//! Fast-forward the existing local branch that the remote advertised as its HEAD.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub(crate) fn matches_advertised_head(reference: &str, fetched: &str, advertised_ref: &str,
    advertised_oid: &str) -> (matches: bool)
    ensures matches == (reference@ == advertised_ref@ && fetched@ == advertised_oid@),
{
    reference == advertised_ref && fetched == advertised_oid
}

/// The remote default must still identify the same root after fetching the named ref.
pub(crate) fn initial_root_matches(reference: &str, source: &str, fetched: &str,
    advertised_ref: &str, advertised_oid: &str) -> (matches: bool)
    ensures matches == (source@ == fetched@ && reference@ == advertised_ref@ && fetched@ == advertised_oid@),
{
    source == fetched && matches_advertised_head(reference, fetched, advertised_ref, advertised_oid)
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{advertised_head, sync};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::matches_advertised_head;
    use crate::{facts::full_oid, ownership::DirectoryLease, start::Runner};
    use serde_json::{Value, json};
    use std::path::Path;

    pub(crate) fn sync(
        r: &mut Runner,
        root: &Path,
        remote: &str,
        fetched_branch: &str,
        base: &str,
    ) -> Value {
        let reference = format!("refs/heads/{fetched_branch}");
        let mut receipt = json!({"remote": remote, "branch": fetched_branch, "target": base});
        let (status, reason) = match fast_forward(r, root, remote, &reference, base, &mut receipt) {
            Ok(outcome) => outcome,
            Err(error) => ("error", error),
        };
        receipt["status"] = json!(status);
        receipt["reason"] = json!(reason);
        receipt
    }

    pub(crate) fn advertised_head(
        r: &mut Runner,
        root: &Path,
        remote: &str,
    ) -> Result<Option<(String, String)>, String> {
        let advertisement = r.text(root, &["ls-remote", "--symref", "--", remote, "HEAD"])?;
        // The HEAD pattern can also match refs/remotes/origin/HEAD. Only the
        // exact HEAD record describes this remote's default.
        let mut lines = advertisement
            .lines()
            .filter_map(|s| s.strip_suffix("\tHEAD"));
        let Some(advertised_ref) = lines.next().and_then(|s| s.strip_prefix("ref: ")) else {
            return Ok(None);
        };
        let advertised_oid = lines.next().ok_or("missing advertised HEAD commit")?;
        full_oid(advertised_oid)?;
        if lines.next().is_some() {
            return Err("ambiguous remote HEAD advertisement".into());
        }
        Ok(Some((advertised_ref.to_owned(), advertised_oid.to_owned())))
    }

    fn fast_forward(
        r: &mut Runner,
        root: &Path,
        remote: &str,
        reference: &str,
        base: &str,
        receipt: &mut Value,
    ) -> Result<(&'static str, String), String> {
        let Some((advertised_ref, advertised_oid)) = advertised_head(r, root, remote)? else {
            return Ok((
                "skipped",
                "remote HEAD has no advertised default branch".into(),
            ));
        };
        if !matches_advertised_head(reference, base, &advertised_ref, &advertised_oid) {
            return Ok((
                "skipped",
                "fetched branch or commit differs from advertised default".into(),
            ));
        }

        // for-each-ref also matches descendants of a missing name. Select the full ref
        // and reject symbolic aliases, which otherwise redirect writes to another branch.
        let refs = r.text(
            root,
            &[
                "for-each-ref",
                "--format=%(refname)%09%(objectname)%09%(symref)",
                "--",
                reference,
            ],
        )?;
        let Some((_, fields)) = refs
            .lines()
            .filter_map(|s| s.split_once('\t'))
            .find(|(name, _)| *name == reference)
        else {
            return Ok(("skipped", "local default branch does not exist".into()));
        };
        let (local, symref) = fields
            .split_once('\t')
            .ok_or("incomplete local branch observation")?;
        full_oid(local)?;
        if !symref.is_empty() {
            return Ok((
                "skipped",
                "local default branch is a symbolic reference".into(),
            ));
        }
        receipt["before"] = json!(local);
        if local == base {
            return Ok(("up-to-date", "local and remote commits match".into()));
        }
        let ancestor = r.command(root, &["merge-base", "--is-ancestor", local, base])?;
        match ancestor.exit_code {
            0 => {}
            1 => return Ok(("skipped", "local history is ahead or diverged".into())),
            code => return Err(format!("Git merge-base exited {code}: {}", ancestor.stderr)),
        }

        let inventory = r.inventory(root)?;
        let primary = inventory.first().ok_or("empty worktree inventory")?;
        let primary_path = Path::new(&primary["worktree"]);
        let Some(_lease) = DirectoryLease::acquire(primary_path, true, None)? else {
            return Ok(("skipped", "primary worktree is busy".into()));
        };
        let mut owners = inventory
            .iter()
            .filter(|row| row.get("branch").is_some_and(|name| name == reference));
        if let Some(owner) = owners.next() {
            if owners.next().is_some()
                || owner != primary
                || owner.contains_key("locked")
                || owner.contains_key("prunable")
            {
                return Ok((
                    "skipped",
                    "default branch has a protected worktree attachment".into(),
                ));
            }
            if let Some(reason) = update_checkout(r, primary_path, reference, local, base)? {
                return Ok(("skipped", reason));
            }
        } else {
            // Git fetch checks every registered checkout and enforces fast-forward
            // updates to refs/heads. Use the object already fetched by the caller.
            let refspec = format!("{base}:{reference}");
            r.git(
                root,
                &[
                    "fetch",
                    "--no-tags",
                    "--no-prune",
                    "--no-recurse-submodules",
                    "--no-write-fetch-head",
                    "--no-auto-maintenance",
                    "--refmap=",
                    "--",
                    ".",
                    &refspec,
                ],
            )?;
        }
        let after = r.oid(root, reference)?;
        receipt["after"] = json!(after);
        if after != base {
            return Err("local default branch changed during synchronization".into());
        }
        Ok((
            "fast-forwarded",
            "verified the local branch at the advertised commit".into(),
        ))
    }

    fn update_checkout(
        r: &mut Runner,
        root: &Path,
        reference: &str,
        local: &str,
        base: &str,
    ) -> Result<Option<String>, String> {
        let flags =
            r.index_observation(root, &["ls-files", "-v", "-z"], r.config.output_limit_bytes)?;
        if flags
            .split(|b| *b == 0)
            .any(|entry| entry.first().is_some_and(|tag| *tag != b'H'))
        {
            return Ok(Some(
                "index contains hidden, unmerged, or sparse paths".into(),
            ));
        }
        if !r
            .git(
                root,
                &[
                    "-c",
                    "core.fsmonitor=false",
                    "status",
                    "--porcelain=v1",
                    "-z",
                    "--untracked-files=all",
                    "--ignore-submodules=none",
                ],
            )?
            .is_empty()
        {
            return Ok(Some("worktree has local changes".into()));
        }
        let id = r.checkout_identity(root)?;
        if id.top != root || id.common != id.metadata || id.branch != reference || id.head != local
        {
            return Ok(Some("primary worktree identity changed".into()));
        }
        for marker in [
            "MERGE_HEAD",
            "CHERRY_PICK_HEAD",
            "REVERT_HEAD",
            "rebase-merge",
            "rebase-apply",
            "BISECT_START",
            "sequencer",
            "index.lock",
            "HEAD.lock",
            "ORIG_HEAD.lock",
            "packed-refs.lock",
            &format!("{reference}.lock"),
        ] {
            if id
                .metadata
                .join(marker)
                .try_exists()
                .map_err(|e| e.to_string())?
            {
                return Ok(Some(format!("active Git operation: {marker}")));
            }
        }
        // Even a clean status can hide ignored files the incoming commit would replace.
        r.git(
            root,
            &[
                "-c",
                "submodule.recurse=false",
                "merge",
                "--ff-only",
                "--no-squash",
                "--no-autostash",
                "--no-overwrite-ignore",
                base,
            ],
        )?;
        Ok(None)
    }
}
