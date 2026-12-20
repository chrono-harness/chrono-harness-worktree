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
pub(crate) use native::{advertised_head, run, sync};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::matches_advertised_head;
    use crate::{facts::full_oid, ownership::DirectoryLease, start::Runner};
    use serde_json::{Value, json};
    use std::path::Path;

    pub(crate) fn run(args: &[String]) -> Result<Value, String> {
        let [option, path] = args else {
            return Err("expected sync-default --host-root ROOT".into());
        };
        if option != "--host-root" || path.is_empty() {
            return Err("expected sync-default --host-root ROOT".into());
        }
        let common = crate::publication::git_common_dir(Path::new(path), None)?;
        let root = common
            .parent()
            .filter(|p| p.join(".git") == common)
            .ok_or("cannot establish the primary checkout from the Git common directory")?;
        let (config, bytes) = crate::publication::committed_configuration(root)?;
        crate::start::with_report(
            root,
            ".chrono-harness/worktree.json",
            config,
            &bytes,
            "sync-default",
            "succeeded",
            |r, _, report| {
                let outcome =
                    refresh(r, root).unwrap_or_else(|e| json!({"status":"error","reason":e}));
                report["default_branch_sync"] = outcome;
                if report["default_branch_sync"]["status"] == "error" {
                    return Err(report["default_branch_sync"]["reason"]
                        .as_str()
                        .unwrap_or("default branch synchronization failed")
                        .to_string());
                }
                Ok(())
            },
        )
    }

    fn refresh(r: &mut Runner, root: &Path) -> Result<Value, String> {
        if !r.config.sync_default_branch {
            return Ok(json!({"status":"disabled","reason":"disabled by host policy"}));
        }
        let remote = r.config.remote.clone();
        let Some((reference, oid)) = advertised_head(r, root, &remote)? else {
            return Ok(json!({"status":"skipped","reason":"no advertised default branch"}));
        };
        let branch = reference
            .strip_prefix("refs/heads/")
            .ok_or("invalid default branch")?;
        let id = r.checkout_identity(root)?;
        if id.top != root || id.common != id.metadata || id.common != root.join(".git") {
            return Err("primary checkout identity changed".into());
        }
        if matches_advertised_head(&id.branch, &id.head, &reference, &oid) {
            return Ok(
                json!({"status":"up-to-date","remote":remote,"branch":branch,
                "target":oid,"after":id.head,"reason":"primary matches remote HEAD"}),
            );
        }
        // Limit the fetch to the named branch, without touching FETCH_HEAD or caller refmaps.
        r.git(root, &["check-ref-format", &reference])?;
        let tracking = format!("refs/remotes/{remote}/{branch}");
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
                &remote,
                &format!("{reference}:{tracking}"),
            ],
        )?;
        let base = r.oid(root, &format!("{tracking}^{{commit}}"))?;
        Ok(sync(r, root, &remote, branch, &base))
    }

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
        if local != base {
            let ancestor = r.command(root, &["merge-base", "--is-ancestor", local, base])?;
            match ancestor.exit_code {
                0 => {}
                1 => return Ok(("skipped", "local history is ahead or diverged".into())),
                code => return Err(format!("Git merge-base exited {code}: {}", ancestor.stderr)),
            }
        }

        let inventory = r.inventory(root)?;
        let primary = inventory.first().ok_or("empty worktree inventory")?;
        let primary_path = Path::new(&primary["worktree"]);
        let Some(_lease) = DirectoryLease::acquire(primary_path, true, None)? else {
            return Ok(("skipped", "primary worktree is busy".into()));
        };
        let (Some(current), Some(head)) = (primary.get("branch"), primary.get("HEAD")) else {
            return Ok(("skipped", "primary checkout has no attached branch".into()));
        };
        if !current.starts_with("refs/heads/")
            || primary.contains_key("locked")
            || primary.contains_key("prunable")
            || inventory.iter().skip(1).any(|row| {
                row.get("branch")
                    .is_some_and(|b| b == reference || b == current)
            })
        {
            return Ok(("skipped", "protected worktree attachment".into()));
        }
        let switching = current != reference;
        if switching || local != base {
            if let Some(reason) = protected(r, primary_path, current, head, reference)? {
                return Ok(("skipped", reason));
            }
            if switching {
                let branch = reference
                    .strip_prefix("refs/heads/")
                    .ok_or("invalid default branch")?;
                r.git(
                    primary_path,
                    &[
                        "-c",
                        "submodule.recurse=false",
                        "switch",
                        "--no-guess",
                        "--no-overwrite-ignore",
                        "--",
                        branch,
                    ],
                )?;
                receipt["previous_branch"] = json!(current);
            }
            if local != base {
                // Recheck after switching. A checkout hook may have changed HEAD or files.
                if switching {
                    if let Some(reason) = protected(r, primary_path, reference, local, reference)? {
                        return Ok(("skipped", reason));
                    }
                } else if head != local {
                    return Ok(("skipped", "local default branch changed".into()));
                }
                r.git(
                    primary_path,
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
            }
        }

        let after = r.checkout_identity(primary_path)?;
        receipt["after"] = json!(after.head);
        if after.top != primary_path
            || after.common != after.metadata
            || !matches_advertised_head(&after.branch, &after.head, reference, base)
        {
            return Err("primary checkout changed during synchronization".into());
        }
        let status = if local != base {
            "fast-forwarded"
        } else if switching {
            "switched"
        } else {
            "up-to-date"
        };
        Ok((
            status,
            "verified primary branch and advertised commit".into(),
        ))
    }

    fn protected(
        r: &mut Runner,
        root: &Path,
        reference: &str,
        local: &str,
        target: &str,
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
            &format!("{target}.lock"),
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
        Ok(None)
    }
}
