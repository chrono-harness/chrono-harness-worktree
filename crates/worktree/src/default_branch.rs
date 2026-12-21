//! Fast-forward the existing local branch that the remote advertised as its HEAD.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

fn sync_root<'a>(args: &'a [String]) -> (path: Option<&'a str>)
    ensures match path {
        Some(p) => args.len() == 2 && args@[0]@ == "--host-root"@ && p@ == args@[1]@ && p@ != ""@,
        None => args.len() != 2 || args@[0]@ != "--host-root"@ || args@[1]@ == ""@,
    },
{
    if args.len() != 2 || args[0].as_str() != "--host-root" || args[1].as_str() == "" {
        None
    } else { Some(args[1].as_str()) }
}

fn sync_outcome<E>(result: Result<(&'static str,E),E>) -> (pair: (&'static str,E))
    ensures pair == match result { Ok(value) => value, Err(e) => ("error",e) },
{
    match result { Ok(value) => value, Err(e) => ("error",e) }
}

fn primary_identity(top: bool, main: bool, git: bool) -> (valid: bool)
    ensures valid == (top && main && git),
{ top && main && git }

fn advertised_commit<'a,E,V,A>(reference: Option<&'a str>, oid: Option<&'a str>,
    validate: V, extra: A, missing: E, ambiguous: E) -> (out: Result<Option<(&'a str,&'a str)>,E>)
    where V: FnOnce(&'a str) -> Result<(),E>, A: FnOnce() -> bool,
    requires forall|s:&'a str| validate.requires((s,)), extra.requires(()),
    ensures match reference {
        None => out == Ok::<Option<(&str,&str)>,E>(None),
        Some(name) => match oid {
            None => out == Err::<Option<(&str,&str)>,E>(missing),
            Some(id) => (out.is_err() && validate.ensures((id,),Err(out->Err_0))) ||
                ((exists|r:Result<(),E>| #[trigger] validate.ensures((id,),r) && r.is_ok()) &&
                    ((extra.ensures((),true) && out == Err::<Option<(&str,&str)>,E>(ambiguous))
                    || (extra.ensures((),false) && out == Ok::<Option<(&str,&str)>,E>(Some((name,id)))))),
        },
    },
{
    let Some(name) = reference else { return Ok(None); };
    let Some(id) = oid else { return Err(missing); };
    let valid = validate(id);
    assert(validate.ensures((id,),valid));
    valid?;
    if extra() { return Err(ambiguous); }
    Ok(Some((name,id)))
}

fn available_attachment<F: Fn(usize) -> bool>(named: bool, locked: bool, prunable: bool,
    rows: usize, occupied: F) -> (free: bool)
    requires forall|i:usize| 1 <= i < rows ==> occupied.requires((i,)),
    ensures if free { named && !locked && !prunable &&
        forall|i:usize| 1 <= i < rows ==> occupied.ensures((i,),false) }
        else { !named || locked || prunable || exists|i:usize| 1 <= i < rows && occupied.ensures((i,),true) },
{
    if !named || locked || prunable { return false; }
    let mut i = 1usize;
    while i < rows
        invariant 1 <= i, named, !locked, !prunable,
            forall|j:usize| 1 <= j < rows ==> occupied.requires((j,)),
            forall|j:usize| 1 <= j < i ==> occupied.ensures((j,),false),
        decreases rows - i,
    {
        if occupied(i) { return false; }
        i += 1;
    }
    true
}

/// Each nonempty NUL-delimited index entry must start with an ordinary cached tag.
fn ordinary_index(flags: &[u8]) -> (clean: bool)
    ensures clean == (forall|i:int| 0 <= i < flags.len() && (i == 0 || flags@[i-1] == 0)
        ==> #[trigger] flags@[i] == 0 || flags@[i] == 72),
{
    let mut i = 0;
    while i < flags.len()
        invariant i <= flags.len(),
            forall|j:int| 0 <= j < i && (j == 0 || flags@[j-1] == 0)
                ==> #[trigger] flags@[j] == 0 || flags@[j] == 72,
        decreases flags.len() - i,
    {
        if (i == 0 || flags[i-1] == 0) && flags[i] != 0 && flags[i] != 72 { return false; }
        i += 1;
    }
    true
}

fn active_marker<E,F: Fn(usize) -> Result<bool,E>>(count: usize, read: F)
    -> (out: Result<Option<usize>,(usize,E)>)
    requires forall|i:usize| i < count ==> read.requires((i,)),
    ensures match out {
        Ok(None) => forall|i:usize| i < count ==> read.ensures((i,),Ok(false)),
        Ok(Some(i)) => i < count && read.ensures((i,),Ok(true)) &&
            forall|j:usize| j < i ==> read.ensures((j,),Ok(false)),
        Err((i,e)) => i < count && read.ensures((i,),Err(e)) &&
            forall|j:usize| j < i ==> read.ensures((j,),Ok(false)),
    },
{
    let mut i = 0usize;
    while i < count
        invariant i <= count, forall|j:usize| j < count ==> read.requires((j,)),
            forall|j:usize| j < i ==> read.ensures((j,),Ok(false)),
        decreases count - i,
    {
        match read(i) {
            Ok(false) => (),
            Ok(true) => return Ok(Some(i)),
            Err(e) => return Err((i,e)),
        }
        i += 1;
    }
    Ok(None)
}

fn checkout_matches(top: bool, main: bool, branch: &str, head: &str, target: &str, oid: &str)
    -> (valid: bool)
    ensures valid == (top && main && branch@ == target@ && head@ == oid@),
{ top && main && matches_advertised_head(branch,head,target,oid) }

fn sync_status(advance: bool, switching: bool) -> (status: &'static str)
    ensures status == if advance { "fast-forwarded" } else if switching { "switched" } else { "up-to-date" },
{
    if advance { "fast-forwarded" } else if switching { "switched" } else { "up-to-date" }
}

fn update_primary<S,E,P,W,R,M>(state: S, switching: bool, advance: bool, same_head: bool,
    moved: E, protect: P, switch: W, recheck: R, merge: M) -> (out: Result<S,E>)
    where P: FnOnce(S) -> Result<S,E>, W: FnOnce(S) -> Result<S,E>,
          R: FnOnce(S) -> Result<S,E>, M: FnOnce(S) -> Result<S,E>,
    requires protect.requires((state,)), forall|s:S| switch.requires((s,)),
        forall|s:S| recheck.requires((s,)), forall|s:S| merge.requires((s,)),
    ensures if !switching && !advance { out == Ok::<S,E>(state) } else {
        (out.is_err() && protect.ensures((state,),out)) ||
        (exists|s:S| #[trigger] protect.ensures((state,),Ok(s)) &&
            if !switching {
                if same_head { merge.ensures((s,),out) } else { out == Err::<S,E>(moved) }
            } else if !advance { switch.ensures((s,),out) } else {
                (out.is_err() && switch.ensures((s,),out)) ||
                (exists|t:S| #[trigger] switch.ensures((s,),Ok(t)) && (
                    (out.is_err() && recheck.ensures((t,),out)) ||
                    (exists|u:S| #[trigger] recheck.ensures((t,),Ok(u)) && merge.ensures((u,),out))
                ))
            })
    },
{
    if !switching && !advance { return Ok(state); }
    let checked = protect(state)?;
    assert(protect.ensures((state,),Ok(checked)));
    if !switching {
        if !same_head { return Err(moved); }
        return merge(checked);
    }
    let switched = switch(checked)?;
    assert(switch.ensures((checked,),Ok(switched)));
    if !advance { return Ok(switched); }
    let ready = recheck(switched)?;
    assert(recheck.ensures((switched,),Ok(ready)));
    merge(ready)
}

fn refresh_head<T,E,F>(enabled: bool, observe: F) -> (out: Result<Option<T>,E>)
    where F: FnOnce() -> Result<T,E>,
    requires enabled ==> observe.requires(()),
    ensures if !enabled { out == Ok::<Option<T>,E>(None) } else {
        match out { Ok(Some(t)) => observe.ensures((),Ok(t)), Err(e) => observe.ensures((),Err(e)), _ => false }
    },
{ if enabled { Ok(Some(observe()?)) } else { Ok(None) } }

fn can_advance<E,F>(local: &str, base: &str, ancestry: F) -> (out: Result<bool,E>)
    where F: FnOnce() -> Result<bool,E>,
    requires ancestry.requires(()),
    ensures if local@ == base@ { out == Ok::<bool,E>(true) } else { ancestry.ensures((),out) },
{ if local == base { Ok(true) } else { ancestry() } }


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

    // verus-boundary bb6baed762bc712260adb1b43ede95534c76ee043d273e8f3bc9fcdcef71a669 Apply sync_root to native argv, locate the main checkout from the common directory and surface the actual synchronization error from the report.
    pub(crate) fn run(args: &[String]) -> Result<Value, String> {
        let path = super::sync_root(args).ok_or("expected sync-default --host-root ROOT")?;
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

    // verus-boundary e820a62c3d4744ed9f8a53c23f3ff328e9cc6293a83c5eca46c94694574c9c6c Use refresh_head to gate network observation and primary_identity and matches_advertised_head before the native named branch fetch.
    fn refresh(r: &mut Runner, root: &Path) -> Result<Value, String> {
        let remote = r.config.remote.clone();
        let Some(advertised) = super::refresh_head(r.config.sync_default_branch, || {
            advertised_head(r, root, &remote)
        })?
        else {
            return Ok(json!({"status":"disabled","reason":"disabled by host policy"}));
        };
        let Some((reference, oid)) = advertised else {
            return Ok(json!({"status":"skipped","reason":"no advertised default branch"}));
        };
        let branch = reference
            .strip_prefix("refs/heads/")
            .ok_or("invalid default branch")?;
        let id = r.checkout_identity(root)?;
        if !super::primary_identity(
            id.top == root,
            id.common == id.metadata,
            id.common == root.join(".git"),
        ) {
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

    // verus-boundary 411d85914b1fbd6fcf89578e829f9725f181c1ce3841cefc5fc9b4f5165bcdf8 Use sync_outcome to preserve the native fast-forward result or error in its separate JSON receipt.
    pub(crate) fn sync(
        r: &mut Runner,
        root: &Path,
        remote: &str,
        fetched_branch: &str,
        base: &str,
    ) -> Value {
        let reference = format!("refs/heads/{fetched_branch}");
        let mut receipt = json!({"remote": remote, "branch": fetched_branch, "target": base});
        let (status, reason) = super::sync_outcome(fast_forward(
            r,
            root,
            remote,
            &reference,
            base,
            &mut receipt,
        ));
        receipt["status"] = json!(status);
        receipt["reason"] = json!(reason);
        receipt
    }

    // verus-boundary b99da430d6143413d00e8a9782f5c9f7c3db05e8b08a3c6c1ed4833e9fd021dc Project only exact HEAD records from native Git output and use advertised_commit to validate the full OID before rejecting ambiguity.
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
        let name = lines.next().and_then(|s| s.strip_prefix("ref: "));
        super::advertised_commit(
            name,
            lines.next(),
            full_oid,
            || lines.next().is_some(),
            "missing advertised HEAD commit".into(),
            "ambiguous remote HEAD advertisement".into(),
        )
        .map(|head| head.map(|(name, id)| (name.to_owned(), id.to_owned())))
    }

    // verus-boundary 72c15bacd50496606155d4e2dfd0fd2d1b1e6cad30fb9b4841011fdc7c20d0dd Bind native Git, lease and inventory facts to matches_advertised_head, can_advance, available_attachment, update_primary and checkout_matches before reporting sync_status.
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
        if !super::can_advance(local, base, || {
            let ancestor = r.command(root, &["merge-base", "--is-ancestor", local, base])?;
            match ancestor.exit_code {
                0 => Ok(true),
                1 => Ok(false),
                code => Err(format!("Git merge-base exited {code}: {}", ancestor.stderr)),
            }
        })? {
            return Ok(("skipped", "local history is ahead or diverged".into()));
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
        if !super::available_attachment(
            current.starts_with("refs/heads/"),
            primary.contains_key("locked"),
            primary.contains_key("prunable"),
            inventory.len(),
            |i| {
                inventory[i]
                    .get("branch")
                    .is_some_and(|b| b == reference || b == current)
            },
        ) {
            return Ok(("skipped", "protected worktree attachment".into()));
        }
        let switching = current != reference;
        let advance = local != base;
        enum Stop {
            Skipped(String),
            Failed(String),
        }
        let update = super::update_primary(
            &mut *r,
            switching,
            advance,
            head == local,
            Stop::Skipped("local default branch changed".into()),
            |r| match protected(r, primary_path, current, head, reference).map_err(Stop::Failed)? {
                Some(reason) => Err(Stop::Skipped(reason)),
                None => Ok(r),
            },
            |r| {
                let branch = reference
                    .strip_prefix("refs/heads/")
                    .ok_or_else(|| Stop::Failed("invalid default branch".into()))?;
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
                )
                .map_err(Stop::Failed)?;

                receipt["previous_branch"] = json!(current);
                Ok(r)
            },
            // A checkout hook may have changed HEAD or files.
            |r| match protected(r, primary_path, reference, local, reference)
                .map_err(Stop::Failed)?
            {
                Some(reason) => Err(Stop::Skipped(reason)),
                None => Ok(r),
            },
            |r| {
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
                )
                .map_err(Stop::Failed)?;

                Ok(r)
            },
        );
        match update {
            Err(Stop::Skipped(reason)) => return Ok(("skipped", reason)),
            Err(Stop::Failed(error)) => return Err(error),
            Ok(_) => (),
        }
        let after = r.checkout_identity(primary_path)?;
        receipt["after"] = json!(after.head);
        if !super::checkout_matches(
            after.top == primary_path,
            after.common == after.metadata,
            &after.branch,
            &after.head,
            reference,
            base,
        ) {
            return Err("primary checkout changed during synchronization".into());
        }
        let status = super::sync_status(advance, switching);
        Ok((
            status,
            "verified primary branch and advertised commit".into(),
        ))
    }

    // verus-boundary e86663be72512333b97ffe7c767efc9b24cdb1d465e05bbe5b66eee84af715b9 Use ordinary_index on NUL records, checkout_matches on native checkout identity and active_marker for ordered file existence checks and first errors.
    fn protected(
        r: &mut Runner,
        root: &Path,
        reference: &str,
        local: &str,
        target: &str,
    ) -> Result<Option<String>, String> {
        let flags =
            r.index_observation(root, &["ls-files", "-v", "-z"], r.config.output_limit_bytes)?;
        if !super::ordinary_index(&flags) {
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
        if !super::checkout_matches(
            id.top == root,
            id.common == id.metadata,
            &id.branch,
            &id.head,
            reference,
            local,
        ) {
            return Ok(Some("primary worktree identity changed".into()));
        }
        let markers = [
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
        ];
        if let Some(i) = super::active_marker(markers.len(), |i| {
            id.metadata
                .join(markers[i])
                .try_exists()
                .map_err(|e| e.to_string())
        })
        .map_err(|(_, error)| error)?
        {
            return Ok(Some(format!("active Git operation: {}", markers[i])));
        }
        Ok(None)
    }
}
