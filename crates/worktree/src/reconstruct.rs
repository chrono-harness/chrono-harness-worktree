use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::document::{decode, no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::{
    Start,
    start::{self, Runner, paths},
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    schema: String,
    base: String,
    candidate: String,
    changes: Vec<Change>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Change {
    path: String,
    action: Action,
    reason: Option<String>,
}
verus! {

fn reconstruction_schema(schema: &str) -> (ok: bool)
    ensures ok == (schema@ == "chrono-worktree-reconstruction/v1"@),
{ schema == "chrono-worktree-reconstruction/v1" }

fn same_revision(expected: &str, observed: &str) -> (ok: bool)
    ensures ok == (expected@ == observed@),
{ expected != observed }

fn patch_bytes<E,F: FnOnce() -> Result<Vec<u8>,E>>(count: usize, generate: F)
    -> (out: Result<Vec<u8>,E>)
    requires count > 0 ==> generate.requires(()),
    ensures if count == 0 { out.is_ok() && out->Ok_0@.len() == 0 }
        else { generate.ensures((),out) },
{ if count == 0 { Ok(Vec::new()) } else { generate() } }

pub fn apply_patch<E,F,D>(len: usize, apply: F, failure: D) -> (out: Result<(),E>)
    where F: FnOnce() -> Result<i32,E>, D: FnOnce(i32) -> E,
    requires len > 0 ==> apply.requires(()), forall|n:i32| failure.requires((n,)),
    ensures if len == 0 { out.is_ok() } else { match out {
        Ok(()) => apply.ensures((),Ok(0i32)),
        Err(e) => apply.ensures((),Err(e)) || exists|n:i32| n != 0 &&
            #[trigger] apply.ensures((),Ok(n)) && failure.ensures((n,),e),
    }},
{
    if len == 0 { return Ok(()); }
    let code = apply()?;
    assert(apply.ensures((),Ok(code)));
    if code != 0 { return Err(failure(code)); }
    Ok(())
}

/// No unlock until the staged paths, source HEAD and source cleanliness agree.
pub fn complete_reconstruction<S,E,H,C,U>(state: S, subset: bool, extra: E, drift: E,
    stable: H, clean: C, unlock: U) -> (out: Result<(),E>)
    where H: FnOnce(S) -> Result<(S,bool),E>, C: FnOnce(S) -> Result<S,E>, U: FnOnce(S) -> Result<(),E>,
    requires stable.requires((state,)), forall|s:S| clean.requires((s,)), forall|s:S| unlock.requires((s,)),
    ensures if !subset { out == Err::<(),E>(extra) } else {
        (out.is_err() && stable.ensures((state,),Err(out->Err_0))) ||
        (out == Err::<(),E>(drift) && exists|s:S| #[trigger] stable.ensures((state,),Ok((s,false)))) ||
        (exists|s:S| #[trigger] stable.ensures((state,),Ok((s,true))) && (
            (out.is_err() && clean.ensures((s,),Err(out->Err_0))) ||
            (exists|t:S| #[trigger] clean.ensures((s,),Ok(t)) && unlock.ensures((t,),out))))
    },
{
    if !subset { return Err(extra); }
    let (checked,same) = stable(state)?;
    assert(stable.ensures((state,),Ok((checked,same))));
    if !same { return Err(drift); }
    let ready = clean(checked)?;
    assert(clean.ensures((checked,),Ok(ready)));
    unlock(ready)
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "lowercase"))]
pub(crate) enum Action { Carry, Retire }

pub(crate) fn valid_choice(fresh: bool, action: &Action, trimmed_reason: Option<&str>)
    -> (valid: bool)
    ensures valid == (fresh && (action is Carry || (trimmed_reason is Some
        && trimmed_reason->Some_0@.len() > 0))),
{
    fresh && match action {
        Action::Carry => true,
        Action::Retire => match trimmed_reason {
            Some(reason) => !reason.is_empty(),
            None => false,
        },
    }
}

pub(crate) enum Selection { Done, Mismatch, Carry(String), Retire }

/// Both iterators yield unique paths in the same string order.
pub(crate) fn select_path(changed: Option<String>, declared: Option<(String, Action)>)
    -> (selection: Selection)
    ensures
        (selection is Done) == (changed is None && declared is None),
        (selection is Mismatch) == (changed.is_some() != declared.is_some()
            || (changed is Some && declared is Some && changed->Some_0@ != declared->Some_0.0@)),
        (selection is Retire) == (changed is Some && declared is Some
            && changed->Some_0@ == declared->Some_0.0@ && declared->Some_0.1 is Retire),
        (selection is Carry) == (changed is Some && declared is Some
            && changed->Some_0@ == declared->Some_0.0@ && declared->Some_0.1 is Carry),
        selection is Carry ==> selection->Carry_0@ == changed->Some_0@,
{
    match (changed, declared) {
        (None, None) => Selection::Done,
        (Some(path), Some((choice, action))) if path.as_str() == choice.as_str() => {
            match action {
                Action::Carry => Selection::Carry(path),
                Action::Retire => Selection::Retire,
            }
        },
        _ => Selection::Mismatch,
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Input {
    path: String,
    bytes: Vec<u8>,
    base: String,
    candidate: String,
    choices: BTreeMap<String, Action>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0fa2645fe8c9a9b349609c692bd02df543537ee363bf2f44ba278e0194bdfdf3 Check reconstruction_schema, native full object IDs and relative paths, then use valid_choice on each map insertion and trimmed retirement reason.
pub(crate) fn read(root: &Path, path: &str) -> Result<Input, String> {
    relative_path(path)?;
    if !path.starts_with(".chrono-harness/state/") {
        return Err("reconstruction plan must be under .chrono-harness/state".into());
    }
    let bytes = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
    let plan: Plan = decode(&bytes)?;
    if !reconstruction_schema(&plan.schema) {
        return Err("unsupported reconstruction plan schema".into());
    }
    facts::full_oid(&plan.base)?;
    facts::full_oid(&plan.candidate)?;
    let mut choices = BTreeMap::new();
    for change in plan.changes {
        relative_path(&change.path)?;
        let fresh = choices.insert(change.path, change.action).is_none();
        if !valid_choice(
            fresh,
            &change.action,
            change.reason.as_deref().map(str::trim),
        ) {
            return Err("duplicate reconstruction path or retirement without a reason".into());
        }
    }
    Ok(Input {
        path: path.into(),
        bytes,
        base: plan.base,
        candidate: plan.candidate,
        choices,
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8a562569d81bc4d14ddfed05850e45bb07daae91d41193d7ce9a69d21d659e7b Use same_revision for the endpoints and HEAD, select_path on ordered inventory, patch_bytes and apply_patch for Git IO, and complete_reconstruction before releasing the creation lock.
pub(crate) fn execute(
    r: &mut Runner,
    o: &Start,
    config_bytes: &[u8],
    token: &str,
    report: &mut Value,
    input: Input,
) -> Result<(), String> {
    report["reconstruction"] = value!({"path":input.path,"sha256":sha256(&input.bytes),"input_bytes":input.bytes,"source_base":input.base,"source_candidate":input.candidate});
    if !same_revision(&input.candidate, &r.oid(&o.root, "HEAD")?) {
        return Err("reconstruction candidate differs from source HEAD".into());
    }
    for revision in [&input.base, &input.candidate] {
        if !same_revision(
            revision,
            &r.oid(&o.root, &format!("{revision}^{{commit}}"))?,
        ) {
            return Err("reconstruction endpoint is not a commit".into());
        }
    }
    let ancestry = r.command(
        &o.root,
        &["merge-base", "--is-ancestor", &input.base, &input.candidate],
    )?;
    if ancestry.exit_code != 0 {
        return Err(format!(
            "reconstruction base ancestry check exited {}",
            ancestry.exit_code
        ));
    }
    let config_path = r.config.host_config.clone();
    let (registrations, _) = start::registrations(r, &o.root, &input.candidate, &config_path)?;
    if !registrations
        .client
        .nonartifact_paths(registrations.config(), std::slice::from_ref(&input.path))?
        .is_empty()
    {
        return Err("reconstruction plan lacks a registered artifact owner".into());
    }
    start::cleanliness(r, &o.root, registrations.config())?;
    let changed = paths(r.git(
        &o.root,
        &[
            "diff",
            "--name-only",
            "--no-renames",
            "--no-ext-diff",
            "--no-textconv",
            "-z",
            &input.base,
            &input.candidate,
            "--",
        ],
    )?)?;
    let mut changed = changed.into_iter();
    let mut declared = input.choices.into_iter();
    let mut carried = BTreeSet::new();
    loop {
        match select_path(changed.next(), declared.next()) {
            Selection::Done => break,
            Selection::Mismatch => {
                return Err(
                    "reconstruction choices must cover exactly the original DELTA paths".into(),
                );
            }
            Selection::Carry(path) => {
                carried.insert(path);
            }
            Selection::Retire => {}
        }
    }
    let patch = patch_bytes(carried.len(), || {
        let mut argv = vec![
            "--literal-pathspecs",
            "diff",
            "--binary",
            "--full-index",
            "--no-renames",
            "--no-ext-diff",
            "--no-textconv",
            "--src-prefix=a/",
            "--dst-prefix=b/",
            &input.base,
            &input.candidate,
            "--",
        ];
        argv.extend(carried.iter().map(String::as_str));
        r.git(&o.root, &argv)
    })?;
    report["reconstruction"]["patch_sha256"] = value!(sha256(&patch));
    report["reconstruction"]["carried_paths"] = value!(carried);
    if !same_revision(&input.candidate, &r.oid(&o.root, "HEAD")?) {
        return Err("source HEAD changed during reconstruction preparation".into());
    }
    // Keep the original creation lock until the staged result is verified.
    start::execute(r, o, config_bytes, token, report, true)?;
    let target = report["destination"]
        .as_str()
        .ok_or("missing destination")?
        .to_string();
    let branch = report["branch_ref"]
        .as_str()
        .ok_or("missing branch")?
        .to_string();
    let base = report["base"]
        .as_str()
        .ok_or("missing fetched base")?
        .to_string();
    report["context"]["candidate"] = Value::Null;
    let target_path = Path::new(&target);
    apply_patch(
        patch.len(),
        || {
            r.input(
                target_path,
                &["apply", "--3way", "--index", "--binary", "-"],
                &patch,
            )
            .map(|applied| applied.exit_code)
        },
        |code| {
            format!(
                "reconstruction apply exited {code}; preserve worktree and lock for AI reconciliation"
            )
        },
    )?;
    start::ensure_identity(r, &o.root, target_path, &branch, &base, token)?;
    let tree = r.text(target_path, &["write-tree"])?.trim().to_string();
    facts::full_oid(&tree)?;
    start::exact_checkout(r, target_path, &tree)?;
    let staged = paths(r.git(
        target_path,
        &[
            "diff",
            "--cached",
            "--name-only",
            "--no-renames",
            "--no-ext-diff",
            "--no-textconv",
            "-z",
            &base,
            "--",
        ],
    )?)?;
    complete_reconstruction(
        r,
        staged.is_subset(&carried),
        "reconstruction changed an undeclared path; preserve worktree and lock".to_string(),
        "source HEAD changed during reconstruction; preserve both worktrees".to_string(),
        |r| {
            let same = same_revision(&input.candidate, &r.oid(&o.root, "HEAD")?);
            Ok((r, same))
        },
        |r| {
            start::cleanliness(r, &o.root, registrations.config())?;
            Ok(r)
        },
        |r| {
            report["reconstruction"]["index_tree"] = value!(tree);
            report["reconstruction"]["staged_paths"] = value!(staged);
            report["recovery"] = value!(
                "Old work is preserved. Review the staged reconstruction, reconcile semantics, commit, then run the registered canonical check with new evidence."
            );
            start::unlock(r, &o.root, &target, &format!("refs/heads/{branch}"), &base)
        },
    )
}
