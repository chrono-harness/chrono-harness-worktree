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
use std::{collections::BTreeMap, fs, path::Path};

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
{ expected == observed }

/// Query HEAD, then both peeled endpoints, before checking ancestry.
#[verifier::prophetic]
pub open spec fn revision_result<'a,S,Q>(s:S, revision:Option<&'a str>, expected:&str,
    query:Q, mismatch:&str, out:Result<S,String>) -> bool
    where Q:Fn(S,Option<&'a str>)->Result<(S,String),String>,
{
    (out.is_err() && query.ensures((s,revision),Err(out->Err_0))) ||
    exists|next:S,observed:String| #[trigger] query.ensures((s,revision),Ok((next,observed))) &&
        if observed@ == expected@ { out == Ok(next) }
        else { out.is_err() && out->Err_0@ == mismatch@ }
}

fn check_revision<'a,S,Q>(s:S, revision:Option<&'a str>, expected:&str,
    query:&Q, mismatch:&str) -> (out:Result<S,String>)
    where Q:Fn(S,Option<&'a str>)->Result<(S,String),String>,
    requires query.requires((s,revision)),
    ensures revision_result(s,revision,expected,*query,mismatch,out),
{
    let (next,observed) = query(s,revision)?;
    assert(query.ensures((s,revision),Ok((next,observed))));
    if !same_revision(expected,observed.as_str()) { return Err(mismatch.to_string()); }
    Ok(next)
}

pub fn reconstruction_source<'a,S,Q,A,D>(initial:S, base:&'a str, candidate:&'a str,
    query:Q, ancestry:A, failure:D) -> (out:Result<S,String>)
    where Q:Fn(S,Option<&'a str>)->Result<(S,String),String>,
          A:FnOnce(S,&'a str,&'a str)->Result<(S,i32),String>, D:FnOnce(i32)->String,
    requires forall|s:S,r:Option<&'a str>| query.requires((s,r)),
        forall|s:S| ancestry.requires((s,base,candidate)),
        forall|code:i32| failure.requires((code,)),
    ensures ({
        let drift = "reconstruction candidate differs from source HEAD";
        let invalid = "reconstruction endpoint is not a commit";
        (out.is_err() && revision_result(initial,None,candidate,query,drift,out)) ||
        (exists|h:S| #[trigger] revision_result(initial,None,candidate,query,drift,Ok(h)) && (
            (out.is_err() && revision_result(h,Some(base),base,query,invalid,out)) ||
            (exists|b:S| #[trigger] revision_result(h,Some(base),base,query,invalid,Ok(b)) && (
                (out.is_err() && revision_result(b,Some(candidate),candidate,query,invalid,out)) ||
                (exists|c:S| #[trigger] revision_result(b,Some(candidate),candidate,query,invalid,Ok(c)) &&
                    ((out.is_err() && ancestry.ensures((c,base,candidate),Err(out->Err_0))) ||
                    (exists|last:S,code:i32| #[trigger] ancestry.ensures((c,base,candidate),Ok((last,code))) &&
                        if code == 0 { out == Ok(last) }
                        else { out.is_err() && failure.ensures((code,),out->Err_0) })))))
        ))
    }),
{
    let h = check_revision(initial,None,candidate,&query,"reconstruction candidate differs from source HEAD")?;
    let invalid = "reconstruction endpoint is not a commit";
    let b = check_revision(h,Some(base),base,&query,invalid)?;
    let c = check_revision(b,Some(candidate),candidate,&query,invalid)?;
    let (last,code) = ancestry(c,base,candidate)?;
    assert(ancestry.ensures((c,base,candidate),Ok((last,code))));
    if code != 0 { return Err(failure(code)); }
    Ok(last)
}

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
pub enum Action { Carry, Retire }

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

pub type PlanRow<'a> = (&'a str, &'a Action, Option<&'a str>);

#[verifier::prophetic]
pub open spec fn choice_result<'a,S,P,I>(prior:S, row:PlanRow<'a>, path:P, insert:I,
    result:Result<S,String>) -> bool
    where P:Fn(&'a str)->Result<(),String>, I:Fn(S,&'a str,&'a Action)->(S,bool),
{
    let (name,action,reason) = row;
    (result.is_err() && path.ensures((name,),Err(result->Err_0))) ||
    (path.ensures((name,),Ok(())) && exists|next:S, fresh:bool|
        #[trigger] insert.ensures((prior,name,action),(next,fresh)) &&
        if fresh && (*action is Carry || (reason is Some && reason->Some_0@.len()>0)) {
            result == Ok(next)
        } else {
            result.is_err() && result->Err_0@ ==
                "duplicate reconstruction path or retirement without a reason"@
        })
}

/// Each row must pass relative-path validation before insertion. A failure
/// returns only the first error, never a partially validated plan.
pub fn plan_choices<'a,S,P,I>(initial:S, rows:&[PlanRow<'a>], path:P, insert:I)
    -> (out:Result<S,String>)
    where P:Fn(&'a str)->Result<(),String>, I:Fn(S,&'a str,&'a Action)->(S,bool),
    requires forall|name:&'a str| path.requires((name,)),
        forall|s:S,name:&'a str,action:&'a Action| insert.requires((s,name,action)),
    ensures exists|states:Seq<S>| states.len()>0 && states.len()<=rows.len()+1 &&
        states[0]==initial &&
        (forall|j:int| 0<=j<states.len()-1 ==>
            #[trigger] choice_result(states[j],rows@[j],path,insert,Ok(states[j+1]))) &&
        match out {
            Ok(last) => states.len()==rows.len()+1 && states.last()==last,
            Err(e) => states.len()<=rows.len() &&
                choice_result(states.last(),rows@[states.len()-1],path,insert,Err(e)),
        },
{
    let mut map = initial;
    let mut i = 0usize;
    let ghost mut states = seq![initial];
    while i < rows.len()
        invariant
            i<=rows.len(), states.len()==i+1, states[0]==initial, states[i as int]==map,
            forall|name:&'a str| path.requires((name,)),
            forall|s:S,name:&'a str,action:&'a Action| insert.requires((s,name,action)),
            forall|j:int| 0<=j<i ==>
                #[trigger] choice_result(states[j],rows@[j],path,insert,Ok(states[j+1])),
        decreases rows.len()-i,
    {
        let (name,action,reason) = rows[i];
        path(name)?;
        let (next,fresh) = insert(map,name,action);
        assert(insert.ensures((map,name,action),(next,fresh)));
        if !valid_choice(fresh,action,reason) {
            return Err("duplicate reconstruction path or retirement without a reason".to_string());
        }
        proof {
            let before = states;
            states = states.push(next);
            assert forall|j:int| 0<=j<=i implies
                #[trigger] choice_result(states[j],rows@[j],path,insert,Ok(states[j+1])) by {
                if j<i {
                    assert(choice_result(before[j],rows@[j],path,insert,Ok(before[j+1])));
                }
            }
        }
        map = next;
        i += 1;
    }
    Ok(map)
}

pub(crate) enum Selection<'a> { Done, Mismatch, Carry(&'a str), Retire }

/// Both iterators yield unique paths in the same string order.
pub(crate) fn select_path<'a>(changed: Option<&'a str>, declared: Option<(&str, &Action)>)
    -> (selection: Selection<'a>)
    ensures
        (selection is Done) == (changed is None && declared is None),
        (selection is Mismatch) == (changed.is_some() != declared.is_some()
            || (changed is Some && declared is Some && changed->Some_0@ != declared->Some_0.0@)),
        (selection is Retire) == (changed is Some && declared is Some
            && changed->Some_0@ == declared->Some_0.0@ && (*declared->Some_0.1) is Retire),
        (selection is Carry) == (changed is Some && declared is Some
            && changed->Some_0@ == declared->Some_0.0@ && (*declared->Some_0.1) is Carry),
        selection is Carry ==> selection->Carry_0 == changed->Some_0,
{
    match (changed, declared) {
        (None, None) => Selection::Done,
        (Some(path), Some((choice, action))) if path == choice => {
            match action {
                Action::Carry => Selection::Carry(path),
                Action::Retire => Selection::Retire,
            }
        },
        _ => Selection::Mismatch,
    }
}

pub open spec fn carried_prefix<'a>(paths:Seq<&'a str>, choices:Seq<(&str,&Action)>, n:nat)
    -> Seq<&'a str>
    decreases n,
{
    if n == 0 { Seq::empty() } else {
        let prior = carried_prefix(paths,choices,(n-1) as nat);
        if *choices[n-1].1 is Carry { prior.push(paths[n-1]) } else { prior }
    }
}

/// The result is exactly the ordered Carry subsequence. On failure the
/// index points at the first unequal pair or the first unmatched suffix.
pub fn reconstruction_paths<'a>(paths:&[&'a str], choices:&[(&str,&Action)])
    -> (out:Result<Vec<&'a str>,usize>)
    ensures match out {
        Ok(kept) => paths.len() == choices.len() &&
            (forall|j:int| 0 <= j < paths.len() ==> #[trigger] paths@[j]@ == choices@[j].0@) &&
            kept@ == carried_prefix(paths@,choices@,paths.len() as nat),
        Err(i) => i <= paths.len() && i <= choices.len() &&
            (forall|j:int| 0 <= j < i ==> #[trigger] paths@[j]@ == choices@[j].0@) &&
            ((i == paths.len()) != (i == choices.len()) ||
                (i < paths.len() && i < choices.len() && paths@[i as int]@ != choices@[i as int].0@)),
    },
{
    let mut kept = Vec::new();
    let mut i = 0usize;
    loop
        invariant
            i <= paths.len(), i <= choices.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] paths@[j]@ == choices@[j].0@,
            kept@ == carried_prefix(paths@,choices@,i as nat),
        decreases paths.len()-i,
    {
        let path = if i < paths.len() { Some(paths[i]) } else { None };
        let choice = if i < choices.len() { Some(choices[i]) } else { None };
        match select_path(path,choice) {
            Selection::Done => return Ok(kept),
            Selection::Mismatch => return Err(i),
            Selection::Carry(path) => kept.push(path),
            Selection::Retire => (),
        }
        i += 1;
    }
}

/// The lookup is against the sorted Carry projection used by the patch.
pub fn staged_subset<'a,F:Fn(&'a str)->bool>(staged:&[&'a str], contains:F)
    -> (ok:bool)
    requires forall|path:&'a str| contains.requires((path,)),
    ensures if ok {
        forall|i:int| 0 <= i < staged.len() ==> #[trigger] contains.ensures((staged@[i],),true)
    } else {
        exists|i:int| 0 <= i < staged.len() && #[trigger] contains.ensures((staged@[i],),false) &&
            forall|j:int| 0 <= j < i ==> #[trigger] contains.ensures((staged@[j],),true)
    },
{
    let mut i = 0usize;
    while i < staged.len()
        invariant
            i <= staged.len(),
            forall|path:&'a str| contains.requires((path,)),
            forall|j:int| 0 <= j < i ==> #[trigger] contains.ensures((staged@[j],),true),
        decreases staged.len()-i,
    {
        if !contains(staged[i]) { return false; }
        i += 1;
    }
    true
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
// verus-boundary 3c5d71661239b47d4d9976bf2cb3758862a04c04c451d94cc855b7cbe85fd484 Use registered_backup and reconstruction_schema before plan_choices. Supply decoded order, relative paths, full OIDs, trimmed reasons and the actual map insertion result.
pub(crate) fn read(root: &Path, path: &str) -> Result<Input, String> {
    relative_path(path)?;
    if !crate::rebind::registered_backup(path.as_bytes()) {
        return Err("reconstruction plan must be under .chrono-harness/state".into());
    }
    let bytes = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
    let plan: Plan = decode(&bytes)?;
    if !reconstruction_schema(&plan.schema) {
        return Err("unsupported reconstruction plan schema".into());
    }
    facts::full_oid(&plan.base)?;
    facts::full_oid(&plan.candidate)?;
    let rows: Vec<_> = plan
        .changes
        .iter()
        .map(|change| {
            (
                change.path.as_str(),
                &change.action,
                change.reason.as_deref().map(str::trim),
            )
        })
        .collect();
    let choices = plan_choices(
        BTreeMap::new(),
        &rows,
        relative_path,
        |mut map, path, action| {
            let fresh = map.insert(path.to_owned(), *action).is_none();
            (map, fresh)
        },
    )?;
    Ok(Input {
        path: path.into(),
        bytes,
        base: plan.base,
        candidate: plan.candidate,
        choices,
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2d8a273a040a317932c34a3fa8ad31acafd7b3789f98f882e4b4c2ffdfb9aeac Use reconstruction_source for HEAD, endpoints and ancestry, reconstruction_paths on sorted Git and plan inventories, staged_subset with binary search, patch_bytes and apply_patch for Git IO, and complete_reconstruction before releasing the creation lock.
pub(crate) fn execute(
    r: &mut Runner,
    o: &Start,
    config_bytes: &[u8],
    token: &str,
    report: &mut Value,
    input: Input,
) -> Result<(), String> {
    report["reconstruction"] = value!({"path":input.path,"sha256":sha256(&input.bytes),"input_bytes":input.bytes,"source_base":input.base,"source_candidate":input.candidate});
    let r = reconstruction_source(
        r,
        &input.base,
        &input.candidate,
        |runner, revision| {
            let observed = match revision {
                None => runner.oid(&o.root, "HEAD")?,
                Some(oid) => runner.oid(&o.root, &format!("{oid}^{{commit}}"))?,
            };
            Ok((runner, observed))
        },
        |runner, base, candidate| {
            let result =
                runner.command(&o.root, &["merge-base", "--is-ancestor", base, candidate])?;
            Ok((runner, result.exit_code))
        },
        |code| format!("reconstruction base ancestry check exited {code}"),
    )?;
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
    let paths_in_order: Vec<_> = changed.iter().map(String::as_str).collect();
    let choices: Vec<_> = input.choices.iter().map(|(p, a)| (p.as_str(), a)).collect();
    let carried = reconstruction_paths(&paths_in_order, &choices)
        .map_err(|_| "reconstruction choices must cover exactly the original DELTA paths")?;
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
        argv.extend(carried.iter().copied());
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
        staged_subset(
            &staged.iter().map(String::as_str).collect::<Vec<_>>(),
            |path| carried.binary_search(&path).is_ok(),
        ),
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
