//! Explicit saved-state maintenance; this produces observations, never judge verdicts.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::automatic_verification as history;
#[cfg(verus_keep_ghost)]
use super::facts;
#[cfg(not(verus_keep_ghost))]
use crate::automatic as history;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub(crate) fn failed_report_identity(
    schema: Option<&str>, status: Option<&str>, operation_allowed: bool,
    source_matches: bool, config_matches: bool, digest_matches: bool, path_matches: bool,
) -> (accepted: bool)
    ensures accepted == (facts::names(schema, "chrono-worktree-report/v1"@) && facts::names(status, "failed"@)
        && operation_allowed && source_matches && config_matches && digest_matches && path_matches),
{
    facts::identity_text(schema, "chrono-worktree-report/v1") && facts::identity_text(status, "failed")
        && operation_allowed && source_matches && config_matches && digest_matches && path_matches
}

pub(crate) fn unchanged_report(actual: &[u8], original: &[u8]) -> (same: bool)
    ensures same == (actual@ == original@),
{
    facts::equal_bytes(actual, original)
}

pub(crate) fn direct_reference(symbolic_exit: i32) -> (direct: bool)
    ensures direct == (symbolic_exit == 1),
{
    symbolic_exit == 1
}

pub(crate) enum FetchRefAction {
    CheckCommit,
    AlreadyAbsent,
    Reject,
}

pub(crate) fn fetch_ref_action(lookup_exit: i32, allow_absent: bool) -> (action: FetchRefAction)
    ensures
        (action is CheckCommit) == (lookup_exit == 0),
        (action is AlreadyAbsent) == (lookup_exit == 1 && allow_absent),
        (action is Reject) == (lookup_exit != 0 && (lookup_exit != 1 || !allow_absent)),
{
    match lookup_exit {
        0 => FetchRefAction::CheckCommit,
        1 if allow_absent => FetchRefAction::AlreadyAbsent,
        _ => FetchRefAction::Reject,
    }
}

pub(crate) fn fetch_ref_absent(lookup_exit: i32) -> (absent: bool)
    ensures absent == (lookup_exit == 1),
{
    lookup_exit == 1
}

/// A successful removal needs independent observations from the filesystem and Git.
pub fn removed_checkout(path_absent: bool, conflicting_registration: bool) -> (absent: bool)
    ensures absent == (path_absent && !conflicting_registration),
{
    path_absent && !conflicting_registration
}

/// Exact references need no ancestry query. Only terminal recovery accepts advances.
pub fn retained_reference_ancestor_required(reference_matches: bool, allow_advance: bool)
    -> (out: Result<bool, String>)
    ensures if reference_matches { out == Ok::<bool, String>(false) }
        else if allow_advance { out == Ok::<bool, String>(true) }
        else { out.is_err() && out->Err_0@ == "retained reference changed"@ },
{
    if reference_matches { Ok(false) }
    else if allow_advance { Ok(true) }
    else { Err("retained reference changed".to_string()) }
}

pub(crate) fn recovery_inventory_matches(
    reported_head: Option<&str>, head: &str, branch_matches: bool,
    reported_lock: Option<&str>, expected_lock: Option<&str>, prunable: bool,
) -> (accepted: bool)
    ensures accepted == (facts::names(reported_head, head@) && branch_matches && !prunable
        && match expected_lock {
            Some(lock) => facts::names(reported_lock, lock@),
            None => reported_lock.is_none(),
        }),
{
    facts::identity_text(reported_head, head) && branch_matches && !prunable
        && match expected_lock {
            Some(lock) => facts::identity_text(reported_lock, lock),
            None => reported_lock.is_none(),
        }
}

pub fn report_field<'a, E: FnOnce() -> String>(value: Option<&'a str>, error: E)
    -> (out: Result<&'a str,String>)
    requires error.requires(()),
    ensures if value.is_some() && value.unwrap()@ != ""@ {out == Ok(value.unwrap())}
        else {out.is_err() && error.ensures((),out->Err_0)},
{
    match value {Some(s) if s != "" => Ok(s), _ => Err(error())}
}

pub fn reach_commit<F: FnOnce() -> Result<(),String>>(retained: &str, current: &str, ancestor: F)
    -> (out: Result<(),String>)
    requires ancestor.requires(()),
    ensures if retained@ == current@ {out == Ok(())} else {ancestor.ensures((), out)},
{
    if retained == current { Ok(()) } else { ancestor() }
}

pub fn retention_count(same_tree: bool, count: usize) -> (out: Result<(), &'static str>)
    ensures out == if count == (if same_tree {4int} else {2int}) { Ok(()) }
        else { Err("cleanup retention inputs did not resolve to the expected object IDs") },
{
    if count == (if same_tree {4usize} else {2usize}) { return Ok(()); }
    Err("cleanup retention inputs did not resolve to the expected object IDs")
}

pub fn retention_proof<F: FnOnce() -> Result<(), String>>(actual: &str, head: &str,
    trees: Option<(&str,&str)>, ancestor: F) -> (out: Result<(),String>)
    requires ancestor.requires(()),
    ensures if actual@ != head@ { out.is_err() && out->Err_0@ == "cleanup HEAD is not a commit"@ }
        else { match trees {
            None => ancestor.ensures((), out),
            Some((a,b)) => if a@ == b@ { out == Ok(()) }
                else {out.is_err() && out->Err_0@ == "retained commit does not preserve the exact worktree tree"@},
        }},
{
    if actual != head { return Err("cleanup HEAD is not a commit".to_string()); }
    match trees {
        None => ancestor(),
        Some((a,b)) => {
            if a != b { return Err("retained commit does not preserve the exact worktree tree".to_string()); }
            Ok(())
        },
    }
}

/// The --revs-only command can succeed with missing rows. Check the entire
/// response before comparing any reference or making an ancestry query.
fn retention_rows(same_tree:bool, rows:&[&str]) -> (out:Result<(),String>)
    ensures if rows.len() != (if same_tree {4int} else {2int}) {
        out.is_err() && out->Err_0@=="cleanup retention inputs did not resolve to the expected object IDs"@
    } else if forall|i:int| 0<=i<rows.len() ==> facts::git_oid(#[trigger] rows@[i].spec_bytes()) {
        out.is_ok()
    } else { out.is_err() && out->Err_0@=="expected full nonzero lowercase commit OID"@ },
{
    if let Err(e) = retention_count(same_tree,rows.len()) { return Err(e.to_string()); }
    let mut i=0;
    while i<rows.len()
        invariant i<=rows.len(), rows.len()==(if same_tree {4int} else {2int}),
            forall|j:int| 0<=j<i ==> facts::git_oid(#[trigger] rows@[j].spec_bytes()),
        decreases rows.len()-i,
    {
        facts::full_oid(rows[i])?;
        i+=1;
    }
    Ok(())
}

#[verifier::prophetic]
spec fn saved_result<S,A:FnOnce(S)->Result<(),String>>(state:S, actual:&str, head:&str,
    trees:Option<(&str,&str)>, ancestor:A, out:Result<(),String>) -> bool
{
    if actual@!=head@ { out.is_err() && out->Err_0@=="cleanup HEAD is not a commit"@ }
    else { match trees {
        None => ancestor.ensures((state,),out),
        Some((a,b)) => if a@==b@ { out.is_ok() }
            else { out.is_err() && out->Err_0@=="retained commit does not preserve the exact worktree tree"@ },
    }}
}

fn saved_observation<S,R,A>(state:S, rows:&[&str], head:&str, retained:&str,
    same_tree:bool, advance:bool, reachable:R, ancestor:A) -> (out:Result<(),String>)
    where R:FnOnce(S,&str,&str)->Result<S,String>, A:FnOnce(S)->Result<(),String>,
    requires forall|current:&str| reachable.requires((state,retained,current)),
        forall|s:S| ancestor.requires((s,)),
    ensures if rows.len() != (if same_tree {4int} else {2int}) {
        out.is_err() && out->Err_0@=="cleanup retention inputs did not resolve to the expected object IDs"@
    } else if !(forall|i:int| 0<=i<rows.len() ==> facts::git_oid(#[trigger] rows@[i].spec_bytes())) {
        out.is_err() && out->Err_0@=="expected full nonzero lowercase commit OID"@
    } else {
        let trees=if same_tree { Some((rows@[2],rows@[3])) } else { None };
        if rows@[0]@==retained@ { saved_result(state,rows@[1],head,trees,ancestor,out) }
        else if !advance { out.is_err() && out->Err_0@=="retained reference changed"@ }
        else { (out.is_err() && reachable.ensures((state,retained,rows@[0]),Err(out->Err_0))) ||
            (exists|s:S| #[trigger] reachable.ensures((state,retained,rows@[0]),Ok(s)) &&
                saved_result(s,rows@[1],head,trees,ancestor,out)) }
    },
{
    retention_rows(same_tree,rows)?;
    let ready=if retained_reference_ancestor_required(rows[0]==retained,advance)? {
        let s=reachable(state,retained,rows[0])?;
        assert(reachable.ensures((state,retained,rows@[0]),Ok(s)));
        s
    } else { state };
    let trees=if same_tree { Some((rows[2],rows[3])) } else { None };
    let result=retention_proof(rows[1],head,trees,|| -> (out:Result<(),String>)
        ensures ancestor.ensures((ready,),out),
    { ancestor(ready) });
    assert(saved_result(ready,rows@[1],head,trees,ancestor,result));
    result
}

pub fn recovery_index(observed: &str, expected: &str, released: bool)
    -> (out: Result<(), &'static str>)
    ensures out == if observed@ == expected@ { Ok(()) }
        else if released { Err("index changed while releasing recovery lock") }
        else { Err("reconciled index tree mismatch") },
{
    if observed == expected { return Ok(()); }
    if released { Err("index changed while releasing recovery lock") }
    else { Err("reconciled index tree mismatch") }
}

/// An error before unlock prevents release. After release recheck the checkout
/// before invoking the same original-evidence guard for a second time.
pub fn guarded_unlock<S,F,U,V>(state: S, stable: F, unlock: U, inspect: V)
    -> (out: Result<(),String>)
    where F: Fn() -> Result<(),String>, U: FnOnce(S) -> Result<S,String>,
        V: FnOnce(S) -> Result<(),String>,
    requires stable.requires(()), unlock.requires((state,)), forall|s: S| inspect.requires((s,)),
    ensures (out.is_err() && stable.ensures((),out)) ||
        (stable.ensures((),Ok(())) && (
            (out.is_err() && unlock.ensures((state,),Err(out->Err_0))) ||
            (exists|s: S| #[trigger] unlock.ensures((state,),Ok(s)) &&
                ((out.is_err() && inspect.ensures((s,),out)) ||
                    (inspect.ensures((s,),Ok(())) && stable.ensures((),out)))))),
{
    stable()?;
    let unlocked = unlock(state)?;
    inspect(unlocked)?;
    stable()
}

pub fn registration_conflict(inside: bool, contains: bool, detached: bool, branch: bool)
    -> (conflict: bool)
    ensures conflict == (inside || contains || (!detached && branch)),
{
    inside || contains || (!detached && branch)
}

pub fn explicit_binding(schema: &str, digest: bool, path: bool, branch: bool, head: bool,
    base: bool, retained_ref: bool, retained_commit: bool, removed: bool) -> (ok: bool)
    ensures ok == (schema@ == "chrono-worktree-maintenance/v1"@ && digest && path && branch
        && head && base && retained_ref && retained_commit && removed),
{
    schema == "chrono-worktree-maintenance/v1" && digest && path && branch && head && base
        && retained_ref && retained_commit && removed
}

pub fn maintenance_option<F: FnOnce() -> bool>(key: &str, value: &str, insert: F)
    -> (ok: bool)
    requires insert.requires(()),
    ensures if (key@ == "--host-root"@ || key@ == "--config"@ || key@ == "--plan"@)
        && value@ != ""@ { insert.ensures((),ok) } else { !ok },
{
    (key == "--host-root" || key == "--config" || key == "--plan") && value != "" && insert()
}

pub fn receipt_digest(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() == 64 && forall|i: int| 0 <= i < bytes.len() ==>
        (facts::lowercase_hex(#[trigger] bytes@[i]) || 65 <= bytes@[i] <= 70)),
{
    if bytes.len() != 64 { return false; }
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len() == 64,
            forall|j: int| 0 <= j < i ==>
                (facts::lowercase_hex(#[trigger] bytes@[j]) || 65 <= bytes@[j] <= 70),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !facts::is_lowercase_hex(b) && !(65 <= b && b <= 70) { return false; }
        i += 1;
    }
    true
}

pub fn maintenance_status(schema: &str, command: &str, operation: &str)
    -> (out: Result<&'static str, &'static str>)
    ensures out == if schema@ != "chrono-worktree-maintenance/v1"@ || command@ != operation@ {
            Err("maintenance schema or operation mismatch")
        } else if operation@ == "resume-start"@ { Ok("created") }
        else if operation@ == "inspect-rebind"@ { Ok("observed") }
        else if operation@ == "rebind"@ || operation@ == "resume-rebind"@ { Ok("rebound") }
        else if operation@ == "recover"@ || operation@ == "recover-interrupted"@ ||
            operation@ == "reconcile-cleanup"@ { Ok("recovered") }
        else { Ok("cleaned") },
{
    if schema != "chrono-worktree-maintenance/v1" || command != operation {
        return Err("maintenance schema or operation mismatch");
    }
    if operation == "resume-start" { Ok("created") }
    else if operation == "inspect-rebind" { Ok("observed") }
    else if operation == "rebind" || operation == "resume-rebind" { Ok("rebound") }
    else if operation == "recover" || operation == "recover-interrupted" ||
        operation == "reconcile-cleanup" { Ok("recovered") }
    else { Ok("cleaned") }
}

pub fn resume_publication(operation: &str, status: Option<&str>) -> (publish: bool)
    ensures publish == (operation@ == "resume-start"@ && status.is_some() && status.unwrap()@ == "created"@),
{
    operation == "resume-start" && facts::identity_text(status,"created")
}

pub fn discard_directory<F: FnOnce() -> bool>(path: &[u8], unique: F) -> (valid: bool)
    requires unique.requires(()),
    ensures if path.len()>0 && path@.last()==47u8 {unique.ensures((),valid)} else {!valid},
{
    !path.is_empty() && path[path.len()-1] == 47u8 && unique()
}

pub fn maintenance_artifacts(count: Result<usize,String>) -> (out: Result<(),String>)
    ensures match count {
        Err(e) => out == Err(e),
        Ok(n) => if n == 0 { out == Ok(()) }
            else { out.is_err() && out->Err_0@ == "maintenance input/output lacks a registered artifact owner"@ },
    },
{
    if count? != 0 { return Err("maintenance input/output lacks a registered artifact owner".to_string()); }
    Ok(())
}

pub fn start_context(destination: bool, branch: bool, context: bool) -> (valid: bool)
    ensures valid == (destination && branch && context),
{
    destination && branch && context
}

pub fn joined_effect(root: bool, cwd: bool, completed: bool, exact: bool, argv: bool)
    -> (valid: bool)
    ensures valid == (root && cwd && completed && exact && argv),
{
    root && cwd && completed && exact && argv
}

/// A checkout needs the actual command in the coordinator, bound to
/// the tool in the start receipt. The outer argument list alone is insufficient.
pub(crate) fn checkout_process(
    path:Option<&str>, hash:Option<&str>, process:&history::GitProcess,
    root:bool, cwd:bool, exact:Option<bool>, releasing:bool, add:bool, unlock:bool,
) -> (valid:bool)
    ensures valid == (history::recorded_git(path,hash,process) && root && cwd
        && exact == Some(true) && (if releasing { unlock } else { add })),
{
    joined_effect(root,cwd,history::git_process(path,hash,process),exact == Some(true),
        if releasing { unlock } else { add })
}

/// A successful unlock must follow the first completed add in this receipt.
pub fn checkout_effects<F: Fn(usize, bool) -> bool>(count: usize, effect: F) -> (done: bool)
    requires forall|i:usize, unlock:bool| i<count ==> effect.requires((i,unlock)),
    ensures if done {
        exists|a:usize,u:usize| a<u<count && #[trigger] effect.ensures((a,false),true)
            && #[trigger] effect.ensures((u,true),true)
    } else {
        (forall|i:usize| i<count ==> #[trigger] effect.ensures((i,false),false)) ||
        (exists|a:usize| a<count && #[trigger] effect.ensures((a,false),true)
            && (forall|i:usize| i<a ==> #[trigger] effect.ensures((i,false),false))
            && (forall|i:usize| a<i<count ==> #[trigger] effect.ensures((i,true),false)))
    },
{
    let mut i = 0usize;
    while i<count
        invariant i<=count, forall|k:usize,b:bool| k<count ==> effect.requires((k,b)),
            forall|k:usize| k<i ==> #[trigger] effect.ensures((k,false),false),
        decreases count-i,
    {
        if effect(i,false) {
            let mut u = i+1;
            while u<count
                invariant i<u<=count, effect.ensures((i,false),true),
                    forall|k:usize,b:bool| k<count ==> effect.requires((k,b)),
                    forall|k:usize| k<i ==> #[trigger] effect.ensures((k,false),false),
                    forall|k:usize| i<k<u ==> #[trigger] effect.ensures((k,true),false),
                decreases count-u,
            {
                if effect(u,true) { return true; }
                u += 1;
            }
            return false;
        }
        i += 1;
    }
    false
}

pub fn detached_cleanup(branch: &str, kind: &str) -> (out: Result<bool,&'static str>)
    ensures out == if branch@ != "HEAD"@ { Ok(false) }
        else if kind@ == "import"@ { Ok(true) }
        else { Err("detached cleanup requires explicit current enrollment") },
{
    if branch != "HEAD" { return Ok(false); }
    if kind != "import" { return Err("detached cleanup requires explicit current enrollment"); }
    Ok(true)
}

pub fn cleanup_reference(checked:Result<(),String>,local:bool,retained:&str,branch:&str)
    -> (out:Result<(),String>)
    ensures match checked {
        Err(e)=>out==Err(e),
        Ok(())=>if local && retained@!=branch@ {out==Ok(())} else {
            out.is_err() && out->Err_0@=="retention must name a distinct explicit local branch"@
        },
    },
{
    checked?;
    if !local || retained==branch {
        return Err("retention must name a distinct explicit local branch".to_string());
    }
    Ok(())
}

/// Source and disposal observations must both succeed before writing intent.
pub fn cleanup_preflight<T,P:FnOnce()->Result<(),String>,W:FnOnce()->Result<T,String>>(
    source:Result<(),String>, paths:P, write:W) -> (out:Result<T,String>)
    requires paths.requires(()), write.requires(()),
    ensures match source {
        Err(e)=>out==Err(e),
        Ok(())=>(out.is_err() && paths.ensures((),Err(out->Err_0))) ||
            (paths.ensures((),Ok(())) && write.ensures((),out)),
    },
{
    source?;
    paths()?;
    write()
}

pub fn target_present(read: Result<(),(bool,String)>, retry: bool) -> (out: Result<bool,String>)
    ensures out == match read {
        Ok(()) => Ok(true),
        Err((missing,e)) => if missing && retry { Ok(false) } else { Err(e) },
    },
{
    match read {
        Ok(()) => Ok(true),
        Err((missing,e)) => if missing && retry { Ok(false) } else { Err(e) },
    }
}

#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum CleanupStep {
    Guard, Lock, LockedIdentity, Saved, Source, Dispose, Unlock,
    UnlockedIdentity, Remove, Absent,
}

pub open spec fn cleanup_order() -> Seq<CleanupStep> {
    seq![
        CleanupStep::Guard, CleanupStep::Lock, CleanupStep::LockedIdentity,
        CleanupStep::Saved, CleanupStep::Source, CleanupStep::Dispose,
        CleanupStep::Source, CleanupStep::Saved, CleanupStep::Unlock,
        CleanupStep::UnlockedIdentity, CleanupStep::Saved, CleanupStep::Source,
        CleanupStep::Guard, CleanupStep::Remove, CleanupStep::Absent,
    ]
}

#[verifier::prophetic]
pub open spec fn cleanup_prefix<S,E,F: Fn(S,CleanupStep) -> Result<S,E>>(
    initial: S, visit:F, states: Seq<S>, n:usize,
) -> bool {
    states.len() == n + 1 && states[0] == initial && n <= cleanup_order().len() &&
        forall|j:usize| j<n ==> #[trigger] visit.ensures(
            (states[j as int],cleanup_order()[j as int]),Ok(states[j as int+1]))
}

/// A failed check ends the sequence before the next effect.
pub fn cleanup_steps<S,E,F: Fn(S,CleanupStep) -> Result<S,E>>(initial: S, visit: F)
    -> (out: Result<(),E>)
    requires forall|s:S,step:CleanupStep| visit.requires((s,step)),
    ensures match out {
        Ok(()) => exists|states:Seq<S>| #[trigger] cleanup_prefix(initial,visit,states,15),
        Err(e) => exists|states:Seq<S>,i:usize| i<15 &&
            #[trigger] cleanup_prefix(initial,visit,states,i) &&
            visit.ensures((states[i as int],cleanup_order()[i as int]),Err(e)),
    },
{
    let steps = [
        CleanupStep::Guard, CleanupStep::Lock, CleanupStep::LockedIdentity,
        CleanupStep::Saved, CleanupStep::Source, CleanupStep::Dispose,
        CleanupStep::Source, CleanupStep::Saved, CleanupStep::Unlock,
        CleanupStep::UnlockedIdentity, CleanupStep::Saved, CleanupStep::Source,
        CleanupStep::Guard, CleanupStep::Remove, CleanupStep::Absent,
    ];
    assert(steps@ =~= cleanup_order());
    let ghost mut states = seq![initial];
    let mut current = initial;
    let mut i = 0usize;
    while i < steps.len()
        invariant
            steps@ == cleanup_order(), steps.len() == 15, i <= 15,
            forall|s:S,step:CleanupStep| visit.requires((s,step)),
            cleanup_prefix(initial,visit,states,i), current == states[i as int],
        decreases 15 - i,
    {
        match visit(current, steps[i]) {
            Err(e) => return Err(e),
            Ok(next) => {
                proof {
                    let old_states = states;
                    states = states.push(next);
                    assert forall|j:usize| j<=i implies #[trigger] visit.ensures(
                        (states[j as int],cleanup_order()[j as int]),Ok(states[j as int+1])) by {
                        if j < i {
                            assert(visit.ensures((old_states[j as int],cleanup_order()[j as int]),
                                Ok(old_states[j as int+1])));
                        }
                    }
                }
                current = next;
            },
        }
        i += 1;
    }
    Ok(())
}

/// Compare the live object before calling the guard. Verify deletion before
/// a caller can publish success. Keep all callback errors intact.
pub fn delete_matching_ref<S, G, D, A>(state: S, actual: &str, expected: &str,
    changed: &'static str, guard: G, delete: D, absent: A) -> (out: Result<S,String>)
    where G: FnOnce(S) -> Result<S,String>, D: FnOnce(S) -> Result<S,String>,
        A: FnOnce(S) -> Result<S,String>,
    requires guard.requires((state,)),
        forall|s:S| delete.requires((s,)) && absent.requires((s,)),
    ensures if actual@ != expected@ { out.is_err() && out->Err_0@ == changed@ }
        else { (out.is_err() && guard.ensures((state,),out)) ||
            (exists|g:S| #[trigger] guard.ensures((state,),Ok(g)) &&
                ((out.is_err() && delete.ensures((g,),out)) ||
                (exists|d:S| #[trigger] delete.ensures((g,),Ok(d)) && absent.ensures((d,),out)))) },
{
    if actual != expected { return Err(changed.to_string()); }
    let guarded = guard(state)?;
    let removed = delete(guarded)?;
    absent(removed)
}

pub fn fetch_absence<F: FnOnce() -> Result<i32,String>>(lookup: i32, symbolic: F)
    -> (out: Result<bool,String>)
    requires symbolic.requires(()),
    ensures if lookup != 1 { out == Ok(false) } else { match out {
        Err(e) => symbolic.ensures((),Err(e)),
        Ok(ok) => exists|code:i32| #[trigger] symbolic.ensures((),Ok(code)) && ok == (code == 1),
    }},
{
    if !fetch_ref_absent(lookup) { return Ok(false); }
    Ok(direct_reference(symbolic()?))
}

pub fn stable_inputs<F: FnOnce() -> Result<Vec<u8>,String>>(first: Result<Vec<u8>,String>,
    expected: &[u8], second: F, original: &[u8], reason: &'static str) -> (out: Result<(),String>)
    requires second.requires(()),
    ensures match first {
        Err(e) => out == Err(e),
        Ok(a) => if a@ != expected@ { out.is_err() && out->Err_0@ == reason@ }
            else { (out.is_err() && second.ensures((),Err(out->Err_0))) ||
                (exists|b:Vec<u8>| #[trigger] second.ensures((),Ok(b)) &&
                    if b@ == original@ { out == Ok(()) }
                    else { out.is_err() && out->Err_0@ == reason@ }) },
    },
{
    if !unchanged_report(first?.as_slice(), expected) ||
        !unchanged_report(second()?.as_slice(), original) {
        return Err(reason.to_string());
    }
    Ok(())
}
}

#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::document::{decode, json, relative_path};
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::facts::identity_text;
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::{
    recovery::{self, ExpectedResult, state_bytes},
    start::{self, Runner},
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Receipt {
    pub(crate) path: String,
    pub(crate) sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "operation", rename_all = "lowercase", deny_unknown_fields)]
enum Plan {
    #[serde(rename = "retire-evidence")]
    RetireEvidence {
        schema: String,
        head: String,
        custody: crate::evidence_retirement::Custody,
    },
    #[serde(rename = "inspect-rebind")]
    InspectRebind {
        schema: String,
        head: String,
        binding: crate::rebind::Binding,
    },
    Rebind {
        schema: String,
        head: String,
        binding: crate::rebind::Binding,
    },
    #[serde(rename = "resume-rebind")]
    ResumeRebind {
        schema: String,
        head: String,
        intent: Receipt,
        result: ExpectedResult,
    },
    #[serde(rename = "cleanup-remote")]
    CleanupRemote {
        schema: String,
        head: String,
        retained_commit: String,
        branch: String,
        expected_url: String,
        retained_ref: String,
        retention: Retention,
        allow_absent_ref: bool,
    },
    #[serde(rename = "resume-start")]
    ResumeStart {
        schema: String,
        receipt: Receipt,
        path: PathBuf,
        branch: String,
        head: String,
    },
    Recover {
        schema: String,
        receipt: Receipt,
        head: String,
        index_tree: String,
        #[serde(default)]
        ownership: Option<crate::automatic::ownership_recovery::Request>,
    },
    #[serde(rename = "recover-interrupted")]
    RecoverInterrupted {
        schema: String,
        intent: Receipt,
        result: ExpectedResult,
        head: String,
        index_tree: String,
    },
    Cleanup {
        schema: String,
        path: String,
        branch: String,
        head: String,
        retained_ref: String,
        retained_commit: String,
        retention: Retention,
        discard_artifacts: Vec<String>,
        remove_branch: bool,
        allow_absent_worktree: bool,
    },
    #[serde(rename = "reconcile-cleanup")]
    ReconcileCleanup {
        schema: String,
        path: String,
        head: String,
        terminal: String,
        receipt: Receipt,
    },
    #[serde(rename = "cleanup-fetch")]
    CleanupFetch {
        schema: String,
        receipt: Receipt,
        head: String,
        retained_ref: String,
        retained_commit: String,
        allow_absent_ref: bool,
    },
    #[serde(rename = "cleanup-fetch-interrupted")]
    CleanupFetchInterrupted {
        schema: String,
        intent: Receipt,
        result: ExpectedResult,
        head: String,
        retained_ref: String,
        retained_commit: String,
        allow_absent_ref: bool,
    },
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Retention {
    Ancestor,
    SameTree,
}

/// Validate the producer's saved plan against its reported cleanup effect.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8e39f493b62099515e7fd1f8a318df733fb74cba308edf8dcc2f9902e9f97252 Decode the original cleanup bytes and bind explicit_binding to the observed report fields and plan digest.
pub(crate) fn explicit_plan(root: &Path, report: &Value) -> Result<(), String> {
    let plan = &report["maintenance_plan"];
    let bytes: Vec<u8> =
        serde_json::from_value(plan["input_bytes"].clone()).map_err(|e| e.to_string())?;
    let Plan::Cleanup {
        schema,
        path,
        branch,
        head,
        retained_ref,
        retained_commit,
        remove_branch,
        ..
    } = decode(&bytes)?
    else {
        return Err("original plan does not authorize explicit cleanup".into());
    };
    if !explicit_binding(
        &schema,
        plan["sha256"] == sha256(&bytes),
        value!(root.join(path)) == report["destination"],
        report["branch_ref"] == branch,
        report["head"] == head,
        report["base"] == head,
        report["retained_ref"] == retained_ref,
        report["retained_commit"] == retained_commit,
        report["branch_removed"] == remove_branch,
    ) {
        return Err("explicit cleanup result differs from its original plan".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b7289796677f45eeb81eb970ec3d313fb4f52b9f994bd6649e1e4307025287b3 Use maintenance_option, receipt_digest, maintenance_status, stable_inputs, resumption_fields and resume_publication for native plan dispatch, policy reads and report effects. Dispatch an explicit ownership plan to its lease-bound recovery implementation.
pub(crate) fn run(args: &[String]) -> Result<Value, String> {
    if args.len() != 7 {
        return Err("usage: chrono-worktree inspect-rebind|rebind|resume-rebind|resume-start|recover|recover-interrupted|cleanup|reconcile-cleanup|cleanup-fetch|cleanup-fetch-interrupted|cleanup-remote --host-root ROOT --config POLICY --plan STATE_PATH".into());
    }
    let values = crate::verified_lifecycle::replay_entries(BTreeMap::new(), 3, |mut values, i| {
        let key = args[1 + i * 2].as_str();
        let value = args[2 + i * 2].as_str();
        if !maintenance_option(key, value, || values.insert(key, value).is_none()) {
            return Err("unknown, repeated or empty maintenance argument".to_string());
        }
        Ok(values)
    })?;
    let root = fs::canonicalize(values["--host-root"]).map_err(|e| e.to_string())?;
    let config_path = values["--config"];
    let plan_path = values["--plan"];
    let (config, config_bytes) = crate::configuration(&root, config_path)?;
    let bytes = state_bytes(&root, plan_path)?;
    let plan: Plan = decode(&bytes)?;
    let (schema, operation, head) = match &plan {
        Plan::RetireEvidence { schema, head, .. } => (schema, "retire-evidence", head),
        Plan::InspectRebind { schema, head, .. } => (schema, "inspect-rebind", head),
        Plan::Rebind { schema, head, .. } => (schema, "rebind", head),
        Plan::ResumeRebind {
            schema,
            head,
            intent,
            ..
        } => {
            if !receipt_digest(intent.sha256.as_bytes()) {
                return Err("invalid rebind intent digest".into());
            }
            (schema, "resume-rebind", head)
        }
        Plan::CleanupRemote {
            schema,
            head,
            retained_commit,
            ..
        } => {
            facts::full_oid(retained_commit)?;
            (schema, "cleanup-remote", head)
        }
        Plan::ResumeStart { schema, head, .. } => (schema, "resume-start", head),
        Plan::Recover {
            schema,
            head,
            index_tree,
            receipt,
            ..
        } => {
            facts::full_oid(index_tree)?;
            if !receipt_digest(receipt.sha256.as_bytes()) {
                return Err("invalid original receipt digest".into());
            }
            (schema, "recover", head)
        }
        Plan::RecoverInterrupted {
            schema,
            head,
            index_tree,
            intent,
            ..
        } => {
            facts::full_oid(index_tree)?;
            if !receipt_digest(intent.sha256.as_bytes()) {
                return Err("invalid recovery intent digest".into());
            }
            (schema, "recover-interrupted", head)
        }
        Plan::Cleanup {
            schema,
            head,
            retained_commit,
            discard_artifacts,
            ..
        } => {
            facts::full_oid(retained_commit)?;
            crate::verified_lifecycle::recover_entries(
                BTreeSet::new(),
                discard_artifacts.len(),
                |mut seen, i| {
                    let path = &discard_artifacts[i];
                    if !discard_directory(path.as_bytes(), || seen.insert(path)) {
                        return Err("invalid or duplicate artifact directory".to_string());
                    }
                    relative_path(path.trim_end_matches('/'))?;
                    Ok(seen)
                },
            )?;
            (schema, "cleanup", head)
        }
        Plan::ReconcileCleanup {
            schema,
            head,
            terminal,
            receipt,
            ..
        } => {
            if !crate::document::valid_digest(terminal)
                || !crate::document::valid_digest(&receipt.sha256)
            {
                return Err("invalid terminal or explicit cleanup digest".into());
            }
            (schema, "reconcile-cleanup", head)
        }
        Plan::CleanupFetch {
            schema,
            receipt,
            head,
            retained_commit,
            ..
        } => {
            facts::full_oid(retained_commit)?;
            if !receipt_digest(receipt.sha256.as_bytes()) {
                return Err("invalid original receipt digest".into());
            }
            (schema, "cleanup-fetch", head)
        }
        Plan::CleanupFetchInterrupted {
            schema,
            intent,
            head,
            retained_commit,
            ..
        } => {
            facts::full_oid(retained_commit)?;
            if !receipt_digest(intent.sha256.as_bytes()) {
                return Err("invalid fetch intent digest".into());
            }
            (schema, "cleanup-fetch-interrupted", head)
        }
    };
    facts::full_oid(head)?;
    let status = maintenance_status(schema, &args[0], operation)?;
    let origin = config.check_inputs.clone();
    let mut resume_lease = None;
    let mut explicit = None;
    let result = start::with_report(
        &root,
        config_path,
        config,
        &config_bytes,
        operation,
        status,
        |r, token, report| {
            if matches!(operation, "cleanup-fetch" | "cleanup-fetch-interrupted") {
                report["fetch_ref_removal"] = value!("not-attempted");
            }
            report["maintenance_plan"] = if operation == "retire-evidence" {
                value!({"path":plan_path,"sha256":sha256(&bytes),"byte_length":bytes.len()})
            } else {
                value!({"path":plan_path,"sha256":sha256(&bytes),"input_bytes":bytes})
            };
            report["recovery"] = value!(
                "Inspect original and new process evidence after partial failure; no original failure or governance verdict is rewritten."
            );
            if physical(r, &root, &["rev-parse", "--show-toplevel"])? != root {
                return Err("host root must be the actual Git checkout root".into());
            }
            let source_head = r.oid(&root, "HEAD")?;
            if r.blob(&root, &source_head, config_path)? != config_bytes {
                return Err("maintenance policy differs from source commit".into());
            }
            let host_config = r.config.host_config.clone();
            let (registrations, digest) =
                start::registrations(r, &root, &source_head, &host_config)?;
            let files = registrations.filemap()["files"].as_array().unwrap();
            if crate::automatic::producer::loaded_index(files.len(), |i| {
                files[i]["path"] == config_path
            })
            .is_none()
            {
                return Err("maintenance policy is not registered in FILEMAP".into());
            }
            artifacts(
                &registrations,
                &[plan_path, report["report_path"].as_str().unwrap()],
            )?;
            report["source_commit"] = value!(source_head);
            report["registry_digest"] = value!(digest);
            match plan {
                Plan::RetireEvidence { head, custody, .. } => custody.execute(
                    r,
                    &root,
                    &registrations,
                    report,
                    &head,
                    plan_path,
                    &bytes,
                    config_path,
                    &config_bytes,
                ),
                Plan::InspectRebind { head, binding, .. } => binding.execute(
                    r,
                    &root,
                    &registrations,
                    token,
                    report,
                    &head,
                    plan_path,
                    &bytes,
                    true,
                    None,
                ),
                Plan::Rebind { head, binding, .. } => binding.execute(
                    r,
                    &root,
                    &registrations,
                    token,
                    report,
                    &head,
                    plan_path,
                    &bytes,
                    false,
                    None,
                ),
                Plan::ResumeRebind {
                    head,
                    intent,
                    result,
                    ..
                } => crate::rebind_resume::execute(
                    r,
                    &root,
                    &registrations,
                    report,
                    &head,
                    &intent.path,
                    &intent.sha256,
                    &result,
                    plan_path,
                    &bytes,
                ),
                Plan::CleanupRemote {
                    head,
                    retained_commit,
                    branch,
                    expected_url,
                    retained_ref,
                    retention,
                    allow_absent_ref,
                    ..
                } => crate::remote::Cleanup {
                    head,
                    retained_commit,
                    branch,
                    expected_url,
                    retained_ref,
                    retention,
                    allow_absent_ref,
                }
                .execute(r, &root, &registrations, report, || {
                    stable_inputs(
                        state_bytes(&root, plan_path),
                        &bytes,
                        || Ok(crate::configuration(&root, config_path)?.1),
                        &config_bytes,
                        "remote cleanup plan or policy changed",
                    )
                }),
                Plan::ResumeStart {
                    receipt,
                    path,
                    branch,
                    head,
                    ..
                } => {
                    let (original, original_bytes) = failed_report(
                        &root,
                        config_path,
                        &config_bytes,
                        &registrations,
                        report,
                        &receipt,
                        &["start"],
                    )?;
                    verify_completed_checkout(&original, &path, &branch)?;
                    let base = field(&original, "base")?;
                    identity(r, &root, &path, &branch, &head, None)?;
                    r.git(&path, &["merge-base", "--is-ancestor", base, &head])?;
                    stable_inputs(
                        state_bytes(&root, &receipt.path),
                        &original_bytes,
                        || state_bytes(&root, plan_path),
                        &bytes,
                        "start receipt or recovery plan changed",
                    )?;
                    resume_lease = crate::automatic::resume_start(
                        r,
                        &root,
                        config_path,
                        &config_bytes,
                        &path,
                        &head,
                        token,
                        report,
                    )?;
                    identity(r, &root, &path, &branch, &head, None)?;
                    let fields = crate::check_inputs::resumption_fields();
                    crate::automatic::inventory::inventory_pass(
                        &mut *report,
                        fields.len(),
                        |report, i| {
                            let name = fields[i];
                            report[name] = original[name].clone();
                            report
                        },
                    );
                    report["reconciled_head"] = value!(head);
                    Ok(())
                }
                Plan::Recover {
                    receipt,
                    head,
                    index_tree,
                    ownership,
                    ..
                } => match ownership {
                    Some(request) => request.execute(
                        r,
                        &root,
                        config_path,
                        &config_bytes,
                        report,
                        &head,
                        &index_tree,
                        token,
                        plan_path,
                        &bytes,
                        receipt.path,
                        receipt.sha256,
                    ),
                    None => recover(
                        r,
                        &root,
                        config_path,
                        &config_bytes,
                        &registrations,
                        report,
                        receipt,
                        &head,
                        &index_tree,
                    ),
                },
                Plan::RecoverInterrupted {
                    intent,
                    result,
                    head,
                    index_tree,
                    ..
                } => {
                    artifacts(&registrations, &[&intent.path])?;
                    let evidence = recovery::inspect(
                        &root,
                        config_path,
                        &config_bytes,
                        &intent.path,
                        &intent.sha256,
                        &result,
                        report,
                    )?;
                    artifacts(
                        &registrations,
                        &[field(&evidence.descriptor, "report_path")?],
                    )?;
                    release_reconciled(
                        r,
                        &root,
                        report,
                        &evidence.descriptor,
                        &head,
                        &index_tree,
                        || evidence.stable(),
                    )
                }
                Plan::Cleanup {
                    path,
                    branch,
                    head,
                    retained_ref,
                    retained_commit,
                    retention,
                    discard_artifacts,
                    remove_branch,
                    allow_absent_worktree,
                    ..
                } => {
                    let cleanup = Cleanup {
                        path: root.join(path),
                        branch,
                        head,
                        retained_ref,
                        retained_commit,
                        retention,
                        allow_retained_ref_advance: false,
                        discard_artifacts,
                        remove_branch,
                        allow_absent_worktree,
                    };
                    explicit = crate::automatic::ExplicitCleanup::prepare(
                        r,
                        &root,
                        config_path,
                        &config_bytes,
                        &cleanup,
                        token,
                        report,
                    )?;
                    cleanup.execute_checked(
                        r,
                        &root,
                        &registrations,
                        token,
                        report,
                        "explicit",
                        |r| {
                            if let Some(handoff) = &explicit {
                                handoff.stable(r)?;
                            }
                            Ok(())
                        },
                    )
                }
                Plan::ReconcileCleanup {
                    path,
                    head,
                    terminal,
                    receipt,
                    ..
                } => {
                    artifacts(&registrations, &[&receipt.path])?;
                    crate::automatic::reconcile_explicit_cleanup(
                        r,
                        &root,
                        config_path,
                        &config_bytes,
                        token,
                        &root.join(path),
                        &head,
                        &terminal,
                        &receipt,
                        report,
                    )
                }
                Plan::CleanupFetch {
                    receipt,
                    head,
                    retained_ref,
                    retained_commit,
                    allow_absent_ref,
                    ..
                } => cleanup_fetch(
                    r,
                    &root,
                    config_path,
                    &config_bytes,
                    &registrations,
                    report,
                    receipt,
                    &head,
                    &retained_ref,
                    &retained_commit,
                    allow_absent_ref,
                ),
                Plan::CleanupFetchInterrupted {
                    intent,
                    result,
                    head,
                    retained_ref,
                    retained_commit,
                    allow_absent_ref,
                    ..
                } => {
                    artifacts(&registrations, &[&intent.path])?;
                    let evidence = crate::fetch_recovery::inspect(
                        &root,
                        config_path,
                        &config_bytes,
                        &intent.path,
                        &intent.sha256,
                        &result,
                        report,
                    )?;
                    artifacts(
                        &registrations,
                        &[field(&evidence.descriptor, "report_path")?],
                    )?;
                    cleanup_fetch_ref(
                        r,
                        &root,
                        report,
                        field(&evidence.descriptor, "fetch_ref")?,
                        &head,
                        &retained_ref,
                        &retained_commit,
                        allow_absent_ref,
                        || evidence.stable(),
                    )
                }
            }
        },
    )?;
    if resume_publication(operation, result["status"].as_str()) {
        if let Some(crate::check_inputs::Policy::Full(policy)) = origin {
            crate::check_inputs::publish_resumed_origin(&root, &result, &policy)?;
        }
    }
    if let Some(handoff) = explicit {
        handoff.complete(&result)?;
    }
    drop(resume_lease);
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f67c3c753dd92b7d1c80f0034343d21ddb1e317cddedad8994544df72670f36e Project the original start context, process directory and add and unlock commands into start_context, checkout_process and checkout_effects.
pub fn verify_completed_checkout(
    original: &Value,
    path: &Path,
    branch: &str,
) -> Result<(), String> {
    let base = field(original, "base")?;
    facts::full_oid(base)?;
    let started = field(original, "branch_started_at")?;
    let token = field(original, "lock_reason")?;
    if !start_context(
        original["destination"] == value!(path),
        original["branch_ref"] == branch,
        original["context"]
            == value!({"base":base, "candidate":base, "dev_tip":base, "fork_point":base,
            "branch_ref":branch, "branch_started_at":started}),
    ) {
        return Err("start receipt does not bind the requested checkout and birth context".into());
    }
    let processes = original["processes"]
        .as_array()
        .ok_or("missing start processes")?;
    let add = value!([
        "--no-replace-objects",
        "worktree",
        "add",
        "--lock",
        "--reason",
        token,
        "--no-track",
        "-b",
        branch,
        "--",
        path,
        base
    ]);
    let unlock = value!(["--no-replace-objects", "worktree", "unlock", path]);
    let source = field(original, "source_root")?;
    let tool = &original["tool"];
    let (git, digest) = history::git_tool_fields(tool);
    if !checkout_effects(processes.len(), |i, releasing| {
        let row = &processes[i];
        let process = &row["process"];
        checkout_process(
            git,
            digest,
            &history::git_process_fields(process),
            row["root"] == source,
            process["cwd"] == source,
            history::git_arguments(tool, row),
            releasing,
            row["argv"] == add,
            row["argv"] == unlock,
        )
    }) {
        return Err("start receipt has no completed Git creation and unlock".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 06e0a9d60868564e2305b41b40d6405d8ac5c6ffc57be6723f1f02462fa0d519 Pass native registry lookup results and errors to maintenance_artifacts.
pub fn artifacts(registrations: &Registrations, paths: &[&str]) -> Result<(), String> {
    let paths: Vec<_> = paths.iter().map(|p| (*p).to_string()).collect();
    maintenance_artifacts(
        registrations
            .client
            .nonartifact_paths(registrations.config(), &paths)
            .map(|missing| missing.len()),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ffd62bbf5d5a6b1b9864ff40323f6fa877759a33d87ebef1410bd619ace51b9a Resolve the Git output against the physical root using the native filesystem canonicalizer.
fn physical(r: &mut Runner, root: &Path, args: &[&str]) -> Result<PathBuf, String> {
    let path = r.text(root, args)?;
    fs::canonicalize(root.join(path.trim())).map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7f585378366ec626e84f42394757ab14c56c665ce4222a8357ed5b421878d007 Request the Git common directory through the physical path adapter.
fn common(r: &mut Runner, root: &Path) -> Result<PathBuf, String> {
    physical(r, root, &["rev-parse", "--git-common-dir"])
}
// HEAD is Git's reserved detached checkout spelling, never a local branch name.
#[cfg(not(verus_keep_ghost))]
pub(crate) use crate::verified_lifecycle::checkout_reference;
#[cfg(not(verus_keep_ghost))]
// verus-boundary 00d52c54371a44946cd1b102c5a61e60052816260b43bb7dcc20729fbbb052d0 Expose the detached key and optional branch value from the Git map to checkout_reference_matches.
pub(crate) fn matches_checkout_reference(row: &BTreeMap<String, String>, reference: &str) -> bool {
    crate::verified_lifecycle::checkout_reference_matches(
        row.contains_key("detached"),
        row.get("branch").map(String::as_str),
        reference,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 54933fff9ce825c54bb957b5e2eb6aa5b99f38df9f0ed6c78512ebcddf4ccf38 Read Git rows and canonical OS paths for maintenance_target, recovery_inventory_matches, canonical_step and physical_checkout, forwarding the accepted checkout.
pub(crate) fn identity(
    r: &mut Runner,
    root: &Path,
    target: &Path,
    branch: &str,
    head: &str,
    lock: Option<&str>,
) -> Result<start::CheckoutIdentity, String> {
    let inventory = r.inventory(root)?;
    use crate::verified_lifecycle::{
        canonical_step, inventory_path, maintenance_target, physical_checkout, require_match,
    };
    let paths = inventory
        .iter()
        .map(|row| {
            inventory_path(row.get("worktree").map(|p| {
                let path = Path::new(p);
                (
                    path == target,
                    path.starts_with(target),
                    target.starts_with(path),
                )
            }))
        })
        .collect::<Vec<_>>();
    let row = &inventory[maintenance_target(target == root, &paths)?];
    let branch = checkout_reference(branch);
    require_match(
        recovery_inventory_matches(
            row.get("HEAD").map(String::as_str),
            head,
            matches_checkout_reference(row, &branch),
            row.get("locked").map(String::as_str),
            lock,
            row.contains_key("prunable"),
        ),
        "worktree identity or ownership lock mismatch",
    )?;
    let observed = r.checkout_identity(target)?;
    let canonical = fs::canonicalize(target).map_err(|e| e.to_string())? == target;
    let top = canonical_step(Ok(canonical), || {
        fs::canonicalize(&observed.top)
            .map(|path| path == target)
            .map_err(|e| e.to_string())
    })?;
    let common_root = canonical_step(Ok(top), || -> Result<bool, String> {
        Ok(fs::canonicalize(&observed.common).map_err(|e| e.to_string())? == common(r, root)?)
    })?;
    require_match(
        physical_checkout(
            canonical,
            top,
            common_root,
            &observed.head,
            head,
            &observed.branch,
            &branch,
        ),
        "checkout identity or common repository mismatch",
    )?;
    Ok(observed)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0461a14870a31e15d0fd1a074cc7f668c981374e4495a58c8a4911ab81d468bd Extract a native JSON string and use report_field to reject missing or empty originals.
fn field<'a>(v: &'a Value, name: &str) -> Result<&'a str, String> {
    report_field(v[name].as_str(), || format!("original report lacks {name}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 580c28b9d7b4abd8f1d11c28c8a2ebfb3b78c802f9414b98e3f4669754aba5b9 Read registered receipt bytes and bind the first allowed operation and actual ownership fields to failed_report_identity.
fn failed_report(
    root: &Path,
    config_path: &str,
    config_bytes: &[u8],
    registrations: &Registrations,
    report: &mut Value,
    receipt: &Receipt,
    operations: &[&str],
) -> Result<(Value, Vec<u8>), String> {
    artifacts(registrations, &[&receipt.path])?;
    let bytes = state_bytes(root, &receipt.path)?;
    if !identity_text(Some(&sha256(&bytes)), &receipt.sha256) {
        return Err("original report digest mismatch".into());
    }
    let original = json(&bytes)?;
    recovery::verify_inputs(root, &original)?;
    report["prior_report"] = value!({
        "receipt":{"path":receipt.path,"sha256":receipt.sha256},
        "input":recovery::retained_input(root, &receipt.path, &bytes, "receipt")
    });
    if !failed_report_identity(
        original["schema"].as_str(),
        original["status"].as_str(),
        crate::automatic::producer::loaded_index(operations.len(), |i| {
            identity_text(original["operation"].as_str(), operations[i])
        })
        .is_some(),
        root.to_str()
            .is_some_and(|root| identity_text(original["source_root"].as_str(), root)),
        identity_text(original["config_path"].as_str(), config_path),
        identity_text(original["config_sha256"].as_str(), &sha256(config_bytes)),
        identity_text(original["report_path"].as_str(), &receipt.path),
    ) {
        return Err("original failed-operation/configuration identity mismatch".into());
    }
    Ok((original, bytes))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e363701126e6fe892a34cab2b236b2504c19efe051afcc46827fd5bb932899d6 Bind the original failed report and ledger_snapshot rechecks to release_reconciled.
fn recover(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    config_bytes: &[u8],
    registrations: &Registrations,
    report: &mut Value,
    receipt: Receipt,
    head: &str,
    tree: &str,
) -> Result<(), String> {
    let (original, bytes) = failed_report(
        root,
        config_path,
        config_bytes,
        registrations,
        report,
        &receipt,
        &["start", "reconstruct", "cleanup", "rebind"],
    )?;
    release_reconciled(r, root, report, &original, head, tree, || {
        crate::verified_lifecycle::ledger_snapshot(
            state_bytes(root, &receipt.path),
            &bytes,
            "original report changed during recovery".to_string(),
        )
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5015fa829f7771ad6c8cf0920ce447a0594a1a79f3a012bbef92c7e436047d59 Apply recovery_index on both sides of guarded_unlock with native Git checkout, attachment and receipt checks.
pub(crate) fn release_reconciled(
    r: &mut Runner,
    root: &Path,
    report: &mut Value,
    original: &Value,
    head: &str,
    tree: &str,
    stable: impl Fn() -> Result<(), String>,
) -> Result<(), String> {
    let target = Path::new(field(original, "destination")?);
    let branch = field(&original, "branch_ref")?;
    let base = field(&original, "base")?;
    let lock = field(&original, "lock_reason")?;
    facts::full_oid(base)?;
    identity(r, root, target, branch, head, Some(lock))?;
    r.git(target, &["merge-base", "--is-ancestor", base, head])?;
    let config_path = r.config.host_config.clone();
    let (target_registrations, _) = start::registrations(r, target, head, &config_path)?;
    start::exact_checkout(r, target, tree)?;
    recovery_index(r.text(target, &["write-tree"])?.trim(), tree, false)?;
    start::untracked(r, target, target_registrations.config())?;
    identity(r, root, target, branch, head, Some(lock))?;
    guarded_unlock(
        r,
        stable,
        |r| {
            start::unlock(
                r,
                root,
                target.to_str().ok_or("worktree path is not UTF-8")?,
                &checkout_reference(branch),
                head,
            )?;
            Ok(r)
        },
        |r| {
            recovery_index(r.text(target, &["write-tree"])?.trim(), tree, true)?;
            start::exact_checkout(r, target, tree)?;
            start::untracked(r, target, target_registrations.config())?;
            Ok(())
        },
    )?;
    report["destination"] = value!(target);
    report["branch_ref"] = value!(branch);
    report["head"] = value!(head);
    report["index_tree"] = value!(tree);
    report["context"] = value!({"base":base,"candidate":null,"branch_ref":branch});
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c238b68192ca5e742d57a701d72b1f4a4941b90474c08cf22963b5536b254d3 Use reach_commit to run the native ancestry query only when the recorded commits differ.
pub(crate) fn retained_commit_reachable(
    r: &mut Runner,
    root: &Path,
    retained_commit: &str,
    current_commit: &str,
) -> Result<(), String> {
    reach_commit(retained_commit, current_commit, || {
        r.git(
            root,
            &[
                "merge-base",
                "--is-ancestor",
                retained_commit,
                current_commit,
            ],
        )?;
        Ok(())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 55385daa2085bdfd305944562f8cfdc1dc427fed870d8189b178c58464de4e2b Forward the native retention inputs with reference advances disabled.
pub(crate) fn saved_commit(
    git: impl FnMut(&[&str]) -> Result<Vec<u8>, String>,
    head: &str,
    retained_ref: &str,
    retained_commit: &str,
    retention: &Retention,
) -> Result<(), String> {
    saved_commit_with_reference(git, head, retained_ref, retained_commit, retention, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 432ca35d0210ac7cb437c5546ccdc2889306cdeed3ad16a1f0728dd213371a1c Bind the rev-parse request, UTF-8 lines and Git ancestry queries to saved_observation.
pub(crate) fn saved_commit_with_reference(
    mut git: impl FnMut(&[&str]) -> Result<Vec<u8>, String>,
    head: &str,
    retained_ref: &str,
    retained_commit: &str,
    retention: &Retention,
    allow_retained_ref_advance: bool,
) -> Result<(), String> {
    let commit = format!("{head}^{{commit}}");
    let head_tree = format!("{head}^{{tree}}");
    let retained_tree = format!("{retained_commit}^{{tree}}");
    let mut argv = vec![
        "rev-parse",
        "--revs-only",
        "--end-of-options",
        retained_ref,
        &commit,
    ];
    let same_tree = matches!(retention, Retention::SameTree);
    if same_tree {
        argv.extend([head_tree.as_str(), retained_tree.as_str()]);
    }
    // Resolve these read-only inputs together at every existing guard. Missing
    // revisions can exit zero under --revs-only, so require the exact result set.
    let observed = String::from_utf8(git(&argv)?).map_err(|_| "Git output is not UTF-8")?;
    let oids: Vec<_> = observed.lines().collect();
    saved_observation(
        &mut git,
        &oids,
        head,
        retained_commit,
        same_tree,
        allow_retained_ref_advance,
        |git, pinned, current| {
            git(&["merge-base", "--is-ancestor", pinned, current])?;
            Ok(git)
        },
        |git| {
            git(&["merge-base", "--is-ancestor", head, retained_commit])?;
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
pub struct Cleanup {
    pub path: PathBuf,
    pub branch: String,
    pub head: String,
    pub retained_ref: String,
    pub retained_commit: String,
    pub retention: Retention,
    pub allow_retained_ref_advance: bool,
    pub discard_artifacts: Vec<String>,
    pub remove_branch: bool,
    pub allow_absent_worktree: bool,
}
#[cfg(not(verus_keep_ghost))]
impl Cleanup {
    // verus-boundary 635a93306b218150f0d0e75f893e4465f8331038b17758bfa0d578b4f5860f5a Bind checkout path and head to the registered artifact_disposal paths lookup.
    pub fn disposal_paths(&self, r: &mut Runner, target: &Path) -> Result<Vec<PathBuf>, String> {
        crate::artifact_disposal::paths(r, target, &self.head, &self.discard_artifacts)
    }
    // verus-boundary a3453958b17c0e065fb67e5e99686fafe4dacccee23493aca17c7995791865e8 Pass this checkout's retained reference, policy and advance permission to saved_commit_with_reference.
    pub fn saved(&self, git: impl FnMut(&[&str]) -> Result<Vec<u8>, String>) -> Result<(), String> {
        saved_commit_with_reference(
            git,
            &self.head,
            &self.retained_ref,
            &self.retained_commit,
            &self.retention,
            self.allow_retained_ref_advance,
        )
    }
    // verus-boundary 41859a205eeb5fa64c4d4c06261357a2e2c90abb95c0898645e3fe5e32937130 Feed lstat absence and the first inventory conflict from inspect_locks and registration_conflict into removed_checkout.
    fn absent(&self, r: &mut Runner, root: &Path) -> Result<(), String> {
        let path_absent = matches!(fs::symlink_metadata(&self.path),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound);
        if !path_absent {
            return Err("cleanup destination still exists".into());
        }
        let rows = r.inventory(root)?;
        let conflict = crate::verified_lifecycle::inspect_locks(rows.len(), |i| {
            let row = &rows[i];
            let Some(path) = row.get("worktree") else {
                return Some(Err("worktree inventory has no path"));
            };
            let path = Path::new(path);
            let detached = self.branch == "HEAD";
            registration_conflict(
                path.starts_with(&self.path),
                self.path.starts_with(path),
                detached,
                !detached && row.get("branch") == Some(&checkout_reference(&self.branch)),
            )
            .then_some(Ok(()))
        });
        let conflicting_registration = match conflict {
            Ok(()) => false,
            Err((_, result)) => {
                result?;
                true
            }
        };
        if !removed_checkout(path_absent, conflicting_registration) {
            return Err("cleanup path or branch remains in use by a registered worktree".into());
        }
        Ok(())
    }
    // verus-boundary 81a2de2917b55bbf971f436aa7910725b6765cef8a1a5744c7e4290f2d603322 Select the native cleanliness callback for execute_with_source and forward the original guard.
    pub fn execute_checked(
        self,
        r: &mut Runner,
        root: &Path,
        registrations: &Registrations,
        token: &str,
        report: &mut Value,
        enrollment_kind: &str,
        guard: impl FnMut(&mut Runner) -> Result<(), String>,
    ) -> Result<(), String> {
        self.execute_with_source(
            r,
            root,
            registrations,
            token,
            report,
            enrollment_kind,
            None,
            guard,
            start::cleanliness,
        )
    }
    // verus-boundary b57c20f07646638ce5cfad4b3ec864415704f80f604a2d9221b6e629c827bd5c Drive cleanup_reference, cleanup_preflight and cleanup_steps from the actual lease, Git and filesystem operations, then use delete_matching_ref for a requested branch removal.
    pub(crate) fn execute_with_source(
        mut self,
        r: &mut Runner,
        root: &Path,
        registrations: &Registrations,
        token: &str,
        report: &mut Value,
        enrollment_kind: &str,
        writes: Option<&crate::removal::GuardWrites>,
        mut guard: impl FnMut(&mut Runner) -> Result<(), String>,
        verify_source: impl Fn(&mut Runner, &Path, &Value) -> Result<(), String>,
    ) -> Result<(), String> {
        guard(r)?;
        report["worktree_removed"] = value!(false);
        report["branch_removed"] = value!(false);
        report["artifact_disposals"] = value!([]);
        report["worktree_removal"] = value!("not-attempted");
        report["branch_removal"] = value!(if self.remove_branch {
            "not-attempted"
        } else {
            "not-requested"
        });
        let branch_ref = checkout_reference(&self.branch);
        if detached_cleanup(&self.branch, enrollment_kind)? {
            self.remove_branch = false;
            report["branch_removal"] = value!("not-applicable-detached");
        } else {
            r.git(root, &["check-ref-format", &branch_ref])?;
        }
        cleanup_reference(
            r.git(root, &["check-ref-format", &self.retained_ref])
                .map(drop),
            self.retained_ref.starts_with("refs/heads/"),
            &self.retained_ref,
            &branch_ref,
        )?;
        let workflow = registrations.workflow();
        if !crate::verified_lifecycle::accepts_cleanup_branch(
            enrollment_kind,
            ["feature_prefix", "integration_prefix"].iter().any(|k| {
                workflow[k]
                    .as_str()
                    .is_some_and(|prefix| self.branch.starts_with(prefix))
            }),
        ) {
            return Err("cleanup branch does not match a registered work prefix".into());
        }
        // Parent resolution supports an explicitly allowed absent final component without following it.
        let parent = fs::canonicalize(self.path.parent().ok_or("cleanup path has no parent")?)
            .map_err(|e| e.to_string())?;
        let target = parent.join(self.path.file_name().ok_or("cleanup path has no name")?);
        self.path = target.clone();
        self.saved(|args| r.git(root, args))?;
        report["destination"] = value!(target);
        report["branch_ref"] = value!(self.branch);
        report["head"] = value!(self.head);
        report["base"] = value!(self.head);
        report["retained_ref"] = value!(self.retained_ref);
        report["retained_commit"] = value!(self.retained_commit);
        let observed = fs::symlink_metadata(&target).map(|_| ()).map_err(|e| {
            (
                e.kind() == std::io::ErrorKind::NotFound,
                format!("cleanup worktree unavailable: {e}"),
            )
        });
        if !target_present(observed, self.allow_absent_worktree)? {
            self.absent(r, root)?;
            report["worktree_removal"] = value!("already-absent");
        } else {
            identity(r, root, &target, &self.branch, &self.head, None)?;
            let config_path = r.config.host_config.clone();
            let (target_registrations, _) =
                start::registrations(r, &target, &self.head, &config_path)?;
            let mut disposal = target_registrations.config().clone();
            crate::artifact_disposal::registered(
                &self.discard_artifacts,
                &[registrations.config(), target_registrations.config()],
            )?;
            disposal["artifacts"].as_array_mut().unwrap().retain(|a| {
                crate::automatic::producer::loaded_index(self.discard_artifacts.len(), |i| {
                    a["path"] == self.discard_artifacts[i]
                })
                .is_some()
            });
            let path = cleanup_preflight(
                verify_source(r, &target, &disposal),
                || self.disposal_paths(r, &target).map(drop),
                || {
                    let path = target.to_str().ok_or("cleanup path is not UTF-8")?;
                    recovery::publish(root, report)?;
                    Ok(path)
                },
            )?;
            cleanup_steps(
                (&mut *r, &mut *report, &mut guard),
                |(r, report, guard), step| {
                    match step {
                        CleanupStep::Guard => guard(r)?,
                        CleanupStep::Lock => {
                            r.git(root, &["worktree", "lock", "--reason", token, "--", path])?;
                        }
                        CleanupStep::LockedIdentity => {
                            identity(r, root, &target, &self.branch, &self.head, Some(token))?;
                        }
                        CleanupStep::Saved => self.saved(|args| r.git(root, args))?,
                        CleanupStep::Source => verify_source(r, &target, &disposal)?,
                        CleanupStep::Dispose => {
                            let artifacts = self.disposal_paths(r, &target)?;
                            crate::artifact_disposal::dispose_recorded(
                                &target,
                                &self.discard_artifacts,
                                &artifacts,
                                report,
                                None,
                                writes,
                                || guard(r),
                            )?;
                        }
                        CleanupStep::Unlock => {
                            start::unlock(r, root, path, &branch_ref, &self.head)?
                        }
                        CleanupStep::UnlockedIdentity => {
                            identity(r, root, &target, &self.branch, &self.head, None)?;
                        }
                        CleanupStep::Remove => {
                            report["worktree_removal"] = value!("attempted-unverified");
                            r.git(root, &["worktree", "remove", "--force", "--", path])?;
                        }
                        CleanupStep::Absent => self.absent(r, root)?,
                    }
                    Ok::<_, String>((r, report, guard))
                },
            )?;
            report["worktree_removed"] = value!(true);
            report["worktree_removal"] = value!("verified-absent");
        }
        self.saved(|args| r.git(root, args))?;
        if self.remove_branch {
            let lookup = r.command(root, &["show-ref", "--verify", "--quiet", &branch_ref])?;
            match fetch_ref_action(lookup.exit_code, self.allow_absent_worktree) {
                FetchRefAction::AlreadyAbsent => {
                    report["branch_removal"] = value!("already-absent")
                }
                FetchRefAction::CheckCommit => {
                    self.absent(r, root)?;
                    let actual = r.oid(root, &branch_ref)?;
                    delete_matching_ref(
                        &mut *r,
                        &actual,
                        &self.head,
                        "cleanup branch changed; preserve its current ref",
                        |r| {
                            guard(r)?;
                            Ok(r)
                        },
                        |r| {
                            report["branch_removal"] = value!("attempted-unverified");
                            r.git(
                                root,
                                &["update-ref", "--no-deref", "-d", &branch_ref, &self.head],
                            )?;
                            Ok(r)
                        },
                        |r| {
                            let absent =
                                r.command(root, &["show-ref", "--verify", "--quiet", &branch_ref])?;
                            if !fetch_ref_absent(absent.exit_code) {
                                return Err("branch absence was not verified after deletion".into());
                            }
                            Ok(r)
                        },
                    )?;
                    report["branch_removed"] = value!(true);
                    report["branch_removal"] = value!("verified-absent");
                }
                FetchRefAction::Reject => {
                    return Err(format!("cleanup branch lookup exited {}", lookup.exit_code));
                }
            }
        }
        guard(r)?;
        self.saved(|args| r.git(root, args))?;
        self.absent(r, root)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5d7834d09879bf6bc7f3e6c120d496519e2830d5dd492f2a1b1b6d6c9938ce6a Bind unresolved_fetch_report and ledger_snapshot to the failed fetch receipt and native input bytes.
fn cleanup_fetch(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    config_bytes: &[u8],
    registrations: &Registrations,
    report: &mut Value,
    receipt: Receipt,
    head: &str,
    retained_ref: &str,
    retained_commit: &str,
    allow_absent: bool,
) -> Result<(), String> {
    let (original, bytes) = failed_report(
        root,
        config_path,
        config_bytes,
        registrations,
        report,
        &receipt,
        &["start", "reconstruct"],
    )?;
    let fetch_ref = field(&original, "fetch_ref")?;
    let expected = format!(
        "refs/chrono-harness/fetch/{}",
        field(&original, "lock_reason")?
    );
    if !crate::fetch_recovery::unresolved_fetch_report(
        fetch_ref,
        &expected,
        original["fetch_ref_removed"].as_bool(),
        original.get("base").map(Value::as_str),
        head,
    ) {
        return Err("original report does not identify this unresolved temporary fetch ref".into());
    }
    cleanup_fetch_ref(
        r,
        root,
        report,
        fetch_ref,
        head,
        retained_ref,
        retained_commit,
        allow_absent,
        || {
            crate::verified_lifecycle::ledger_snapshot(
                state_bytes(root, &receipt.path),
                &bytes,
                "original report changed during fetch-ref cleanup".to_string(),
            )
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5ba48b728c3be9703af23c1ea308f8e3f1f7cace7b3fbeacf8f05032ec34672d Apply direct_reference, fetch_ref_action, delete_matching_ref and fetch_absence to retained commits and the native Git reference.
fn cleanup_fetch_ref(
    r: &mut Runner,
    root: &Path,
    report: &mut Value,
    fetch_ref: &str,
    head: &str,
    retained_ref: &str,
    retained_commit: &str,
    allow_absent: bool,
    stable: impl Fn() -> Result<(), String>,
) -> Result<(), String> {
    r.git(root, &["check-ref-format", fetch_ref])?;
    r.git(root, &["check-ref-format", retained_ref])?;
    if !retained_ref.starts_with("refs/heads/") {
        return Err("fetch retention must name an explicit local branch".into());
    }
    report["fetch_ref"] = value!(fetch_ref);
    report["head"] = value!(head);
    report["retained_ref"] = value!(retained_ref);
    report["retained_commit"] = value!(retained_commit);
    saved_commit(
        |args| r.git(root, args),
        head,
        retained_ref,
        retained_commit,
        &Retention::Ancestor,
    )?;
    let symbolic = r.command(root, &["symbolic-ref", "--quiet", fetch_ref])?;
    if !direct_reference(symbolic.exit_code) {
        return Err("temporary fetch ref must be a direct ref".into());
    }
    let exists = r.command(root, &["show-ref", "--verify", "--quiet", fetch_ref])?;
    match fetch_ref_action(exists.exit_code, allow_absent) {
        FetchRefAction::AlreadyAbsent => report["fetch_ref_removal"] = value!("already-absent"),
        FetchRefAction::CheckCommit => {
            let actual = r.oid(root, fetch_ref)?;
            delete_matching_ref(
                &mut *r,
                &actual,
                head,
                "temporary fetch ref changed; preserve its current value",
                |r| {
                    stable()?;
                    saved_commit(
                        |args| r.git(root, args),
                        head,
                        retained_ref,
                        retained_commit,
                        &Retention::Ancestor,
                    )?;
                    let symbolic = r.command(root, &["symbolic-ref", "--quiet", fetch_ref])?;
                    if !direct_reference(symbolic.exit_code) {
                        return Err("temporary fetch ref must be a direct ref".into());
                    }
                    Ok(r)
                },
                |r| {
                    report["fetch_ref_removal"] = value!("attempted-unverified");
                    r.git(root, &["update-ref", "--no-deref", "-d", fetch_ref, head])?;
                    Ok(r)
                },
                |r| {
                    let lookup =
                        r.command(root, &["show-ref", "--verify", "--quiet", fetch_ref])?;
                    if !fetch_absence(lookup.exit_code, || {
                        Ok(r.command(root, &["symbolic-ref", "--quiet", fetch_ref])?
                            .exit_code)
                    })? {
                        return Err(
                            "temporary fetch-ref absence was not verified after deletion".into(),
                        );
                    }
                    Ok(r)
                },
            )?;
            report["fetch_ref_removed"] = value!(true);
            report["fetch_ref_removal"] = value!("verified-absent");
        }
        FetchRefAction::Reject => {
            return Err(format!(
                "temporary fetch-ref lookup exited {}; absence requires an explicit retry plan",
                exists.exit_code,
            ));
        }
    }
    saved_commit(
        |args| r.git(root, args),
        head,
        retained_ref,
        retained_commit,
        &Retention::Ancestor,
    )?;
    stable()
}
