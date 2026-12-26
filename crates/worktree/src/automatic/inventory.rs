//! One explicit maintain's diagnostic original, never a membership or deletion authority.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::Disposition;

verus! {
pub fn elapsed_millis(ms:u128) -> (out:Option<u64>)
    ensures if ms > u64::MAX {out.is_none()} else {out==Some(ms as u64)},
{
    if ms > u64::MAX as u128 {None} else {Some(ms as u64)}
}

/// Preserve each matching action's original index, including repeated addresses.
pub fn append_action_index(mut indices: Vec<usize>, matches: bool, index: usize)
    -> (out: Vec<usize>)
    ensures out@ == if matches { indices@.push(index) } else { indices@ },
{
    if matches { indices.push(index); }
    indices
}

/// Every occurrence is decided at its own original offset. The witness records
/// the actual path comparisons, including misses and duplicate addresses.
pub fn action_indices<F: Fn(usize) -> bool>(count: usize, matches: F) -> (out: Vec<usize>)
    requires forall|i:usize| i < count ==> matches.requires((i,)),
    ensures exists|prefix:Seq<Seq<usize>>| prefix.len() == count + 1 && prefix[0] == Seq::<usize>::empty()
        && prefix[count as int] == out@
        && forall|i:usize| i < count ==> (#[trigger] prefix[i as int + 1] == prefix[i as int]
                && matches.ensures((i,),false)
            || prefix[i as int + 1] == prefix[i as int].push(i) && matches.ensures((i,),true)),
{
    let mut indices = Vec::new();
    let ghost mut prefix = seq![indices@];
    let mut i = 0;
    while i < count
        invariant i <= count, prefix.len() == i + 1, prefix[0] == Seq::<usize>::empty(),
            prefix[i as int] == indices@,
            forall|j:usize| j < count ==> matches.requires((j,)),
            forall|j:usize| j < i ==> (#[trigger] prefix[j as int + 1] == prefix[j as int]
                    && matches.ensures((j,),false)
                || prefix[j as int + 1] == prefix[j as int].push(j) && matches.ensures((j,),true)),
        decreases count - i,
    {
        let hit = matches(i);
        indices = append_action_index(indices, hit, i);
        proof {
            let prev = prefix;
            prefix = prefix.push(indices@);
            assert forall|j:usize| j <= i implies (#[trigger] prefix[j as int + 1] == prefix[j as int]
                    && matches.ensures((j,),false)
                || prefix[j as int + 1] == prefix[j as int].push(j) && matches.ensures((j,),true)) by {
                if j < i { assert(prev[j as int + 1] == prefix[j as int + 1]); }
            }
        }
        i += 1;
    }
    indices
}

pub fn action_labels(count: usize) -> (out: (&'static str,&'static str))
    ensures if count == 0 {
        out.0@ == "not-executed"@ && out.1@ == "not-selected-or-not-reached"@
    } else { out.0@ == "see original results"@ && out.1@ == "responsible-owner-result"@ },
{
    if count == 0 { ("not-executed","not-selected-or-not-reached") }
    else { ("see original results","responsible-owner-result") }
}

#[verifier::prophetic]
pub open spec fn disposed_at<'a,F: Fn(usize) -> &'a str>(status: F, i: usize) -> bool {
    exists|s:&str| #[trigger] status.ensures((i,),s) && s@ == "disposed"@
}

/// Stop at the first live entry. An entirely disposed ledger still identifies
/// the last address, whereas an empty ledger has only the manager's scope.
pub fn snapshot_index<'a,F: Fn(usize) -> &'a str>(count: usize, status: F) -> (out: Option<usize>)
    requires forall|i:usize| i < count ==> status.requires((i,)),
    ensures match out {
        None => count == 0,
        Some(index) => index < count &&
            (forall|j:usize| j < index ==> #[trigger] disposed_at(status,j))
            && (index + 1 == count || exists|s:&str| #[trigger] status.ensures((index,),s) && s@ != "disposed"@),
    },
{
    let mut i = 0;
    while i < count
        invariant i <= count,
            forall|j:usize| j < count ==> status.requires((j,)),
            forall|j:usize| j < i ==> #[trigger] disposed_at(status,j),
        decreases count - i,
    {
        let s = status(i);
        if s != "disposed" { return Some(i); }
        assert(disposed_at(status,i));
        i += 1;
    }
    if i == 0 { None } else { Some(i - 1) }
}

/// The limit covers the newline too. No counter changes on any failure.
pub fn commit_line<B,W>(mut bytes: Vec<u8>, written: &mut u64, rows: &mut u64, budget: B, write: W)
    -> (out: Result<(),String>)
    where B: FnOnce(u64) -> Result<(),String>, W: FnOnce(&Vec<u8>) -> Result<(),String>,
    requires forall|n:u64| budget.requires((n,)), forall|data:Vec<u8>| write.requires((&data,)),
    ensures
        out.is_err() ==> *final(written) == *old(written) && *final(rows) == *old(rows),
        if *old(written) + bytes@.len() + 1 > u64::MAX {
            out.is_err() && out.unwrap_err()@ == "inventory byte overflow"@
        } else if *old(rows) == u64::MAX {
            out.is_err() && out.unwrap_err()@ == "inventory row overflow"@
        } else {
            let total = (*old(written) + bytes@.len() + 1) as u64;
            (out.is_err() && budget.ensures((total,),out)) ||
                (budget.ensures((total,),Ok(())) &&
                 (exists|data:Vec<u8>| data@ == bytes@.push(10) && #[trigger] write.ensures((&data,),out))
                 && (out.is_ok() ==> *final(written) == total && *final(rows) == *old(rows) + 1))
        },
{
    bytes.push(10);
    let Some(total) = written.checked_add(bytes.len() as u64) else {
        return Err("inventory byte overflow".to_string());
    };
    let Some(next) = rows.checked_add(1) else {
        return Err("inventory row overflow".to_string());
    };
    budget(total)?;
    write(&bytes)?;
    *written = total;
    *rows = next;
    Ok(())
}

pub fn sync_flushed<T,F: FnOnce(T) -> Result<(),String>>(flushed: Result<(),String>, writer: T, sync: F)
    -> (out: Result<(),String>)
    requires sync.requires((writer,)),
    ensures match flushed { Err(e) => out == Err(e), Ok(()) => sync.ensures((writer,),out) },
{
    flushed?;
    sync(writer)
}

pub fn record_once<F: FnOnce() -> Result<(),String>>(previous: Option<String>, write: F)
    -> (out: Result<(),String>)
    requires previous.is_none() ==> write.requires(()),
    ensures match previous { Some(e) => out == Err(e), None => write.ensures((),out) },
{
    if let Some(e) = previous { return Err(e); }
    write()
}

pub fn check_budget<P,F: FnOnce(P,u64) -> Result<(),String>>(policy: Option<P>, total: u64, limit: F)
    -> (out: Result<(),String>)
    requires forall|p:P| limit.requires((p,total)),
    ensures match policy { Some(p) => limit.ensures((p,total),out), None => out == Ok(()) },
{
    match policy { Some(p) => limit(p,total), None => Ok(()) }
}

/// Only an actual declaration body participates in the digest table.
pub fn declaration_key<F: FnOnce() -> Result<String,String>>(declaration: bool, object: bool, digest: F)
    -> (key: Result<Option<String>,String>)
    requires declaration && object ==> digest.requires(()),
    ensures if declaration && object {
        match key {
            Ok(Some(d)) => digest.ensures((),Ok(d)),
            Err(e) => digest.ensures((),Err(e)),
            _ => false,
        }
    } else { key == Ok(None) },
{
    if !declaration || !object { return Ok(None); }
    Ok(Some(digest()?))
}

pub fn declaration_line<T,B: FnOnce(u64) -> T,R: FnOnce(u64) -> T>(
    first: Option<u64>, line: u64, body: B, reference: R) -> (out: T)
    requires body.requires((line,)), forall|n:u64| reference.requires((n,)),
    ensures match first { Some(n) => reference.ensures((n,),out), None => body.ensures((line,),out) },
{
    match first { Some(n) => reference(n), None => body(line) }
}

/// Read the parent before lstat, never walk a linked root. Absence is
/// observable, but other metadata failures are not evidence of absence.
pub fn observe_root<T,M,F>(parent: Result<(),String>, metadata: M, footprint: F)
    -> (out: Result<(bool,T),String>)
    where M: FnOnce() -> Result<bool,(bool,String)>, F: FnOnce() -> Result<T,String>,
    requires metadata.requires(()), footprint.requires(()),
    ensures match parent {
        Err(e) => out == Err(e),
        Ok(()) => match out {
            Ok((present,t)) => footprint.ensures((),Ok(t)) && if present {
                metadata.ensures((),Ok(false))
            } else { exists|e:String| #[trigger] metadata.ensures((),Err((true,e))) },
            Err(e) => metadata.ensures((),Err((false,e))) ||
                (metadata.ensures((),Ok(true)) && e@ == "inventory root is a symbolic link"@) ||
                ((metadata.ensures((),Ok(false)) ||
                    (exists|m:String| #[trigger] metadata.ensures((),Err((true,m))))) && footprint.ensures((),Err(e))),
        },
    },
{
    parent?;
    let present = match metadata() {
        Ok(true) => return Err("inventory root is a symbolic link".to_string()),
        Ok(false) => true,
        Err((true,_)) => false,
        Err((false,e)) => return Err(e),
    };
    Ok((present,footprint()?))
}

pub fn timed_measurement<T>(footprint: Result<T,String>, start: Result<u64,String>, end: Result<u64,String>)
    -> (out: Result<T,String>)
    ensures out == match footprint {
        Err(e) => Err(e),
        Ok(t) => match start {
            Err(e) => Err(e),
            Ok(_) => match end { Err(e) => Err(e), Ok(_) => Ok(t) },
        },
    },
{
    let t = footprint?;
    start?;
    end?;
    Ok(t)
}

/// Continue even after an observation fails. Every next row receives the
/// previous row's report, so errors cannot restart an enumeration.
pub fn inventory_pass<S,F: Fn(S,usize) -> S>(initial: S, count: usize, visit: F) -> (out: S)
    requires forall|state:S, i:usize| i < count ==> visit.requires((state,i)),
    ensures exists|states:Seq<S>| states.len() == count + 1 && states[0] == initial
        && states[count as int] == out
        && forall|i:usize| i < count ==> #[trigger] visit.ensures((states[i as int],i),states[i as int + 1]),
{
    let mut state = initial;
    let ghost mut states = seq![initial];
    let mut i = 0;
    while i < count
        invariant i <= count, states.len() == i + 1, states[0] == initial, states[i as int] == state,
            forall|s:S, j:usize| j < count ==> visit.requires((s,j)),
            forall|j:usize| j < i ==> #[trigger] visit.ensures((states[j as int],j),states[j as int + 1]),
        decreases count - i,
    {
        state = visit(state,i);
        proof {
            let prev = states;
            states = states.push(state);
            assert forall|j:usize| j <= i implies #[trigger] visit.ensures((states[j as int],j),states[j as int + 1]) by {
                if j < i { assert(visit.ensures((prev[j as int],j),prev[j as int + 1])); }
            }
        }
        i += 1;
    }
    state
}

pub fn status_available<S,F: FnOnce(S,String) -> S>(state: S, observed: Result<(),String>,
    missing: bool, error: F) -> (out: (S,bool))
    requires forall|e:String| error.requires((state,e)),
    ensures match observed {
        Ok(()) => out == (state,true),
        Err(e) => error.ensures((state,e),out.0) && out.1 == !missing,
    },
{
    match observed { Ok(()) => (state,true), Err(e) => (error(state,e),!missing) }
}

pub fn worktree_owner(enrolled: bool, state: &str) -> (out: &'static str)
    ensures out@ == if enrolled || state@ == "coordinator"@ { "worktree-lifecycle"@ } else { "unknown"@ },
{
    if enrolled || state == "coordinator" { "worktree-lifecycle" } else { "unknown" }
}

pub fn worktree_measurement<S,T,P,A,M>(state: S, path: Option<P>, address: bool, phase: &str,
    add: A, measure: M) -> (out: (S,Option<T>,bool))
    where P: Copy, A: FnOnce(S,P) -> S, M: FnOnce(S,P) -> (S,T),
    requires forall|p:P| add.requires((state,p)), forall|s:S,p:P| measure.requires((s,p)),
    ensures match path {
        None => out == (state,None,false),
        Some(p) => out.2 && if address && phase@ == "before"@ {
            exists|s:S| #[trigger] add.ensures((state,p),s) &&
                out.1.is_some() && measure.ensures((s,p),(out.0,out.1.unwrap()))
        } else { add.ensures((state,p),out.0) && out.1.is_none() },
    },
{
    let Some(p) = path else { return (state,None,false); };
    let state = add(state,p);
    if address && phase == "before" {
        let (next,t) = measure(state,p);
        (next,Some(t),true)
    } else { (state,None,true) }
}

pub fn disposition_label(value: &Disposition) -> (out: &'static str)
    ensures out@ == match *value {
        Disposition::Dispose => "dispose"@,
        Disposition::FinishDispose => "finish-dispose"@,
        Disposition::Retain => "retain"@,
        Disposition::EvidenceRetain => "evidence-retain"@,
    },
{
    match value {
        Disposition::Dispose => "dispose",
        Disposition::FinishDispose => "finish-dispose",
        Disposition::Retain => "retain",
        Disposition::EvidenceRetain => "evidence-retain",
    }
}

pub enum RetentionObservation { Declaration(bool), Namespace, RoundError, Quotas, Other }

pub fn retention_observation(kind: &str, error: bool, accounting: usize) -> (out: RetentionObservation)
    ensures out == if kind@ == "declaration-state"@ { RetentionObservation::Declaration(error) }
        else if kind@ == "enumeration-error"@ { RetentionObservation::Namespace }
        else if kind@ == "round"@ && (error || accounting > 0) { RetentionObservation::RoundError }
        else if kind@ == "source-result"@ { RetentionObservation::Quotas }
        else { RetentionObservation::Other },
{
    if kind == "declaration-state" { RetentionObservation::Declaration(error) }
    else if kind == "enumeration-error" { RetentionObservation::Namespace }
    else if kind == "round" && (error || accounting > 0) { RetentionObservation::RoundError }
    else if kind == "source-result" { RetentionObservation::Quotas }
    else { RetentionObservation::Other }
}

/// The absence of a current output path does not authorize measuring retired metadata.
pub fn declaration_measurement<'a>(current: bool, path: Option<&'a str>, metadata: Option<&'a str>)
    -> (out: Option<(&'a str,bool,&'static str)>)
    ensures match (if current { path } else { metadata }) {
        None => out.is_none(),
        Some(p) => out.is_some() && out.unwrap().0 == p && out.unwrap().1 == current &&
            out.unwrap().2@ == if current { "current physical path; declaration identity is separate"@ }
                else { "retired output declaration metadata only"@ },
    },
{
    let p = if current { path? } else { metadata? };
    Some((p,current,if current { "current physical path; declaration identity is separate" }
        else { "retired output declaration metadata only" }))
}

pub fn unknown_policy<'a,F: FnOnce(&'a str) -> bool>(address: bool, path: Option<&'a str>, known: F)
    -> (out: Option<&'a str>)
    requires forall|p:&'a str| known.requires((p,)),
    ensures if address && path.is_some() {
        let p = path.unwrap();
        (known.ensures((p,),false) && out == Some(p)) || (known.ensures((p,),true) && out.is_none())
    } else { out.is_none() },
{
    if !address { return None; }
    let p = path?;
    if known(p) { None } else { Some(p) }
}

pub fn incomplete(enumeration: &mut bool, measurements: &mut bool)
    ensures !*final(enumeration) && !*final(measurements),
{
    *enumeration = false;
    *measurements = false;
}

pub enum LinkObservation { Companion, Other, Unresolved }

/// Missing custody is distinct from unreadable, empty or stale custody.
pub fn companion_observation(absent:bool, linked:bool, present:bool, unregistered:bool,
    initial:Option<bool>, clean:bool, needs_binding:bool) -> (view:LinkObservation)
    ensures (view is Companion) == (absent && linked && present && unregistered && initial == Some(true) && clean),
        (view is Other) == (initial.is_none() && clean && !needs_binding),
{
    if absent && linked && present && unregistered && initial == Some(true) && clean {
        LinkObservation::Companion
    } else if initial.is_none() && clean && !needs_binding {
        LinkObservation::Other
    } else {
        LinkObservation::Unresolved
    }
}

/// Check the inventory *before* adding missing checkout declarations. In particular,
/// an absent producer registry clears both flags without adding an IO error.
pub fn companion_gaps(clean:bool, members:bool, measured:bool, errors:usize,
    expected:usize, matched:usize) -> (only:bool)
    ensures only == (clean && members && measured && errors == 0 && expected > 0 && matched == expected),
{
    clean && members && measured && errors == 0 && expected > 0 && matched == expected
}

/// Keep the incomplete descriptor visible if opening the newly created
/// original fails. Path validation always precedes creation.
pub fn open_inventory<P,A,W,C,D,O>(path: Result<P,String>, create: C, describe: D, open: O)
    -> (out: Result<(A,W),String>)
    where C: FnOnce(&P) -> Result<A,String>, D: FnOnce() -> (), O: FnOnce(P) -> Result<W,String>,
    requires forall|p:P| create.requires((&p,)) && open.requires((p,)), describe.requires(()),
    ensures match path {
        Err(e) => out == Err(e),
        Ok(p) => match out {
            Err(e) => create.ensures((&p,),Err(e)) ||
                ((exists|a:A| #[trigger] create.ensures((&p,),Ok(a))) &&
                    describe.ensures((),()) && open.ensures((p,),Err(e))),
            Ok((a,w)) => create.ensures((&p,),Ok(a)) && describe.ensures((),()) && open.ensures((p,),Ok(w)),
        },
    },
{
    let p = path?;
    let a = create(&p)?;
    describe();
    Ok((a,open(p)?))
}

pub fn inventory_status(errors: usize, enumeration: bool, measurements: bool, io_failed: bool)
    -> (out: (&'static str,bool,bool))
    ensures out.0@ == if errors == 0 && enumeration && !io_failed { "observed"@ } else { "incomplete"@ },
        out.1 == (enumeration && !io_failed), out.2 == (measurements && !io_failed),
{
    (if errors == 0 && enumeration && !io_failed { "observed" } else { "incomplete" },
        enumeration && !io_failed,measurements && !io_failed)
}

pub fn persist_inventory<W,D,F>(writer: W, error: Option<String>, discard: D, flush: F)
    -> (out: Result<(),String>)
    where D: FnOnce(W) -> (), F: FnOnce(W) -> Result<(),String>,
    requires discard.requires((writer,)), flush.requires((writer,)),
    ensures match error {
        Some(e) => discard.ensures((writer,),()) && out == Err(e),
        None => flush.ensures((writer,),out),
    },
{
    if let Some(e) = error { discard(writer); return Err(e); }
    flush(writer)
}

pub fn partial_rows(length: Option<u64>) -> (rows: Option<u64>)
    ensures rows == if length == Some(0u64) { Some(0u64) } else { None },
{
    match length { Some(0) => Some(0), _ => None }
}

/// Return the live read guard to the parent. A declaration failure prevents
/// guard acquisition; a guard failure cannot mark publication complete.
pub fn publish_inventory<P,G,C,R>(publication: Option<P>, errors: usize, complete: C, read: R)
    -> (out: Result<G,String>)
    where C: FnOnce(P,&'static str) -> Result<(),String>, R: FnOnce() -> Result<G,String>,
    requires forall|p:P,s:&'static str| complete.requires((p,s)), read.requires(()),
    ensures match publication {
        None => read.ensures((),out),
        Some(p) => {
            let status = if errors == 0 { "observed" } else { "failed" };
            (complete.ensures((p,status),Ok(())) && read.ensures((),out)) ||
                (match out { Err(e) => complete.ensures((p,status),Err(e)), _ => false })
        },
    },
{
    if let Some(p) = publication {
        complete(p,if errors == 0 { "observed" } else { "failed" })?;
    }
    read()
}

pub fn inventory_result<F: FnOnce() -> String>(errors: usize, diagnostic: F)
    -> (out: Result<(),String>)
    requires errors != 0 ==> diagnostic.requires(()),
    ensures if errors == 0 { out == Ok(()) }
        else { out.is_err() && diagnostic.ensures((),out.unwrap_err()) },
{
    if errors == 0 { Ok(()) } else { Err(diagnostic()) }
}

/// Failed persistence can report a partial length, never a receipt.
/// A failed identity read must not commit a publication either.
pub fn inventory_receipt<T,S,D,I>(state: S, persisted: Result<(),String>, partial: D, identity: I)
    -> (out: Result<(S,T),String>)
    where D: FnOnce(S) -> (), I: FnOnce() -> Result<T,String>,
    requires partial.requires((state,)), identity.requires(()),
    ensures match persisted {
        Err(e) => partial.ensures((state,),()) && out == Err(e),
        Ok(()) => match out {
            Err(e) => identity.ensures((),Err(e)),
            Ok((s,t)) => s == state && identity.ensures((),Ok(t)),
        },
    },
{
    if let Err(e) = persisted { partial(state); return Err(e); }
    Ok((state,identity()?))
}

pub fn retention_line<S,C,W,E>(state: S, rows: u64, compact: C, write: W, error: E)
    -> (out: S)
    where C: FnOnce(S,u64) -> (S,Result<(),String>), W: FnOnce(S) -> S, E: FnOnce(S,String) -> S,
    requires forall|n:u64| compact.requires((state,n)),
        forall|s:S| write.requires((s,)), forall|s:S,e:String| error.requires((s,e)),
    ensures if rows == u64::MAX {
        exists|e:String| e@ == "inventory row overflow"@ && #[trigger] error.ensures((state,e),out)
    } else {
        exists|s:S,r:Result<(),String>| #[trigger] compact.ensures((state,(rows+1) as u64),(s,r)) &&
            match r { Ok(()) => write.ensures((s,),out), Err(e) => error.ensures((s,e),out) }
    },
{
    if rows == u64::MAX { return error(state,"inventory row overflow".to_string()); }
    let (next,result) = compact(state,rows+1);
    match result { Ok(()) => write(next), Err(e) => error(next,e) }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::retention::{self, Publication};
#[cfg(not(verus_keep_ghost))]
use std::time::{Instant, SystemTime, UNIX_EPOCH};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5ab158fd23b98f97f81b8a2dae461011a55f5824cebb1589517524a21bb0a614 Read SystemTime and translate the native epoch and conversion errors.
pub fn timestamp() -> Result<u64, String> {
    u64::try_from(
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_millis(),
    )
    .map_err(|e| e.to_string())
}

/// Construct the output used by the complete maintenance inventory.
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7b0cbad2e9e5fb6cb2bc80432e09fa2d7a49540b04da15aff6c6f396533ef131 Allocate the standard buffered writer at the existing 64 KiB capacity.
pub fn inventory_writer<W: Write>(output: W) -> std::io::BufWriter<W> {
    std::io::BufWriter::with_capacity(64 * 1024, output)
}

/// Flush before syncing, and never let Drop retry a failed buffered write.
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary ddb598011b8b7167198e53a4cf0746886ad10960469e7ebcf7df63115ac1c81f Detach the native BufWriter before sync_flushed decides whether to sync.
pub fn finish_inventory_writer<W: Write>(
    mut output: std::io::BufWriter<W>,
    sync: impl FnOnce(&mut W) -> Result<(), String>,
) -> Result<(), String> {
    let flushed = output.flush().map_err(|e| format!("inventory flush: {e}"));
    let (mut output, _unwritten) = output.into_parts();
    sync_flushed(flushed, &mut output, |writer| {
        sync(writer).map_err(|e| format!("inventory sync: {e}"))
    })
}

/// The actual report write boundary; callers retain partial bytes on IO failure.
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary ca5ba660d8b27002af8da7a470360d3c1add5de9414d14b01a0b068abd9ca74a Serialize JSON and expose Write::write_all to commit_line with the original counters.
pub fn write_record(
    output: &mut impl Write,
    row: &Value,
    bytes_written: &mut u64,
    rows_written: &mut u64,
    within_limit: impl FnOnce(u64) -> Result<(), String>,
) -> Result<(), String> {
    let bytes = serde_json::to_vec(row).map_err(|e| e.to_string())?;
    commit_line(bytes, bytes_written, rows_written, within_limit, |line| {
        output.write_all(line).map_err(|e| e.to_string())
    })
}

/// Keep every observation, sharing only identical declaration bodies within
/// this original. References are one-based JSONL line numbers, never authority.
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary ae01f5b7b750d1dfa128ddab69a80f664f1fc40a8f17d2b42b979b5cfdf5ff78 Bind SHA-256, JSON fields and the report-local map to declaration_key and declaration_line.
pub fn compact_retention_record(
    row: &mut Value,
    first_records: &mut BTreeMap<String, u64>,
    line: u64,
) -> Result<(), String> {
    if let Some(digest) = declaration_key(
        row["kind"] == "declaration-state",
        row["record"].is_object(),
        || {
            serde_json::to_vec(&row["record"])
                .map(|bytes| sha256(&bytes))
                .map_err(|e| e.to_string())
        },
    )? {
        declaration_line(
            first_records.get(&digest).copied(),
            line,
            |n| {
                first_records.insert(digest, n);
            },
            |first| {
                row.as_object_mut().unwrap().remove("record");
                row["record_ref"] = value!(first);
            },
        );
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub struct Report {
    root: PathBuf,
    path: String,
    output: std::io::BufWriter<fs::File>,
    publication: Option<Publication>,
    bytes: u64,
    rows: u64,
    began: Instant,
    started: u64,
    enumeration_complete: bool,
    measurements_complete: bool,
    errors: Vec<String>,
    io_error: Option<String>,
    artifact_addresses: BTreeSet<PathBuf>,
    companions: BTreeMap<PathBuf, Value>,
    worktree_addresses: BTreeSet<PathBuf>,
    retention_records: BTreeMap<String, u64>,
}

#[cfg(not(verus_keep_ghost))]
impl Report {
    // verus-boundary 5ed14bdf172a31f6c80d3f0b3d7ff4fc3668254488c0b17029cc0e0fcdc26c94 Bind path checks, adoption, descriptor JSON and file handles to open_inventory.
    pub fn begin(root: &Path, parent: &mut Value) -> Result<Self, String> {
        let parent_path = parent["report_path"]
            .as_str()
            .ok_or("maintenance report path")?
            .to_owned();
        let path = format!("{parent_path}.inventory.jsonl");
        let (publication, output) = open_inventory(
            no_symlink_parents(root, &path),
            |physical| {
                retention::create_adopted(
                    root,
                    "lifecycle-original",
                    physical,
                    false,
                    value!({"operation":"maintenance-inventory","status":"not-established"}),
                )
            },
            || {
                parent["complete_inventory"] = value!({"schema":"chrono-maintenance-inventory/v2",
                "path":path,"format":"jsonl","status":"incomplete",
                "member_enumeration_complete":false,"measurements_complete":false,
                "publication_complete":false});
            },
            |physical| {
                fs::OpenOptions::new()
                    .write(true)
                    .open(physical)
                    .map(inventory_writer)
                    .map_err(|e| e.to_string())
            },
        )?;
        let mut report = Self {
            root: root.into(),
            path,
            output,
            publication,
            bytes: 0,
            rows: 0,
            began: Instant::now(),
            started: timestamp()?,
            enumeration_complete: true,
            measurements_complete: true,
            errors: vec![],
            io_error: None,
            artifact_addresses: BTreeSet::new(),
            companions: BTreeMap::new(),
            worktree_addresses: BTreeSet::new(),
            retention_records: BTreeMap::new(),
        };
        report.record(value!({"kind":"scope","source":"maintenance-round",
            "trigger":parent["maintenance_trigger"],
            "coordinator_root":root,"parent_report":parent_path,
            "window_started_unix_millis":report.started,"atomic":false,
            "physical_release_bytes":null,"aggregation":"overlapping scopes; do not sum",
            "authority":"observation-only"}));
        Ok(report)
    }

    // Keep independent cleanup running after report IO failure. The final producer
    // result remains failed, and the partially written original stays protected.
    // verus-boundary adec338186fca81d4183e82212ce811662e87011b7e4b6c83e56a7829621dd9d Connect the writer and publication length check to record_once and check_budget.
    pub(super) fn record(&mut self, row: Value) {
        self.io_error = record_once(self.io_error.take(), || {
            write_record(
                &mut self.output,
                &row,
                &mut self.bytes,
                &mut self.rows,
                |total| check_budget(self.publication.as_ref(), total, |p, n| p.check_length(n)),
            )
        })
        .err();
    }

    // verus-boundary 87333045c76b080b147d4908d00b02bca38ef7e515f0c8d5bdd7cec989f9c483 Render the native error and record the incomplete observation.
    pub(super) fn error(&mut self, scope: &str, error: impl ToString) {
        incomplete(
            &mut self.enumeration_complete,
            &mut self.measurements_complete,
        );
        let error = error.to_string();
        self.record(
            value!({"kind":"enumeration-error","scope":scope,"error":error,
            "members":"unknown","action":"not-established"}),
        );
        self.errors.push(format!("{scope}: {error}"));
    }

    // verus-boundary 9fdbcbce89c302c1303d8ea7addfc1f7eaffb14ffb80d74aa42cedb2d9ebd907 Emit unknown declaration JSON with both completeness flags cleared by incomplete.
    pub(super) fn unknown(&mut self, scope: &str, reason: &str) {
        incomplete(
            &mut self.enumeration_complete,
            &mut self.measurements_complete,
        );
        self.record(
            value!({"kind":"unknown-declarations","scope":scope,"reason":reason,
            "members":null,"action":"not-established"}),
        );
    }

    // verus-boundary 5b6e0357d9bea8ede25c972b460d30a40b68e5b68b77b33ec715ede5c424d894 Bind lstat, clock, footprint and JSON fields to observe_root and timed_measurement.
    pub fn measure(&mut self, path: &Path) -> Value {
        let started = timestamp();
        let parent = path
            .parent()
            .ok_or_else(|| "inventory measurement parent".to_string())
            .and_then(|p| absolute(p, true).map(|_| ()));
        let footprint = observe_root(
            parent,
            || {
                fs::symlink_metadata(path)
                    .map(|m| m.file_type().is_symlink())
                    .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()))
            },
            || {
                super::service::observe_boundary("footprint", path);
                crate::artifact_disposal::observed_artifact_footprint(path)
            },
        );
        let finished = timestamp();
        let mut measurement = value!({"unit":"bytes","path":path,
            "logical_method":"literal-entry-lengths",
            "allocated_method":"lstat-blocks-times-512-including-directories",
            "window_started_unix_millis":started.as_ref().ok(),
            "window_finished_unix_millis":finished.as_ref().ok(),
            "freshness":"this-round-non-atomic","physical_release_bytes":null});
        match timed_measurement(footprint, started, finished) {
            Ok((present, (footprint, sockets))) => {
                measurement["presence"] = value!(if present { "present" } else { "absent" });
                measurement["footprint"] = value!(footprint);
                measurement["retained_socket_entries"] = value!(sockets);
            }
            Err(error) => {
                self.measurements_complete = false;
                self.errors.push(format!("{}: {error}", path.display()));
                measurement["freshness"] = value!("unknown");
                measurement["error"] = value!(error);
                measurement["footprint"] = Value::Null;
            }
        }
        measurement
    }

    // verus-boundary ab59fc1fbdc58bed254f0a70ac54920e7f49a814d30e9a52ffaebe27b524afc3 Adapt attention JSON and address storage to status_available, inventory_pass and worktree_measurement.
    pub(super) fn worktrees(
        &mut self,
        observation: &Observation<'_>,
        r: &mut Runner,
        parent: &mut Value,
        phase: &str,
    ) {
        let observation_owner = observation;
        let mut observation = value!({"agent":parent["agent"]});
        let observed = observation_owner.observe_attention(r, &mut observation, true);
        let status = &observation["worktree_status"];
        let (report, available) =
            status_available(self, observed, status.is_null(), |report, e| {
                report.error("worktree-status", e);
                report
            });
        if !available {
            return;
        }
        parent["worktree_status"] = status.clone();
        let coexist = observation_owner
            .scan
            .is_some_and(|s| s.read_only_companions);
        if coexist && phase == "before" {
            let initial = parent["worktree_inventory"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default();
            inventory_pass(&mut *report, initial.len(), |report, i| {
                let git = &initial[i];
                if git["unmanaged_link"] == true
                    && let Some(path) = git["path"].as_str()
                {
                    report
                        .companions
                        .insert(path.into(), git["attachment"].clone());
                }
                if let Some(error) = git["attachment_error"].as_str() {
                    report.error(
                        "checkout-binding",
                        value!({"phase":"initial","path":git["path"],"cause":error}),
                    );
                }
                report
            });
        }
        if !status["namespace_error"].is_null() {
            report.error("enrollment-namespace", &status["namespace_error"]);
        }
        let issues = status["namespace_issues"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        let report = inventory_pass(report, issues.len(), |report, i| {
            report.error("enrollment-namespace", &issues[i]);
            report
        });
        let states = status["worktrees"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        let (report, matched) = inventory_pass(
            (report, 0usize),
            states.len(),
            |(report, mut matched), i| {
                let state = &states[i];
                if coexist && state["record_kind"].is_null() {
                    let git = &state["git_observation"];
                    let initial = state["path"]
                        .as_str()
                        .and_then(|path| report.companions.get(Path::new(path)));
                    match companion_observation(
                        state["enrollment_absent"] == true,
                        git["unmanaged_link"] == true,
                        state["physical_present"] == true,
                        state["work_state"] == "unregistered",
                        initial.map(|a| a.is_object() && a == &git["attachment"]),
                        state["error"].is_null(),
                        state["git_registered"] == true
                            && state["work_state"] != "coordinator"
                            && git["enrollment_match"] != true,
                    ) {
                        LinkObservation::Companion => matched += 1,
                        LinkObservation::Other => {}
                        LinkObservation::Unresolved => {
                            report.error("checkout-binding", value!({"phase":phase,"path":state["path"],
                                "cause":state["error"],"reason":"unverified checkout or enrollment"}));
                        }
                    }
                }
                let owner = worktree_owner(
                    state["git_observation"]["enrollment_match"] == true,
                    state["work_state"].as_str().unwrap_or_default(),
                );
                let mut row = value!({"kind":"worktree","phase":phase,"state":state,
                "reporting_owner":"worktree-lifecycle","owner":owner,
                "qualification":"see original drain; no permission inferred"});
                let (report, measurement, known) = worktree_measurement(
                    report,
                    state["path"].as_str(),
                    state["record_kind"].is_null(),
                    phase,
                    |report, path| {
                        report.worktree_addresses.insert(path.into());
                        report
                    },
                    |report, path| {
                        let m = report.measure(Path::new(path));
                        (report, m)
                    },
                );
                report.enumeration_complete &= known;
                if let Some(m) = measurement {
                    row["measurement"] = m;
                }
                report.record(row);
                (report, matched)
            },
        );
        if matched != report.companions.len() {
            report.error(
                "checkout-binding",
                format!("inconsistent attachment observations {phase}"),
            );
        }
    }

    // verus-boundary 0ce411285796254972583a0cad87ad414489549656386c3082ca4b36d736c2a8 Project the native artifact and terminal fields at each inventory_pass index using disposition_label.
    pub(super) fn artifacts(&mut self, snapshot: &ArtifactSnapshot) {
        let entry = snapshot.entry.as_ref();
        let root = &snapshot.root;
        self.artifact_addresses.insert(root.into());
        inventory_pass(self, snapshot.artifacts.len(), |report, i| {
            let artifact = &snapshot.artifacts[i];
            let path = root.join(artifact.path.trim_end_matches('/'));
            let measurement = report.measure(&path);
            let disposition = disposition_label(&artifact.disposition);
            report.record(value!({"kind":"worktree-artifact","worktree":root,"path":path,
                "source":{"policy_sha256":snapshot.policy_sha256,
                    "policy_path":snapshot.policy_path,"source_head":snapshot.source_head},
                "owner":"worktree-lifecycle","disposition":disposition,
                "cleanup_state":entry.map(|e| &e.status),"cleanup_progress":entry.and_then(|e| e.cleanup.as_ref()),
                "uses":entry.map(|e| &e.uses),"ownership":entry.and_then(|e| e.ownership.as_ref()),
                "terminal_source":entry.and_then(|e| e.terminal.as_ref()).map(|t| &t.receipt),
                "terminal_established":entry.and_then(|e| e.terminal.as_ref()).and_then(|t| t.established.as_ref()),
                "qualification":"not-evaluated-by-report","action":"see worktree-action",
                "measurement":measurement}));
            report
        });
    }

    // verus-boundary 93f40c2d155f536417bc09fbbd6dd73256e4fdb498b35e2824adb59b97ecf865 Bind retention_observation and retention_line to JSON, quota iterators and per-observation paths.
    pub(super) fn retention(&mut self, source_root: &Path, mut row: Value) {
        match retention_observation(
            row["kind"].as_str().unwrap_or_default(),
            !row["error"].is_null(),
            row["original"]["accounting_errors"]
                .as_array()
                .map_or(0, Vec::len),
        ) {
            RetentionObservation::Declaration(failed) => {
                let record = &row["record"];
                if let Some((path, current, scope)) = declaration_measurement(
                    record["output"].is_object(),
                    record["path"].as_str(),
                    record["metadata_path"].as_str(),
                ) {
                    let path = if current {
                        source_root.join(path)
                    } else {
                        path.into()
                    };
                    row["measurement"] = self.measure(&path);
                    row["measurement"]["scope"] = value!(scope);
                }
                if failed {
                    self.error(
                        &format!("retention-declaration:{}", source_root.display()),
                        &row["error"],
                    );
                }
            }
            RetentionObservation::Namespace => self.error(
                &format!("retention-namespace:{}", source_root.display()),
                &row["error"],
            ),
            RetentionObservation::RoundError => {
                incomplete(
                    &mut self.enumeration_complete,
                    &mut self.measurements_complete,
                );
                self.errors.push(format!(
                    "retention {} round {}: original error retained",
                    source_root.display(),
                    row["address"]
                ));
            }
            RetentionObservation::Quotas => {
                if let Some(quotas) = row["original"]["terminal_quotas"].as_object() {
                    let _ = inventory_pass(
                        (&mut *self, quotas.iter()),
                        quotas.len(),
                        |(report, mut iter), _| {
                            let (producer, quota) = iter.next().expect("fixed quota map");
                            let errors = quota["errors"]
                                .as_array()
                                .map(Vec::as_slice)
                                .unwrap_or_default();
                            let report = inventory_pass(report, errors.len(), |report, i| {
                                report.error(
                                    &format!(
                                        "retention-quota:{}:{producer}",
                                        source_root.display()
                                    ),
                                    &errors[i],
                                );
                                report
                            });
                            (report, iter)
                        },
                    );
                }
            }
            RetentionObservation::Other => {}
        }
        // Measurements remain per observation: identical declarations do not
        // establish that the physical path is unchanged. Only reuse the body.
        // A failed write stops all later writes, so no reference can target a
        // first body that failed publication.
        let rows = self.rows;
        let _ = retention_line(
            (self, row),
            rows,
            |(report, mut row), line| {
                let result =
                    compact_retention_record(&mut row, &mut report.retention_records, line);
                ((report, row), result)
            },
            |(report, row)| {
                report.record(value!({"kind":"retention","owner":"runner-retention",
                    "source_root":source_root,"observation":row}));
                (report, row)
            },
            |(report, row), error| {
                report.error("retention-record", error);
                (report, row)
            },
        );
    }

    // verus-boundary b768c88bbec7f01271942f42d8a2cf6019cb6fdce03a3109277c76c283a4e634 Adapt native iterators, parent JSON, writer, identity and guard to elapsed_millis, the verified passes and publication steps.
    pub fn finish(mut self, parent: &mut Value) -> Result<(), String> {
        let worktrees = std::mem::take(&mut self.worktree_addresses);
        let count = worktrees.len();
        let _ = inventory_pass(
            (&mut self, worktrees.into_iter()),
            count,
            |(report, mut paths), _| {
                let path = paths.next().expect("fixed address set");
                report.record(worktree_action(&path, &parent["drain"]));
                (report, paths)
            },
        );
        let drains = parent["producer_drains"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        inventory_pass(&mut self, drains.len(), |report, i| {
            report.record(value!({"kind":"producer-result","original":drains[i]}));
            report
        });
        let rows = parent["worktree_status"]["worktrees"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        let prior_complete = self.enumeration_complete;
        let prior_measured = self.measurements_complete;
        let (_, companions, only_companions) = inventory_pass(
            (&mut self, Vec::new(), true),
            rows.len(),
            |(report, mut paths, mut only), i| {
                let row = &rows[i];
                if let Some(path) =
                    unknown_policy(row["record_kind"].is_null(), row["path"].as_str(), |path| {
                        report.artifact_addresses.contains(Path::new(path))
                            && !(row["enrollment_absent"] == false
                                && row["work_state"] == "unregistered")
                    })
                {
                    if report.companions.contains_key(Path::new(path)) {
                        paths.push(path);
                    } else {
                        only = false;
                    }
                    report.unknown(
                        path,
                        "no observable adopted artifact policy; do not infer declarations",
                    );
                }
                (report, paths, only)
            },
        );
        if let Some(error) = &self.io_error {
            self.errors.push(format!("inventory IO: {error}"));
        }
        let finished = timestamp()?;
        let (status, members, measurements) = inventory_status(
            self.errors.len(),
            self.enumeration_complete,
            self.measurements_complete,
            self.io_error.is_some(),
        );
        let mut descriptor = value!({"schema":"chrono-maintenance-inventory/v2",
            "path":self.path,"format":"jsonl","rows":self.rows,"byte_length":self.bytes,
            "status":status,"member_enumeration_complete":members,"measurements_complete":measurements,
            "window_started_unix_millis":self.started,"window_finished_unix_millis":finished,
            "elapsed_millis":elapsed_millis(self.began.elapsed().as_millis()),
            "publication_complete":false,"errors":self.errors,"physical_release_bytes":null});
        if companion_gaps(
            only_companions,
            prior_complete,
            prior_measured,
            self.errors.len(),
            self.companions.len(),
            companions.len(),
        ) {
            descriptor["read_only_companions"] = value!(companions);
        }
        self.record(
            value!({"kind":"completion","data_rows":self.rows,"data_bytes":self.bytes,
            "member_enumeration_complete":descriptor["member_enumeration_complete"],
            "measurements_complete":descriptor["measurements_complete"],
            "window_finished_unix_millis":finished,"errors":self.errors}),
        );
        parent["complete_inventory"] = descriptor;
        parent["complete_inventory"]["rows"] = value!(self.rows);
        let persisted = persist_inventory(
            self.output,
            self.io_error.map(|e| format!("inventory IO: {e}")),
            |writer| {
                let _ = writer.into_parts();
            },
            |writer| {
                finish_inventory_writer(writer, |output| {
                    output.sync_all().map_err(|e| e.to_string())
                })
            },
        );
        let physical = self.root.join(&self.path);
        let (parent, (digest, length)) = inventory_receipt(
            parent,
            persisted,
            |parent| {
                parent["complete_inventory"]["status"] = value!("incomplete");
                parent["complete_inventory"]["member_enumeration_complete"] = value!(false);
                parent["complete_inventory"]["measurements_complete"] = value!(false);
                // Buffered writes can have succeeded before the underlying file received any bytes.
                // Only an empty physical file establishes an exact remaining JSONL row count here.
                let length = fs::symlink_metadata(&physical)
                    .ok()
                    .filter(|m| m.is_file())
                    .map(|m| m.len());
                parent["complete_inventory"]["byte_length"] = value!(length);
                parent["complete_inventory"]["rows"] = value!(partial_rows(length));
            },
            || crate::document::file_identity(&physical),
        )?;
        parent["complete_inventory"]["receipt"] = value!({"path":self.path,"sha256":digest});
        parent["complete_inventory"]["byte_length"] = value!(length);
        let _guard = publish_inventory(
            self.publication,
            self.errors.len(),
            |publication, status| {
                publication.complete(value!({"operation":"maintenance-inventory","status":status}))
            },
            || retention::read_guard(&self.root, &self.path),
        )?;
        parent["complete_inventory"]["publication_complete"] = value!(true);
        inventory_result(self.errors.len(), || {
            format!(
                "maintenance inventory incomplete: {}",
                self.errors.join("; ")
            )
        })
    }
}

/// Copied declarations are observations, never a lease or effect authorization.
#[cfg(not(verus_keep_ghost))]
pub(super) struct ArtifactSnapshot {
    root: PathBuf,
    artifacts: Vec<Artifact>,
    entry: Option<Entry>,
    policy_sha256: String,
    policy_path: String,
    source_head: String,
}
#[cfg(not(verus_keep_ghost))]
impl ArtifactSnapshot {
    // verus-boundary 2fc6f98b07d78ad0e1833420fc001f149c9919d5be400810546fc9b9fefa8160 Clone the policy bytes and ledger fields at snapshot_index, using manager scope for an empty ledger.
    pub(super) fn from_owner(manager: &Manager) -> Self {
        let entries = &manager.ledger.entries;
        let entry =
            snapshot_index(entries.len(), |i| &entries[i].status).map(|i| entries[i].clone());
        Self {
            root: entry
                .as_ref()
                .map(|e| e.path.clone())
                .unwrap_or_else(|| manager.scope.clone()),
            artifacts: manager.inputs.policy.artifacts.clone(),
            entry,
            policy_sha256: sha256(&manager.inputs.policy_bytes),
            policy_path: manager.inputs.policy_path.clone(),
            source_head: manager.inputs.source_head.clone(),
        }
    }
}

/// Project all original actions; pointers refer to the unchanged published parent.
#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
// verus-boundary 0768c932477ac48620467a50af0cad959ddf5612cf504e05abcf3832b1eb496e Supply native Path equality to action_indices and render the original JSON pointers and action_labels.
pub fn worktree_action(path: &Path, drain: &Value) -> Value {
    let rows = drain.as_array().map(Vec::as_slice).unwrap_or_default();
    let indices = action_indices(rows.len(), |i| {
        rows[i]["path"]
            .as_str()
            .is_some_and(|p| Path::new(p) == path)
    });
    let (execution, selection) = action_labels(indices.len());
    let results: Vec<_> = indices
        .into_iter()
        .map(|index| format!("/drain/{index}"))
        .collect();
    value!({"kind":"worktree-action","path":path,
        "execution":execution, "selection":selection,
        "parent_report_pointers":results})
}
