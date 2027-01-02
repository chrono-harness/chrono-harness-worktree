//! One executor per physical coordinator. Events never carry business authority.
#[cfg(verus_keep_ghost)]
use super::super::{CleanupStage, ledger_snapshot, pending_handoff};
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::{CleanupStage, ledger_snapshot, pending_handoff};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// The only commit point is moving an intact record into an empty slot.
/// An absent source alone is never a receipt.
fn history_replay(active: bool, archived: bool) -> (out: Result<bool,String>)
    ensures if active != archived { out == Ok::<bool,String>(archived) }
        else { out.is_err() && out->Err_0@ == "missing or conflicting historical registration"@ },
{
    if active == archived { return Err("missing or conflicting historical registration".to_string()); }
    Ok(archived)
}

fn retirement_ready(entries: usize, held: bool, generation: u64, exact: bool, members: bool)
    -> (ready: bool)
    ensures ready == (entries == 1 && held && generation > 0 && exact && members),
{
    entries == 1 && held && generation > 0 && exact && members
}

/// A prepared file and a published file both need the exact original.
/// Reading a missing file must fail before asking for encoded bytes.
pub fn history_handoff<R,E>(staged:bool, retired:bool, read:R, encode:E) -> (out:Result<(),String>)
    where R:FnOnce()->Result<Vec<u8>,String>, E:FnOnce()->Result<Vec<u8>,String>,
    requires staged || retired ==> read.requires(()) && encode.requires(()),
    ensures if !staged && !retired { out == Ok(()) } else {
        (out matches Err(e) && read.ensures((),Err(e))) ||
        exists|actual:Vec<u8>| #[trigger] read.ensures((),Ok(actual)) && (
            (out matches Err(e) && encode.ensures((),Err(e))) ||
            exists|expected:Vec<u8>| #[trigger] encode.ensures((),Ok(expected)) && (
                if actual@ == expected@ { out == Ok(()) }
                else { out matches Err(e) && e@ == "historical handoff changed"@ }))
    },
{
    if !staged && !retired { return Ok(()); }
    let actual = read()?;
    let expected = encode()?;
    ledger_snapshot(Ok(actual),&expected,"historical handoff changed".to_string())
}

/// A failure and its intent travel together under the same inventory.
pub fn history_custody<G>(report:Option<G>, intent:Option<G>, adopted:bool)
    -> (out:Result<(Option<G>,Option<G>),String>)
    ensures if report.is_some() == adopted && intent.is_some() == adopted {
        out == Ok((report,intent))
    } else { out matches Err(e) && e@ == "historical original custody unavailable"@ },
{
    if report.is_some() != adopted || intent.is_some() != adopted {
        return Err("historical original custody unavailable".to_string());
    }
    Ok((report,intent))
}

/// Before publishing, preserve the earlier failure and do not consult a
/// later observation when either receipt or namespace has changed.
pub fn history_recheck<A,R>(receipt:bool, archive:A, read:R, expected:&[u8])
    -> (out:Result<(),String>)
    where A:FnOnce()->Result<bool,String>, R:FnOnce()->Result<Vec<u8>,String>,
    requires receipt ==> archive.requires(()),
        receipt && archive.ensures((),Ok(true)) ==> read.requires(()),
    ensures ({
        let changed = out matches Err(e) && e@ == "historical registration changed before transfer"@;
        if !receipt { changed } else {
            (out matches Err(e) && archive.ensures((),Err(e))) ||
            (archive.ensures((),Ok(false)) && changed) ||
            (archive.ensures((),Ok(true)) && (
                (out matches Err(e) && read.ensures((),Err(e))) ||
                exists|actual:Vec<u8>| #[trigger] read.ensures((),Ok(actual)) &&
                    (if actual@ == expected@ {out == Ok(())} else {changed})))
        }
    }),
{
    let changed = "historical registration changed before transfer".to_string();
    if !receipt || !archive()? { return Err(changed); }
    ledger_snapshot(read(),expected,changed)
}

/// Never reconstruct a missing historical receipt on replay or replace a
/// conflicting one. Only a still-active enrollment can prepare the transfer.
pub fn prepare_history<E,W>(archived: bool, existing: Option<Vec<u8>>, expected:&[u8],
    mismatch: E, write: W)
    -> (out:Result<(),E>)
    where W:FnOnce()->Result<(),E>,
    requires !archived && existing.is_none() ==> write.requires(()),
    ensures match existing {
        Some(raw) => if raw@ == expected@ { out == Ok(()) } else { out == Err(mismatch) },
        None => if archived {out == Err::<(),E>(mismatch)} else {write.ensures((),out)},
    },
{
    match existing {
        Some(raw) => ledger_snapshot(Ok(raw),expected,mismatch),
        None => if archived {Err(mismatch)} else {write()},
    }
}

/// Preserve first failure. Replay skips the move and still requires readback.
fn commit_history<S,E,T,M,R>(state:S, archived:bool, checked: Result<(),E>, publish:M, read:R)
    -> (out:Result<T,E>)
    where M:FnOnce(S)->Result<S,E>, R:FnOnce(S)->Result<T,E>,
    requires publish.requires((state,)), forall|s:S| read.requires((s,)),
    ensures match checked {
        Err(e) => out == Err::<T,E>(e),
        Ok(()) => if archived {read.ensures((state,),out)} else {
            (out.is_err() && publish.ensures((state,),Err(out->Err_0))) ||
            (exists|s:S| #[trigger] publish.ensures((state,),Ok(s)) && read.ensures((s,),out))
        },
    },
{
    checked?;
    if archived {return read(state);}
    let next=publish(state)?;
    assert(publish.ensures((state,),Ok(next)));
    read(next)
}

/// A pinned record can establish preservation, never physical admission.
pub fn history_record(kernel: bool, pinned: bool, generations: usize, retiring: usize,
    absent: bool, attached: bool) -> (ok: bool)
    ensures ok == (kernel && pinned && generations <= 1 && retiring == 0 && absent && !attached),
{
    kernel && pinned && generations <= 1 && retiring == 0 && absent && !attached
}

/// Historical rows may still owe evidence even if a checkout no longer exists.
/// Unknown non-null history shapes are not proof of an empty list.
pub fn history_obligations(reports: bool, cache_only: bool, migrations: usize, cache_attempts: usize,
    adoptions: usize, disposed: bool, cleanup: bool, removal: bool, age: bool, release: bool,
    uses_null: bool, uses: Option<usize>, history_null: bool, history: Option<usize>) -> (busy: bool)
    ensures !busy == (!reports && !cache_only && migrations == 0 && cache_attempts == 0 &&
        adoptions == 0 && !disposed && !cleanup && !removal && !age && !release &&
        (uses_null || uses == Some(0usize)) && (history_null || history == Some(0usize))),
{
    reports || cache_only || migrations > 0 || cache_attempts > 0 || adoptions > 0 || disposed
        || cleanup || removal || age || release || pending_handoff(uses_null,uses,history_null,history)
}

pub open spec fn eligible_history(status: Seq<char>, handoff: bool, established: bool, uses: usize,
    pending: bool, metadata: bool, attempts: usize, failed: bool) -> bool
{
    established && uses == 0 && !pending && metadata &&
        ((status == "active"@ && !handoff && attempts == 0 && !failed) ||
        (status == "terminal"@ && handoff && (if failed { attempts == 1 } else { attempts == 0 })))
}

pub fn history_generation(status: &str, handoff: bool, established: bool, uses: usize,
    pending: bool, metadata: bool, attempts: usize, failed: bool) -> (ok: bool)
    ensures ok == eligible_history(status@,handoff,established,uses,pending,metadata,attempts,failed),
{
    established && uses == 0 && !pending && metadata &&
        ((status == "active" && !handoff && attempts == 0 && !failed) ||
        (status == "terminal" && handoff && (if failed { attempts == 1 } else { attempts == 0 })))
}

/// Only a known stage can request a handoff. The exclusive lease comes last,
/// after generation checks and the exact optional attempt path.
pub fn history_use<L,H,A>(stage: Option<&CleanupStage>, status: &str, birth: bool, established: bool,
    uses: usize, pending: bool, in_directory: bool, named: bool, normalized: bool, attempts: usize,
    report: Option<&str>, last: Option<&str>, handoff: H, acquire: A) -> (out: Result<L,String>)
    where H: FnOnce()->Result<bool,String>, A: FnOnce(bool)->Result<Option<L>,String>,
    requires handoff.requires(()), acquire.requires((true,)),
    ensures ({
        let allowed = match stage { None => true, Some(s) =>
            *s == CleanupStage::Pending || *s == CleanupStage::Failed };
        let failed = stage is Some && *stage.unwrap() == CleanupStage::Failed;
        let same_path = match (report,last) {
            (None,None) => true, (Some(a),Some(b)) => a@ == b@, _ => false,
        };
        if !allowed {
            out matches Err(e) && e@ == "unresolved historical cleanup stage"@
        } else {
            (out matches Err(e) && handoff.ensures((),Err(e))) ||
            exists|bound:bool| #[trigger] handoff.ensures((),Ok(bound)) && (
                if !eligible_history(status@,bound,birth && established,uses,pending,
                    in_directory && named && normalized,attempts,failed) {
                    out matches Err(e) && e@ == "unknown or busy historical generation"@
                } else if !same_path {
                    out matches Err(e) && e@ == "historical cleanup record mismatch"@
                } else {
                    match out {
                        Ok(lease) => acquire.ensures((true,),Ok(Some(lease))),
                        Err(e) => acquire.ensures((true,),Err(e)) ||
                            (acquire.ensures((true,),Ok(None)) && e@ == "historical enrollment is busy"@),
                    }
                })
        }
    }),
{
    let failed = match stage {
        None | Some(CleanupStage::Pending) => false,
        Some(CleanupStage::Failed) => true,
        _ => return Err("unresolved historical cleanup stage".to_string()),
    };
    let bound = handoff()?;
    assert(handoff.ensures((),Ok(bound)));
    if !history_generation(status,bound,birth && established,uses,pending,
        in_directory && named && normalized,attempts,failed) {
        return Err("unknown or busy historical generation".to_string());
    }
    let same = match (report,last) {
        (None,None) => true,
        (Some(a),Some(b)) => a == b,
        _ => false,
    };
    if !same { return Err("historical cleanup record mismatch".to_string()); }
    let result = acquire(true);
    assert(acquire.ensures((true,),result));
    match result? {
        Some(lease) => Ok(lease),
        None => Err("historical enrollment is busy".to_string()),
    }
}

fn history_failure(publication: bool, target: bool, head: bool, status: &str, removal: &str,
    intent: bool) -> (ok: bool)
    ensures ok == (publication && target && head && status@ == "failed"@ &&
        removal@ == "preserved"@ && intent),
{
    publication && target && head && status == "failed" && removal == "preserved" && intent
}

/// Only a successfully checked observation can supply a held history row.
fn hold_history<T,E,A,V>(acquire:A, verify:V) -> (out:Result<T,E>)
    where A:FnOnce()->Result<T,E>, V:FnOnce(&T)->Result<(),E>,
    requires acquire.requires(()), forall|t:&T| verify.requires((t,)),
    ensures match out {
        Ok(t) => acquire.ensures((),Ok(t)) && verify.ensures((&t,),Ok(())),
        Err(e) => acquire.ensures((),Err(e)) || exists|t:T|
            #[trigger] acquire.ensures((),Ok(t)) && verify.ensures((&t,),Err(e)),
    },
{
    let guard = acquire()?;
    verify(&guard)?;
    Ok(guard)
}

/// The frozen enrollment vector has one cursor position per address. Every native
/// iteration consumes that position (including a locally protected or failed row).
pub fn next_enrollment(index: usize, count: usize) -> (next: Option<usize>)
    ensures next == (if index < count { Some((index + 1) as usize) } else { None }),
        next.is_some() ==> next.unwrap() > index && next.unwrap() <= count,
{
    if index < count { Some(index + 1) } else { None }
}

/// A drained socket completes its activation.
pub fn maintenance_has_events(received: usize) -> (run: bool)
    ensures run == (received > 0),
{
    received != 0
}

pub(crate) fn maintenance_complete(failures: usize) -> (complete: bool)
    ensures complete == (failures == 0),
{
    failures == 0
}

pub(crate) fn standalone_expiry_ready(schema: Option<&str>, failures: usize, complete: bool)
    -> (ready: bool)
    ensures ready == (schema.is_some() && schema.unwrap()@ == "chrono-worktree-config/v3"@
        && failures == 0 && complete),
{
    match schema {
        Some(schema) => schema == "chrono-worktree-config/v3"
            && maintenance_complete(failures) && complete,
        None => false,
    }
}

/// Preserve both actual roots, including their order and a repeated root.
pub fn maintenance_exclusions<P>(coordinator: P, invoking: P) -> (excluded: Vec<P>)
    ensures excluded@ == seq![coordinator, invoking],
{
    let mut excluded = Vec::new();
    excluded.push(coordinator);
    excluded.push(invoking);
    excluded
}

#[verifier::prophetic]
pub open spec fn maintenance_retention_result<S, T, R, A, C, F, D>(
    source: S, namespace_complete: bool, unprotected: usize,
    attempt: A, completed: C, failed: F, deferred: D, out: (S, R)) -> bool
    where A: FnOnce(S) -> (S, Result<T, String>), C: FnOnce(S, T) -> (S, R),
        F: FnOnce(S, String) -> (S, R), D: FnOnce(S) -> (S, R),
{
    if namespace_complete && unprotected == 0 {
        exists|observed: S, result: Result<T, String>|
            #[trigger] attempt.ensures((source,), (observed, result))
            && match result {
                Ok(value) => completed.ensures((observed, value), out),
                Err(error) => failed.ensures((observed, error), out),
            }
    } else {
        deferred.ensures((source,), out)
    }
}

/// 只在完整命名空间且全部登记项原件已保护时清理；原结果决定唯一后续路径。
pub fn maintenance_retention_phase<S, T, R, A, C, F, D>(
    source: S, namespace_complete: bool, unprotected: usize,
    attempt: A, completed: C, failed: F, deferred: D) -> (out: (S, R))
    where A: FnOnce(S) -> (S, Result<T, String>), C: FnOnce(S, T) -> (S, R),
        F: FnOnce(S, String) -> (S, R), D: FnOnce(S) -> (S, R),
    requires attempt.requires((source,)), deferred.requires((source,)),
        forall|state: S, value: T| completed.requires((state, value)),
        forall|state: S, error: String| failed.requires((state, error)),
    ensures maintenance_retention_result(source, namespace_complete, unprotected,
        attempt, completed, failed, deferred, out),
{
    if namespace_complete && unprotected == 0 {
        let (state, result) = attempt(source);
        let ghost observed = state;
        let ghost observation = result;
        assert(attempt.ensures((source,), (observed, observation)));
        match result {
            Ok(value) => {
                let out = completed(state, value);
                assert(completed.ensures((observed, value), out));
                out
            },
            Err(error) => {
                let out = failed(state, error);
                assert(failed.ensures((observed, error), out));
                out
            },
        }
    } else {
        deferred(source)
    }
}

pub open spec fn activation_error<S>(source: S, message: Seq<char>,
    out: (S, Result<(), String>)) -> bool
{
    out.0 == source && match out.1 {
        Err(error) => error@ == message,
        Ok(()) => false,
    }
}

#[verifier::prophetic]
pub open spec fn activation_binding_result<S, T, B, D>(source: S, named: bool,
    address: T, binding: B, describe: D, out: (S, Result<(), String>)) -> bool
    where B: FnOnce(S, &T) -> (S, bool), D: FnOnce(S, T) -> (S, String),
{
    if named { out == (source, Ok::<(), String>(())) }
    else {
        exists|bound: S, matches: bool|
            #[trigger] binding.ensures((source, &address), (bound, matches))
            && if matches { out == (bound, Ok::<(), String>(())) }
            else { out.1.is_err()
                && describe.ensures((bound, address), (out.0, out.1->Err_0)) }
    }
}

fn check_activation_binding<S, T, B, D>(source: S, named: bool,
    address: T, binding: B, describe: D) -> (out: (S, Result<(), String>))
    where B: FnOnce(S, &T) -> (S, bool), D: FnOnce(S, T) -> (S, String),
    requires forall|state: S, address: &T| binding.requires((state, address)),
        forall|state: S, address: T| describe.requires((state, address)),
    ensures activation_binding_result(source, named, address, binding, describe, out),
{
    if named { return (source, Ok(())); }
    let ghost original_address = address;
    let (state, matches) = binding(source, &address);
    let ghost bound = state;
    assert(binding.ensures((source, &original_address), (bound, matches)));
    if matches { (state, Ok(())) }
    else {
        let (state, error) = describe(state, address);
        assert(describe.ensures((bound, original_address), (state, error)));
        (state, Err(error))
    }
}

#[verifier::prophetic]
pub open spec fn activation_path_result<S, T, M, U, B, D>(source: S, named: bool,
    address: T, metadata: M, user: U, binding: B, describe: D,
    out: (S, Result<(), String>)) -> bool
    where M: FnOnce(S) -> (S, Result<(bool, u32), String>),
        U: FnOnce(S) -> (S, u32), B: FnOnce(S, &T) -> (S, bool),
        D: FnOnce(S, T) -> (S, String),
{
    exists|observed: S, result: Result<(bool, u32), String>|
        #[trigger] metadata.ensures((source,), (observed, result))
        && match result {
            Err(error) => out == (observed, Err::<(), String>(error)),
            Ok(fields) => if !fields.0 {
                activation_error(observed, "adopted activation path is not an owned socket"@, out)
            } else {
                exists|identified: S, uid: u32|
                    #[trigger] user.ensures((observed,), (identified, uid))
                    && if fields.1 != uid {
                        activation_error(identified,
                            "adopted activation path is not an owned socket"@, out)
                    } else {
                        activation_binding_result(identified, named, address, binding, describe, out)
                    }
            },
        }
}

fn check_activation_path<S, T, M, U, B, D>(source: S, named: bool,
    address: T, metadata: M, user: U, binding: B, describe: D)
    -> (out: (S, Result<(), String>))
    where M: FnOnce(S) -> (S, Result<(bool, u32), String>),
        U: FnOnce(S) -> (S, u32), B: FnOnce(S, &T) -> (S, bool),
        D: FnOnce(S, T) -> (S, String),
    requires metadata.requires((source,)), forall|state: S| user.requires((state,)),
        forall|state: S, address: &T| binding.requires((state, address)),
        forall|state: S, address: T| describe.requires((state, address)),
    ensures activation_path_result(source, named, address, metadata, user, binding, describe, out),
{
    let (state, result) = metadata(source);
    let ghost observed = state;
    let ghost observation = result;
    assert(metadata.ensures((source,), (observed, observation)));
    let fields = match result {
        Err(error) => return (state, Err(error)),
        Ok(fields) => fields,
    };
    if !fields.0 {
        return (state, Err("adopted activation path is not an owned socket".to_string()));
    }
    let (state, uid) = user(state);
    let ghost identified = state;
    assert(user.ensures((observed,), (identified, uid)));
    if fields.1 != uid {
        return (state, Err("adopted activation path is not an owned socket".to_string()));
    }
    check_activation_binding(state, named, address, binding, describe)
}

#[verifier::prophetic]
pub open spec fn activation_sequence_result<S, T, Q, E, A, M, U, B, D>(source: S,
    named: bool, datagram: i32, query: Q, last_error: E, address: A,
    metadata: M, user: U, binding: B, describe: D, out: (S, Result<(), String>)) -> bool
    where Q: FnOnce(S) -> (S, (i32, i32)), E: FnOnce(S) -> (S, String),
        A: FnOnce(S) -> (S, Result<T, String>),
        M: FnOnce(S) -> (S, Result<(bool, u32), String>),
        U: FnOnce(S) -> (S, u32), B: FnOnce(S, &T) -> (S, bool),
        D: FnOnce(S, T) -> (S, String),
{
    exists|queried: S, raw: (i32, i32)|
        #[trigger] query.ensures((source,), (queried, raw))
        && if raw.0 != 0 {
            out.1.is_err() && last_error.ensures((queried,), (out.0, out.1->Err_0))
        } else if raw.1 != datagram {
            activation_error(queried, "OS activation requires a Unix datagram socket"@, out)
        } else {
            exists|observed: S, result: Result<T, String>|
                #[trigger] address.ensures((queried,), (observed, result))
                && match result {
                    Err(error) => out == (observed, Err::<(), String>(error)),
                    Ok(value) => activation_path_result(
                        observed, named, value, metadata, user, binding, describe, out),
                }
        }
}

/// 先核描述符类型，再观察地址和路径；首错保留原状态，命名激活也须核路径所有者。
pub fn validate_activation_sequence<S, T, Q, E, A, M, U, B, D>(source: S,
    named: bool, datagram: i32, query: Q, last_error: E, address: A,
    metadata: M, user: U, binding: B, describe: D) -> (out: (S, Result<(), String>))
    where Q: FnOnce(S) -> (S, (i32, i32)), E: FnOnce(S) -> (S, String),
        A: FnOnce(S) -> (S, Result<T, String>),
        M: FnOnce(S) -> (S, Result<(bool, u32), String>),
        U: FnOnce(S) -> (S, u32), B: FnOnce(S, &T) -> (S, bool),
        D: FnOnce(S, T) -> (S, String),
    requires query.requires((source,)),
        forall|state: S| last_error.requires((state,)),
        forall|state: S| address.requires((state,)),
        forall|state: S| metadata.requires((state,)),
        forall|state: S| user.requires((state,)),
        forall|state: S, address: &T| binding.requires((state, address)),
        forall|state: S, address: T| describe.requires((state, address)),
    ensures activation_sequence_result(source, named, datagram, query, last_error,
        address, metadata, user, binding, describe, out),
{
    let (state, raw) = query(source);
    let ghost queried = state;
    assert(query.ensures((source,), (queried, raw)));
    if raw.0 != 0 {
        let (state, error) = last_error(state);
        assert(last_error.ensures((queried,), (state, error)));
        return (state, Err(error));
    }
    if raw.1 != datagram {
        return (state, Err("OS activation requires a Unix datagram socket".to_string()));
    }
    let (state, result) = address(state);
    let ghost observed = state;
    let ghost observation = result;
    assert(address.ensures((queried,), (observed, observation)));
    let value = match result {
        Err(error) => return (state, Err(error)),
        Ok(value) => value,
    };
    check_activation_path(state, named, value, metadata, user, binding, describe)
}

pub enum Hint { Received, Interrupted, Empty, Failed(String) }

pub fn peek_result<E,F:FnOnce()->E>(count:isize, failure:F) -> (out:Result<(),E>)
    requires failure.requires(()),
    ensures if count >= 0 { out == Ok::<(),E>(()) }
        else { out.is_err() && failure.ensures((),out->Err_0) },
{
    if count >= 0 { Ok(()) } else { Err(failure()) }
}

pub fn read_socket<E,P,R>(peek:bool, inspect:P, receive:R) -> (out:Result<(),E>)
    where P:FnOnce()->Result<(),E>, R:FnOnce()->Result<(),E>,
    requires inspect.requires(()), receive.requires(()),
    ensures if peek { inspect.ensures((),out) } else { receive.ensures((),out) },
{
    if peek { inspect() } else { receive() }
}

pub fn socket_failure<F:FnOnce()->String>(blocked:bool, interrupted:bool, describe:F) -> (out:Hint)
    requires describe.requires(()),
    ensures if blocked { out == Hint::Empty }
        else if interrupted { out == Hint::Interrupted }
        else { out is Failed && describe.ensures((),out->Failed_0) },
{
    if blocked { Hint::Empty }
    else if interrupted { Hint::Interrupted }
    else { Hint::Failed(describe()) }
}

#[cfg(verus_keep_ghost)]
pub enum QueueOp { Read(bool,Hint), Execute(usize,Result<(),String>) }
#[cfg(verus_keep_ghost)]
pub enum QueueState { Pending(usize), Due(usize), Stop(Result<bool,String>), Invalid }

/// The ghost history records observations and the actual owner results. A
/// finite run has finitely many datagrams and interruptions before it stops.
/// No wall-clock bound or termination of an unending sender is assumed.
pub trait QueueIo {
    spec fn history(&self) -> Seq<QueueOp>;
    spec fn remaining(&self) -> nat;

    fn read_hint(&mut self, peek: bool) -> (event: Hint)
        ensures final(self).history() == old(self).history().push(QueueOp::Read(peek,event)),
            final(self).remaining() <= old(self).remaining(),
            event is Received || event is Interrupted ==> final(self).remaining() < old(self).remaining();

    fn execute_round(&mut self, batch: usize) -> (out: Result<(),String>)
        requires 0 < batch <= 64,
        ensures final(self).history() == old(self).history().push(QueueOp::Execute(batch,out)),
            final(self).remaining() <= old(self).remaining();
}

pub open spec fn queue_transition(state: QueueState, op: QueueOp, peek: bool) -> QueueState {
    match (state,op) {
        (QueueState::Pending(n), QueueOp::Read(mode,hint)) if mode == peek => match hint {
            Hint::Received => if peek { QueueState::Stop(Ok(true)) }
                else if n == 63 { QueueState::Due(64) } else { QueueState::Pending((n+1) as usize) },
            Hint::Interrupted => QueueState::Pending(n),
            Hint::Empty => if n == 0 { QueueState::Stop(Ok(false)) } else { QueueState::Due(n) },
            Hint::Failed(e) => QueueState::Stop(Err(e)),
        },
        (QueueState::Due(n), QueueOp::Execute(m,out)) if n == m => match out {
            Ok(()) => QueueState::Pending(0),
            Err(e) => QueueState::Stop(Err(e)),
        },
        _ => QueueState::Invalid,
    }
}

pub open spec fn replay_queue(history: Seq<QueueOp>, start: int, peek: bool) -> QueueState
    decreases history.len(),
{
    if history.len() == 0 || history.len() <= start { QueueState::Pending(0) }
    else { queue_transition(replay_queue(history.drop_last(),start,peek),history.last(),peek) }
}

proof fn queue_append(history: Seq<QueueOp>, op: QueueOp, start: int, peek: bool)
    requires start <= history.len(),
    ensures replay_queue(history.push(op),start,peek) ==
        queue_transition(replay_queue(history,start,peek),op,peek),
{
    assert(history.push(op).drop_last() =~= history);
    assert(history.push(op).last() == op);
}

pub fn service_queue<I:QueueIo>(io: &mut I, peek: bool) -> (out: Result<bool,String>)
    ensures replay_queue(final(io).history(),old(io).history().len() as int,peek) == QueueState::Stop(out),
        final(io).history().take(old(io).history().len() as int) == old(io).history(),
        final(io).history().len() > old(io).history().len(),
        !peek ==> out != Ok(true),
{
    let ghost initial = io.history();
    let ghost start = initial.len() as int;
    let mut received = 0usize;
    assert(initial.take(start) =~= initial);
    loop
        invariant received < 64, peek ==> received == 0,
            initial == old(io).history(), start == initial.len(), start <= io.history().len(),
            io.history().take(start) == initial,
            replay_queue(io.history(),start,peek) == QueueState::Pending(received),
        decreases io.remaining(), received,
    {
        let ghost before = io.history();
        let hint = io.read_hint(peek);
        proof {
            queue_append(before,QueueOp::Read(peek,hint),start,peek);
            assert(io.history().take(start) =~= initial);
        }
        match hint {
            Hint::Interrupted => continue,
            Hint::Failed(e) => return Err(e),
            Hint::Empty => if !maintenance_has_events(received) { return Ok(false); },
            Hint::Received => {
                if peek { return Ok(true); }
                received += 1;
                if received < 64 { continue; }
            },
        }
        let ghost batch = io.history();
        assert(replay_queue(batch,start,peek) == QueueState::Due(received));
        let result = io.execute_round(received);
        proof {
            queue_append(batch,QueueOp::Execute(received,result),start,peek);
            assert(io.history().take(start) =~= initial);
        }
        result?;
        received = 0;
    }
}

pub fn launch_descriptors(result: i32, provided: bool, count: usize)
    -> (out: Result<(),&'static str>)
    ensures out == if result != 0 { Err("launch_activate_socket failed") }
        else if !provided { Err("activation returned no socket descriptors") }
        else if count != 1 { Err("maintenance activation requires exactly one socket") }
        else { Ok(()) },
{
    if result != 0 { return Err("launch_activate_socket failed"); }
    if !provided { return Err("activation returned no socket descriptors"); }
    if count != 1 { return Err("maintenance activation requires exactly one socket"); }
    Ok(())
}

pub fn inherited_socket(pid: Option<u32>, own: u32, fds: Option<&str>)
    -> (out: Result<i32,String>)
    ensures if pid == Some(own) && fds.is_some() && fds.unwrap()@ == "1"@ { out == Ok(3) }
        else { out.is_err() && out.unwrap_err()@ == "service requires one OS-owned activation socket"@ },
{
    if pid == Some(own) {
        if let Some(count) = fds {
            if count == "1" { return Ok(3); }
        }
    }
    Err("service requires one OS-owned activation socket".to_string())
}

pub fn secure_socket<S,E>(flags: i32, set: S, error: E) -> (out: Result<(),String>)
    where S: FnOnce() -> i32, E: FnOnce() -> String,
    requires set.requires(()), error.requires(()),
    ensures match out {
        Ok(()) => flags != -1 && exists|rc:i32| #[trigger] set.ensures((),rc) && rc != -1,
        Err(e) => error.ensures((),e) && (flags == -1 || set.ensures((),(-1) as i32)),
    },
{
    if flags == -1 || set() == -1 { return Err(error()); }
    Ok(())
}

pub fn queued_service<T,V,P,R>(socket: Result<T,String>, validate: V, pending: P, run: R)
    -> (out: Result<(),String>)
    where V: FnOnce(&T) -> Result<(),String>, P: FnOnce(&T) -> Result<bool,String>,
        R: FnOnce(&T) -> Result<(),String>,
    requires forall|s:&T| validate.requires((s,)) && pending.requires((s,)) && run.requires((s,)),
    ensures match socket {
        Err(e) => out == Err(e),
        Ok(s) => (out.is_err() && validate.ensures((&s,),out)) ||
            (validate.ensures((&s,),Ok(())) && (
                (out.is_err() && pending.ensures((&s,),Err(out->Err_0))) ||
                (pending.ensures((&s,),Ok(false)) && out == Ok(())) ||
                (pending.ensures((&s,),Ok(true)) && run.ensures((&s,),out)))),
    },
{
    let s = socket?;
    validate(&s)?;
    if pending(&s)? { run(&s)?; }
    Ok(())
}

pub fn round_reference<E: FnOnce() -> String>(emitted: Result<(),String>, status: &str, failure: E)
    -> (out: Result<(),String>)
    requires failure.requires(()),
    ensures match emitted {
        Err(e) => out == Err(e),
        Ok(()) => if status@ == "maintained"@ { out == Ok(()) }
            else { out.is_err() && failure.ensures((),out->Err_0) },
    },
{
    emitted?;
    if status != "maintained" { return Err(failure()); }
    Ok(())
}

pub type ServiceOptions<'a> = (Option<&'a String>,Option<&'a String>);

pub open spec fn service_arguments<'a>(args: Seq<String>, i: nat, previous: ServiceOptions<'a>)
    -> Result<ServiceOptions<'a>,&'static str>
    decreases args.len() - i,
{
    if i >= args.len() { Ok(previous) }
    else if i + 1 == args.len() { Err("invalid service argument") }
    else if args[i as int]@ == "--host-root"@ {
        if previous.0.is_some() { Err("invalid service argument") }
        else { service_arguments(args,i+2,(Some(&args[(i+1) as int]),previous.1)) }
    } else if args[i as int]@ == "--config"@ {
        if previous.1.is_some() { Err("invalid service argument") }
        else { service_arguments(args,i+2,(previous.0,Some(&args[(i+1) as int]))) }
    } else { Err("unknown service argument") }
}

/// At most two successful steps, regardless of input length.
pub fn service_options<'a>(args: &'a [String], i: usize, previous: ServiceOptions<'a>)
    -> (out: Result<ServiceOptions<'a>,&'static str>)
    ensures out == service_arguments(args@,i as nat,previous),
    decreases args.len() - i,
{
    if i >= args.len() { return Ok(previous); }
    if i + 1 == args.len() { return Err("invalid service argument"); }
    let key = args[i].as_str();
    let value = &args[i+1];
    let next = if key == "--host-root" {
        if previous.0.is_some() { return Err("invalid service argument"); }
        (Some(value),previous.1)
    } else if key == "--config" {
        if previous.1.is_some() { return Err("invalid service argument"); }
        (previous.0,Some(value))
    } else { return Err("unknown service argument"); };
    service_options(args,i+2,next)
}

pub fn service_binding<T,F:FnOnce() -> Result<bool,String>>(registered: Result<(),String>, policy: T, committed: F, same_state: bool)
    -> (out: Result<Option<T>,String>)
    requires committed.requires(()),
    ensures match registered {
        Err(e) => out == Err(e),
        Ok(()) => match out {
            Ok(Some(p)) => committed.ensures((),Ok(true)) && same_state && p == policy,
            Ok(None) => false,
            Err(e) => committed.ensures((),Err(e)) ||
                ((committed.ensures((),Ok(false)) || (committed.ensures((),Ok(true)) && !same_state))
                    && e@ == "maintenance policy differs from committed coordinator ownership"@),
        },
    },
{
    registered?;
    if !committed()? || !same_state {
        return Err("maintenance policy differs from committed coordinator ownership".to_string());
    }
    Ok(Some(policy))
}

/// Absent policy alone is insufficient: input workspaces also need a sweep.
pub fn linked_probe<P,W>(root: Result<(),(bool,String)>, policy: P, workspaces: W)
    -> (out: Result<Option<&'static str>,String>)
    where P: FnOnce() -> Result<bool,String>, W: FnOnce() -> Result<bool,String>,
    requires policy.requires(()), workspaces.requires(()),
    ensures match root {
        Err((absent,e)) => out == if absent { Ok(Some("absent")) } else { Err(e) },
        Ok(()) => match out {
            Err(e) => policy.ensures((),Err(e)) ||
                (policy.ensures((),Ok(false)) && workspaces.ensures((),Err(e))),
            Ok(None) => policy.ensures((),Ok(true)) ||
                (policy.ensures((),Ok(false)) && workspaces.ensures((),Ok(true))),
            Ok(Some(s)) => s@ == "not-adopted"@ && policy.ensures((),Ok(false)) && workspaces.ensures((),Ok(false)),
        },
    },
{
    match root {
        Err((true,_)) => return Ok(Some("absent")),
        Err((false,e)) => return Err(e),
        Ok(()) => (),
    }
    if !policy()? && !workspaces()? { return Ok(Some("not-adopted")); }
    Ok(None)
}

/// Check every field used to re-open an attachment with a failed cleanup's lock.
pub fn locked_cleanup(receipt_path: bool, schema: &str, operation: &str, status: &str,
    automatic: bool, coordinator: bool, config: bool, destination: bool, branch: bool,
    base: bool, head: bool, report_path: bool, token: bool, terminal: bool)
    -> (valid: bool)
    ensures valid == (receipt_path && schema@ == "chrono-worktree-report/v1"@ &&
        operation@ == "cleanup"@ && status@ == "failed"@ && automatic && coordinator && config &&
        destination && branch && base && head && report_path && token && terminal),
{
    receipt_path && schema == "chrono-worktree-report/v1" && operation == "cleanup"
        && status == "failed" && automatic && coordinator && config && destination
        && branch && base && head && report_path && token && terminal
}

pub fn terminal_binding<H:FnOnce() -> Result<bool,String>,R:FnOnce() -> bool>(
    handoff: bool, verify: H, receipt: R) -> (out: Result<bool,String>)
    requires verify.requires(()), receipt.requires(()),
    ensures if handoff { verify.ensures((),out) }
        else { out.is_ok() && receipt.ensures((),out->Ok_0) },
{
    if handoff { verify() } else { Ok(receipt()) }
}

pub fn retry_attachment<T,A,R,V,F>(unlocked: Result<(),String>, terminal: Option<T>,
    attempt: Option<A>, receipt: Option<R>, verify: V, retry: F)
    -> (out: Result<(),String>)
    where A: Copy, V: FnOnce(T,A,R) -> Result<bool,String>, F: FnOnce(A) -> Result<(),String>,
    requires forall|t:T,a:A,r:R| verify.requires((t,a,r)), forall|a:A| retry.requires((a,)),
    ensures match unlocked {
        Ok(()) => out == Ok(()),
        Err(e) => match (terminal,attempt,receipt) {
            (Some(t),Some(a),Some(r)) =>
                (out == Err(e) && verify.ensures((t,a,r),Ok(false))) ||
                (out.is_err() && verify.ensures((t,a,r),Err(out->Err_0))) ||
                (verify.ensures((t,a,r),Ok(true)) && retry.ensures((a,),out)),
            _ => out == Err(e),
        },
    },
{
    let Err(error) = unlocked else { return Ok(()); };
    let (Some(t),Some(a),Some(r)) = (terminal,attempt,receipt) else { return Err(error); };
    if !verify(t,a,r)? { return Err(error); }
    retry(a)
}

/// Keep the first transport error and the original receipt for slot checks.
/// Only an object can supply the inventory summary.
pub(crate) fn retention_receipt<T,S,F:FnOnce(&T) -> Option<S>>(
    reply: Result<T,String>, project: F,
) -> (out: Result<(T,S),String>)
    requires forall|t:&T| project.requires((t,)),
    ensures match reply {
        Err(e) => out == Err::<(T,S),String>(e),
        Ok(t) => match out {
            Err(e) => project.ensures((&t,),None::<S>)
                && e@ == "maintenance retention response is not an object"@,
            Ok((original,summary)) => original == t && project.ensures((&t,),Some(summary)),
        },
    },
{
    let original = reply?;
    match project(&original) {
        Some(summary) => Ok((original,summary)),
        None => Err("maintenance retention response is not an object".to_string()),
    }
}

pub fn physical_retention(root: Result<bool,(bool,String)>) -> (out: Result<bool,String>)
    ensures match root {
        Ok(true) => out == Ok(true),
        Ok(false) => out.is_err() && (out->Err_0)@ == "retention root is not a physical directory; preserve it"@,
        Err((absent,e)) => out == if absent { Ok(false) } else { Err(e) },
    },
{
    match root {
        Ok(true) => Ok(true),
        Ok(false) => Err("retention root is not a physical directory; preserve it".to_string()),
        Err((true,_)) => Ok(false),
        Err((false,e)) => Err(e),
    }
}

pub fn round_configuration<'a,T,E,F,D>(frozen:Option<&'a Vec<u8>>, parse:F, disk:D)
    -> (out:Result<T,E>)
    where F:FnOnce(&'a Vec<u8>)->Result<T,E>, D:FnOnce()->Result<T,E>,
    requires forall|bytes:&'a Vec<u8>| parse.requires((bytes,)), disk.requires(()),
    ensures match frozen {
        Some(bytes) => parse.ensures((bytes,),out),
        None => disk.ensures((),out),
    },
{
    match frozen { Some(bytes) => parse(bytes), None => disk() }
}

pub fn scoped_coordinator(scoped: bool, primary: bool) -> (out: Result<(),String>)
    ensures if scoped && !primary { out.is_err() && (out->Err_0)@ == "scoped maintenance requires a physical primary"@ }
        else { out == Ok(()) },
{
    if scoped && !primary { Err("scoped maintenance requires a physical primary".to_string()) }
    else { Ok(()) }
}

pub fn round_executor<T,L,S,A>(held: Option<L>, primary: bool, stable: S, acquire: A)
    -> (out: Result<Option<T>,String>)
    where S:FnOnce(L) -> Result<(),String>, A:FnOnce() -> Result<Option<T>,String>,
    requires forall|l:L| stable.requires((l,)), acquire.requires(()),
    ensures match held {
        None => acquire.ensures((),out),
        Some(l) => if !primary {
            out.is_err() && (out->Err_0)@ == "maintenance service must run at the physical coordinator"@
        } else { match out {
            Ok(None) => stable.ensures((l,),Ok(())),
            Err(e) => stable.ensures((l,),Err(e)),
            _ => false,
        } },
    },
{
    if let Some(l) = held {
        if !primary { return Err("maintenance service must run at the physical coordinator".to_string()); }
        stable(l)?;
        Ok(None)
    } else { acquire() }
}

pub fn round_started(held: bool, acquired: bool) -> (out: bool)
    ensures out == (held || acquired),
{
    held || acquired
}

fn local_object_store(redirected: bool) -> (out: Result<(),String>)
    ensures if redirected {
        out.is_err() && (out->Err_0)@ == "Git object directory redirection is unsupported"@
    } else { out == Ok(()) },
{
    if redirected { Err("Git object directory redirection is unsupported".to_string()) }
    else { Ok(()) }
}

/// A round holds the coordinator lease through both Git and publication.
fn daily_compaction<L,G,W>(now: u64, previous: Option<u64>, locked: L, git: G, save: W)
    -> (out: Result<&'static str,String>)
    where L: FnOnce() -> Result<bool,String>, G: FnOnce() -> Result<(),String>,
        W: FnOnce(u64) -> Result<(),String>,
    requires locked.requires(()), git.requires(()), save.requires((now,)),
    ensures if previous.is_some() && previous.unwrap() > now {
        out.is_err() && (out->Err_0)@ == "Git compaction timestamp is in the future"@
    } else if previous.is_some() && previous.unwrap() as int + 86_400_000 > now as int {
        out == Ok::<&str,String>("not-due")
    } else {
        match out {
            Ok(status) => (status@ == "busy"@ && locked.ensures((),Ok(true))) ||
                (status@ == "git-exited-zero"@ && locked.ensures((),Ok(false))
                    && git.ensures((),Ok(())) && save.ensures((now,),Ok(()))),
            Err(e) => locked.ensures((),Err(e)) || (locked.ensures((),Ok(false))
                && (git.ensures((),Err(e)) || (git.ensures((),Ok(())) && save.ensures((now,),Err(e))))),
        }
    },
{
    if let Some(last) = previous {
        if last > now { return Err("Git compaction timestamp is in the future".to_string()); }
        if now - last < 86_400_000 { return Ok("not-due"); }
    }
    if locked()? { return Ok("busy"); }
    git()?;
    save(now)?;
    Ok("git-exited-zero")
}

pub fn wake_result(sent: Result<(),String>) -> (out: (Option<String>,Result<(),String>))
    ensures match sent {
        Ok(()) => out == (None::<String>,Ok::<(),String>(())),
        Err(e) => out.0 == Some(e) && out.1.is_err() &&
            (out.1->Err_0)@ == "maintenance executor busy; activation was not accepted; existing responsibilities retained"@,
    },
{
    match sent {
        Ok(()) => (None,Ok(())),
        Err(e) => (Some(e),Err("maintenance executor busy; activation was not accepted; existing responsibilities retained".to_string())),
    }
}

pub fn maintenance_attempt<T,E:FnOnce(&String) -> T>(result: Result<(T,Option<String>),String>, failed: E)
    -> (out: (T,Option<String>))
    requires forall|e:&String| failed.requires((e,)),
    ensures match result {
        Ok(pair) => out == pair,
        Err(e) => failed.ensures((&e,),out.0) && out.1 == Some(e),
    },
{
    match result { Ok(pair) => pair, Err(e) => (failed(&e),Some(e)) }
}

pub fn preserve_failures(failures: &mut Vec<String>, outcome: Result<Vec<String>,String>)
    ensures final(failures)@ == match outcome {
        Ok(errors) => old(failures)@ + errors@,
        Err(e) => old(failures)@.push(e),
    },
{
    match outcome {
        Ok(mut errors) => failures.append(&mut errors),
        Err(e) => failures.push(e),
    }
}

pub fn maintenance_result<F:FnOnce() -> String>(count: usize, diagnostic: F) -> (out: Result<(),String>)
    requires diagnostic.requires(()),
    ensures if count == 0 { out == Ok(()) } else { out.is_err() && diagnostic.ensures((),out->Err_0) },
{
    if maintenance_complete(count) { Ok(()) } else { Err(diagnostic()) }
}

#[verifier::prophetic]
pub open spec fn enrollment_step<S,O,D,P>(state: S, i: usize, observe: O, drain: D, protect: P, next: S) -> bool
    where O:Fn(S,usize) -> S, D:Fn(S,usize) -> (S,Result<(),String>), P:Fn(S,usize,String) -> S,
{
    exists|seen:S,attempted:S,result:Result<(),String>|
        #[trigger] observe.ensures((state,i),seen) && #[trigger] drain.ensures((seen,i),(attempted,result))
        && match result {
            Ok(()) => next == attempted,
            Err(e) => protect.ensures((attempted,i,e),next),
        }
}

/// Observation grants no effect authority. Always reopen for the actual drain;
/// only a failed drain requires another current-ledger protection attempt.
pub fn drain_enrollments<S,O,D,P>(initial: S, count: usize, observe: O, drain: D, protect: P)
    -> (out: S)
    where O:Fn(S,usize) -> S, D:Fn(S,usize) -> (S,Result<(),String>), P:Fn(S,usize,String) -> S,
    requires forall|s:S,i:usize| i < count ==> observe.requires((s,i)) && drain.requires((s,i)),
        forall|s:S,i:usize,e:String| i < count ==> protect.requires((s,i,e)),
    ensures exists|states:Seq<S>| states.len() == count + 1 && states[0] == initial && states[count as int] == out &&
        forall|i:usize| i < count ==> #[trigger] enrollment_step(states[i as int],i,observe,drain,protect,states[i as int+1]),
{
    let mut state = initial;
    let mut i = 0usize;
    let ghost mut states = seq![initial];
    while i < count
        invariant i <= count, states.len() == i + 1, states[0] == initial, states[i as int] == state,
            forall|s:S,j:usize| j < count ==> observe.requires((s,j)) && drain.requires((s,j)),
            forall|s:S,j:usize,e:String| j < count ==> protect.requires((s,j,e)),
            forall|j:usize| j < i ==> #[trigger] enrollment_step(states[j as int],j,observe,drain,protect,states[j as int+1]),
        decreases count - i,
    {
        let seen = observe(state,i);
        let ghost observed = seen;
        let (attempt,result) = drain(seen,i);
        let ghost tried = attempt;
        let ghost original = result;
        assert(observe.ensures((state,i),observed));
        assert(drain.ensures((observed,i),(tried,original)));
        state = match result {
            Ok(()) => attempt,
            Err(e) => protect(attempt,i,e),
        };
        proof {
            let prev = states;
            assert(enrollment_step(prev[i as int],i,observe,drain,protect,state));
            states = states.push(state);
            assert forall|j:usize| j <= i implies
                #[trigger] enrollment_step(states[j as int],j,observe,drain,protect,states[j as int+1]) by {
                if j < i { assert(enrollment_step(prev[j as int],j,observe,drain,protect,prev[j as int+1])); }
            }
        }
        i = next_enrollment(i,count).unwrap();
    }
    state
}

pub fn linked_candidate(coordinator: bool, entries: usize) -> (out: bool)
    ensures out == (!coordinator && entries != 0),
{
    !coordinator && entries > 0
}

pub fn cleanup_disposition(busy: bool, remains_busy: bool, protected: bool)
    -> (out: (&'static str,bool,bool))
    ensures out.0@ == if busy || remains_busy { "preserved"@ } else { "failed"@ },
        out.1 == (!busy && !remains_busy), out.2 == !protected,
{
    let defer = busy || remains_busy;
    (if defer { "preserved" } else { "failed" }, !defer, !protected)
}

pub fn drain_address<S,D,R>(owner: S, restored: Result<(),String>, drain: D, retire: R)
    -> (out: Result<Vec<String>,String>)
    where D:FnOnce(S) -> Result<(S,Vec<String>),String>, R:FnOnce(S) -> Result<(),String>,
    requires drain.requires((owner,)), forall|s:S| retire.requires((s,)),
    ensures match restored {
        Err(e) => out == Err(e),
        Ok(()) => (out.is_err() && drain.ensures((owner,),Err(out->Err_0))) ||
            (exists|s:S,errors:Vec<String>,r:Result<(),String>|
                #[trigger] drain.ensures((owner,),Ok((s,errors))) && #[trigger] retire.ensures((s,),r) &&
                out == match r { Ok(()) => Ok(errors), Err(e) => Err(e) }),
    },
{
    restored?;
    let (s,errors) = drain(owner)?;
    assert(drain.ensures((owner,),Ok((s,errors))));
    let result = retire(s);
    assert(retire.ensures((s,),result));
    result?;
    Ok(errors)
}

pub fn linked_access<F: FnOnce() -> Result<&'static str,String>>(unprotected: bool, probe: F)
    -> (out: Result<Option<&'static str>,String>)
    requires !unprotected ==> probe.requires(()),
    ensures if unprotected { out == Ok(None) } else { match out {
        Ok(Some(s)) => probe.ensures((),Ok(s)),
        Err(e) => probe.ensures((),Err(e)),
        _ => false,
    } },
{
    if unprotected { return Ok(None); }
    Ok(Some(probe()?))
}

/// A terminal handoff may cover temporary outputs alone. Never reuse this
/// selection to expire reports or retire the checkout.
pub fn linked_scratch_lease<L,A>(status:&str, same:bool, cache:bool, uses:usize,
    pending:bool, handoff:bool, acquire:A) -> (out:Result<Option<L>,String>)
    where A:FnOnce()->Result<Option<L>,String>,
    requires acquire.requires(()),
    ensures if (status@ == "terminal"@ || status@ == "retained"@) &&
        same && !cache && uses == 0 && !pending && handoff {
        acquire.ensures((),out)
    } else { out == Ok(None) },
{
    if (status == "terminal" || status == "retained") && same && !cache
        && uses == 0 && !pending && handoff { acquire() }
    else { Ok(None) }
}

/// Publish the process observation before checking that its target still matches.
/// A failed process needs the same identity check as a successful process.
pub fn checked_scratch<R,V>(before:Result<(),String>, run:R, after:V)
    -> (out:Result<(),String>)
    where R:FnOnce()->Result<(),String>, V:FnOnce()->Result<(),String>,
    requires run.requires(()), after.requires(()),
    ensures if before.is_err() { out == before }
        else { (run.ensures((),out) && after.ensures((),Ok(()))) ||
            (out.is_err() && after.ensures((),out) &&
                exists|result:Result<(),String>| #[trigger] run.ensures((),result)) },
{
    before?;
    let result = run();
    assert(exists|observed:Result<(),String>| #[trigger] run.ensures((),observed));
    after()?;
    result
}

/// An ordinary observation never grants access to a checkout's report slots.
pub fn linked_slot_lease<L,A>(selected:bool, status:&str, generation:bool, handoff:bool, acquire:A)
    -> (out:Result<Option<L>,String>)
    where A:FnOnce()->Result<Option<L>,String>,
    requires acquire.requires(()),
    ensures if selected && status@ == "terminal"@ && generation && handoff {
        acquire.ensures((),out)
    } else { out == Ok(None) },
{
    if selected && status == "terminal" && generation && handoff { acquire() }
    else { Ok(None) }
}

/// Keep the same lease through the observation and receipt. A busy checkout
/// still receives its ordinary sweep, without the linked slot request.
pub fn linked_observation<L,V,F>(lease:Option<&L>, stable:V, sweep:F)
    -> (out:Result<bool,String>)
    where V:Fn(&L)->Result<(),String>, F:FnOnce(bool)->Result<bool,String>,
    requires forall|l:&L| stable.requires((l,)), forall|selected:bool| sweep.requires((selected,)),
    ensures match lease {
        None => sweep.ensures((false,),out),
        Some(l) => (out.is_err() && stable.ensures((l,),Err(out->Err_0))) ||
            (stable.ensures((l,),Ok(())) && (
                (out != Ok(false) && sweep.ensures((true,),out)) ||
                (out.is_err() && out->Err_0@ == "selected linked retention disappeared"@
                    && sweep.ensures((true,),Ok(false))))),
    },
{
    let Some(guard) = lease else { return sweep(false); };
    stable(guard)?;
    let observed = sweep(true)?;
    if !observed { return Err("selected linked retention disappeared".to_string()); }
    stable(guard)?;
    Ok(true)
}

pub fn linked_sweep<S,A,L,R>(state: S, captures: A, logs: L, retention: R)
    -> (out: (S,Result<bool,String>))
    where A:FnOnce(S) -> S, L:FnOnce(S) -> S, R:FnOnce(S) -> (S,Result<bool,String>),
    requires captures.requires((state,)), forall|s:S| logs.requires((s,)) && retention.requires((s,)),
    ensures exists|c:S,l:S| #[trigger] captures.ensures((state,),c) &&
        #[trigger] logs.ensures((c,),l) && retention.ensures((l,),out),
{
    let c = captures(state);
    let ghost saved = c;
    let l = logs(c);
    let ghost logged = l;
    let out = retention(l);
    assert(captures.ensures((state,),saved));
    assert(logs.ensures((saved,),logged));
    assert(retention.ensures((logged,),out));
    out
}

pub fn linked_result<F:FnOnce() -> Result<bool,String>>(status: &'static str, sweep: F)
    -> (out: Result<&'static str,String>)
    requires sweep.requires(()),
    ensures if status@ != "ready"@ { out == Ok(status) }
        else { match out {
            Err(e) => sweep.ensures((),Err(e)),
            Ok(s) => (s@ == "reported"@ && sweep.ensures((),Ok(true))) ||
                (s@ == "no-adopted-storage"@ && sweep.ensures((),Ok(false))),
        } },
{
    if status != "ready" { return Ok(status); }
    if sweep()? { Ok("reported") } else { Ok("no-adopted-storage") }
}

pub fn producer_receipt<P:FnOnce() -> (),E:FnOnce() -> String>(status: &str, publish: P, failure: E)
    -> (out: Result<(),String>)
    requires publish.requires(()), failure.requires(()),
    ensures publish.ensures((),()), if status@ == "cleaned"@ { out == Ok(()) }
        else { out.is_err() && failure.ensures((),out->Err_0) },
{
    publish();
    if status != "cleaned" { return Err(failure()); }
    Ok(())
}

pub fn host_maintenance<V:FnOnce() -> Result<(),String>,R:FnOnce() -> ()>(
    count: usize, stable: V, run: R) -> (out: Result<(),String>)
    requires stable.requires(()), run.requires(()),
    ensures if count == 0 { out == Ok(()) } else {
        stable.ensures((),out) && (out == Ok(()) ==> run.ensures((),()))
    },
{
    if count > 0 { stable()?; run(); }
    Ok(())
}

pub fn enrollment_paths<T,F:FnOnce(&T) -> bool>(paths: Result<T,String>, complete: bool, includes: F)
    -> (out: (Result<T,String>,bool,bool))
    requires forall|t:&T| includes.requires((t,)),
    ensures out.0 == paths, out.1 == (paths.is_ok() && complete),
        match paths { Err(_) => out.2, Ok(p) => includes.ensures((&p,),!out.2) },
{
    let add_root = match &paths { Ok(p) => !includes(p), Err(_) => true };
    let known = complete && paths.is_ok();
    (paths,known,add_root)
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::maintenance_signal::{self as signal, Policy as ServicePolicy, RoundGuard};
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
use std::os::{
    fd::{AsRawFd, FromRawFd},
    unix::net::UnixDatagram,
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary a599753b223c89cb549498f2dbc2f341dfc7d19c18fb1caa3d3bdd5449313a96 Render the request-only JSON envelope with the coordinator path and caller reason.
pub fn handoff(inputs: &PolicyInputs, reason: &str) -> Value {
    value!({"schema":"chrono-maintenance-handoff/v1","reason":reason,
        "coordinator_root":inputs.policy.coordinator_root,"responsibility":"existing-owner-state",
        "activation":"after-original-publication","accepted":false,
        "round_completion":"not-established","disposal":"not-attempted"})
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f9610348ed7a3bd328dc4743ad960237ab2c04364d4529b580c57d33a4d79191 Bind adopted policy bytes, registration and the committed Git blob to service_binding.
fn service_policy(r: &mut Runner, inputs: &PolicyInputs) -> Result<Option<ServicePolicy>, String> {
    let root = &inputs.policy.coordinator_root;
    let Some((policy, bytes)) = signal::adopted(root)? else {
        return Ok(None);
    };
    let registered = start::registered_policy(
        &start::registrations(
            r,
            root,
            &inputs.anchor_head,
            &decode::<crate::Config>(&inputs.anchor_config_bytes)?.host_config,
        )?
        .0,
        signal::POLICY_PATH,
        &inputs.policy.state_directory,
    );
    let same_state = policy.state_directory == inputs.anchor_policy.state_directory;
    service_binding(
        registered,
        policy,
        || {
            r.blob(root, &inputs.anchor_head, signal::POLICY_PATH)
                .map(|blob| blob == bytes)
        },
        same_state,
    )
}

/// Singleton is independent of enrollment metadata and is never acquired by business.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 782cc8ab10a1126d44e848fdac87f5cdd275a65c175dba1f3fef70b21ef38e9f Create the validated native directory and join its maintenance lease filename.
fn singleton_path(root: &Path, directory: &str) -> Result<PathBuf, String> {
    let directory = no_symlink_parents(root, directory.trim_end_matches('/'))?;
    fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
    Ok(directory.join("maintenance.lease"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 382a7644c40170b9374880a3ea7a0336158f2ccd3523bddddafa2286c355d7c9 Forward the explicit caller's root, trigger and optional consumer to round.
pub fn maintain(
    root: &Path,
    config_path: &str,
    trigger: &str,
    consumer: Option<&str>,
) -> Result<Value, String> {
    round(root, config_path, trigger, None, consumer, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 372217b3c928154fb26df838c58d96ab24138c24831fcfce7878fc3eb6515656 Forward the frozen scoped owner, scan and configuration bytes to round.
pub fn scoped_round(
    root: &Path,
    config_path: &str,
    config: Vec<u8>,
    owner: &scope::Owner,
    scan: &scope::Scan,
) -> Result<Value, String> {
    round(
        root,
        config_path,
        "scope",
        None,
        None,
        Some((owner, scan, config)),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3cb28f75c4036b8b88d5bfe6a2c06d5f7c01eab4fe858b21a058d73ed95c5bd0 Bind native owner checks and fresh Git admissions to round_configuration, round_executor, wake_result and recover_entries.
fn round(
    root: &Path,
    config_path: &str,
    trigger: &str,
    held: Option<&Lease>,
    consumer: Option<&str>,
    scoped: Option<(&scope::Owner, &scope::Scan, Vec<u8>)>,
) -> Result<Value, String> {
    let _internal = RoundGuard::enter();
    let (config, bytes) = round_configuration(
        scoped.as_ref().map(|(_, _, raw)| raw),
        |raw| crate::parse_configuration(raw.clone()),
        || crate::configuration(root, config_path),
    )?;
    // Keep executor ownership through the final parent publication and recovery handoff.
    let executor = std::cell::RefCell::new(None);
    start::with_report_for_consumer(
        root,
        config_path,
        config,
        &bytes,
        "maintain",
        "maintained",
        consumer,
        |r, report| {
            let inputs = PolicyInputs::load(r, root, config_path, &bytes)?
                .ok_or("automatic cleanup is not opted in")?;
            let primary = root == inputs.policy.coordinator_root;
            scoped_coordinator(scoped.is_some(), primary)?;
            let policy = service_policy(r, &inputs)?;
            report["maintenance_policy"] = value!(policy);
            let acquired = round_executor(
                held,
                primary,
                |lease| lease.stable(),
                || {
                    let lease_path = singleton_path(
                        &inputs.policy.coordinator_root,
                        &inputs.policy.state_directory,
                    )?;
                    Lease::acquire(&lease_path, None, true, true, None)
                },
            )?;
            *executor.borrow_mut() = acquired;
            Ok((inputs.policy.coordinator_root.clone(), inputs))
        },
        |r, token, report, inputs| {
            inputs.report_source(report);
            report["invoking_root"] = value!(root);
            report["maintenance_trigger"] = value!(trigger);
            if !round_started(held.is_some(), executor.borrow().is_some()) {
                // Do not claim a round or wait for the current executor.
                // Suppression applies only to actual rounds, not this external hint.
                report["round_started"] = value!(false);
                let socket = signal::adopted(&inputs.policy.coordinator_root)?
                    .ok_or("maintenance executor busy without adopted activation")?
                    .0
                    .socket_path(&inputs.policy.coordinator_root)?;
                let (failure, result) = wake_result(signal::send(&socket, b"explicit"));
                report["maintenance_request"] = match failure {
                    None => {
                        value!({"accepted":true,"status":"requested","round_completion":"not-established"})
                    }
                    Some(error) => {
                        value!({"accepted":false,"status":"wake-failed","error":error,"round_completion":"not-established"})
                    }
                };
                return result;
            }
            report["round_started"] = value!(true);
            if let Some((owner, scan, _)) = &scoped {
                owner.check(scan, root, true)?;
                // Git attachments are a precondition for this owner. Historical
                // declarations are admitted individually on every enumeration.
                let registered = r.inventory(root)?;
                crate::verified_lifecycle::recover_entries((), registered.len(), |(), i| {
                    scan.admit(root, &PathBuf::from(&registered[i]["worktree"]))
                })?;
            }
            run_round(
                r,
                token,
                report,
                &inputs,
                root,
                scoped.as_ref().map(|(owner, scan, _)| (*owner, *scan)),
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2be9e2a959e7c45ef4b050349aeee93282e927ec7961d7a50d7b93c3e6892eb4 Supply lstat, ledger, original JSON and Git attachment observations to linked_probe, retry_attachment and locked_cleanup.
fn linked_retention_status(
    r: &mut Runner,
    token: &str,
    inputs: &PolicyInputs,
    path: &Path,
    selected: bool,
    slot_lease: &mut Option<Lease>,
) -> Result<&'static str, String> {
    let exists = |relative| {
        no_symlink_parents(path, relative).and_then(|p| p.try_exists().map_err(|e| e.to_string()))
    };
    let mut adopted = false;
    let probe = linked_probe(
        fs::symlink_metadata(path)
            .map(|_| ())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        || {
            let policy = no_symlink_parents(path, crate::retention::POLICY_PATH)?;
            adopted = crate::verified_lifecycle::removal_policy(
                fs::symlink_metadata(policy)
                    .map(|_| ())
                    .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
            )?;
            Ok(adopted)
        },
        || exists(crate::check_inputs::local_pair::WORKSPACES),
    )?;
    if let Some(status) = probe {
        return Ok(status);
    }
    let mut owner = Manager::open_metadata(
        r,
        &inputs.policy.coordinator_root,
        &inputs.config_path,
        &inputs.anchor_config_bytes,
        token,
        path,
        false,
        false,
        false,
    )?
    .ok_or("cleanup policy disappeared")?;
    let Some(index) = owner.ledger.current_entry(path) else {
        return Ok("no-current-enrollment");
    };
    let head = r.oid(path, "HEAD")?;
    let entry = &owner.ledger.entries[index];
    let generation = selected
        && adopted
        && entry.terminal.as_ref().is_some_and(|terminal| {
            explicit_generation(
                entry.path == path,
                entry.cache_only,
                terminal.head == head,
                terminal.artifacts_only,
                entry.uses.len(),
                entry.report_handoff_pending(),
            )
        });
    let lease = linked_slot_lease(
        selected && adopted,
        &entry.status,
        generation,
        generation && entry.terminal_handoff()?.is_some(),
        || owner.lease(entry, true),
    )?;
    if let Some(guard) = &lease {
        guard.stable()?;
        owner.adopt_cleanup_policy(r, true)?;
        owner.stable(r)?;
    }
    let entry = &owner.ledger.entries[index];
    let check = |lock: Option<&str>| {
        if lease.is_some() {
            owner.check_entry(r, entry, &head, lock)
        } else {
            owner.check_attachment(r, entry, &head, lock)
        }
    };
    entry.retry_terminal_attachment(
        &head,
        &inputs.policy.coordinator_root,
        &inputs.config_path,
        false,
        check,
        |receipt| owner.originals().receipt(receipt),
    )?;
    if lease.is_some() {
        owner.pinned_retention(r, entry.terminal.as_ref().ok_or("missing terminal")?)?;
    }
    *slot_lease = lease;
    Ok("ready")
}

#[cfg(not(verus_keep_ghost))]
impl Entry {
    // verus-boundary b22c41d9ec90352594a62056c1ca5a84a0cbe87b89a7d5b29acd11cb70066c4e Supply the current attachment, receipt bytes and terminal facts to retry_attachment, terminal_binding and locked_cleanup.
    pub(super) fn retry_terminal_attachment(
        &self,
        head: &str,
        coordinator: &Path,
        config: &str,
        require_handoff: bool,
        mut check: impl FnMut(Option<&str>) -> Result<(), String>,
        read: impl FnOnce(&Receipt) -> Result<Vec<u8>, String>,
    ) -> Result<bool, String> {
        let attempt = self.attempts.last();
        let unlocked = check(None);
        let retry = unlocked.is_err();
        retry_attachment(
            unlocked,
            self.terminal.as_ref().filter(|t| t.head == head),
            attempt,
            attempt.and_then(|a| a.receipt.as_ref()),
            |terminal, attempt, receipt| {
                let original = crate::document::decode::<Value>(&read(receipt)?)?;
                let handoff = original.get("terminal_handoff");
                let terminal_matches = terminal_binding(
                    handoff.is_some(),
                    || Ok(self.terminal_handoff()?.as_ref() == handoff),
                    || {
                        !require_handoff
                            && self.terminal_source_matches(&original, &terminal.receipt)
                    },
                )?;
                Ok(locked_cleanup(
                    receipt.path == attempt.path,
                    original["schema"].as_str().unwrap_or_default(),
                    original["operation"].as_str().unwrap_or_default(),
                    original["status"].as_str().unwrap_or_default(),
                    original["automatic_cleanup"] == true,
                    original["source_root"] == value!(coordinator),
                    original["config_path"] == config,
                    original["destination"] == value!(self.path),
                    original["branch_ref"] == self.current_branch(),
                    original["base"] == head,
                    original["head"] == head,
                    original["report_path"] == attempt.path,
                    original["lock_reason"] == attempt.token,
                    terminal_matches,
                ))
            },
            |attempt| check(Some(&attempt.token)),
        )?;
        Ok(retry)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 146568f76afa858cb26057de9cae48d7b26ae0d0dd350952745decd2871db0d3 Adapt native diagnostics IO and per-error JSON to removal_policy and inventory_pass.
fn maintain_logs(
    r: &Runner,
    coordinator: &Path,
    root: &Path,
    inventory: &mut inventory::Report,
    failures: &mut Vec<String>,
    results: &mut Vec<Value>,
) {
    let scope = format!("runtime logs: {}", root.display());
    let expiry = (|| {
        let adopted = crate::verified_lifecycle::removal_policy(
            fs::symlink_metadata(root.join(".chrono-harness/logging.json"))
                .map(|_| ())
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )?;
        if !adopted {
            return Ok(None);
        }
        let selected = r
            .config
            .diagnostics_program
            .as_deref()
            .unwrap_or("chrono-diagnostics");
        let executable = crate::process::resolve_program(
            coordinator,
            selected,
            r.environment.get("PATH").map(String::as_str),
        )?;
        crate::log_retention::expire(
            root,
            executable
                .to_str()
                .ok_or("diagnostics program path is not UTF-8")?,
            r.config.timeout_seconds,
            r.config.output_limit_bytes,
            &r.environment,
            |command| {
                let _custody = crate::retention::forward_scope()?;
                let p = crate::process::run_process(coordinator, command, &[])?;
                Ok((p.exit_code, p.stdout_bytes, p.stderr_bytes))
            },
        )
    })();
    let result = match expiry {
        Ok(None) => return,
        Ok(Some(result)) => {
            let _ = inventory::inventory_pass(
                (inventory, failures),
                result.errors.len(),
                |(inventory, failures), i| {
                    let error = &result.errors[i];
                    inventory.error(&scope, error);
                    failures.push(format!("{scope}: {error}"));
                    (inventory, failures)
                },
            );
            value!({"source_root":root.to_str(),"log_retention":result})
        }
        Err(error) => {
            let error = error.to_string();
            inventory.error(&scope, &error);
            failures.push(format!("{scope}: {error}"));
            value!({"source_root":root.to_str(),"error":error})
        }
    };
    results.push(result);
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e7c8d13ab481726e9aec24210246aec09e2e713ab0e5b4840b7a01f9ecb27149 Bind physical_retention and removal_policy to lstat and supply the stream and JSON projection to retention_receipt.
fn maintain_retention_inventory(
    root: &Path,
    inventory: &mut inventory::Report,
    selection: Option<&scope::Retention<'_>>,
) -> Result<Option<Value>, String> {
    let present = physical_retention(
        fs::symlink_metadata(root)
            .map(|m| m.is_dir())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
    )?;
    if !present {
        inventory.retention(root, value!({"kind":"source-result","status":"absent"}));
        return Ok(None);
    }
    let root = absolute(root, false)?;
    let adopted = crate::verified_lifecycle::removal_policy(
        fs::symlink_metadata(root.join(".chrono-harness/retention.json"))
            .map(|_| ())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
    )?;
    if !adopted {
        inventory.retention(
            &root,
            value!({"kind":"source-result","status":"not-adopted"}),
        );
        return Ok(None);
    }
    let request = selection
        .map(scope::Retention::request)
        .unwrap_or_else(|| value!({"operation":"observe-maintenance"}));
    let reply = crate::retention_session::Session::open(&root)?
        .observe_maintenance(request, |row| inventory.retention(&root, row));
    let (result, summary) = retention_receipt(reply, |receipt| {
        // Rows have already been recorded. Keep quotas here and the full reply for validation.
        let mut summary = receipt.as_object()?.clone();
        summary.remove("samples");
        Some(summary)
    })?;
    inventory.retention(&root, value!({"kind":"source-result","original":summary}));
    Ok(Some(result))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4506b6ad6a74e08d7692ed3b07a83a1bcc2c3435fbd7be9b979d0965e4c5be3b Bind process_outcome to the supervised process with the registered environment, executable digest, argv, limits, retained descriptors and both compacted streams.
fn execute_maintenance(
    root: &Path,
    config: &crate::Config,
    program: &Path,
    args: Vec<String>,
    digest: &str,
) -> Result<(Value, Option<String>), String> {
    let command = crate::process::CommandSpec {
        program: program
            .to_str()
            .ok_or("maintenance executable path is not UTF-8")?
            .into(),
        args,
        env: crate::start::environment(config)?.1,
        timeout_seconds: config.timeout_seconds,
        output_limit_bytes: config.output_limit_bytes,
    };
    let _custody = crate::retention::forward_scope()?;
    let result = crate::process::run_process_observed(root, &command, &[], digest)?;
    let failure = match super::process_outcome(result.failure.as_ref(), result.exit_code) {
        super::ProcessOutcome::Succeeded => None,
        super::ProcessOutcome::Failed(error) => Some(error.clone()),
        super::ProcessOutcome::NonzeroExit => Some(format!(
            "exit {} (signal {:?})",
            result.exit_code, result.exit_signal
        )),
    };
    Ok((result.compact()?, failure))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8e3515ef0b04dfdfe587334aead7399ecf4b17ab1e95ac0ceb85a6d8a7cef6a5 Bind the literal coordinator command and target argument to execute_maintenance. No search or execution relative to the linked checkout.
pub fn run_linked_scratch(
    root: &Path,
    target: &Path,
    config: &crate::Config,
    operation: &crate::LinkedScratchMaintenance,
    digest: &str,
) -> Result<(Value, Option<String>), String> {
    let program = no_symlink_parents(root, &operation.program)?;
    let mut args = operation.args.clone();
    args.push(target.to_str().ok_or("scratch target is not UTF-8")?.into());
    execute_maintenance(root, config, &program, args, digest)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d428c582e2ce7d84f8633ce125a6253a18efe538d4f91e04cd551bd414268dd0 Bind linked_scratch_lease to current enrollment and terminal handoff, revalidate scope, checkout, policy, referenced commit and lease around the supervised process, and retain its result even on readback failure.
fn maintain_linked_scratch(
    r: &mut Runner,
    token: &str,
    inputs: &PolicyInputs,
    scan: Option<&scope::Scan>,
    path: &Path,
    config: &crate::Config,
    operation: &crate::LinkedScratchMaintenance,
    row: &mut Value,
) -> Result<(), String> {
    let root = &inputs.policy.coordinator_root;
    if let Some(scan) = scan {
        scan.admit(root, path)?;
    }
    // An empty directory has no entries for the producer to examine. This
    // observation can skip a dispatch, never authorize one.
    absolute(path, true)?;
    let directory = no_symlink_parents(path, &operation.directory)?;
    if !physical_retention(
        fs::symlink_metadata(&directory)
            .map(|m| m.is_dir())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
    )? {
        row["status"] = value!("absent");
        return Ok(());
    }
    let directory_id_before = directory_id(&directory)?;
    if fs::read_dir(&directory)
        .and_then(|mut entries| entries.next().transpose())
        .map_err(|e| e.to_string())?
        .is_none()
    {
        row["status"] = value!("empty");
        return Ok(());
    }
    let mut owner = Manager::open_metadata(
        r,
        root,
        &inputs.config_path,
        &inputs.anchor_config_bytes,
        token,
        path,
        false,
        false,
        false,
    )?
    .ok_or("cleanup policy disappeared")?;
    let Some(index) = owner.ledger.current_entry(path) else {
        row["status"] = value!("no-current-enrollment");
        return Ok(());
    };
    let entry = &owner.ledger.entries[index];
    let lease = linked_scratch_lease(
        &entry.status,
        entry.path == path && path != root,
        entry.cache_only,
        entry.uses.len(),
        entry.pending_recovery()
            || !entry.enrollment["pending_explicit_cleanup"].is_null()
            || !entry.enrollment["observed_explicit_removal"].is_null(),
        entry.terminal_handoff()?.is_some(),
        || owner.lease(entry, true),
    )?;
    let Some(lease) = lease else {
        row["status"] = value!("not-handed-off-or-busy");
        return Ok(());
    };
    lease.stable()?;
    owner.adopt_cleanup_policy(r, true)?;
    let entry = &owner.ledger.entries[index];
    let terminal = entry.terminal.as_ref().ok_or("missing terminal handoff")?;
    let verify = |r: &mut Runner| {
        if let Some(scan) = scan {
            scan.admit(root, path)?;
        }
        inputs.anchor_stable(r)?;
        owner.stable(r)?;
        owner.check_entry(r, entry, &terminal.head, None)?;
        owner.pinned_retention(r, terminal)?;
        if directory_id(&no_symlink_parents(path, &operation.directory)?)? != directory_id_before {
            return Err("scratch directory changed during maintenance".into());
        }
        lease.stable()
    };
    crate::document::relative_path(&operation.program)?;
    let digest = sha256(&r.blob(root, &inputs.anchor_head, &operation.program)?);
    row["terminal"] = value!(terminal.receipt);
    row["head"] = value!(terminal.head);
    checked_scratch(
        verify(r),
        || {
            let (process, failure) = run_linked_scratch(root, path, config, operation, &digest)?;
            row["process"] = process;
            if let Some(reason) = failure {
                row["process_error"] = value!(reason);
                return Err(reason);
            }
            Ok(())
        },
        || {
            verify(r)?;
            let program = no_symlink_parents(root, &operation.program)?;
            if crate::document::file_identity(&program)?.0 != digest {
                return Err("coordinator maintenance program changed".into());
            }
            Ok(())
        },
    )?;
    row["status"] = value!("executed");
    Ok(())
}

/// Operations use the coordinator's committed configuration and execute directly
/// with its process bounds. A failed owner cannot prevent subsequent owners.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 89d5c856a1c470809894bd336b65ba5dcf8bfc563ec4c95bcaf4c5f9e29c3e3c Supply the ordered configuration map and bounded process observations to inventory_pass and maintenance_attempt.
pub fn maintain_host_operations(
    root: &Path,
    config: &crate::Config,
    report: &mut Value,
    failures: &mut Vec<String>,
) {
    if config.maintenance_operations.is_empty() {
        return;
    }
    let (results, _, _) = inventory::inventory_pass(
        (
            serde_json::Map::new(),
            failures,
            config.maintenance_operations.iter(),
        ),
        config.maintenance_operations.len(),
        |(mut results, failures, mut iter), _| {
            let (name, operation) = iter.next().expect("fixed host operation map");
            let attempt = (|| {
                crate::document::relative_path(&operation.program)?;
                let program = root.join(&operation.program);
                let (digest, _) = crate::document::file_identity(&program)?;
                execute_maintenance(root, config, &program, operation.args.clone(), &digest)
            })();
            let (observation, failure) =
                maintenance_attempt(attempt, |error| value!({"error":error}));
            if let Some(error) = failure {
                failures.push(format!("host operation {name}: {error}"));
            }
            results.insert(name.clone(), observation);
            (results, failures, iter)
        },
    );
    report["maintenance_operations"] = Value::Object(results);
}

/// Git itself also takes this lock. A competing process can win after our
/// observation, so a clean exit alone never establishes a reduction in bytes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f042cc4d74da546b5dd07bc8623ddd6a3de0c29cc39ecaa2ebb902b8d0dae761 Bind daily_compaction to the coordinator's timestamp and Git lock. Use after_check to sequence bounded Git tasks before atomic publication.
pub fn compact_git(
    directory: &Path,
    common: &Path,
    now: u64,
    mut git: impl FnMut(&[&str]) -> Result<(), String>,
) -> Result<Value, String> {
    let path = no_symlink_parents(directory, "git-compaction.json")?;
    let metadata = policy_bytes_or_missing(
        fs::symlink_metadata(&path)
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
    )?;
    let previous = mapped_inputs(metadata, |meta| {
        if !meta.is_file() || meta.len() > 20 {
            return Err("invalid Git compaction timestamp file".into());
        }
        decode::<u64>(&fs::read(&path).map_err(|e| e.to_string())?)
    })?;
    let status = daily_compaction(
        now,
        previous,
        || {
            no_symlink_parents(common, "objects/maintenance.lock")?
                .try_exists()
                .map_err(|e| e.to_string())
        },
        || {
            // Older Git versions run multiple --task flags in reverse order.
            // A fresh store needs its first pack before the multi-pack index.
            crate::verified_lifecycle::after_check(
                git(&["maintenance", "run", "--quiet", "--task=loose-objects"]),
                || git(&["maintenance", "run", "--quiet", "--task=incremental-repack"]),
            )
        },
        |stamp| write_json(&path, &stamp, false).map(|_| ()),
    )?;
    Ok(value!({"status":status,"observed_ms":now,"previous_ms":previous}))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub(super) struct History {
    // Even a rejected request must never fall through to an ordinary drain.
    pub(super) records: BTreeMap<PathBuf, Option<HeldHistory>>,
    pub(super) issues: Vec<Value>,
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct HeldHistory {
    manager: Manager,
    lease: Option<Lease>,
    digest: String,
    archive: Option<PathBuf>,
    pub(super) paths: BTreeSet<String>,
    pub(super) row: Value,
}

#[cfg(not(verus_keep_ghost))]
impl HeldHistory {
    // verus-boundary 0846346fc14a6f998a40e4955d11756d6ede14668c4a71a8e1eca07058755ae6 Supply retained JSON text and inventory observations to cleanup_intent and cleanup_custody. Bind automatic report and original intent bytes to cleanup_path, published_cleanup_receipt and history_failure.
    fn check_failure(
        m: &Manager,
        entry: &Entry,
        attempt: &Attempt,
        retire: bool,
    ) -> Result<Value, String> {
        use crate::verified_lifecycle as policy;
        let receipt = attempt
            .receipt
            .as_ref()
            .ok_or("unsealed historical cleanup")?;
        let config: crate::Config = decode(&m.inputs.anchor_config_bytes)?;
        relative_path(&attempt.token)?;
        policy::require_match(
            policy::cleanup_path(
                &receipt.path,
                &attempt.path,
                &format!("{}{}.json", config.report_directory, attempt.token),
            ),
            "historical cleanup receipt path mismatch",
        )?;
        let bytes = m.originals().receipt(receipt)?;
        let report = json(&bytes)?;
        let root = &m.inputs.policy.coordinator_root;
        let terminal = entry
            .terminal
            .as_ref()
            .ok_or("historical cleanup lacks terminal")?;
        let handoff = entry
            .terminal_handoff()?
            .ok_or("historical cleanup lacks handoff")?;
        let identity = attempt.cleanup_receipt_identity(&report, root, &m.inputs.config_path);
        let status = report["status"].as_str().unwrap_or_default();
        let intent: Receipt =
            serde_json::from_value(report["recovery_intent"].clone()).map_err(|e| e.to_string())?;
        policy::require_match(
            intent.path == format!("{}.intent.json", receipt.path),
            "historical cleanup intent path mismatch",
        )?;
        let request = m.originals().receipt(&intent)?;
        let original = json(&request)?;
        policy::require_match(
            history_failure(
                policy::published_cleanup_receipt(
                    &identity,
                    status,
                    report.get("terminal_handoff").map(|v| v == &handoff),
                    report["terminal_receipt"] == value!(terminal.receipt),
                ),
                report["destination"] == value!(entry.path),
                report["head"] == terminal.head,
                status,
                report["worktree_removal"].as_str().unwrap_or_default(),
                policy::cleanup_intent(original["schema"].as_str(), |key| {
                    (original[key].as_str(), report[key].as_str())
                }),
            ),
            "historical cleanup failure does not bind this enrollment".to_owned(),
        )?;
        if retire {
            if let Some(owner) = crate::retention::Inventory::adopted(root)? {
                policy::cleanup_custody(
                    owner.published_original(&receipt.path, &receipt.sha256, bytes.len() as u64),
                    || owner.published_original(&intent.path, &intent.sha256, request.len() as u64),
                    "historical failure or intent is not under verified custody",
                )?;
            }
        }
        Ok(value!({"receipt":receipt,"intent":intent}))
    }

    // verus-boundary 8d537a93061f4fbffa6514542562917513497a2bf0f73ab12ebaa127514defd5 Project the ledger fields, JSON shapes and native path components for history_obligations and history_use. Supply terminal binding and the kernel lease on demand.
    fn acquire_use(m: &Manager, e: &Entry) -> Result<Lease, String> {
        let metadata = &e.attachment.metadata;
        let interrupted = &e.enrollment["interrupted_uses"];
        let history = &e.enrollment["terminal_history"];
        let pending = history_obligations(
            e.report_handoff_pending(),
            e.cache_only,
            e.policy_migrations.len(),
            e.cache_attempts.len(),
            e.main_cache_adoptions.len(),
            e.disposed_at.is_some(),
            !e.enrollment["pending_explicit_cleanup"].is_null(),
            !e.enrollment["observed_explicit_removal"].is_null(),
            !e.enrollment["age_retirement"].is_null(),
            !e.enrollment["cache_release"].is_null(),
            interrupted.is_null(),
            interrupted.as_array().map(Vec::len),
            history.is_null(),
            history.as_array().map(Vec::len),
        );
        history_use(
            e.cleanup.as_ref().map(|c| &c.stage),
            &e.status,
            e.enrollment["kind"] == "birth",
            matches!(e.adopted_birth, Some(AdoptedBirth::Established)),
            e.uses.len(),
            pending,
            metadata.parent() == Some(m.inputs.common.join("worktrees").as_path()),
            metadata.file_name().is_some(),
            metadata.components().collect::<PathBuf>().as_os_str() == metadata.as_os_str(),
            e.attempts.len(),
            e.cleanup.as_ref().and_then(|c| c.report_path.as_deref()),
            e.attempts.last().map(|attempt| attempt.path.as_str()),
            || e.terminal_handoff().map(|value| value.is_some()),
            |exclusive| m.lease(e, exclusive),
        )
    }

    // verus-boundary 7a27a0bdf5bf9c20010a53c7bd51fcf428b69727fc552cfb96448f5b90f3837f Bind existing-only metadata and enrollment leases to history_record and the guard held by hold_history. Reference only required originals without pruning.
    fn acquire(
        r: &mut Runner,
        token: &str,
        inputs: &PolicyInputs,
        h: &scope::HistoricalAbsence,
        git: &[BTreeMap<String, String>],
    ) -> Result<Self, String> {
        use crate::verified_lifecycle::require_match;
        require_match(
            inputs.policy.schema == "chrono-worktree-automatic-cleanup/v2",
            "historical observations require kernel ownership",
        )?;
        let location = no_symlink_parents(
            &inputs.policy.coordinator_root,
            inputs.policy.state_directory.trim_end_matches('/'),
        )?;
        let archive = h
            .retire_registration
            .then(|| historical_directory(&location, &h.path))
            .transpose()?;
        let replay = match &archive {
            Some(dir) => history_replay(
                !retirement::absent(&record_directory(&location, &h.path)?)?,
                !retirement::absent(dir)?,
            )?,
            None => false,
        };
        let m = Manager::open_record(
            r,
            inputs.clone(),
            token,
            &h.path,
            EnrollmentAccess::Existing,
            false,
            false,
            false,
            h.retire_registration.then_some(replay),
        )?;
        let file = no_symlink_parents(&m.record_directory, "ledger.json")?;
        let bytes = fs::read(file).map_err(|e| e.to_string())?;
        require_match(
            history_record(
                m._gate.lease.is_some(),
                sha256(&bytes) == h.ledger_sha256
                    && value!(decode::<Ledger>(&bytes)?) == value!(m.ledger),
                m.ledger.entries.len(),
                m.ledger.retired_leases.len(),
                retirement::absent(&h.path)?,
                git.iter().any(|g| Path::new(&g["worktree"]) == h.path),
            ),
            "changed, occupied or unresolved historical record",
        )?;
        let entry = m.ledger.entries.first();
        let lease = entry.map(|e| Self::acquire_use(&m, e)).transpose()?;
        let originals = m.originals();
        let paths = originals.original_paths(&m.ledger, |e| m.policy_binding(e).map(|_| ()))?;
        // Fail closed if the enrollment schema grows a dependency we cannot verify.
        require_match(
            paths.iter().eq(entry
                .into_iter()
                .flat_map(|e| e.attempts.iter().map(|a| &a.path))),
            "unverified historical originals",
        )?;
        let row = value!({"path":h.path,"record_kind":"historical-absence","ledger_sha256":h.ledger_sha256,
            "record_path":m.record_directory,"action":"preserved","physical_present":false,
            "git_registered":false,"task_completion":"unknown","worktree_removal":"not-claimed",
            "work_state":"unknown","enrollment_status":entry.map(|e|&e.status),
            "creator_agent":entry.and_then(|e|e.creator_agent.as_ref()),
            "cleanup_progress":entry.and_then(|e|e.cleanup.as_ref()),
            "cleanup_receipt":entry.and_then(|e|e.attempts.last()).and_then(|a|a.receipt.as_ref()),
            "protected_originals":paths,"attention_required":true,"next_action":"preserve-history"});
        Ok(Self {
            manager: m,
            lease,
            digest: h.ledger_sha256.clone(),
            archive,
            paths,
            row,
        })
    }

    // verus-boundary f387971ec7c95a3ad54248b958d36118ff381e6bd756a1a094dd94b4dadb2585 Supply leases, namespace, Git and original bindings under hold_history. Project staged and retired observations, checked file reads and serialized receipt bytes for history_handoff.
    fn verify(&self, git: &[BTreeMap<String, String>]) -> Result<Option<Value>, String> {
        use crate::verified_lifecycle::{replay_entries, require_match};
        let m = &self.manager;
        m._namespace.stable()?;
        m._gate.stable()?;
        if let Some(lease) = &self.lease {
            lease.stable()?;
        }
        let record = m
            .observation()
            .snapshot_at(&m.scope, m.record_directory.clone())?
            .ok_or("historical record disappeared")?;
        let bytes = fs::read(no_symlink_parents(&m.record_directory, "ledger.json")?)
            .map_err(|e| e.to_string())?;
        absolute(&m.scope, true)?;
        require_match(
            history_record(
                m._gate.lease.is_some(),
                sha256(&bytes) == self.digest && value!(record) == value!(m.ledger),
                record.entries.len(),
                record.retired_leases.len(),
                retirement::absent(&m.scope)?,
                git.iter().any(|g| Path::new(&g["worktree"]) == m.scope),
            ),
            "historical record or address changed",
        )?;
        let mut failure = Value::Null;
        if let Some(e) = m.ledger.entries.first() {
            m.check_absent_enrollment(e, git)?;
            m.validate_adopted_binding(&m.policy_binding(e)?)?;
            m.originals().birth_ready(e)?;
            failure = replay_entries(failure, e.attempts.len(), |_, i| {
                Self::check_failure(m, e, &e.attempts[i], self.archive.is_some())
            })?;
        }
        let Some(archive) = &self.archive else {
            return Ok(None);
        };
        let active = record_directory(&m.directory, &m.scope)?;
        require_match(
            historical_directory(&m.directory, &m.scope)? == *archive,
            "historical namespace changed",
        )?;
        let retired = history_replay(!retirement::absent(&active)?, !retirement::absent(archive)?)?;
        require_match(
            retired == (m.record_directory == *archive),
            "historical location changed",
        )?;
        let entry = m
            .ledger
            .entries
            .first()
            .ok_or("empty registration cannot transfer task history")?;
        let ownership = entry
            .ownership
            .as_ref()
            .ok_or("missing historical ownership")?;
        let birth = entry.enrollment["receipt"]["report_path"]
            .as_str()
            .ok_or("missing historical birth address")?;
        relative_path(birth)?;
        let mut names = retirement::names(&m.record_directory)?;
        let staged = names.remove("handoff.json");
        require_match(
            retirement_ready(
                m.ledger.entries.len(),
                self.lease.is_some(),
                ownership.generation,
                ownership.path
                    == format!(
                        "{}enrollment-{}.lease",
                        m.inputs.policy.state_directory,
                        sha256(birth.as_bytes())
                    ),
                names
                    == BTreeSet::from([
                        "ledger.json".to_string(),
                        "owner.json".to_string(),
                        "metadata.lease".to_string(),
                    ]),
            ),
            "unknown historical owner or registration members",
        )?;
        let receipt = value!({"schema":"chrono-worktree-historical-registration/v1",
            "path":m.scope,"coordinator_root":m.inputs.policy.coordinator_root,
            "root_id":directory_id(&m.inputs.policy.coordinator_root)?,"common_id":directory_id(&m.inputs.common)?,
            "directory_id":directory_id(&m.record_directory)?,"admission_id":m.ledger.admission_id,
            "ledger_sha256":self.digest, "owner_sha256":sha256(&fs::read(no_symlink_parents(&m.record_directory,"owner.json")?).map_err(|e|e.to_string())?),
            "failure":failure,"task_completion":"unknown","worktree_removal":"not-claimed"});
        history_handoff(
            staged,
            retired,
            || {
                let file = no_symlink_parents(&m.record_directory, "handoff.json")?;
                crate::ownership::identity(&file)?;
                fs::read(file).map_err(|e| e.to_string())
            },
            || serde_json::to_vec_pretty(&receipt).map_err(|e| e.to_string()),
        )?;
        Ok(Some(receipt))
    }

    // verus-boundary cbbdbdfa83bacd87f0348fe81a6c9b88a104d1d3d7971d396b9a60294a47316b Supply report and intent guards to history_custody, file bytes and no-clobber writes to prepare_history, and fresh receipt, namespace and bytes to history_recheck. Bind commit_history to the held directory, leases, Git inventory and publication readback.
    fn transfer(
        &mut self,
        r: &mut Runner,
        owner: &scope::Owner,
        scan: &scope::Scan,
        receipt: Value,
    ) -> Result<(), String> {
        use crate::verified_lifecycle::require_match;
        let archive = self
            .archive
            .clone()
            .ok_or("historical transfer not selected")?;
        let m = &self.manager;
        let root = &m.inputs.policy.coordinator_root;
        let replay = m.record_directory == archive;
        // Keep both published originals readable through the move and readback.
        // Only the existing enrollment consumer can read an expired failure.
        let _reads = if let Some(path) = receipt["failure"]["receipt"]["path"].as_str() {
            let role = m.originals().original_role()?;
            let report = crate::retention::consumer_read_guard(root, path, &role)?;
            let intent =
                crate::retention::consumer_read_guard(root, &format!("{path}.intent.json"), &role)?;
            let adopted = crate::retention::Inventory::adopted(root)?.is_some();
            Some(history_custody(report, intent, adopted)?)
        } else {
            None
        };
        let handoff = archive
            .join("handoff.json")
            .strip_prefix(root)
            .map_err(|e| e.to_string())?
            .to_owned();
        let path = no_symlink_parents(&m.record_directory, "handoff.json")?;
        let bytes = serde_json::to_vec_pretty(&receipt).map_err(|e| e.to_string())?;
        let existing = match fs::read(&path) {
            Ok(raw) => Some(raw),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => return Err(e.to_string()),
        };
        prepare_history(
            replay,
            existing,
            &bytes,
            "missing or conflicting historical handoff".to_string(),
            || write_bytes_staged(&path, &bytes, true, &m.directory),
        )?;
        // Replay already verified the published record against this phase's
        // shared Git inventory. Only a new move needs another admission.
        let checked = if replay {
            Ok(())
        } else {
            fs::create_dir_all(archive.parent().ok_or("historical namespace")?)
                .map_err(|e| e.to_string())?;
            observe_boundary("history-prepared", &m.record_directory);
            owner.check(scan, root, true)?;
            m.inputs.anchor_stable(r)?;
            let git = r.inventory(root)?;
            crate::verified_lifecycle::recover_entries((), git.len(), |(), i| {
                scan.admit(root, Path::new(&git[i]["worktree"]))
            })?;
            history_recheck(
                self.verify(&git)?.as_ref() == Some(&receipt),
                || Ok(historical_directory(&m.directory, &m.scope)? == archive),
                || {
                    fs::read(no_symlink_parents(&m.record_directory, "handoff.json")?)
                        .map_err(|e| e.to_string())
                },
                &bytes,
            )
        };
        commit_history(
            self,
            replay,
            checked,
            |held| {
                let m = &mut held.manager;
                crate::artifact_disposal::publish_entry(&m.record_directory, &archive)?;
                m.record_directory = archive.clone();
                m._gate.path = archive.join("metadata.lease");
                m._gate
                    .directory
                    .as_mut()
                    .ok_or("missing history directory lease")?
                    .follow_move(&archive)?;
                m._gate
                    .lease
                    .as_mut()
                    .ok_or("missing history metadata lease")?
                    .follow_move(&m._gate.path)?;
                observe_boundary("history-published", &archive);
                Ok(held)
            },
            |held| {
                let root = &held.manager.inputs.policy.coordinator_root;
                if !replay {
                    let now = r.inventory(root)?;
                    require_match(
                        held.verify(&now)?.as_ref() == Some(&receipt),
                        "historical transfer readback failed",
                    )?;
                }
                held.row["record_kind"] = value!("historical-retirement");
                held.row["record_path"] = value!(archive);
                held.row["action"] = value!(if replay { "already-retired" } else { "retired" });
                held.row["handoff"] = value!({"path":handoff,"sha256":sha256(&bytes)});
                held.row["next_action"] = value!("retain-task-evidence");
                Ok(())
            },
        )
    }
}

#[cfg(not(verus_keep_ghost))]
impl History {
    // verus-boundary d10fe1a570ddd6f54ca1ebab836a787adc42c116ad1b96218834196e843e3bf4 Supply inventory_pass with one Git snapshot and held record per pinned address. Publish native errors separately from independently protected records.
    fn observe(
        r: &mut Runner,
        token: &str,
        inputs: &PolicyInputs,
        owner: Option<&scope::Owner>,
    ) -> Self {
        let requested = owner
            .map(|o| o.historical_absences.as_slice())
            .unwrap_or_default();
        if requested.is_empty() {
            return Self::default();
        }
        let root = &inputs.policy.coordinator_root;
        let git = r.inventory(root);
        let (history, _) = inventory::inventory_pass(
            (Self::default(), r),
            requested.len(),
            |(mut history, r), i| {
                let h = &requested[i];
                let result = hold_history(
                    || {
                        HeldHistory::acquire(
                            r,
                            token,
                            inputs,
                            h,
                            git.as_ref().map_err(Clone::clone)?,
                        )
                    },
                    |record| {
                        record.verify(git.as_ref().map_err(Clone::clone)?)?;
                        if !record.paths.is_empty() {
                            if let Some(inventory) = crate::retention::Inventory::adopted(root)? {
                                inventory.reference_paths(
                                    &record.manager.originals().original_role()?,
                                    &record.paths.iter().cloned().collect::<Vec<_>>(),
                                )?;
                            }
                        }
                        Ok::<_, String>(())
                    },
                );
                if let Err(error) = &result {
                    history
                        .issues
                        .push(value!({"address":h.path,"ledger_sha256":h.ledger_sha256,
                    "history":"unverified","action":"preserved","error":error}));
                }
                history.records.insert(h.path.clone(), result.ok());
                (history, r)
            },
        );
        history
    }

    // verus-boundary 0d1f3814f8fc60592b539429377d59b35f9bbb12913eb30c27f96976e6edf043 Bind one fresh Git inventory to the held native leases and turn lost custody into a preserved namespace issue before further retention.
    fn recheck(
        &mut self,
        r: &mut Runner,
        root: &Path,
        transfer: Option<(&scope::Owner, &scope::Scan)>,
    ) {
        if self.records.is_empty() {
            return;
        }
        let git = r.inventory(root);
        for (path, record) in &mut self.records {
            if let Some(held) = record {
                if let Err(error) = git
                    .as_ref()
                    .map_err(Clone::clone)
                    .and_then(|rows| held.verify(rows))
                    .and_then(|receipt| match (receipt, transfer) {
                        (Some(receipt), Some((owner, scan))) => {
                            held.transfer(r, owner, scan, receipt)
                        }
                        _ => Ok(()),
                    })
                {
                    let moved = held.archive.as_ref() == Some(&held.manager.record_directory);
                    self.issues.push(value!({"address":path,"ledger_sha256":held.digest,
                        "record_path":held.manager.record_directory,"history":"unverified",
                        "action":if moved { "verify-retirement" } else { "preserved" },"error":error}));
                    *record = None;
                }
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e7abc88f7206e686840fc60f0c478878827339e4509e7e1153b8b6f0fb22c77c Bind the scope scan and namespace lease to inventory, drain_enrollments, historical transfer, separate linked and primary retention and local_object_store before the revalidated Git command.
fn run_round(
    r: &mut Runner,
    token: &str,
    report: &mut Value,
    inputs: &PolicyInputs,
    invoking_root: &Path,
    scoped: Option<(&scope::Owner, &scope::Scan)>,
) -> Result<(), String> {
    let owner = scoped.map(|(owner, _)| owner);
    let scan = scoped.map(|(_, scan)| scan);
    let root = &inputs.policy.coordinator_root;
    let exclude = maintenance_exclusions(root.clone(), invoking_root.to_path_buf());
    let directory = no_symlink_parents(root, inputs.policy.state_directory.trim_end_matches('/'))?;
    // Shared deployment custody protects executable/policy identity, never business metadata.
    let namespace = open_namespace(inputs, &directory, false, None)?;
    let mut history = History::observe(r, token, inputs, owner);
    let observe = || Observation {
        inputs,
        directory: &directory,
        scope: root,
        scan,
        history: None,
    };
    let observation = Observation {
        history: Some(&history),
        ..observe()
    };
    report["drain"] = value!([]);
    report["cleanup_failures"] = value!([]);
    report["producer_drains"] = value!([]);
    report["maintenance_scope"] = value!({"kind":"declared-enrollments"});
    let mut inventory = inventory::Report::begin(root, report)?;
    if let Err(error) = observation.observe_inventory(r, &exclude, report, true, &BTreeSet::new()) {
        inventory.error("git-inventory", error);
    }
    inventory.worktrees(&observation, r, report, "before");
    let mut failures = Vec::new();
    if let Err(error) = operation_scopes::cleanup(&directory) {
        inventory.error("operation-scopes", &error);
        failures.push(error);
    }
    let mut unprotected = Vec::new();
    let mut linked_retention_roots = BTreeSet::new();
    preserve_failures(
        &mut failures,
        retirement::resume_retired_addresses(inputs, &directory, &namespace, r, report, scan),
    );
    // Enumeration errors do not silently omit members or prevent independent producers.
    let mut namespace_complete = history.issues.is_empty();
    let observed = observation.enrollment_paths_observed(|row| {
        namespace_complete = false;
        inventory.error("enrollment-namespace", row);
    });
    let (paths, namespace_complete, add_root) =
        enrollment_paths(observed, namespace_complete, |paths| paths.contains(root));
    let mut paths = match paths {
        Ok(paths) => paths,
        Err(error) => {
            inventory.error("enrollment-namespace", &error);
            failures.push(error);
            vec![]
        }
    };
    // The committed coordinator policy declares its artifacts even before a
    // cache enrollment exists. Keep the original explicit-maintain observation.
    if add_root {
        paths.push(root.clone());
        paths.sort();
    }
    let _ = drain_enrollments(
        (
            &mut *r,
            &mut *report,
            &mut inventory,
            &mut failures,
            &mut linked_retention_roots,
            &mut unprotected,
        ),
        paths.len(),
        |(r, report, inventory, failures, linked, unprotected), i| {
            let path = &paths[i];
            // Observe adopted declarations, then DROP enrollment exclusion before footprint IO.
            let snapshot = (|| {
                let mut owner = Manager::open_metadata(
                    r,
                    root,
                    &inputs.config_path,
                    &inputs.anchor_config_bytes,
                    token,
                    path,
                    false,
                    false,
                    true,
                )?
                .ok_or("cleanup policy disappeared")?;
                // A verified enrollment is the association; an empty admission or
                // an inventory-only address cannot authorize a foreign store.
                if linked_candidate(path == root, owner.ledger.entries.len()) {
                    linked.insert(path.clone());
                }
                owner.restore_absent_policy(r)?;
                if crate::verified_lifecycle::enrolled_policy_required(owner.ledger.entries.len()) {
                    owner.adopt_cleanup_policy(r, true)?;
                }
                Ok::<_, String>(inventory::ArtifactSnapshot::from_owner(&owner))
            })();
            match snapshot {
                Ok(snapshot) => inventory.artifacts(&snapshot),
                Err(error) => {
                    inventory.error(&path.to_string_lossy(), &error);
                }
            }
            (r, report, inventory, failures, linked, unprotected)
        },
        |(r, report, inventory, failures, linked, unprotected), i| {
            let path = &paths[i];
            // Every actual effect reopens the original owner and validates current identity,
            // policy, lease, generation and source custody. Snapshots grant no permission.
            let result = (|| {
                let mut owner = Manager::open_metadata(
                    r,
                    root,
                    &inputs.config_path,
                    &inputs.anchor_config_bytes,
                    token,
                    path,
                    false,
                    false,
                    true,
                )?
                .ok_or("cleanup policy disappeared")?;
                let restored = owner.restore_absent_policy(r);
                drain_address(
                    (&mut owner, &mut *r, &mut *report),
                    restored,
                    |(owner, r, report)| {
                        observe_boundary("disposition", path);
                        let errors = owner.drain_entries(r, &exclude, report, true)?;
                        Ok(((owner, r, report), errors))
                    },
                    |(owner, r, report)| owner.retire_empty_address(r, report),
                )
            })();
            let outcome = result.map(|errors| failures.extend(errors));
            (
                (r, report, inventory, failures, linked, unprotected),
                outcome,
            )
        },
        |(r, report, inventory, failures, linked, unprotected), i, error| {
            let path = &paths[i];
            // Reopen CURRENT durable metadata under its own lease. This
            // validates identity and protects every declared original before
            // returning, without interpreting the checkout's cleanup policy.
            // A pre-drain ledger or footprint snapshot cannot establish that.
            let protection = Manager::open_metadata(
                r,
                root,
                &inputs.config_path,
                &inputs.anchor_config_bytes,
                token,
                path,
                false,
                false,
                false,
            )
            .and_then(|owner| owner.ok_or("cleanup policy disappeared".into()));
            let (status, failed, preserve) = cleanup_disposition(
                error.contains("metadata is busy"),
                error.contains("metadata remains busy"),
                protection.is_ok(),
            );
            if preserve {
                unprotected.push(path.clone());
            }
            let original_protection = match protection {
                Ok(_) => value!({"status":"protected","source":"current-enrollment-ledger"}),
                Err(protection_error) => {
                    value!({"status":"unknown","error":protection_error})
                }
            };
            report["drain"]
                .as_array_mut()
                .unwrap()
                .push(value!({"path":path,
                    "status":status,"error":error,
                    "original_protection":original_protection}));
            if failed {
                failures.push(format!("{}: {error}", path.display()));
            }
            (r, report, inventory, failures, linked, unprotected)
        },
    );
    let producers = &inputs.anchor_policy.retained_producers;
    let _ = inventory::inventory_pass(
        (&mut *report, &mut inventory, &mut failures),
        producers.len(),
        |(report, inventory, failures), i| {
            let producer = &producers[i];
            // Ordinary drain leases are released. Only pinned history stays held.
            observe_boundary("producer", root);
            producer.observe_inventory(inputs, inventory);
            let attempt = (|| {
                let (config, bytes) = crate::configuration(root, &inputs.config_path)?;
                let result = start::with_report(
                    root,
                    &inputs.config_path,
                    config,
                    &bytes,
                    "producer-cleanup",
                    "cleaned",
                    |r, _, report| {
                        report["producer_objects"] = value!([]);
                        producer.drain(inputs, r, report)
                    },
                )?;
                let path = result["report_path"]
                    .as_str()
                    .ok_or("producer drain report path")?;
                let bytes = crate::recovery::state_bytes(root, path)?;
                producer_receipt(
                    result["status"].as_str().unwrap_or_default(),
                    || {
                        report["producer_drains"].as_array_mut().unwrap().push(
                            value!({"producer":producer.id,
                "status":result["status"],"error":result["error"],
                "receipt":{"path":path,"sha256":sha256(&bytes)},
                "input":crate::recovery::retained_input(root, path, &bytes, "receipt")}),
                        );
                    },
                    || format!("producer {}: {}", producer.id, result["error"]),
                )
            })();
            if let Err(error) = attempt {
                inventory.error(&producer.id, &error);
                failures.push(error);
            }
            (report, inventory, failures)
        },
    );
    history.recheck(r, root, scoped);
    let namespace_complete = namespace_complete && history.issues.is_empty();
    let primary = owner.map(|owner| owner.retention(false));
    let (_, retention) = maintenance_retention_phase(
        (&mut inventory, &mut failures),
        namespace_complete,
        unprotected.len(),
        |(inventory, failures)| {
            let result = maintain_retention_inventory(root, inventory, primary.as_ref());
            ((inventory, failures), result)
        },
        |state, result| (state, value!(result)),
        |(inventory, failures), error| {
            inventory.error("retention", &error);
            failures.push(error.clone());
            (
                (inventory, failures),
                value!({"status":"failed","error":error}),
            )
        },
        |(inventory, failures)| {
            inventory.error(
                "retention",
                "enrollment original protection unavailable; dependent retention deferred",
            );
            (
                (inventory, failures),
                value!({"status":"preserved",
                "reason":"enrollment original protection unavailable",
                "namespace_complete":namespace_complete,"unprotected_enrollments":unprotected}),
            )
        },
    );
    report["output_retention"] = retention;
    if let Some(selection) = primary {
        if let Err(error) = selection.validate(&report["output_retention"]) {
            inventory.error("retention", &error);
            failures.push(error);
        }
    }
    let keep = inputs
        .policy
        .terminal_history
        .as_ref()
        .map_or(86_400, |h| h.keep_seconds);
    let mut captures = Vec::new();
    let expire_captures = |r: &mut Runner,
                           path: &Path,
                           failures: &mut Vec<String>,
                           captures: &mut Vec<Value>| {
        match crate::check_inputs::local_pair::expire_input_workspaces(path, keep, |name| {
            inputs.anchor_stable(r)?;
            crate::artifact_disposal::source_safe(r, path, name)
        }) {
            Ok(0) => (),
            Ok(n) => captures.push(value!({"source_root":path,"removed":n,"keep_seconds":keep})),
            Err(error) => failures.push(format!("input workspaces {}: {error}", path.display())),
        }
    };
    expire_captures(r, root, &mut failures, &mut captures);
    let mut linked_retention = Vec::new();
    let mut runtime_logs = Vec::new();
    maintain_logs(
        r,
        root,
        root,
        &mut inventory,
        &mut failures,
        &mut runtime_logs,
    );
    let count = linked_retention_roots.len();
    let coordinator_config: crate::Config = decode(&inputs.anchor_config_bytes)?;
    let mut scratch = Vec::new();
    let linked = owner
        .map(|owner| owner.retention(true))
        .filter(|s| !s.slots.is_empty());
    let _ = inventory::inventory_pass(
        (
            linked_retention_roots.into_iter(),
            &mut *r,
            &mut inventory,
            &mut failures,
            &mut captures,
            &mut runtime_logs,
            &mut linked_retention,
            &mut scratch,
        ),
        count,
        |(mut iter, r, inventory, failures, captures, runtime_logs, linked_retention, scratch),
         _| {
            let path = iter.next().expect("fixed linked roots");
            if let Some(operation) = &coordinator_config.linked_scratch_maintenance {
                let mut row =
                    value!({"path":path,"directory":operation.directory,"status":"preserved"});
                if path.as_path() != invoking_root && !unprotected.contains(&path) {
                    if let Err(error) = maintain_linked_scratch(
                        r,
                        token,
                        inputs,
                        scan,
                        &path,
                        &coordinator_config,
                        operation,
                        &mut row,
                    ) {
                        failures.push(format!("linked scratch {}: {error}", path.display()));
                        row["status"] = value!("failed");
                        row["error"] = value!(error);
                    }
                }
                scratch.push(row);
            }
            let mut slot_lease = None;
            let access = linked_access(unprotected.contains(&path), || {
                linked_retention_status(r, token, inputs, &path, linked.is_some(), &mut slot_lease)
            });
            if let Ok(None) = access {
                inventory.retention(
                    &path,
                    value!({"kind":"source-result","status":"preserved",
                "reason":"current enrollment original protection unavailable"}),
                );
                linked_retention.push(value!({"source_root":path,"status":"preserved",
                "reason":"current enrollment original protection unavailable"}));
                return (
                    iter,
                    r,
                    inventory,
                    failures,
                    captures,
                    runtime_logs,
                    linked_retention,
                    scratch,
                );
            }
            // Unknown coordinator originals do not block an independent linked store.
            let result = access.and_then(|allowed| {
                let status = allowed.expect("preserved address already returned");
                if status != "ready" {
                    inventory.retention(&path, value!({"kind":"source-result","status":status}));
                }
                linked_result(status, || {
                    let (_, result) = linked_sweep(
                        (&mut *r, &mut *inventory, &mut *failures),
                        |(r, inventory, failures)| {
                            expire_captures(r, &path, failures, captures);
                            (r, inventory, failures)
                        },
                        |(r, inventory, failures)| {
                            maintain_logs(r, root, &path, inventory, failures, runtime_logs);
                            (r, inventory, failures)
                        },
                        |(r, inventory, failures)| {
                            let result =
                                linked_observation(slot_lease.as_ref(), Lease::stable, |allowed| {
                                    let selection = linked.as_ref().filter(|_| allowed);
                                    let result =
                                        maintain_retention_inventory(&path, inventory, selection)?;
                                    if let (Some(selected), Some(receipt)) = (selection, &result) {
                                        selected.validate(receipt)?;
                                    }
                                    Ok(result.is_some())
                                });
                            ((r, inventory, failures), result)
                        },
                    );
                    result
                })
            });
            match result {
                Ok(status) => linked_retention.push(value!({"source_root":path,
                "status":status,
                "original":"see complete_inventory"})),
                Err(error) => {
                    let scope = format!("retention:{}", path.display());
                    inventory.error(&scope, &error);
                    failures.push(format!("{scope}: {error}"));
                    linked_retention
                        .push(value!({"source_root":path,"status":"failed","error":error}));
                }
            }
            (
                iter,
                r,
                inventory,
                failures,
                captures,
                runtime_logs,
                linked_retention,
                scratch,
            )
        },
    );
    report["linked_output_retention"] = value!(linked_retention);
    report["input_workspace_retention"] = value!(captures);
    report["runtime_logs"] = value!(runtime_logs);
    if namespace_complete
        && !history.records.is_empty()
        && !root
            .join(crate::retention::POLICY_PATH)
            .try_exists()
            .unwrap_or(false)
    {
        history.recheck(r, root, None);
    }
    if standalone_expiry_ready(
        Some(&r.config.schema),
        failures.len(),
        namespace_complete && history.issues.is_empty(),
    ) {
        let observation = Observation {
            history: Some(&history),
            ..observe()
        };
        match standalone_expiry::expire(r, token, inputs, &observation, report) {
            Ok(Some(result)) => report["standalone_report_retention"] = result,
            Ok(None) => (),
            Err(error) => failures.push(format!("standalone report retention: {error}")),
        }
    }
    if coordinator_config.linked_scratch_maintenance.is_some() {
        report["linked_scratch_maintenance"] = Value::Array(scratch);
    }
    if let Err(error) = host_maintenance(
        coordinator_config.maintenance_operations.len(),
        || inputs.anchor_stable(r),
        || maintain_host_operations(root, &coordinator_config, report, &mut failures),
    ) {
        failures.push(format!("host maintenance configuration: {error}"));
    }
    let compaction = inventory::timestamp().and_then(|now| {
        compact_git(&directory, &inputs.common, now, |args| {
            local_object_store(r.environment.contains_key("GIT_OBJECT_DIRECTORY"))?;
            no_symlink_parents(&inputs.common, "objects/pack")?;
            if let Some((owner, scan)) = scoped {
                owner.check(scan, root, true)?;
            }
            inputs.anchor_stable(r)?;
            r.git(root, args).map(|_| ())
        })
    });
    report["git_compaction"] = match compaction {
        Ok(result) => result,
        Err(error) => {
            failures.push(format!("Git compaction: {error}"));
            value!({"status":"failed","error":error})
        }
    };
    history.recheck(r, root, None);
    let observation = Observation {
        history: Some(&history),
        ..observe()
    };
    inventory.worktrees(&observation, r, report, "after");
    if let Err(error) = inventory.finish(report) {
        failures.push(error);
    }
    report["cleanup_failures"] = value!(failures);
    report["owned_work_joined"] = value!(true); // All work above is synchronous; no children are detached.
    maintenance_result(failures.len(), || {
        format!("maintenance incomplete: {}", failures.join("; "))
    })
}

#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 92e37ffb10bb2e403fb022a33cb548f9c27578b2eab360cb8264c67e5e589461 Bind launchd allocation and raw descriptor ownership or LISTEN environment to launch_descriptors and inherited_socket.
fn activated_socket() -> Result<UnixDatagram, String> {
    #[cfg(target_os = "macos")]
    {
        unsafe extern "C" {
            fn launch_activate_socket(
                name: *const libc::c_char,
                fds: *mut *mut libc::c_int,
                count: *mut libc::size_t,
            ) -> libc::c_int;
        }
        let mut fds = std::ptr::null_mut();
        let mut count = 0;
        let result =
            unsafe { launch_activate_socket(c"Maintenance".as_ptr(), &mut fds, &mut count) };
        let selection = launch_descriptors(result, !fds.is_null(), count);
        if let Err(error) = selection {
            if result != 0 {
                return Err(format!("{error}: {result}"));
            }
            if !fds.is_null() {
                let descriptors = unsafe { std::slice::from_raw_parts(fds, count) };
                inventory::inventory_pass((), count, |(), i| unsafe {
                    libc::close(descriptors[i]);
                });
                unsafe {
                    libc::free(fds.cast());
                }
            }
            return Err(error.into());
        }
        let fd = unsafe { *fds };
        unsafe {
            libc::free(fds.cast());
        }
        let socket = unsafe { UnixDatagram::from_raw_fd(fd) };
        return Ok(socket);
    }
    #[cfg(not(target_os = "macos"))]
    {
        let fd = inherited_socket(
            std::env::var("LISTEN_PID")
                .ok()
                .and_then(|v| v.parse().ok()),
            std::process::id(),
            std::env::var("LISTEN_FDS").ok().as_deref(),
        )?;
        Ok(unsafe { UnixDatagram::from_raw_fd(fd) })
    }
}

/// Narrow, injectable service loop used by the Rust socket boundary expectations.
/// The supplied round must join its work; this function owns no detached tasks.
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 30051a4f9df1c75fa02ab6b1747740413a98fbcddcb06f8d4e48d02087e84725 Adapt Unix socket flags and the synchronous round callback to secure_socket and service_queue.
pub fn serve(
    socket: &UnixDatagram,
    mut execute: impl FnMut() -> Result<(), String>,
) -> Result<(), String> {
    socket.set_nonblocking(true).map_err(|e| e.to_string())?;
    let descriptor = socket.as_raw_fd();
    let flags = unsafe { libc::fcntl(descriptor, libc::F_GETFD) };
    secure_socket(
        flags,
        || unsafe { libc::fcntl(descriptor, libc::F_SETFD, flags | libc::FD_CLOEXEC) },
        || std::io::Error::last_os_error().to_string(),
    )?;
    service_queue(
        &mut SocketQueue {
            socket,
            execute: &mut execute,
        },
        false,
    )
    .map(|_| ())
}

#[cfg(all(unix, not(verus_keep_ghost)))]
struct SocketQueue<'a> {
    socket: &'a UnixDatagram,
    execute: &'a mut dyn FnMut() -> Result<(), String>,
}

#[cfg(all(unix, not(verus_keep_ghost)))]
impl QueueIo for SocketQueue<'_> {
    // verus-boundary 717fa2866bfc98393c363c28cf83d3cef5b3e5244d51141a8c2b39b152a68a6e Use read_socket, peek_result and socket_failure with the native descriptor and errno. Finite input is an external assumption.
    fn read_hint(&mut self, peek: bool) -> Hint {
        let result = read_socket(
            peek,
            || {
                let mut byte = 0u8;
                let count = unsafe {
                    libc::recv(
                        self.socket.as_raw_fd(),
                        (&mut byte as *mut u8).cast(),
                        1,
                        libc::MSG_PEEK | libc::MSG_DONTWAIT,
                    )
                };
                peek_result(count, std::io::Error::last_os_error)
            },
            || self.socket.recv(&mut [0u8; 64]).map(|_| ()),
        );
        match result {
            Ok(()) => Hint::Received,
            Err(error) => socket_failure(
                error.kind() == std::io::ErrorKind::WouldBlock,
                error.kind() == std::io::ErrorKind::Interrupted,
                || error.to_string(),
            ),
        }
    }
    // verus-boundary 7defcf389e537da48ff4d583607d1b91d84d2deeaad676a13ba8079d5f17f1fa Invoke the synchronous native owner once and return its original result.
    fn execute_round(&mut self, _batch: usize) -> Result<(), String> {
        (self.execute)()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d0c77e2a2b2381204e9ceac6e44a4a3c3337621bc29dc2dbe69756b4ba30c01d Resolve default paths and canonicalize service_options output before OS activation.
pub(crate) fn dispatch(args: &[String]) -> Result<Value, String> {
    let (root, config) = service_options(args, 1, (None, None))?;
    let root = root.map_or(Path::new("."), |p| Path::new(p));
    let config_path = config.map_or(".chrono-harness/worktree.json", String::as_str);
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        run_service(
            &root,
            &config_path,
            cfg!(target_os = "macos"),
            activated_socket,
        )
    }
    #[cfg(not(unix))]
    {
        Err("maintenance service requires Unix socket activation".into())
    }
}

/// Inspect the OS-owned queue without taking a hint away from a competing
/// executor or a replacement process. Only a real event may wait for the lease.
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary e360e0c43e77288ea3fce13bfcfcdad2b93600b2f1022efac18336be8902fac9 Bind non-consuming OS observation to the peek mode of service_queue.
fn event_pending(socket: &UnixDatagram) -> Result<bool, String> {
    service_queue(
        &mut SocketQueue {
            socket,
            execute: &mut || unreachable!("peek cannot execute a round"),
        },
        true,
    )
}

#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 746762f1ea91af04a7e212537021ca4d7c099b57c894a74585e625907420f194 Bind adopted socket policy, activation and lease request to queued_service.
fn run_service(
    root: &Path,
    config_path: &str,
    named_activation: bool,
    activate: impl FnOnce() -> Result<UnixDatagram, String>,
) -> Result<Value, String> {
    let (policy, _) = signal::adopted(&root)?.ok_or("maintenance service policy is not adopted")?;
    queued_service(
        activate(),
        |socket| validate_activation(socket, &policy.socket_path(root)?, named_activation),
        event_pending,
        |socket| run_queued_events(root, config_path, &policy, socket),
    )?;
    Ok(value!({"status":"maintenance-queue-empty","owned_work_joined":true}))
}

#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary da53b2fe173e5caf539c2f811573300b92e42f8181e50ea651d16f5d051749b9 Hold machine and executor leases through serve and emit each original path via round_reference.
fn run_queued_events(
    root: &Path,
    config_path: &str,
    policy: &ServicePolicy,
    socket: &UnixDatagram,
) -> Result<(), String> {
    // Only the activated worker waits. Leave hints queued while an explicit
    // round owns the lease, including if this process is interrupted waiting.
    let _machine = crate::ownership::DirectoryLease::machine_cleanup()?;
    let path = singleton_path(root, &policy.state_directory)?;
    observe_boundary("service-before-lease", &path);
    let executor = Lease::exclusive_blocking(&path)?;
    serve(socket, || {
        let report = round(root, config_path, "event", Some(&executor), None, None)?;
        // Each round already has its own retained original. Do not accumulate reports.
        let emitted =
            serde_json::to_string(&value!({"schema":"chrono-maintenance-round-reference/v1",
            "source_root":root,"report_path":report["report_path"],"status":report["status"],
            "trigger":"event"}))
            .map(|line| eprintln!("{line}"))
            .map_err(|e| e.to_string());
        round_reference(
            emitted,
            report["status"].as_str().unwrap_or_default(),
            || {
                format!(
                    "maintenance round {} failed: {}",
                    report["report_path"], report["error"]
                )
            },
        )
    })
}

/// launchd may forward a named socket from a private address. Its returned
/// descriptor is selected by the job's Maintenance entry, not getsockname text.
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 17b0cc0ea90772fd683b853336ed126c524b6ac1106c851e9c4ca6d45694d95f Supply native socket options, address, lstat and effective UID to validate_activation_sequence.
pub fn validate_activation(
    socket: &UnixDatagram,
    expected: &Path,
    named_activation: bool,
) -> Result<(), String> {
    use std::os::unix::fs::{FileTypeExt, MetadataExt};
    let (_, result) = validate_activation_sequence(
        (),
        named_activation,
        libc::SOCK_DGRAM,
        |()| {
            let mut kind: libc::c_int = 0;
            let mut length = std::mem::size_of_val(&kind) as libc::socklen_t;
            let status = unsafe {
                libc::getsockopt(
                    socket.as_raw_fd(),
                    libc::SOL_SOCKET,
                    libc::SO_TYPE,
                    (&mut kind as *mut libc::c_int).cast(),
                    &mut length,
                )
            };
            ((), (status, kind))
        },
        |()| ((), std::io::Error::last_os_error().to_string()),
        |()| ((), socket.local_addr().map_err(|error| error.to_string())),
        |()| {
            (
                (),
                fs::symlink_metadata(expected)
                    .map(|metadata| (metadata.file_type().is_socket(), metadata.uid()))
                    .map_err(|error| error.to_string()),
            )
        },
        |()| ((), unsafe { libc::geteuid() }),
        |(), address: &std::os::unix::net::SocketAddr| {
            ((), address.as_pathname() == Some(expected))
        },
        |(), address: std::os::unix::net::SocketAddr| {
            (
                (),
                format!(
                    "OS activation socket differs from adopted coordinator: {address:?}; expected {}",
                    expected.display()
                ),
            )
        },
    );
    result
}

/// Rust OS-provider mock exercises the production singleton and round path.
#[cfg(all(unix, feature = "producer-birth-test"))]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1f0715b616d32def34a845ebd3155f9a11d8221c51f3d8fd6b0d58d3f42e9baa Canonicalize the test root and supply the test provider's Unix socket.
pub fn run_with_socket(
    root: &Path,
    config_path: &str,
    socket: UnixDatagram,
) -> Result<Value, String> {
    let root = fs::canonicalize(root).map_err(|error| error.to_string())?;
    run_service(&root, config_path, false, || Ok(socket))
}

#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
::std::thread_local! {
    static BOUNDARY: std::cell::RefCell<Option<Box<dyn FnMut(&str, &Path)>>> = const { std::cell::RefCell::new(None) };
}
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
// verus-boundary b84fcc941943ac4763c87060a7a8a3f2dc5280421da7742fbc5741c511d3eac3 Install the feature-gated thread-local test probe for the lifetime of its reset guard.
pub fn with_observer<T>(observer: impl FnMut(&str, &Path) + 'static, run: impl FnOnce() -> T) -> T {
    struct Reset;
    impl Drop for Reset {
        // verus-boundary 4c1ddbc38deac72eda18877d6400d93ff1f728e50a5994a0a2b926992b8f9bf3 Remove the feature-gated thread-local probe during native unwinding.
        fn drop(&mut self) {
            BOUNDARY.with(|slot| {
                slot.borrow_mut().take();
            });
        }
    }
    BOUNDARY.with(|slot| {
        assert!(slot.borrow().is_none());
        *slot.borrow_mut() = Some(Box::new(observer));
    });
    let _reset = Reset;
    run()
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a5089151364a2e3b9adac9868c6149aca045e090ef337e03d31c91e8b2826f42 Notify the feature-gated native observer at the real IO boundary.
pub(super) fn observe_boundary(kind: &str, path: &Path) {
    #[cfg(feature = "producer-birth-test")]
    BOUNDARY.with(|slot| {
        if let Some(observer) = slot.borrow_mut().as_mut() {
            observer(kind, path);
        }
    });
    #[cfg(not(feature = "producer-birth-test"))]
    let _ = (kind, path);
}
