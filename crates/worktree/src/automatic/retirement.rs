//! Retire only identity-bound capabilities and declared empty enrollment metadata.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::{facts, recorded_identity};
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::verified_attention::agent_pending as recorded_identity;

verus! {
pub fn retire_history(disposed: bool, consumers_released: bool,
    confirmed_at: Option<u64>, observed: u64, keep_seconds: u64, over_limit: bool) -> (retire: bool)
    ensures retire <==> (disposed && consumers_released
        && confirmed_at.is_some()
        && confirmed_at.unwrap() <= observed
        && (over_limit || observed - confirmed_at.unwrap() >= keep_seconds)),
{
    match confirmed_at {
        Some(confirmed) => disposed && consumers_released
            && confirmed <= observed && (over_limit || observed - confirmed >= keep_seconds),
        None => false,
    }
}

pub open spec fn original_due(published: int, now: int, keep: int, referenced: bool) -> bool {
    !referenced && published + keep <= now
}
/// Default output time window. This comparison cannot overflow for any u64 timestamp.
pub fn expired_original(published: u64, now: u64, keep: u64, referenced: bool) -> (due: bool)
    ensures due == original_due(published as int, now as int, keep as int, referenced),
{
    !referenced && published <= now && now - published >= keep
}

/// The first successful round after the later of expiration and last reference
/// is eligible. A host-supplied upper bound on the next round bounds the delay.
pub proof fn first_eligible_round(published: nat, keep: nat, released: nat,
    horizon: nat, round_delay: nat, maximum_gap: nat)
    requires horizon == if published+keep>=released {published+keep} else {released},
        round_delay<=maximum_gap,
    ensures original_due(published as int,(horizon+round_delay) as int,keep as int,false),
        horizon+round_delay <= horizon+maximum_gap,
        horizon+round_delay >= released,
{}

pub fn retire_cache_history(completed: bool, generation: u64, current_generation: u64,
    current_main_cache_settled: bool, consumers_released: bool, confirmed_at: Option<u64>,
    observed: u64, keep_seconds: u64, over_limit: bool) -> (retire: bool)
    ensures retire <==> (completed && (generation < current_generation
        || (generation == current_generation && current_main_cache_settled)) && consumers_released
        && confirmed_at.is_some() && confirmed_at.unwrap() <= observed
        && (over_limit || observed - confirmed_at.unwrap() >= keep_seconds)),
{
    let settled = generation < current_generation
        || (generation == current_generation && current_main_cache_settled);
    retire_history(completed && settled, consumers_released,
        confirmed_at, observed, keep_seconds, over_limit)
}

pub fn retired_creator(creator: Option<(&str, &str)>) -> (out: Result<(),String>)
    ensures if recorded_identity::recorded_agent_valid(creator) == Some(false) {
        out.is_err() && (out->Err_0)@ == "invalid retired capability creator identity"@
    } else { out == Ok(()) },
{
    if recorded_identity::validate_recorded_agent(creator) == Some(false) {
        return Err("invalid retired capability creator identity".to_string());
    }
    Ok(())
}

/// Retired capability suffixes use digest syntax, including all-zero digests.
pub fn retired_suffix(bytes: &[u8], pending: bool) -> (valid: bool)
    ensures valid == (!pending && bytes.len() == 64 &&
        forall|i:int| 0 <= i < bytes.len() ==> facts::lowercase_hex(#[trigger] bytes@[i])),
{
    if pending || bytes.len() != 64 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes.len() == 64, !pending,
            forall|j:int| 0 <= j < i ==> facts::lowercase_hex(#[trigger] bytes@[j]),
        decreases bytes.len()-i,
    {
        if !facts::is_lowercase_hex(bytes[i]) { return false; }
        i += 1;
    }
    true
}

pub fn member_read<R,I>(before: String, read: R, identity: I) -> (out: Result<(String,Vec<u8>),String>)
    where R:FnOnce() -> Result<Vec<u8>,String>, I:FnOnce() -> Result<String,String>,
    requires read.requires(()), identity.requires(()),
    ensures match out {
        Ok((id,bytes)) => id == before && read.ensures((),Ok(bytes)) &&
            exists|after:String| #[trigger] identity.ensures((),Ok(after)) && after@ == before@,
        Err(e) => read.ensures((),Err(e)) ||
            ((exists|bytes:Vec<u8>| #[trigger] read.ensures((),Ok(bytes))) &&
                (identity.ensures((),Err(e)) || (e@ == "enrollment retirement member changed"@ &&
                    exists|after:String| #[trigger] identity.ensures((),Ok(after)) && after@ != before@))),
    },
{
    let bytes = read()?;
    let after = identity()?;
    if after != before { return Err("enrollment retirement member changed".to_string()); }
    Ok((before,bytes))
}

/// Skip only an absent member. A changed length prevents the content read.
pub fn checked_member<L,R,E>(missing: Result<bool,String>, expected: u64, length: L, read: R, error: E)
    -> (out: Result<bool,String>)
    where L:FnOnce() -> Result<u64,String>, R:FnOnce() -> Result<(bool,bool,u64),String>, E:FnOnce(bool) -> String,
    requires length.requires(()), read.requires(()), forall|early:bool| error.requires((early,)),
    ensures match missing {
        Err(e) => out == Err(e),
        Ok(true) => out == Ok(false),
        Ok(false) => match out {
            Ok(present) => present && length.ensures((),Ok(expected)) && read.ensures((),Ok((true,true,expected))),
            Err(e) => length.ensures((),Err(e)) ||
                ((exists|n:u64| #[trigger] length.ensures((),Ok(n)) && n != expected) && error.ensures((true,),e)) ||
                (length.ensures((),Ok(expected)) && (read.ensures((),Err(e)) ||
                    (error.ensures((false,),e) && exists|v:(bool,bool,u64)| #[trigger] read.ensures((),Ok(v)) &&
                        (!v.0 || !v.1 || v.2 != expected)))),
        },
    },
{
    if missing? { return Ok(false); }
    if length()? != expected { return Err(error(true)); }
    let v = read()?;
    if !v.0 || !v.1 || v.2 != expected { return Err(error(false)); }
    Ok(true)
}

pub fn retirement_candidate<M:FnOnce() -> Result<bool,String>>(gate: bool, entries: usize,
    leases: usize, coordinator: bool, missing: M) -> (out: Result<bool,String>)
    requires missing.requires(()),
    ensures if gate && entries == 0 && leases == 0 && !coordinator {
        missing.ensures((),out)
    } else { out == Ok(false) },
{
    if !gate || entries != 0 || leases != 0 || coordinator { return Ok(false); }
    missing()
}

pub fn registered_address<F:Fn(usize) -> bool>(count: usize, matches: F) -> (found: bool)
    requires forall|i:usize| i < count ==> matches.requires((i,)),
    ensures if found {
        exists|i:usize| i < count && matches.ensures((i,),true) &&
            (forall|j:usize| j < i ==> matches.ensures((j,),false))
    } else { forall|i:usize| i < count ==> matches.ensures((i,),false) },
{
    let mut i = 0;
    while i < count
        invariant i <= count,
            forall|j:usize| j < count ==> matches.requires((j,)),
            forall|j:usize| j < i ==> matches.ensures((j,),false),
        decreases count - i,
    {
        if matches(i) { return true; }
        i += 1;
    }
    false
}

pub fn retirement_owner<D:FnOnce() -> Result<bool,String>,I:FnOnce() -> Result<bool,String>>(
    schema: &str, coordinator: bool, common: bool, directory: D, primary: bool, identity: I,
    members: usize, ledger: &str, owner: &str, lease: &str, admission: bool)
    -> (out: Result<bool,String>)
    requires directory.requires(()), identity.requires(()),
    ensures if schema@ != "chrono-worktree-address-retirement/v1"@ || !coordinator || !common {
        out == Ok(false)
    } else { match out {
        Err(e) => directory.ensures((),Err(e)) ||
            (directory.ensures((),Ok(true)) && !primary && identity.ensures((),Err(e))),
        Ok(valid) => (directory.ensures((),Ok(false)) && !valid) ||
            (directory.ensures((),Ok(true)) &&
                if primary { !valid } else {
                    exists|same:bool| #[trigger] identity.ensures((),Ok(same)) &&
                        valid == (same && members == 3 && ledger@ == "ledger.json"@ && owner@ == "owner.json"@
                            && lease@ == "metadata.lease"@ && admission)
                }),
    } },
{
    if schema != "chrono-worktree-address-retirement/v1" || !coordinator || !common ||
        !directory()? || primary { return Ok(false); }
    let same = identity()?;
    Ok(same && members == 3 && ledger == "ledger.json" && owner == "owner.json" &&
        lease == "metadata.lease" && admission)
}

pub fn address_vacant<F:FnOnce() -> Result<bool,String>>(missing: Result<bool,String>, registered: F)
    -> (out: Result<(),String>)
    requires registered.requires(()),
    ensures match missing {
        Err(e) => out == Err(e),
        Ok(absent) => match out {
            Ok(()) => absent && registered.ensures((),Ok(false)),
            Err(e) => (absent && registered.ensures((),Err(e))) ||
                ((!absent || registered.ensures((),Ok(true))) &&
                    e@ == "retiring enrollment address is present or Git registered"@),
        },
    },
{
    if !missing? || registered()? {
        return Err("retiring enrollment address is present or Git registered".to_string());
    }
    Ok(())
}

pub fn retirement_admission<T,H,M,A,S>(held: Option<bool>, validate: H, missing: M, acquire: A, stable: S)
    -> (out: Result<Option<T>,String>)
    where H:FnOnce() -> Result<(),String>, M:FnOnce() -> Result<bool,String>,
        A:FnOnce() -> Result<Option<T>,String>, S:FnOnce(&T) -> Result<(),String>,
    requires validate.requires(()), missing.requires(()), acquire.requires(()),
        forall|t:&T| stable.requires((t,)),
    ensures match held {
        Some(false) => out.is_err() && (out->Err_0)@ == "retirement admission changed"@,
        Some(true) => match out {
            Ok(None) => validate.ensures((),Ok(())), Err(e) => validate.ensures((),Err(e)), _ => false,
        },
        None => match out {
            Ok(None) => missing.ensures((),Ok(true)),
            Ok(Some(t)) => missing.ensures((),Ok(false)) && acquire.ensures((),Ok(Some(t))) && stable.ensures((&t,),Ok(())),
            Err(e) => missing.ensures((),Err(e)) || (missing.ensures((),Ok(false)) && (
                acquire.ensures((),Err(e)) ||
                (acquire.ensures((),Ok(None)) && e@ == "retiring enrollment still has live metadata consumers"@) ||
                (exists|t:T| #[trigger] acquire.ensures((),Ok(Some(t))) && stable.ensures((&t,),Err(e))))),
        },
    },
{
    if let Some(same) = held {
        if !same { return Err("retirement admission changed".to_string()); }
        validate()?;
        return Ok(None);
    }
    if missing()? { return Ok(None); }
    let Some(lease) = acquire()? else {
        return Err("retiring enrollment still has live metadata consumers".to_string());
    };
    stable(&lease)?;
    Ok(Some(lease))
}

pub fn stable_retirement<G:FnOnce() -> Result<(),String>,R:FnOnce() -> Result<bool,String>>(
    namespace: Result<(),String>, gate: G, unchanged: R) -> (out: Result<(),String>)
    requires gate.requires(()), unchanged.requires(()),
    ensures match namespace {
        Err(e) => out == Err(e),
        Ok(()) => match out {
            Ok(()) => gate.ensures((),Ok(())) && unchanged.ensures((),Ok(true)),
            Err(e) => gate.ensures((),Err(e)) || (gate.ensures((),Ok(())) &&
                (unchanged.ensures((),Err(e)) || (unchanged.ensures((),Ok(false)) &&
                    e@ == "enrollment retirement declaration changed"@))),
        },
    },
{
    namespace?;
    gate()?;
    if !unchanged()? { return Err("enrollment retirement declaration changed".to_string()); }
    Ok(())
}

pub fn member_effect<H:FnOnce() -> Result<(),String>,C:FnOnce() -> Result<bool,String>>(
    stable: Result<(),String>, held: bool, validate: H, present: C) -> (out: Result<(),String>)
    requires validate.requires(()), present.requires(()),
    ensures match stable {
        Err(e) => out == Err(e),
        Ok(()) => (held && out.is_err() && validate.ensures((),out)) ||
            ((!held || validate.ensures((),Ok(()))) && match out {
                Ok(()) => present.ensures((),Ok(true)),
                Err(e) => present.ensures((),Err(e)) ||
                    (present.ensures((),Ok(false)) && e@ == "retirement member disappeared"@),
            }),
    },
{
    stable?;
    if held { validate()?; }
    if !present()? { return Err("retirement member disappeared".to_string()); }
    Ok(())
}

#[verifier::prophetic]
pub open spec fn member_prefix<C:Fn(usize) -> Result<bool,String>>(check: C, n: usize) -> bool {
    forall|i:usize| i < n ==> check.ensures((i,),Ok(true)) || check.ensures((i,),Ok(false))
}

#[verifier::prophetic]
pub open spec fn removed_prefix<C:Fn(usize) -> Result<bool,String>,D:Fn(usize) -> Result<(),String>>(
    check: C, dispose: D, n: usize) -> bool {
    forall|i:usize| i < n ==> check.ensures((i,),Ok(false)) ||
        (check.ensures((i,),Ok(true)) && dispose.ensures((i,),Ok(())))
}

/// Preflight the complete declaration before the first effect. A fresh
/// absence on the second pass is a completed step of an interrupted removal.
pub fn retire_members<C,D>(count: usize, check: C, dispose: D) -> (out: Result<(),String>)
    where C:Fn(usize) -> Result<bool,String>, D:Fn(usize) -> Result<(),String>,
    requires forall|i:usize| i < count ==> check.requires((i,)) && dispose.requires((i,)),
    ensures match out {
        Ok(()) => member_prefix(check,count) && removed_prefix(check,dispose,count),
        Err(e) => (exists|i:usize| i < count &&
            #[trigger] member_prefix(check,i) && check.ensures((i,),Err(e))) ||
            (member_prefix(check,count) && exists|i:usize| i < count && #[trigger] removed_prefix(check,dispose,i) &&
                (check.ensures((i,),Err(e)) || (check.ensures((i,),Ok(true)) && dispose.ensures((i,),Err(e))))),
    },
{
    let mut i = 0;
    while i < count
        invariant i <= count, member_prefix(check,i),
            forall|j:usize| j < count ==> check.requires((j,)) && dispose.requires((j,)),
        decreases count - i,
    {
        let _present = check(i)?;
        assert(check.ensures((i,),Ok(_present)));
        i += 1;
    }
    i = 0;
    while i < count
        invariant i <= count, member_prefix(check,count), removed_prefix(check,dispose,i),
            forall|j:usize| j < count ==> check.requires((j,)) && dispose.requires((j,)),
        decreases count - i,
    {
        if check(i)? { dispose(i)?; }
        i += 1;
    }
    Ok(())
}

/// Do not remove the declaration until it is the sole remaining name.
pub fn finish_address<D,R,A>(only_declaration: bool, declaration: D, directory: R, missing: A)
    -> (out: Result<(),String>)
    where D:FnOnce() -> Result<(),String>, R:FnOnce() -> Result<(),String>, A:FnOnce() -> Result<bool,String>,
    requires declaration.requires(()), directory.requires(()), missing.requires(()),
    ensures if !only_declaration { out.is_err() && (out->Err_0)@ == "retiring enrollment acquired an unknown member"@ }
        else { match out {
            Ok(()) => declaration.ensures((),Ok(())) && directory.ensures((),Ok(())) && missing.ensures((),Ok(true)),
            Err(e) => declaration.ensures((),Err(e)) ||
                (declaration.ensures((),Ok(())) && (directory.ensures((),Err(e)) ||
                    (directory.ensures((),Ok(())) && (missing.ensures((),Err(e)) ||
                        (missing.ensures((),Ok(false)) && e@ == "retired enrollment removal is unverified"@))))),
        } },
{
    if !only_declaration { return Err("retiring enrollment acquired an unknown member".to_string()); }
    declaration()?;
    directory()?;
    if !missing()? { return Err("retired enrollment removal is unverified".to_string()); }
    Ok(())
}

#[verifier::prophetic]
pub open spec fn snapshot_prefix<T,R:Fn(usize) -> Result<T,String>>(read: R, rows: Seq<T>) -> bool {
    forall|j:usize| j < rows.len() ==> read.ensures((j,),Ok(#[trigger] rows[j as int]))
}

pub fn retirement_snapshot<T,R:Fn(usize) -> Result<T,String>>(count: usize, read: R)
    -> (out: Result<Vec<T>,String>)
    requires forall|i:usize| i < count ==> read.requires((i,)),
    ensures match out {
        Ok(rows) => rows.len() == count && forall|i:usize| i < count ==>
            read.ensures((i,),Ok(#[trigger] rows@[i as int])),
        Err(e) => exists|prior:Seq<T>| prior.len() < count && #[trigger] snapshot_prefix(read,prior)
            && read.ensures((prior.len() as usize,),Err(e)),
    },
{
    let mut rows = Vec::new();
    while rows.len() < count
        invariant rows.len() <= count,
            forall|i:usize| i < count ==> read.requires((i,)),
            forall|i:usize| i < rows.len() ==> read.ensures((i,),Ok(#[trigger] rows@[i as int])),
        decreases count - rows.len(),
    {
        let i = rows.len();
        let row = match read(i) {
            Ok(v) => v,
            Err(e) => {
                assert(snapshot_prefix(read,rows@));
                assert(read.ensures((i,),Err(e)));
                return Err(e);
            },
        };
        rows.push(row);
    }
    Ok(rows)
}

pub fn remove_capability<L,A,N,D,C>(missing: Result<bool,String>, acquire: A, size: N, remove: D, confirm: C)
    -> (out: Result<&'static str,String>)
    where A:FnOnce() -> Result<Option<L>,String>, N:FnOnce() -> Result<u64,String>,
        D:FnOnce(&L) -> Result<(),String>, C:FnOnce() -> Result<bool,String>,
    requires acquire.requires(()), size.requires(()), forall|l:&L| remove.requires((l,)), confirm.requires(()),
    ensures match missing {
        Err(e) => out == Err(e),
        Ok(true) => out == Ok("already-absent"),
        Ok(false) => match out {
            Ok(status) => status@ == "removed"@ && size.ensures((),Ok(0u64)) && confirm.ensures((),Ok(true)) &&
                (exists|l:L| #[trigger] acquire.ensures((),Ok(Some(l))) && remove.ensures((&l,),Ok(()))),
            Err(e) => acquire.ensures((),Err(e)) ||
                (acquire.ensures((),Ok(None)) && e@ == "retired capability still has live consumers"@) ||
                (exists|l:L| #[trigger] acquire.ensures((),Ok(Some(l))) && (
                    size.ensures((),Err(e)) ||
                    (e@ == "retired capability contains unknown bytes"@ &&
                        exists|n:u64| #[trigger] size.ensures((),Ok(n)) && n != 0) ||
                    (size.ensures((),Ok(0u64)) && (remove.ensures((&l,),Err(e)) ||
                        (remove.ensures((&l,),Ok(())) && (confirm.ensures((),Err(e)) ||
                            (confirm.ensures((),Ok(false)) && e@ == "retired capability removal is unverified"@))))))),
        },
    },
{
    if missing? { return Ok("already-absent"); }
    let Some(lease) = acquire()? else {
        return Err("retired capability still has live consumers".to_string());
    };
    if size()? != 0 { return Err("retired capability contains unknown bytes".to_string()); }
    remove(&lease)?;
    if !confirm()? { return Err("retired capability removal is unverified".to_string()); }
    Ok("removed")
}

#[verifier::prophetic]
pub open spec fn lease_edit<S,R:FnOnce(S)->S,K:FnOnce(S,&String)->S>(state:S,result:Result<&'static str,String>,
    remove:R, keep:K, edited:S) -> bool {
    match result { Ok(_) => remove.ensures((state,),edited), Err(e) => keep.ensures((state,&e),edited) }
}

/// Persist the exact ledger change before reporting the observation.
pub fn save_retirement<S,R,K,W,N>(state: S, result: Result<&'static str,String>, remove: R,
    keep: K, save: W, note: N) -> (out: Result<(S,bool),String>)
    where R:FnOnce(S) -> S, K:FnOnce(S,&String) -> S,
        W:FnOnce(S) -> Result<S,String>, N:FnOnce(S,Result<&'static str,String>) -> S,
    requires remove.requires((state,)), forall|e:&String| keep.requires((state,e)),
        forall|s:S| save.requires((s,)), forall|s:S,r:Result<&'static str,String>| note.requires((s,r)),
    ensures exists|edited:S| #[trigger] lease_edit(state,result,remove,keep,edited) && match out {
            Err(e) => save.ensures((edited,),Err(e)),
            Ok((next,preserved)) => preserved == result.is_err() &&
                (exists|saved:S| #[trigger] save.ensures((edited,),Ok(saved)) && note.ensures((saved,result),next)),
        },
{
    let edited = match &result { Ok(_) => remove(state), Err(e) => keep(state,e) };
    assert(lease_edit(state,result,remove,keep,edited));
    let saved = save(edited)?;
    assert(save.ensures((edited,),Ok(saved)));
    let preserved = result.is_err();
    let next = note(saved,result);
    assert(note.ensures((saved,result),next));
    Ok((next,preserved))
}

#[verifier::prophetic]
pub open spec fn retired_prefix<S,F:Fn(S,usize) -> Result<(S,bool),String>>(
    initial: S, steps: Seq<(S,usize)>, visit: F, n: usize) -> bool {
    steps.len() == n + 1 && steps[0] == (initial,0usize) &&
        forall|i:usize| i < n ==> {
            let before = steps[i as int];
            let after = #[trigger] steps[i as int + 1];
            (after.1 == before.1 && visit.ensures(before,Ok((after.0,false)))) ||
            (after.1 == before.1 + 1 && visit.ensures(before,Ok((after.0,true))))
        }
}

/// A removed entry shifts the next entry into the same slot. A preserved
/// entry stays in place. A failed save ends this pass immediately.
pub fn retired_pass<S,F:Fn(S,usize) -> Result<(S,bool),String>>(initial: S, count: usize, visit: F)
    -> (out: Result<S,String>)
    requires forall|s:S,i:usize| i < count ==> visit.requires((s,i)),
    ensures match out {
        Ok(s) => exists|steps:Seq<(S,usize)>| #[trigger] retired_prefix(initial,steps,visit,count)
            && steps[count as int].0 == s,
        Err(e) => exists|steps:Seq<(S,usize)>,n:usize| n < count && #[trigger] retired_prefix(initial,steps,visit,n)
            && visit.ensures(steps[n as int],Err(e)),
    },
{
    let mut state = initial;
    let mut index = 0usize;
    let mut n = 0usize;
    let ghost mut steps = seq![(state,index)];
    while n < count
        invariant index <= n <= count, retired_prefix(initial,steps,visit,n), steps[n as int] == (state,index),
            forall|s:S,i:usize| i < count ==> visit.requires((s,i)),
        decreases count - n,
    {
        let (next,keep) = visit(state,index)?;
        state = next;
        if keep { index += 1; }
        proof {
            let prev = steps;
            steps = steps.push((state,index));
            assert forall|j:usize| j <= n implies {
                let before = steps[j as int];
                let after = #[trigger] steps[j as int + 1];
                (after.1 == before.1 && visit.ensures(before,Ok((after.0,false)))) ||
                (after.1 == before.1 + 1 && visit.ensures(before,Ok((after.0,true))))
            } by {
                if j < n { assert(prev[j as int+1] == steps[j as int+1]); }
            }
        }
        n += 1;
    }
    Ok(state)
}

/// The finite stream is the order returned by read_dir, including errors.
/// Do not prefetch or sort entries before visiting them.
pub trait DirectoryRows<T> {
    spec fn pending(&self) -> Seq<T>;
    fn next_row(&mut self) -> (out: Option<T>)
        ensures match out {
            None => old(self).pending().len() == 0,
            Some(row) => old(self).pending().len() > 0 && row == old(self).pending()[0] &&
                final(self).pending() == old(self).pending().drop_first(),
        };
}

#[verifier::prophetic]
pub open spec fn directory_prefix<S,T,F:Fn(S,T) -> Result<S,String>>(rows:Seq<T>,initial:S,
    visit:F, states:Seq<S>, end:int) -> bool {
    0 <= end <= rows.len() && states.len() == end + 1 && states[0] == initial &&
        forall|j:int| 0 <= j < end ==> #[trigger] visit.ensures((states[j],rows[j]),Ok(states[j+1]))
}

pub fn walk_directory<S,T,I:DirectoryRows<T>,F:Fn(S,T) -> Result<S,String>>(input:I, initial:S, visit:F)
    -> (out: Result<S,String>)
    requires forall|s:S,t:T| visit.requires((s,t)),
    ensures match out {
        Ok(s) => exists|states:Seq<S>| #[trigger] directory_prefix(input.pending(),initial,visit,states,input.pending().len() as int)
            && s == states.last(),
        Err(e) => exists|states:Seq<S>,i:int| #[trigger] directory_prefix(input.pending(),initial,visit,states,i)
            && i < input.pending().len() && visit.ensures((states[i],input.pending()[i]),Err(e)),
    },
{
    let ghost rows = input.pending();
    let mut stream = input;
    let ghost mut states = seq![initial];
    let ghost mut i = 0int;
    let mut state = initial;
    assert(rows.skip(0) =~= rows);
    loop
        invariant rows == input.pending(), directory_prefix(rows,initial,visit,states,i), state == states[i],
            stream.pending() == rows.skip(i), forall|s:S,t:T| visit.requires((s,t)),
        decreases stream.pending().len(),
    {
        let Some(row) = stream.next_row() else {
            assert(i == rows.len());
            assert(states.last() == state);
            return Ok(state);
        };
        assert(row == rows[i]);
        state = visit(state,row)?;
        proof {
            let prev = states;
            states = states.push(state);
            assert forall|j:int| 0 <= j <= i implies #[trigger] visit.ensures((states[j],rows[j]),Ok(states[j+1])) by {
                if j < i { assert(visit.ensures((prev[j],rows[j]),Ok(prev[j+1]))); }
            }
            assert(stream.pending() =~= rows.skip(i+1));
            i = i+1;
        }
    }
}

/// A child batch is complete only after the stream ends without an error.
pub fn child_batch<T,I:DirectoryRows<Result<T,String>>>(input:I) -> (out:Result<Vec<T>,String>)
    ensures match out {
        Ok(v)=>v@.len()==input.pending().len() &&
            forall|j:int| 0<=j<v@.len() ==> input.pending()[j]==Ok(v@[j]),
        Err(e)=>exists|i:int| 0<=i<input.pending().len() && input.pending()[i]==Err(e) &&
            (forall|j:int| 0<=j<i ==> input.pending()[j].is_ok()),
    },
{
    let ghost rows=input.pending();
    let mut stream=input;
    let mut paths=Vec::new();
    assert(rows.skip(0) =~= rows);
    loop
        invariant rows==input.pending(), paths@.len()<=rows.len(),
            stream.pending()==rows.skip(paths@.len() as int),
            forall|j:int| 0<=j<paths@.len() ==> rows[j]==Ok(paths@[j]),
        decreases stream.pending().len(),
    {
        let Some(row)=stream.next_row() else { return Ok(paths); };
        let ghost i=paths@.len() as int;
        assert(row==rows[i]);
        match row {
            Err(e)=>{
                assert forall|j:int| 0<=j<i implies rows[j].is_ok() by {
                    assert(rows[j]==Ok(paths@[j]));
                }
                return Err(e);
            }
            Ok(path)=>paths.push(path),
        }
        assert(stream.pending() =~= rows.skip(i+1));
    }
}

pub fn scan_retirements(schema:&str) -> (out: bool)
    ensures out == (schema@ == "chrono-worktree-automatic-cleanup/v2"@),
{
    schema == "chrono-worktree-automatic-cleanup/v2"
}

pub fn resume_candidate<F:FnOnce() -> Result<(bool,bool),String>>(directory: bool, members:F)
    -> (out: Result<bool,String>)
    requires directory ==> members.requires(()),
    ensures if !directory { out == Ok(false) } else {
        match out {
            Err(e) => members.ensures((),Err(e)),
            Ok(try_gate) => exists|pair:(bool,bool)| #[trigger] members.ensures((),Ok(pair)) &&
                try_gate == (pair.0 || pair.1),
        }
    },
{
    if !directory { return Ok(false); }
    let pair = members()?;
    Ok(pair.0 || pair.1)
}

/// Check emptiness again under the actual acquired directory lease.
pub fn resume_locked<S,G,Q,D,R>(state:S, acquired: Result<Option<G>,String>, empty: Q, remove: D, resume: R)
    -> (out: Result<(),String>)
    where Q:FnOnce() -> Result<bool,String>, D:FnOnce(&G,S) -> Result<(),String>, R:FnOnce(&G,S) -> Result<(),String>,
    requires empty.requires(()), forall|g:&G| remove.requires((g,state)) && resume.requires((g,state)),
    ensures match acquired {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(()),
        Ok(Some(g)) => (out.is_err() && empty.ensures((),Err(out->Err_0))) ||
            (empty.ensures((),Ok(true)) && remove.ensures((&g,state),out)) ||
            (empty.ensures((),Ok(false)) && resume.ensures((&g,state),out)),
    },
{
    let Some(gate) = acquired? else { return Ok(()); };
    if empty()? { remove(&gate,state) } else { resume(&gate,state) }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{artifact_disposal as disposal, ownership::DirectoryLease};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Member {
    name: String,
    identity: String,
    sha256: String,
    length: u64,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Retirement {
    schema: String,
    coordinator_root: PathBuf,
    common: PathBuf,
    path: PathBuf,
    directory_identity: String,
    admission_id: String,
    members: Vec<Member>,
}
#[cfg(not(verus_keep_ghost))]
const MEMBERS: [&str; 3] = ["ledger.json", "owner.json", "metadata.lease"];

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct RetiredLease {
    pub(super) ownership: Ownership,
    pub(super) creator_agent: Option<crate::AgentIdentity>,
    pub(super) branch: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) error: Option<String>,
}
#[cfg(not(verus_keep_ghost))]
impl RetiredLease {
    // verus-boundary 2320db5378257e327804612245b9f98622350451f78d2bdecbf69208858f83c2 Borrow the two fields of the deserialized retired creator for retired_creator.
    pub(super) fn check_agent(&self) -> Result<(), String> {
        retired_creator(
            self.creator_agent
                .as_ref()
                .map(|agent| (agent.id.as_str(), agent.environment.as_str())),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9dfeee8ca3d93e6249abcab507e6ad6bb26801701739ea154d91888874a94157 Map lstat and NotFound to removal_policy and invert its presence result.
pub(super) fn absent(path: &Path) -> Result<bool, String> {
    crate::verified_lifecycle::removal_policy(
        fs::symlink_metadata(path)
            .map(|_| ())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
    )
    .map(|present| !present)
}
#[cfg(not(verus_keep_ghost))]
pub struct Entries<I>(pub I);
#[cfg(not(verus_keep_ghost))]
impl<T, I: Iterator<Item = T>> DirectoryRows<T> for Entries<I> {
    // verus-boundary 0397013cdf26ddf50d972948ba218191110bd7530b55603bc79c98d902b05e65 Expose one native directory or custody observation in stream order. Finite enumeration is assumed.
    fn next_row(&mut self) -> Option<T> {
        self.0.next()
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 47822952db402eb60ddfc0d62fad28cd8b05f05321a6cb71ebe40adf1e3b6a2f Decode native directory entry names as UTF-8 in walk_directory and retain the ordered set.
pub(super) fn names(directory: &Path) -> Result<BTreeSet<String>, String> {
    let entries = fs::read_dir(directory).map_err(|error| error.to_string())?;
    walk_directory(Entries(entries), BTreeSet::new(), |mut names, entry| {
        let name = entry
            .map_err(|e| e.to_string())?
            .file_name()
            .into_string()
            .map_err(|_| "enrollment member is not UTF-8".to_string())?;
        names.insert(name);
        Ok(names)
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2dac8d931b8b2c5fc7a5907ca711b0247e4848ba9ae4d2b0db82b4210973b1e8 Bind native ownership reads and file bytes to member_read before computing SHA-256.
fn observe(directory: &Path, name: &str) -> Result<Member, String> {
    let path = no_symlink_parents(directory, name)?;
    let (identity, bytes) = member_read(
        crate::ownership::identity(&path)?,
        || fs::read(&path).map_err(|e| e.to_string()),
        || crate::ownership::identity(&path),
    )?;
    Ok(Member {
        name: name.into(),
        identity,
        sha256: sha256(&bytes),
        length: bytes.len() as u64,
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 20535a181141d465534e02c21f401a643bfe2bda4f756be987708e5bcf6227e4 Supply filesystem lengths, file identities and digests to checked_member.
fn check_member(directory: &Path, member: &Member) -> Result<bool, String> {
    let path = no_symlink_parents(directory, &member.name)?;
    checked_member(
        absent(&path),
        member.length,
        || {
            fs::symlink_metadata(&path)
                .map(|m| m.len())
                .map_err(|e| e.to_string())
        },
        || {
            let actual = observe(directory, &member.name)?;
            Ok((
                actual.identity == member.identity,
                actual.sha256 == member.sha256,
                actual.length,
            ))
        },
        |early| {
            if early {
                format!("retirement member length changed; preserve {}", member.name)
            } else {
                format!("retirement member changed; preserve {}", member.name)
            }
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5853e93935b399840948e0468bce687aa493ba5c8fa91e052e18b2e609f35c1f Initialize the requested JSON array on first use and append its native report row.
pub fn note(report: &mut Value, field: &str, value: Value) {
    if report[field].is_null() {
        report[field] = value!([]);
    }
    report[field].as_array_mut().unwrap().push(value);
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // Transfer to this field and publish the ledger BEFORE dropping the final
    // history reference. An interrupted unlink therefore retains its owner.
    // verus-boundary d85ffadf75041e400b17dc1fee2148c7e83aa3505563af7ae8b3049b8efba2c8 Bind ledger mutation, stable lease IO and JSON to retired_pass, remove_capability and save_retirement.
    pub(super) fn retire_leases(
        &mut self,
        r: &mut Runner,
        report: &mut Value,
    ) -> Result<Vec<String>, String> {
        let count = self.ledger.retired_leases.len();
        let (_, _, _, failures) = retired_pass(
            (self, r, report, Vec::new()),
            count,
            |(manager, r, report, failures), index| {
                let pending = manager.ledger.retired_leases[index].clone();
                let owner = &pending.ownership;
                let result: Result<&'static str, String> = (|| {
                    let suffix = owner
                        .path
                        .strip_prefix(&format!(
                            "{}enrollment-",
                            manager.inputs.policy.state_directory
                        ))
                        .and_then(|name| name.strip_suffix(".lease"))
                        .ok_or("retired capability is outside its declared owner")?;
                    if !retired_suffix(suffix.as_bytes(), owner.cache_pending) {
                        return Err("retired capability has unresolved or invalid ownership".into());
                    }
                    let root = &manager.inputs.policy.coordinator_root;
                    let path = no_symlink_parents(root, &owner.path)?;
                    remove_capability(
                        absent(&path),
                        || Lease::acquire(&path, Some(&owner.id), false, true, None),
                        || {
                            fs::metadata(&path)
                                .map(|m| m.len())
                                .map_err(|e| e.to_string())
                        },
                        |lease| {
                            disposal::dispose_entry(
                                root,
                                &owner.path,
                                &format!("{}:file", owner.id),
                                || {
                                    manager.stable(r)?;
                                    lease.stable()
                                },
                            )
                        },
                        || absent(&path),
                    )
                })();
                save_retirement(
                    (manager, r, report, failures),
                    result,
                    |state| {
                        state.0.ledger.retired_leases.remove(index);
                        state
                    },
                    |state, error| {
                        state.0.ledger.retired_leases[index].error = Some(error.clone());
                        state
                    },
                    |state| {
                        state.0.save()?;
                        Ok(state)
                    },
                    |mut state, outcome| {
                        let row = match outcome {
                            Ok(status) => value!({"path":owner.path,"status":status}),
                            Err(error) => {
                                state.3.push(format!("{}: {error}", owner.path));
                                value!({"path":owner.path,"status":"preserved","error":error})
                            }
                        };
                        note(state.2, "lease_retirement", row);
                        state
                    },
                )
            },
        )?;
        Ok(failures)
    }

    // verus-boundary eb6d8b8a6eea4b32723b5781e3dc4dc8fdd3f5a449f953834b99beccd4289efd Bind native directory ownership, Git paths and exclusive JSON creation to retirement_candidate, registered_address and retirement_snapshot.
    pub(super) fn retire_empty_address(
        &self,
        r: &mut Runner,
        report: &mut Value,
    ) -> Result<(), String> {
        if !retirement_candidate(
            self._gate.directory.is_some(),
            self.ledger.entries.len(),
            self.ledger.retired_leases.len(),
            self.scope == self.inputs.policy.coordinator_root,
            || absent(&self.scope),
        )? {
            return Ok(());
        }
        let rows = r.inventory(&self.inputs.policy.coordinator_root)?;
        if registered_address(rows.len(), |i| {
            rows[i]
                .get("worktree")
                .is_some_and(|p| Path::new(p) == self.scope)
        }) {
            return Ok(());
        }
        self.stable(r)?;
        if names(&self.record_directory)? != MEMBERS.iter().map(|name| (*name).into()).collect() {
            return Err("empty enrollment has unknown members; preserve its metadata".into());
        }
        let retirement = Retirement {
            schema: "chrono-worktree-address-retirement/v1".into(),
            coordinator_root: self.inputs.policy.coordinator_root.clone(),
            common: self.inputs.common.clone(),
            path: self.scope.clone(),
            directory_identity: disposal::identity(&self.record_directory)?,
            admission_id: self
                .ledger
                .admission_id
                .clone()
                .ok_or("retirement lacks admission identity")?,
            members: retirement_snapshot(MEMBERS.len(), |i| {
                observe(&self.record_directory, MEMBERS[i])
            })?,
        };
        write_json(
            &self.record_directory.join("retirement.json"),
            &retirement,
            true,
        )?;
        self.resume_address(
            r,
            &self.record_directory,
            self._gate.directory.as_ref().unwrap(),
            self._gate.lease.as_ref(),
            report,
        )
    }

    // verus-boundary fb71bb2d13a2c78fcc8ea817d7eff2e1f2bdd8e729dbcddf9486cd4bad5178c0 Forward this manager's held namespace and admission leases to address recovery.
    pub fn resume_address(
        &self,
        r: &mut Runner,
        directory: &Path,
        gate: &DirectoryLease,
        held: Option<&Lease>,
        report: &mut Value,
    ) -> Result<(), String> {
        resume_address(
            &self.inputs,
            &self.directory,
            &self._namespace,
            r,
            directory,
            gate,
            held,
            report,
            None,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e96816958dfdc960a280b23915eac0e5385f7f7c3ff95c9682ece62fd6eda2f4 Admit the decoded retirement address before native path IO and bind retirement_owner, retire_members and finish_address to held leases.
pub(super) fn resume_address(
    inputs: &PolicyInputs,
    owner_directory: &Path,
    namespace: &Lease,
    r: &mut Runner,
    directory: &Path,
    gate: &DirectoryLease,
    held: Option<&Lease>,
    report: &mut Value,
    scan: Option<&scope::Scan>,
) -> Result<(), String> {
    let declaration = directory.join("retirement.json");
    let bytes = fs::read(&declaration).map_err(|error| error.to_string())?;
    let retirement: Retirement = decode(&bytes)?;
    if let Some(scan) = scan {
        scan.admit(&inputs.policy.coordinator_root, &retirement.path)?;
    }
    absolute(&retirement.path, true)?;
    let members = &retirement.members;
    let name = |i: usize| members.get(i).map_or("", |m| m.name.as_str());
    if !retirement_owner(
        &retirement.schema,
        retirement.coordinator_root == inputs.policy.coordinator_root,
        retirement.common == inputs.common,
        || Ok(record_directory(owner_directory, &retirement.path)? == directory),
        retirement.path == inputs.policy.coordinator_root,
        || Ok(disposal::identity(directory)? == retirement.directory_identity),
        members.len(),
        name(0),
        name(1),
        name(2),
        members
            .get(2)
            .is_some_and(|m| m.identity == retirement.admission_id),
    )? {
        return Err("enrollment retirement ownership mismatch; preserve metadata".into());
    }
    address_vacant(absent(&retirement.path), || {
        let rows = r.inventory(&inputs.policy.coordinator_root)?;
        Ok(registered_address(rows.len(), |i| {
            rows[i]
                .get("worktree")
                .is_some_and(|p| Path::new(p) == retirement.path)
        }))
    })?;
    let expected: BTreeSet<_> = MEMBERS
        .iter()
        .copied()
        .chain(["retirement.json"])
        .map(String::from)
        .collect();
    if !names(directory)?.is_subset(&expected) {
        return Err("retiring enrollment has unknown members; preserve metadata".into());
    }
    let metadata = directory.join("metadata.lease");
    let _acquired = retirement_admission(
        held.map(|l| l.id() == retirement.admission_id),
        || held.unwrap().stable(),
        || absent(&metadata),
        || Lease::acquire(&metadata, Some(&retirement.admission_id), false, true, None),
        |lease| lease.stable(),
    )?;
    inputs.stable(r)?;
    let stable = || {
        stable_retirement(
            namespace.stable(),
            || gate.stable(),
            || Ok(fs::read(&declaration).map_err(|e| e.to_string())? == bytes),
        )
    };
    retire_members(
        members.len(),
        |i| check_member(directory, &members[i]),
        |i| {
            let member = &members[i];
            disposal::dispose_entry(
                directory,
                &member.name,
                &format!("{}:file", member.identity),
                || {
                    member_effect(
                        stable(),
                        held.is_some(),
                        || held.unwrap().stable(),
                        || check_member(directory, member),
                    )
                },
            )
        },
    )?;
    finish_address(
        names(directory)? == BTreeSet::from(["retirement.json".into()]),
        || {
            disposal::dispose_entry(
                directory,
                "retirement.json",
                &disposal::identity(&declaration)?,
                stable,
            )
        },
        || {
            let parent = directory.parent().ok_or("retirement directory parent")?;
            disposal::dispose_entry(
                parent,
                directory
                    .file_name()
                    .unwrap()
                    .to_str()
                    .ok_or("retirement address UTF-8")?,
                &retirement.directory_identity,
                || {
                    namespace.stable()?;
                    gate.stable()
                },
            )
        },
        || absent(directory),
    )?;
    note(
        report,
        "address_retirement",
        value!({"path":retirement.path,"record_directory":directory,"status":"removed"}),
    );
    Ok(())
}

// The declared enrollment namespace is the inventory, as in retention's
// transaction owner. No source/output directory discovery supplies members.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2b9300d9771912bf31f4f112b7c51054dc180a6c191def88f00f73e90d0684a3 Bind namespace enumeration, directory locks and per-address diagnostics to walk_directory and resume_locked.
pub(super) fn resume_retired_addresses(
    inputs: &PolicyInputs,
    owner_directory: &Path,
    namespace: &Lease,
    r: &mut Runner,
    report: &mut Value,
    scan: Option<&scope::Scan>,
) -> Result<Vec<String>, String> {
    if !scan_retirements(&inputs.policy.schema) {
        return Ok(vec![]);
    }
    let members = match fs::read_dir(owner_directory.join("enrollments")) {
        Ok(members) => members,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(vec![]),
        Err(error) => return Err(error.to_string()),
    };
    let (_, _, failures) = walk_directory(
        Entries(members),
        (r, report, Vec::new()),
        |(r, report, mut failures), entry| {
            let entry = entry.map_err(|error| error.to_string())?;
            let directory = entry.path();
            if !resume_candidate(
                entry.file_type().map_err(|e| e.to_string())?.is_dir(),
                || {
                    let members = names(&directory)?;
                    Ok((members.is_empty(), members.contains("retirement.json")))
                },
            )? {
                return Ok((r, report, failures));
            }
            let result = resume_locked(
                &mut *report,
                DirectoryLease::acquire(&directory, true, None),
                || Ok(names(&directory)?.is_empty()),
                |gate, report| {
                    disposal::dispose_entry(
                        &owner_directory.join("enrollments"),
                        entry
                            .file_name()
                            .to_str()
                            .ok_or("enrollment address UTF-8")?,
                        &disposal::identity(&directory)?,
                        || {
                            namespace.stable()?;
                            gate.stable()
                        },
                    )?;
                    note(
                        report,
                        "address_retirement",
                        value!({"record_directory":directory,"status":"empty-directory-removed"}),
                    );
                    Ok(())
                },
                |gate, report| {
                    resume_address(
                        inputs,
                        owner_directory,
                        namespace,
                        r,
                        &directory,
                        gate,
                        None,
                        report,
                        scan,
                    )
                },
            );
            if let Err(error) = result {
                failures.push(format!("{}: {error}", directory.display()));
                note(
                    report,
                    "address_retirement",
                    value!({"record_directory":directory,"status":"preserved","error":error}),
                );
            }
            Ok((r, report, failures))
        },
    )?;
    Ok(failures)
}
