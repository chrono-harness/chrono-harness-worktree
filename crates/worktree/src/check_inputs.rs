//! Automatic local endpoint/context production; start/reconstruct own branch birth.
#[cfg(verus_keep_ghost)]
use super::prepared::{Context, Original, PreparedCheck, Scope, Selection};
#[cfg(verus_keep_ghost)]
use super::{
    all_recovery_rows, facts, remote_target, reuse_cached_observation, start_verification as start,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::{all_recovery_rows, remote_target, reuse_cached_observation};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

fn finish_preparation<S,E,C,I,V>(head: bool, changed: E, state: S, clean: C, input: I, validate: V)
    -> (out: Result<(),E>)
    where C: FnOnce(S) -> Result<S,E>, I: FnOnce() -> Result<(),E>, V: FnOnce(S) -> Result<(),E>,
    requires clean.requires((state,)), input.requires(()), forall|s:S| validate.requires((s,)),
    ensures if !head { out == Err::<(),E>(changed) } else {
        (out.is_err() && clean.ensures((state,),Err(out->Err_0))) ||
        (exists|s:S| #[trigger] clean.ensures((state,),Ok(s)) &&
            ((out.is_err() && input.ensures((),out)) ||
             ((exists|r:Result<(),E>| #[trigger] input.ensures((),r) && r.is_ok()) && validate.ensures((s,),out))))
    },
{
    if !head { return Err(changed); }
    let checked = clean(state)?;
    assert(clean.ensures((state,),Ok(checked)));
    let stable = input();
    assert(input.ensures((),stable));
    if stable.is_err() { return stable; }
    validate(checked)
}

/// Resolve the registered branch before fetching, then read only this run's ref.
pub(crate) fn local_fetch<S,C,F,R>(
    state:S, branch:Option<&str>, token:&str, check:C, fetch:F, read:R,
) -> (out:Result<(S,String,String),String>)
    where C:FnOnce(S,&str)->Result<S,String>,
        F:FnOnce(S,&str,&str,&str)->Result<S,String>,
        R:FnOnce(S,&str)->Result<(S,String),String>,
    requires forall|s:S,h:&str| check.requires((s,h)) && read.requires((s,h)),
        forall|s:S,h:&str,t:&str,p:&str| fetch.requires((s,h,t,p)),
    ensures match branch {
        None => out matches Err(e) && e@ == "local input target branch missing"@,
        Some(name) => {
            let source = "refs/heads/"@ + name@;
            let target = "refs/chrono-harness/check/"@ + token@;
            (exists|h:&str| h@ == source && out.is_err()
                && #[trigger] check.ensures((state,h),Err(out->Err_0))) ||
            (exists|h:&str,s:S,t:&str,p:&str| h@ == source && t@ == target
                && p@ == h@ + ":"@ + t@ && check.ensures((state,h),Ok(s))
                && out.is_err() && #[trigger] fetch.ensures((s,h,t,p),Err(out->Err_0))) ||
            (exists|h:&str,s:S,t:&str,p:&str,next:S| h@ == source && t@ == target
                && p@ == h@ + ":"@ + t@ && check.ensures((state,h),Ok(s))
                && #[trigger] fetch.ensures((s,h,t,p),Ok(next))
                && match out {
                    Err(e) => read.ensures((next,t),Err(e)),
                    Ok((last,path,oid)) => path@ == t@ && read.ensures((next,t),Ok((last,oid))),
                })
        },
    },
{
    let reference = match remote_target(branch) {
        Ok(name) => name,
        Err(_) => return Err("local input target branch missing".to_string()),
    };
    let h = reference.as_str();
    let ready = check(state,h)?;
    assert(check.ensures((state,h),Ok(ready)));
    let mut target = "refs/chrono-harness/check/".to_string();
    target.push_str(token);
    let t = target.as_str();
    let mut refspec = h.to_string();
    refspec.push_str(":");
    refspec.push_str(t);
    let p = refspec.as_str();
    assert(p@ == h@ + ":"@ + t@);
    assert(t@ == "refs/chrono-harness/check/"@ + token@);
    let loaded = fetch(ready,h,t,p)?;
    assert(fetch.ensures((ready,h,t,p),Ok(loaded)));
    let (last,oid) = read(loaded,t)?;
    assert(read.ensures((loaded,t),Ok((last,oid))));
    Ok((last,target,oid))
}

/// A successful peel alone can also mean that a tag points at a commit.
pub(crate) fn release_fetch<'a,S,C,D>(state:S, oid:&'a str, commit:C, remove:D)
    -> (out:Result<(),String>)
    where C:FnOnce(S,&'a str)->Result<(S,String),String>, D:FnOnce(S,&'a str)->Result<(),String>,
    requires commit.requires((state,oid)), forall|s:S| remove.requires((s,oid)),
    ensures (out matches Err(e) && commit.ensures((state,oid),Err(e))) ||
        (exists|s:S,p:String| #[trigger] commit.ensures((state,oid),Ok((s,p)))
            && if p@ == oid@ { remove.ensures((s,oid),out) }
               else { out matches Err(e) && e@ == "fetched target is not a commit"@ }),
{
    let (checked,peeled) = commit(state,oid)?;
    assert(commit.ensures((state,oid),Ok((checked,peeled))));
    let delete = || -> (result:Result<(),String>)
        ensures remove.ensures((checked,oid),result),
    { remove(checked,oid) };
    let answer = start::release_fetched_ref(oid,peeled.as_str(),delete);
    assert(peeled@ == oid@ ==> remove.ensures((checked,oid),answer));
    answer
}

pub(crate) fn birth_context<'a,T,F>(
    recorded:Option<&str>, branch:Result<String,String>, fork:Option<&'a str>, started:T, peel:F,
) -> (out:Result<(String,&'a str,T),String>)
    where F:FnOnce(&'a str)->Result<String,String>,
    requires fork.is_some() ==> peel.requires((fork.unwrap(),)),
    ensures match branch {
        Err(e) => out == Err::<(String,&str,T),String>(e),
        Ok(name) => if !facts::names(recorded,name@) {
            out matches Err(e) && e@ == "full check branch differs from original birth association"@
        } else { match fork {
            None => out matches Err(e) && e@ == "origin fork point missing"@,
            Some(oid) => if !facts::git_oid(oid.spec_bytes()) {
                out matches Err(e) && e@ == "expected full nonzero lowercase commit OID"@
            } else {
                (out matches Err(e) && peel.ensures((oid,),Err(e))) ||
                exists|p:String| #[trigger] peel.ensures((oid,),Ok(p)) &&
                    if p@ == oid@ { out == Ok::<(String,&str,T),String>((name,oid,started)) }
                    else { out matches Err(e) && e@ == "origin fork point is not a commit"@ }
            },
        } },
    },
{
    let name = branch?;
    if !facts::identity_text(recorded,name.as_str()) {
        return Err("full check branch differs from original birth association".to_string());
    }
    let Some(oid) = fork else { return Err("origin fork point missing".to_string()); };
    facts::full_oid(oid)?;
    let peeled = peel(oid)?;
    assert(peel.ensures((oid,),Ok(peeled)));
    if peeled.as_str() != oid {
        return Err("origin fork point is not a commit".to_string());
    }
    Ok((name,oid,started))
}


/// Only a missing optional artifact can be treated as absent.
pub(crate) fn optional_read<T,E>(read: Result<T,(bool,E)>) -> (out: Result<Option<T>,E>)
    ensures out == match read {
        Ok(value) => Ok(Some(value)),
        Err((missing,e)) => if missing { Ok(None) } else { Err(e) },
    },
{
    match read {
        Ok(value) => Ok(Some(value)),
        Err((true,_)) => Ok(None),
        Err((false,e)) => Err(e),
    }
}

/// Consult the local projection only for scoped checks. A missing file is
/// the only read error that may fall back to the newly captured context.
pub(crate) fn cached_context<S,T,P,L,R,D,C>(
    scope:Option<S>, current:T, locate:L, read:R, decode:D, select_context:C,
) -> (out:Result<T,String>)
    where L:FnOnce()->Result<P,String>, R:FnOnce(P)->Result<Vec<u8>,(bool,String)>,
        D:FnOnce(Vec<u8>)->Result<T,String>, C:FnOnce(T,T)->Result<T,String>,
    requires scope is Some ==> locate.requires(()),
        forall|p:P| scope is Some && #[trigger] locate.ensures((),Ok(p)) ==> read.requires((p,)),
        forall|p:P,raw:Vec<u8>| scope is Some && locate.ensures((),Ok(p))
            && #[trigger] read.ensures((p,),Ok(raw)) ==> decode.requires((raw,)),
        forall|p:P,raw:Vec<u8>,old:T| scope is Some && locate.ensures((),Ok(p))
            && #[trigger] read.ensures((p,),Ok(raw)) && #[trigger] decode.ensures((raw,),Ok(old))
            ==> select_context.requires((old,current)),
    ensures if scope is None { out == Ok::<T,String>(current) } else {
        (out matches Err(e) && locate.ensures((),Err(e))) ||
        exists|p:P| #[trigger] locate.ensures((),Ok(p)) && (
            (exists|missing:bool,e:String| #[trigger] read.ensures((p,),Err((missing,e)))
                && out == if missing { Ok(current) } else { Err(e) }) ||
            (exists|raw:Vec<u8>| #[trigger] read.ensures((p,),Ok(raw)) && (
                (out matches Err(e) && decode.ensures((raw,),Err(e))) ||
                (exists|old:T| #[trigger] decode.ensures((raw,),Ok(old))
                    && select_context.ensures((old,current),out))
            ))
        )
    },
{
    if scope.is_none() { return Ok(current); }
    let path = locate()?;
    let loaded = read(path);
    assert(read.ensures((path,),loaded));
    let Some(bytes) = optional_read(loaded)? else { return Ok(current); };
    let cached = decode(bytes);
    assert(decode.ensures((bytes,),cached));
    let old = cached?;
    let decision = select_context(old,current);
    assert(select_context.ensures((old,current),decision));
    decision
}

fn capture_program(program: Option<&[u8]>) -> (valid: bool)
    ensures valid == match program {
        None => true,
        Some(bytes) => bytes.len() > 0 && forall|j:int| 0 <= j < bytes.len() ==> bytes@[j] != 0u8,
    },
{
    let Some(bytes) = program else { return true; };
    let mut i = 0;
    while i < bytes.len()
        invariant program == Some(bytes), i <= bytes.len(), forall|j:int| 0 <= j < i ==> bytes@[j] != 0u8,
        decreases bytes.len() - i,
    {
        if bytes[i] == 0 {
            assert(exists|j:int| 0 <= j < bytes@.len() && bytes@[j] == 0u8);
            return false;
        }
        i += 1;
    }
    i > 0
}

fn input_roles(roles: &[(&str,&str)]) -> (valid: bool)
    ensures valid == (roles.len() > 0 && forall|i:int| 0 <= i < roles.len() ==>
        ((roles@[i].0@ == "feature"@ || roles@[i].0@ == "integration"@) &&
         (roles@[i].1@ == "integration"@ || roles@[i].1@ == "delivery"@))),
{
    let mut i = 0;
    while i < roles.len()
        invariant i <= roles.len(),
            forall|j:int| 0 <= j < i ==>
                ((roles@[j].0@ == "feature"@ || roles@[j].0@ == "integration"@) &&
                 (roles@[j].1@ == "integration"@ || roles@[j].1@ == "delivery"@)),
        decreases roles.len() - i,
    {
        let (source,target) = roles[i];
        if (source != "feature" && source != "integration")
            || (target != "integration" && target != "delivery") { return false; }
        i += 1;
    }
    i != 0
}

pub(crate) fn resumption_fields() -> (keys:[&'static str;8])
    ensures keys@ == seq!["base","base_tree","branch_ref","branch_started_at",
        "context","creation_kind","destination","target_ref"],
{
    ["base","base_tree","branch_ref","branch_started_at","context","creation_kind","destination","target_ref"]
}

pub(crate) fn same_resumption<F:Fn(usize)->bool>(
    operation:Option<&str>, status:Option<&str>, receipt:bool, source:bool, matches:F,
) -> (same:bool)
    requires forall|i:usize| i < 8 ==> matches.requires((i,)),
    ensures if facts::names(operation,"resume-start"@) && facts::names(status,"created"@)
        && receipt && source {
        if same { forall|i:usize| i < 8 ==> matches.ensures((i,),true) }
        else { exists|i:usize| i < 8 && matches.ensures((i,),false)
            && forall|j:usize| j < i ==> matches.ensures((j,),true) }
    } else { !same },
{
    facts::identity_text(operation,"resume-start") && facts::identity_text(status,"created")
        && receipt && source && all_recovery_rows(resumption_fields().len(),matches)
}

/// Only an absent association selects the new report. A conflict cannot fall back.
pub(crate) fn publish_resumption<T,P:FnOnce(T)->Result<(),String>>(
    current:T, first:Option<(T,bool)>, publish:P,
) -> (out:Result<(),String>)
    requires forall|doc:T| publish.requires((doc,)),
    ensures match first {
        None => publish.ensures((current,),out),
        Some((birth,true)) => publish.ensures((birth,),out),
        Some((_,false)) => out matches Err(e) && e@ == "existing origin belongs to a different start"@,
    },
{
    let selected = match first {
        None => current,
        Some((birth,true)) => birth,
        Some((_,false)) => return Err("existing origin belongs to a different start".to_string()),
    };
    publish(selected)
}

/// Select the role for the producer's own creation kind. Resolve missing
/// fields in order before handing all three values to the native publisher.
pub(crate) fn publish_fields<'a,L,P>(
    destination:Option<&'a str>, kind:Option<&'a str>, original:Option<&'a str>,
    lookup:L, publish:P,
) -> (out:Result<(),String>)
    where L:FnOnce(&'a str)->Option<&'a str>,
        P:FnOnce(&'a str,&'a str,&'a str)->Result<(),String>,
    requires forall|k:&'a str| lookup.requires((k,)),
        forall|dst:&'a str,role:&'a str,path:&'a str| publish.requires((dst,role,path)),
    ensures match (destination,kind) {
        (None,_) => out matches Err(e) && e@ == "origin destination missing"@,
        (_,None) => out matches Err(e) && e@ == "origin creation kind missing"@,
        (Some(dst),Some(k)) =>
            (lookup.ensures((k,),None) && (out matches Err(e)
                && e@ == "creation kind lacks explicit run-role mapping"@))
            || exists|role:&'a str| #[trigger] lookup.ensures((k,),Some(role))
                && match original {
                    None => out matches Err(e) && e@ == "origin original report missing"@,
                    Some(path) => publish.ensures((dst,role,path),out),
                },
    },
{
    let Some(dst) = destination else { return Err("origin destination missing".to_string()); };
    let Some(k) = kind else { return Err("origin creation kind missing".to_string()); };
    let mapped = lookup(k);
    assert(lookup.ensures((k,),mapped));
    let Some(role) = mapped else {
        return Err("creation kind lacks explicit run-role mapping".to_string());
    };
    let Some(path) = original else { return Err("origin original report missing".to_string()); };
    publish(dst,role,path)
}

fn publish_association<E,W,A>(matches: bool, mismatch: E, write: W, associate: A)
    -> (out: Result<(),E>)
    where W: FnOnce() -> Result<(),E>, A: FnOnce() -> Result<(),E>,
    requires write.requires(()), associate.requires(()),
    ensures if !matches { out == Err::<(),E>(mismatch) } else {
        (out.is_err() && write.ensures((),out)) ||
        ((exists|r: Result<(),E>| #[trigger] write.ensures((),r) && r.is_ok()) && associate.ensures((),out))
    },
{
    if !matches { return Err(mismatch); }
    let result = write();
    assert(write.ensures((),result));
    if result.is_err() { return result; }
    associate()
}

fn publish_output<E,R,W,C>(exists: bool, replace: bool, same: R, persist: W, collision: C)
    -> (out: Result<(),E>)
    where R: FnOnce() -> Result<bool,E>, W: FnOnce(bool) -> Result<(),E>, C: FnOnce() -> E,
    requires same.requires(()), persist.requires((replace,)), collision.requires(()),
    ensures if exists && !replace {
        match out {
            Ok(()) => same.ensures((),Ok(true)),
            Err(e) => same.ensures((),Err(e)) || (same.ensures((),Ok(false)) && collision.ensures((),e)),
        }
    } else { persist.ensures((replace,),out) },
{
    if exists && !replace {
        if same()? { return Ok(()); }
        return Err(collision());
    }
    persist(replace)
}

/// The caller reads the policy at the captured HEAD. Only after its exact
/// bytes match may we read the ordinary and optional initial profile there.
#[verifier::prophetic]
pub(crate) open spec fn profile_result<'a,S,F:Fn(S,&'a str,&'a str)->Result<(S,String),String>>(
    read:&F, state:S, head:&'a str, expected:(&'a str,&'a str), mismatch:&str, out:Result<S,String>,
) -> bool {
    (out matches Err(e) && read.ensures((state,head,expected.0),Err(e))) ||
    exists|s:S,hash:String| #[trigger] read.ensures((state,head,expected.0),Ok((s,hash)))
        && if hash@ == expected.1@ { out == Ok(s) }
           else { out matches Err(e) && e@ == mismatch@ }
}

fn committed_profile<'a,S,F:Fn(S,&'a str,&'a str)->Result<(S,String),String>>(
    read:&F, state:S, head:&'a str, expected:(&'a str,&'a str), mismatch:&str,
) -> (out:Result<S,String>)
    requires read.requires((state,head,expected.0)),
    ensures profile_result(read,state,head,expected,mismatch,out),
{
    let result = read(state,head,expected.0);
    assert(read.ensures((state,head,expected.0),result));
    let (next,hash) = result?;
    if !facts::identity_text(Some(hash.as_str()),expected.1) {
        return Err(mismatch.to_string());
    }
    Ok(next)
}

pub(crate) fn committed_inputs<'a,S,F:Fn(S,&'a str,&'a str)->Result<(S,String),String>>(
    state:S, head:&'a str, policy:&[u8], committed:&[u8],
    profile:(&'a str,&'a str), initial:Option<(&'a str,&'a str)>, read:F,
) -> (out:Result<S,String>)
    requires policy@ == committed@ ==> read.requires((state,head,profile.0)),
        forall|s:S| initial is Some ==> #[trigger] read.requires((s,head,initial.unwrap().0)),
    ensures if policy@ != committed@ {
        out matches Err(e) && e@ == "local input policy/profile differs from committed HEAD"@
    } else {
        (out is Err && profile_result(&read,state,head,profile,
            "local input policy/profile differs from committed HEAD",out)) ||
        exists|s:S| #[trigger] profile_result(&read,state,head,profile,
            "local input policy/profile differs from committed HEAD",Ok(s))
            && match initial {
                None => out == Ok(s),
                Some(p) => profile_result(&read,s,head,p,"local initial profile differs from committed HEAD",out),
            }
    },
{
    let mismatch = "local input policy/profile differs from committed HEAD";
    if !facts::equal_bytes(policy,committed) { return Err(mismatch.to_string()); }
    let next = committed_profile(&read,state,head,profile,mismatch)?;
    let Some(first) = initial else { return Ok(next); };
    committed_profile(&read,next,head,first,"local initial profile differs from committed HEAD")
}

fn physical_root(parents: usize) -> (initial: bool)
    ensures initial == (parents == 0),
{ parents == 0 }

fn current_context(object: bool, version_two: bool) -> (valid: bool)
    ensures valid == (object && version_two),
{ object && version_two }

/// Even a stale match needs the second age query. Its failure must
/// stop publication instead of silently falling back to the new value.
pub(crate) fn check_freshness<T,A,C,F>(
    previous:T, current:T, object:bool, version_two:bool, cached_age:A, compare:C, current_age:F,
) -> (out:Result<T,String>)
    where A:FnOnce(&T)->Result<bool,String>, C:FnOnce(&T,&T)->bool, F:FnOnce(&T)->Result<bool,String>,
    requires cached_age.requires((&previous,)), compare.requires((&previous,&current)),
        current_age.requires((&current,)),
    ensures if !(object && version_two) {
        out matches Err(e) && e@ == "E_LOCAL_CONTEXT: cached context must be a schema2 object"@
    } else {
        (out matches Err(e) && cached_age.ensures((&previous,),Err(e))) ||
        (exists|fresh:bool| #[trigger] cached_age.ensures((&previous,),Ok(fresh)) && (
            (compare.ensures((&previous,&current),false) && out == Ok(current)) ||
            (compare.ensures((&previous,&current),true) && (
                (out matches Err(e) && current_age.ensures((&current,),Err(e))) ||
                (exists|now:bool| #[trigger] current_age.ensures((&current,),Ok(now))
                    && out == Ok(if fresh && now { previous } else { current }))
            ))
        ))
    },
{
    if !current_context(object, version_two) {
        return Err("E_LOCAL_CONTEXT: cached context must be a schema2 object".to_string());
    }
    let fresh = cached_age(&previous)?;
    assert(cached_age.ensures((&previous,),Ok(fresh)));
    let same = compare(&previous,&current);
    let now = same && current_age(&current)?;
    if reuse_cached_observation(fresh,same,now) { Ok(previous) } else { Ok(current) }
}

fn input_arguments(args: &[String]) -> (valid: bool)
    ensures valid == (args.len() == 3 && args@[0]@ == "check-inputs"@ && args@[1]@ == "--config"@),
{
    args.len() == 3 && args[0].as_str() == "check-inputs" && args[1].as_str() == "--config"
}

fn bounded_request(size: usize) -> (valid: bool)
    ensures valid == (size <= 67108864),
{ size <= 64 * 1024 * 1024 }

/// Read at most one byte beyond the limit so a truncated prefix is never decoded.
pub fn request_bytes<R>(args:&[String], read:R) -> (out:Result<Vec<u8>,String>)
    where R:FnOnce(u64)->Result<Vec<u8>,String>,
    requires read.requires((67108865u64,)),
    ensures if args.len()!=3 || args@[0]@!="check-inputs"@ || args@[1]@!="--config"@ {
        out.is_err() && (out->Err_0)@ == "check-inputs requires its registered worktree --config"@
    } else {
        match out {
            Ok(raw) => raw.len() <= 67108864 && read.ensures((67108865u64,),Ok(raw)),
            Err(e) => read.ensures((67108865u64,),Err(e)) ||
                (e@ == "check input request exceeds bound"@ &&
                    exists|raw:Vec<u8>| #[trigger] read.ensures((67108865u64,),Ok(raw))
                        && raw.len() > 67108864),
        }
    },
{
    if !input_arguments(args) {
        return Err("check-inputs requires its registered worktree --config".to_string());
    }
    let raw = read(64 * 1024 * 1024 + 1)?;
    assert(read.ensures((67108865u64,),Ok(raw)));
    if !bounded_request(raw.len()) {
        return Err("check input request exceeds bound".to_string());
    }
    Ok(raw)
}

/// Only the suffix is a dependency of the report itself. A failed or changed
/// second observation cannot be handed off as evidence for the first one.
pub fn bind_report<'a,T,F>(rows:&'a [T], expected:&str, reread:Result<String,String>,
    register:Option<F>) -> (out:Result<String,String>)
    where F:FnOnce(&'a [T])->Result<(),String>,
    requires rows.len()>0,
        forall|f:F, tail:&'a [T]| register == Some(f) && tail@ == rows@.skip(1)
            ==> #[trigger] f.requires((tail,)),
    ensures match reread {
        Err(e) => out == Err::<String,String>(e),
        Ok(hash) => if hash@ != expected@ {
            out.is_err() && (out->Err_0)@ == "prepared report changed during handoff"@
        } else {
            match register {
                None => out == Ok::<String,String>(hash),
                Some(f) => exists|tail:&'a [T]| #[trigger] tail@ == rows@.skip(1) &&
                    ((out.is_err() && f.ensures((tail,),Err(out->Err_0))) ||
                        (out == Ok::<String,String>(hash) && f.ensures((tail,),Ok(())))),
            }
        },
    },
{
    let hash = reread?;
    if hash.as_str() != expected {
        return Err("prepared report changed during handoff".to_string());
    }
    if let Some(f) = register {
        let tail = &rows[1..];
        assert(tail@ =~= rows@.skip(1));
        assert(f.requires((tail,)));
        f(tail)?;
    }
    Ok(hash)
}

/// Hash the encoded request before using report fields. A missing field or
/// failed context decode must stop the response before decoding the scope.
pub(crate) fn prepared_response<E,H,C,S>(
    request:Result<Vec<u8>,String>, hash:H, source:&str,
    profile:Option<&str>, base:Option<&str>, candidate:Option<&str>, initial:Option<bool>,
    context:C, scope:S, originals:Vec<Original>, evidence:E,
) -> (out:Result<PreparedCheck<E>,String>)
    where H:FnOnce(&Vec<u8>)->String, C:FnOnce()->Result<Option<Context>,String>,
        S:FnOnce()->Result<Option<Scope>,String>,
    requires
        forall|raw:Vec<u8>| request == Ok::<_,String>(raw) ==> #[trigger] hash.requires((&raw,)),
        request is Ok && profile is Some && candidate is Some && initial is Some ==> context.requires(()),
        forall|c:Option<Context>| request is Ok && profile is Some && candidate is Some
            && initial is Some && #[trigger] context.ensures((),Ok(c)) ==> scope.requires(()),
    ensures match request {
        Err(e) => out matches Err(err) && err == e,
        Ok(raw) => if profile is None { out matches Err(e) && e@ == "profile missing"@ }
            else if candidate is None { out matches Err(e) && e@ == "candidate missing"@ }
            else if initial is None { out matches Err(e) && e@ == "initial missing"@ }
            else { match out {
                Err(e) => context.ensures((),Err(e)) || exists|c:Option<Context>|
                    #[trigger] context.ensures((),Ok(c)) && scope.ensures((),Err(e)),
                Ok(p) => p.schema@ == "chrono-check-inputs/v1"@
                    && hash.ensures((&raw,),p.request_sha256) && p.source@ == source@
                    && p.profile@ == profile.unwrap()@ && p.candidate@ == candidate.unwrap()@
                    && p.initial == initial.unwrap()
                    && (match base {
                        None => p.base is None,
                        Some(b) => p.base matches Some(s) && s@ == b@,
                    })
                    && context.ensures((),Ok(p.context)) && scope.ensures((),Ok(p.scope))
                    && p.originals == originals && p.evidence == evidence,
            } },
    },
{
    let raw = request?;
    let request_sha256 = hash(&raw);
    let Some(profile) = profile else { return Err("profile missing".to_string()); };
    let Some(candidate) = candidate else { return Err("candidate missing".to_string()); };
    let Some(initial) = initial else { return Err("initial missing".to_string()); };
    let context_result = context();
    assert(context.ensures((),context_result));
    let decoded = context_result?;
    let selection = scope()?;
    Ok(PreparedCheck {
        schema:"chrono-check-inputs/v1".to_string(),
        request_sha256, source:source.to_string(), profile:profile.to_string(),
        base:match base { Some(b) => Some(b.to_string()), None => None },
        candidate:candidate.to_string(), initial, context:decoded, scope:selection,
        originals, evidence,
    })
}

pub(crate) fn scoped_check_profile(schema: Option<&str>) -> (scoped: bool)
    ensures scoped == (facts::names(schema, "chrono-ci-check/v1"@)
        || facts::names(schema, "chrono-ci-check/v2"@) || facts::names(schema, "chrono-ci-check/v3"@)),
{
    facts::identity_text(schema, "chrono-ci-check/v1")
        || facts::identity_text(schema, "chrono-ci-check/v2")
        || facts::identity_text(schema, "chrono-ci-check/v3")
}

pub(crate) fn full_check_origin<'a>(
    schema: Option<&str>, destination_matches: bool, role: Option<&str>, reference: Option<&'a str>,
) -> (out: Result<&'a str,String>)
    ensures if facts::names(schema, "chrono-worktree-origin/v1"@) && destination_matches
        && (facts::names(role, "integration"@) || facts::names(role, "delivery"@)) {
        match reference {
            Some(path) => out == Ok::<&str,String>(path),
            None => out matches Err(e) && e@ == "origin birth report reference missing"@,
        }
    } else {
        out matches Err(e) && e@ == "invalid full check origin identity/role"@
    },
{
    if !facts::identity_text(schema, "chrono-worktree-origin/v1") || !destination_matches
        || !(facts::identity_text(role, "integration") || facts::identity_text(role, "delivery")) {
        return Err("invalid full check origin identity/role".to_string());
    }
    let Some(path) = reference else {
        return Err("origin birth report reference missing".to_string());
    };
    Ok(path)
}

/// A path error prevents reading. Only the bytes whose digest matched the origin
/// may reach the decoder. Hand that same digest to the report writer.
pub(crate) fn read_birth<'a,T,R,D>(
    path: &'a str, checked: Result<(),String>, expected: Option<&str>, read: R, decode: D,
) -> (out: Result<(T,String),String>)
    where R: FnOnce(&'a str) -> Result<(Vec<u8>,String),String>,
          D: FnOnce(Vec<u8>) -> Result<T,String>,
    requires checked.is_ok() ==> read.requires((path,)),
        forall|raw:Vec<u8>, digest:String| checked.is_ok()
            && #[trigger] read.ensures((path,),Ok((raw,digest))) && facts::names(expected,digest@)
            ==> decode.requires((raw,)),
    ensures match checked {
        Err(e) => out == Err::<(T,String),String>(e),
        Ok(()) =>
            (out matches Err(e) && read.ensures((path,),Err(e))) ||
            exists|raw:Vec<u8>, digest:String| #[trigger] read.ensures((path,),Ok((raw,digest))) &&
                if !facts::names(expected,digest@) {
                    out matches Err(e) && e@ == "full check origin birth report drift"@
                } else { match out {
                    Err(e) => decode.ensures((raw,),Err(e)),
                    Ok((value,hash)) => hash == digest && decode.ensures((raw,),Ok(value)),
                } },
    },
{
    checked?;
    let (raw,digest) = read(path)?;
    assert(read.ensures((path,),Ok((raw,digest))));
    if !facts::identity_text(expected, digest.as_str()) {
        return Err("full check origin birth report drift".to_string());
    }
    let value = decode(raw)?;
    assert(decode.ensures((raw,),Ok(value)));
    Ok((value,digest))
}

pub(crate) fn full_check_birth(
    status: Option<&str>, destination_matches: bool, fork_matches_base: bool, processes_array: bool,
) -> (out: Result<(),String>)
    ensures if (facts::names(status, "created"@) || facts::names(status, "reconstructed"@))
        && destination_matches && fork_matches_base && processes_array {
        out == Ok::<(),String>(())
    } else {
        out matches Err(e) && e@ == "full check origin does not reference successful creation"@
    },
{
    if (facts::identity_text(status, "created") || facts::identity_text(status, "reconstructed"))
        && destination_matches && fork_matches_base && processes_array {
        Ok(())
    } else {
        Err("full check origin does not reference successful creation".to_string())
    }
}

/// A configured collector owns the pair. Only an unconfigured check may
/// reuse an origin path, after both path and file checks in that order.
pub(crate) fn context_pair<'a,G,C,V,I>(
    program:Option<&'a str>, origin:Option<&'a str>, capture:C, validate:V, identify:I,
) -> (out:Result<Option<(String,Option<G>)>,String>)
    where C:FnOnce(&'a str)->Result<(String,Option<G>),String>,
          V:FnOnce(&'a str)->Result<(),String>, I:FnOnce(&'a str)->Result<(),String>,
    requires forall|p:&'a str| program == Some(p) ==> #[trigger] capture.requires((p,)),
        forall|p:&'a str| program.is_none() && origin == Some(p) ==> #[trigger] validate.requires((p,)),
        forall|p:&'a str| program.is_none() && origin == Some(p) && validate.ensures((p,),Ok(()))
            ==> #[trigger] identify.requires((p,)),
    ensures match program {
        Some(p) => match out {
            Err(e) => capture.ensures((p,),Err(e)),
            Ok(Some(pair)) => capture.ensures((p,),Ok(pair)),
            _ => false,
        },
        None => match origin {
            None => out == Ok::<Option<(String,Option<G>)>,String>(None),
            Some(p) => (out matches Err(e) && validate.ensures((p,),Err(e))) ||
                (validate.ensures((p,),Ok(())) &&
                    ((out matches Err(e) && identify.ensures((p,),Err(e))) ||
                     (identify.ensures((p,),Ok(())) && (out matches Ok(Some((path,None))) && path@ == p@)))),
        },
    },
{
    if let Some(p) = program {
        let pair = capture(p)?;
        return Ok(Some(pair));
    }
    let Some(path) = origin else { return Ok(None); };
    validate(path)?;
    identify(path)?;
    Ok(Some((path.to_string(),None)))
}

/// Keep the pair lease with the caller through inventory registration.
/// The context passed here is the retained one, after any cache reuse.
pub(crate) fn bind_pair<'a,G,T,F>(
    guard:G, owner:Option<T>, context:&'a str, pair:Option<&'a str>, register:F,
) -> (out:Result<G,String>)
    where F:FnOnce(T,&'a str,&'a str)->Result<(),String>,
    requires forall|o:T,p:&'a str| owner == Some(o) && pair == Some(p)
        ==> #[trigger] register.requires((o,context,p)),
    ensures match (owner,pair) {
        (Some(o),Some(p)) => match out {
            Err(e) => register.ensures((o,context,p),Err(e)),
            Ok(g) => g == guard && register.ensures((o,context,p),Ok(())),
        },
        _ => out == Ok::<G,String>(guard),
    },
{
    if let (Some(o),Some(p)) = (owner,pair) {
        register(o,context,p)?;
    }
    Ok(guard)
}

/// Publish exactly the retained bytes and keep their file identity separate
/// from the canonical digest of the selected (possibly cached) document.
pub(crate) fn project_context<'a,T,R,P,D,H>(
    retained:String, target:&'a str, selected:&'a T, read:R, publish:P, digest:D, hash:H,
) -> (out:Result<Context,String>)
    where R:FnOnce(&String)->Result<Vec<u8>,String>,
        P:FnOnce(&'a str,&Vec<u8>)->Result<(),String>,
        D:FnOnce(&'a T)->Result<String,String>, H:FnOnce(&Vec<u8>)->String,
    requires read.requires((&retained,)),
        forall|raw:Vec<u8>| #[trigger] read.ensures((&retained,),Ok(raw))
            ==> publish.requires((target,&raw)),
        forall|raw:Vec<u8>| read.ensures((&retained,),Ok(raw))
            && #[trigger] publish.ensures((target,&raw),Ok(())) ==> digest.requires((selected,)),
        forall|raw:Vec<u8>,id:String| read.ensures((&retained,),Ok(raw))
            && #[trigger] publish.ensures((target,&raw),Ok(()))
            && #[trigger] digest.ensures((selected,),Ok(id)) ==> hash.requires((&raw,)),
    ensures
        (out matches Err(e) && read.ensures((&retained,),Err(e))) ||
        exists|raw:Vec<u8>| #[trigger] read.ensures((&retained,),Ok(raw)) && (
            (out matches Err(e) && publish.ensures((target,&raw),Err(e))) ||
            (publish.ensures((target,&raw),Ok(())) && match out {
                Err(e) => digest.ensures((selected,),Err(e)),
                Ok(c) => c.path == retained && c.raw == raw
                    && digest.ensures((selected,),Ok(c.semantic_digest))
                    && hash.ensures((&raw,),c.sha256),
            })
        ),
{
    let raw = read(&retained)?;
    assert(read.ensures((&retained,),Ok(raw)));
    publish(target,&raw)?;
    let semantic_digest = digest(selected)?;
    assert(digest.ensures((selected,),Ok(semantic_digest)));
    let sha256 = hash(&raw);
    Ok(Context { path:retained, raw, sha256, semantic_digest })
}

pub(crate) fn context_originals<'a>(
    context: Option<&'a str>, origin: Option<&'a str>, birth: Option<&'a str>,
) -> (paths: [Option<&'a str>; 3])
    ensures paths@ == seq![context, origin, birth],
{
    [context, origin, birth]
}

/// An absent optional path consumes its slot without reading or appending.
fn append_original<'a,T,F>(mut rows:Vec<T>, path:Option<&'a str>, read:F)
    -> (out:Result<Vec<T>,String>)
    where F:FnOnce(&'a str)->Result<T,String>,
    requires rows.len()<usize::MAX, forall|p:&'a str| read.requires((p,)),
    ensures match path {
        None=>out==Ok(rows),
        Some(p)=>match out {
            Err(e)=>read.ensures((p,),Err(e)),
            Ok(next)=>exists|row:T| #[trigger] read.ensures((p,),Ok(row)) && next@==rows@.push(row),
        },
    },
{
    if let Some(p)=path {
        rows.push(read(p)?);
    }
    Ok(rows)
}

pub fn accepts_input_entry(expected: &str, observed: &str, regular: bool) -> (valid: bool)
    ensures valid == (regular && expected@ == observed@),
{
    regular && expected == observed
}

pub open spec fn usable_input_component(value: &str) -> bool {
    value@ != ""@ && value@ != "."@ && value@ != ".."@ && value@ != ".git"@
}

/// The caller passes the path split at every slash, including empty components.
pub fn dedicated_input_path(parts: &[&str]) -> (valid: bool)
    ensures valid == (parts.len() >= 4 && parts@[0]@ == ".chrono-harness"@
        && parts@[1]@ == "state"@
        && forall|i: int| 2 <= i < parts.len() ==> usable_input_component(parts@[i])),
{
    if parts.len() < 4 || parts[0] != ".chrono-harness"
        || parts[1] != "state" { return false; }
    let mut i = 2;
    while i < parts.len()
        invariant 2 <= i <= parts.len(),
            forall|j: int| 2 <= j < i ==> usable_input_component(parts@[j]),
        decreases parts.len() - i,
    {
        let part = parts[i];
        if part == "" || part == "."
            || part == ".." || part == ".git" {
            return false;
        }
        i += 1;
    }
    true
}

pub fn unchanged_input(first: Option<(&str, u64)>, last: Option<(&str, u64)>) -> (same: bool)
    ensures same == match (first, last) {
        (Some((a, n)), Some((b, m))) => a@ == b@ && n == m,
        (None, None) => true,
        _ => false,
    },
{
    match (first, last) {
        (Some((a, n)), Some((b, m))) => a == b && n == m,
        (None, None) => true,
        _ => false,
    }
}

pub fn full_paths_distinct(origin: &str, context: &str, manifest: &str) -> (valid: bool)
    ensures valid == (origin@ != context@ && origin@ != manifest@ && context@ != manifest@),
{
    origin != context && origin != manifest && context != manifest
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{Config, configuration, start};
#[cfg(not(verus_keep_ghost))]
pub(crate) mod local_pair;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod observation_age;
#[cfg(not(verus_keep_ghost))]
use crate::document as wire;
#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::{
    document::{decode, file_identity, no_symlink_parents},
    prepared::{
        self, Context, InputRequest, Original, PreparedCheck, Scope, Selection, artifact_path,
    },
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs,
    io::{Read, Write},
    path::Path,
};
#[cfg(not(verus_keep_ghost))]
use time::{OffsetDateTime, format_description::well_known::Rfc3339};

verus! {
/// 完整检查登记创建原件和上下文。范围检查只登记收集清单。
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(untagged, deny_unknown_fields))]
pub enum InputPolicy<R> {
    Full(FullInputs<R>),
    Scoped {
        collection_manifest: String,
        #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
        optional_input_file: Option<String>,
    },
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct FullInputs<R> {
    #[cfg_attr(not(verus_keep_ghost), serde(default = "default_observation_age_program"))]
    pub observation_age_program: String,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub inputs_program: Option<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub optional_input_file: Option<String>,
    pub origin_path: String,
    pub context_path: String,
    pub collection_manifest: String,
    pub roles: R,
}

fn default_observation_age_program() -> (out:String)
    ensures out@ == "chrono-judge-workflow"@,
{ "chrono-judge-workflow".to_string() }

impl<R> InputPolicy<R> {
    pub fn optional_input_file(&self) -> (out: Option<&str>)
        ensures ({
            let name = match self {
                Self::Full(p) => p.optional_input_file,
                Self::Scoped { optional_input_file, .. } => *optional_input_file,
            };
            match name {
                Some(value) => out.is_some() && out.unwrap()@ == value@,
                None => out.is_none(),
            }
        }),
    {
        let name = match self {
            Self::Full(p) => &p.optional_input_file,
            Self::Scoped { optional_input_file, .. } => optional_input_file,
        };
        match name { Some(value) => Some(value.as_str()), None => None }
    }

    pub fn collection_manifest(&self) -> (out: &str)
        ensures out@ == match self {
            Self::Full(p) => p.collection_manifest@,
            Self::Scoped { collection_manifest, .. } => collection_manifest@,
        },
    {
        match self {
            Self::Full(p) => p.collection_manifest.as_str(),
            Self::Scoped { collection_manifest, .. } => collection_manifest.as_str(),
        }
    }
}

/// A unit carries the request's name. Only collection needs the registered manifest.
pub(crate) fn requested_scope<R>(selection:&Selection, policy:Option<&InputPolicy<R>>)
    -> (out:Result<Option<Scope>,&'static str>)
    ensures match selection {
        Selection::All => out == Ok::<_,&str>(None),
        Selection::Unit { unit } => out matches Ok(Some(Scope::Unit { unit: name }))
            && name@ == unit@,
        Selection::Collect => match policy {
            None => out matches Err(e) && e@ == "local collection manifest binding missing"@,
            Some(p) => out matches Ok(Some(Scope::Collect { manifest }))
                && manifest@ == match p {
                    InputPolicy::Full(full) => full.collection_manifest@,
                    InputPolicy::Scoped { collection_manifest, .. } => collection_manifest@,
                },
        },
    },
{
    match selection {
        Selection::All => Ok(None),
        Selection::Unit { unit } => Ok(Some(Scope::Unit { unit: unit.clone() })),
        Selection::Collect => {
            let Some(p) = policy else { return Err("local collection manifest binding missing"); };
            Ok(Some(Scope::Collect { manifest: p.collection_manifest().to_string() }))
        },
    }
}

/// A missing collection manifest is the first error even when the full
/// profile also lacks an origin. Lightweight profiles need no origin.
pub(crate) fn profile_scope<'a,R>(schema:Option<&str>, selection:&Selection,
    policy:Option<&'a InputPolicy<R>>)
    -> (out:Result<(Option<Scope>,Option<&'a FullInputs<R>>),&'static str>)
    ensures ({
        let light = facts::names(schema, "chrono-ci-check/v1"@)
            || facts::names(schema, "chrono-ci-check/v2"@)
            || facts::names(schema, "chrono-ci-check/v3"@);
        if selection is Collect && policy is None {
            out matches Err(e) && e@ == "local collection manifest binding missing"@
        } else if !light && policy is None {
            out matches Err(e) && e@ == "full local check context/origin binding missing"@
        } else if !light && policy.unwrap() is Scoped {
            out matches Err(e) && e@ == "full local check requires a registered branch origin and context"@
        } else {
            out matches Ok((scope,full))
                && (if light { full.is_none() } else {
                    policy.unwrap() matches InputPolicy::Full(p) && full matches Some(f) && *f == p
                })
                && match selection {
                    Selection::All => scope.is_none(),
                    Selection::Unit { unit } => scope matches Some(Scope::Unit { unit: name })
                        && name@ == unit@,
                    Selection::Collect => scope matches Some(Scope::Collect { manifest })
                        && manifest@ == match policy.unwrap() {
                            InputPolicy::Full(p) => p.collection_manifest@,
                            InputPolicy::Scoped { collection_manifest, .. } => collection_manifest@,
                        },
                }
        }
    }),
{
    let scope = requested_scope(selection,policy)?;
    if scoped_check_profile(schema) { return Ok((scope,None)); }
    match policy {
        None => Err("full local check context/origin binding missing"),
        Some(InputPolicy::Scoped { .. }) =>
            Err("full local check requires a registered branch origin and context"),
        Some(InputPolicy::Full(p)) => Ok((scope,Some(p))),
    }
}

/// Each path check refers to the actual policy field. The native adapters
/// project path components, UTF-8 program bytes and the ordered role map.
#[verifier::prophetic]
pub open spec fn full_admission<R,A:Fn(&String)->Result<(),String>,
    P:FnOnce(&Option<String>)->bool, K:FnOnce(&R)->bool>(
    p:&FullInputs<R>, artifact:A, program:P, roles:K, out:Result<(),String>,
) -> bool {
    let distinct = p.origin_path@ != p.context_path@ && p.origin_path@ != p.collection_manifest@
        && p.context_path@ != p.collection_manifest@;
    (program.ensures((&p.inputs_program,),false) && (out matches Err(e)
        && e@ == "full input capture requires a nonempty program"@))
    || (program.ensures((&p.inputs_program,),true) && (
        (out.is_err() && artifact.ensures((&p.origin_path,),out))
        || (artifact.ensures((&p.origin_path,),Ok(())) && (
            (out.is_err() && artifact.ensures((&p.context_path,),out))
            || (artifact.ensures((&p.context_path,),Ok(())) && match out {
                Ok(()) => distinct && roles.ensures((&p.roles,),true),
                Err(e) => e@ == "invalid local check origin/context/role binding"@
                    && (!distinct || roles.ensures((&p.roles,),false)),
            })
        ))
    ))
}

pub(crate) fn admit_policy<R,A,P,K,D>(
    policy:&InputPolicy<R>, artifact:A, dedicated:D, program:P, roles:K,
) -> (out:Result<(),String>)
    where A:Fn(&String)->Result<(),String>, D:FnOnce(&String)->bool,
        P:FnOnce(&Option<String>)->bool, K:FnOnce(&R)->bool,
    requires forall|s:&String| artifact.requires((s,)),
        forall|s:&String| dedicated.requires((s,)),
        forall|s:&Option<String>| program.requires((s,)),
        forall|r:&R| roles.requires((r,)),
    ensures ({
        let (manifest,input) = match policy {
            InputPolicy::Full(p) => (p.collection_manifest,p.optional_input_file),
            InputPolicy::Scoped{collection_manifest,optional_input_file} =>
                (*collection_manifest,*optional_input_file),
        };
        let next = match policy {
            InputPolicy::Full(p) => full_admission(p,artifact,program,roles,out),
            InputPolicy::Scoped{..} => out.is_ok(),
        };
        (out.is_err() && artifact.ensures((&manifest,),out))
        || (artifact.ensures((&manifest,),Ok(())) && match input {
            None => next,
            Some(path) => (out.is_err() && artifact.ensures((&path,),out)) ||
                (artifact.ensures((&path,),Ok(())) && (
                    (dedicated.ensures((&path,),false) && (out matches Err(e)
                        && e@ == "single-file input must name a file in a dedicated state directory"@))
                    || (dedicated.ensures((&path,),true) && next)
                )),
        })
    }),
{
    let (manifest,input) = match policy {
        InputPolicy::Full(p) => (&p.collection_manifest,&p.optional_input_file),
        InputPolicy::Scoped{collection_manifest,optional_input_file} =>
            (collection_manifest,optional_input_file),
    };
    artifact(manifest)?;
    if let Some(path) = input {
        artifact(path)?;
        if !dedicated(path) {
            return Err("single-file input must name a file in a dedicated state directory".to_string());
        }
    }
    let InputPolicy::Full(p) = policy else { return Ok(()); };
    if !program(&p.inputs_program) {
        return Err("full input capture requires a nonempty program".to_string());
    }
    artifact(&p.origin_path)?;
    artifact(&p.context_path)?;
    if !full_paths_distinct(p.origin_path.as_str(), p.context_path.as_str(), manifest.as_str())
        || !roles(&p.roles) {
        return Err("invalid local check origin/context/role binding".to_string());
    }
    Ok(())
}


fn identity(value: &(String, u64)) -> (out: (&str, u64))
    ensures out.0@ == value.0@ && out.1 == value.1,
{ (value.0.as_str(), value.1) }

pub fn verify_input_identity(first:&Option<(String,u64)>, observed:Result<Option<(String,u64)>,String>)
    -> (out:Result<(),String>)
    ensures match observed {
        Err(e) => out == Err(e),
        Ok(last) => if match (*first,last) {
            (Some(a),Some(b)) => a.0@ == b.0@ && a.1 == b.1,
            (None,None) => true,
            _ => false,
        } { out == Ok::<(),String>(()) }
        else { out.is_err() && (out->Err_0)@ == "declared input changed during local preparation"@ },
    },
{
    let last = observed?;
    let initial = match first { Some(v) => Some(identity(v)), None => None };
    let current = match &last { Some(v) => Some(identity(v)), None => None };
    if !unchanged_input(initial,current) {
        return Err("declared input changed during local preparation".to_string());
    }
    Ok(())
}
}

#[cfg(not(verus_keep_ghost))]
pub type Policy = InputPolicy<BTreeMap<String, String>>;
#[cfg(not(verus_keep_ghost))]
pub type FullPolicy = FullInputs<BTreeMap<String, String>>;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 55809e74311ebef61eaa9fb2803ed5a5227f30d11897601310ece317cfe1d8a6 Supply admit_policy with artifact_path, split components for dedicated_input_path, UTF-8 for capture_program and ordered map entries for input_roles.
pub(crate) fn validate(policy: &Policy) -> Result<(), String> {
    admit_policy(
        policy,
        |path| artifact_path(path),
        |path| dedicated_input_path(&path.split('/').collect::<Vec<_>>()),
        |name| capture_program(name.as_deref().map(str::as_bytes)),
        |roles| {
            input_roles(
                &roles
                    .iter()
                    .map(|(k, v)| (k.as_str(), v.as_str()))
                    .collect::<Vec<_>>(),
            )
        },
    )
}
/// A declared subdirectory in the existing state area may contain only its optional data file.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b3b7ac72e91c0fbf51914262be021a61e7f3abed2f92c500994479fd75bc637 Map read_dir via optional_read. Supply one native observation per observe_entries step, using accepts_input_entry before file_identity.
pub fn observe_input_directory(root: &Path, path: &str) -> Result<Option<(String, u64)>, String> {
    let file = no_symlink_parents(root, path)?;
    let parent = file.parent().ok_or("missing declared input directory")?;
    let name = file
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or("invalid declared filename")?;
    let Some(entries) = optional_read(
        fs::read_dir(parent).map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e)),
    )
    .map_err(|e| format!("read {}: {e}", parent.display()))?
    else {
        return Ok(None);
    };
    let mut observations = entries.map(|item| {
        let item = item.map_err(|e| e.to_string())?;
        let actual = item.file_name();
        let kind = item.file_type().map_err(|e| e.to_string())?;
        if !accepts_input_entry(name, actual.to_str().unwrap_or(""), kind.is_file()) {
            return Err(format!(
                "unexpected installation data entry: {}",
                item.path().display()
            ));
        }
        file_identity(&file)
    });
    crate::verified_lifecycle::observe_entries(&mut crate::NativeAttempts(|()| observations.next()))
}

/// Replaying a completed recovery reuses the first finalized producer report.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0e5f42c3128bc7be756f3aa75eb14d8af8df4dd3c294ab58a66b32018c5d0d55 Bind filesystem reads and JSON comparisons for resumption_fields to same_resumption, then pass the selected report to publish_origin through publish_resumption.
pub fn publish_resumed_origin(source: &Path, report: &Value, p: &FullPolicy) -> Result<(), String> {
    let root = Path::new(
        report["destination"]
            .as_str()
            .ok_or("origin destination missing")?,
    );
    let current = no_symlink_parents(root, &p.origin_path)?;
    let bytes =
        optional_read(fs::read(current).map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e)))
            .map_err(|e| e.to_string())?;
    let birth = bytes
        .map(|bytes| {
            let origin: Value = decode(&bytes)?;
            let path = origin["birth_report"]
                .as_str()
                .ok_or("missing existing origin producer")?;
            artifact_path(path)?;
            decode::<Value>(&fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?)
        })
        .transpose()?;
    let first = birth.as_ref().map(|doc| {
        let fields = resumption_fields();
        let same = same_resumption(
            doc["operation"].as_str(),
            doc["status"].as_str(),
            doc["prior_report"]["receipt"] == report["prior_report"]["receipt"],
            doc["source_root"] == report["source_root"],
            |i| doc[fields[i]] == report[fields[i]],
        );
        (doc, same)
    });
    publish_resumption(report, first, |selected| {
        publish_origin(source, selected, p)
    })
}

/// Publish the final original producer report in the destination, then its exact association.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ac1fdcd169f0884ec0fa6892b7b8e9b5648a48f4cb70faa3d513817a2f069d3b Project the three JSON strings and exact role lookup into publish_fields. Read finalized bytes and supply equality and both native writes to publish_association.
pub fn publish_origin(source: &Path, report: &Value, p: &FullPolicy) -> Result<(), String> {
    publish_fields(
        report["destination"].as_str(),
        report["creation_kind"].as_str(),
        report["report_path"].as_str(),
        |kind| p.roles.get(kind).map(String::as_str),
        |destination, role, original| {
            let root = Path::new(destination);
            let bytes =
                fs::read(no_symlink_parents(source, original)?).map_err(|e| e.to_string())?;
            let matches = decode::<Value>(&bytes)? == *report;
            let hash = sha256(&bytes);
            let path = format!(".chrono-harness/state/origins/{hash}.json");
            publish_association(
                matches,
                "origin report differs from actual finalized producer output".into(),
                || publish(root, &path, &bytes, false),
                || {
                    let origin = json!({"schema":"chrono-worktree-origin/v1","destination":root,"birth_report":path,"birth_sha256":hash,"run_kind":role,"integration_evidence":null,"retained_inputs":null});
                    publish(
                        root,
                        &p.origin_path,
                        &serde_json::to_vec(&origin).map_err(|e| e.to_string())?,
                        false,
                    )
                },
            )
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 927cf8a8c56838887bbb6235b17de47e2004d092cda69531087fe900176362a9 Bind native existence, byte comparison and tempfile persistence modes to publish_output.
pub fn publish(root: &Path, path: &str, bytes: &[u8], replace: bool) -> Result<(), String> {
    let target = no_symlink_parents(root, path)?;
    publish_output(
        target.exists(),
        replace,
        || Ok(fs::read(&target).map_err(|e| e.to_string())? == bytes),
        |overwrite| {
            let parent = target.parent().ok_or("output parent")?;
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
            let mut f = tempfile::NamedTempFile::new_in(parent).map_err(|e| e.to_string())?;
            f.write_all(bytes).map_err(|e| e.to_string())?;
            if overwrite {
                f.persist(&target).map_err(|e| e.to_string())?;
            } else {
                f.persist_noclobber(&target).map_err(|e| e.to_string())?;
            }
            Ok(())
        },
        || format!("producer output collision: {path}"),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 949f93335145b79a5f704653ac219a80cc9a1ec672fc96d15ffe4ee50079880d Read the mandatory report then replay context_originals through append_original with the native artifact reader.
pub fn prepared_originals(root: &Path, report: &Value) -> Result<Vec<prepared::Original>, String> {
    let first = prepared::original(root, report["report_path"].as_str().ok_or("report path")?)?;
    let paths = context_originals(
        report["check_context"]["path"].as_str(),
        report["origin"]["path"].as_str(),
        report["origin"]["birth_report"].as_str(),
    );
    crate::verified_lifecycle::replay_entries(vec![first], paths.len(), |rows, i| {
        append_original(rows, paths[i], |path| prepared::original(root, path))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f6f34654c6d70a7899582247bd0449c2b4c83d0267d6d4fa23c60a1d184f7960 Supply captured HEAD, policy bytes and profile paths, hashes and Git reads to committed_inputs. Bind parent, Git and workflow observations to physical_root, local_fetch (Git check, fetch and revision commands plus native report fields), release_fetch, full_check_origin, read_birth (path validation, original bytes, SHA-256 and JSON decoding), full_check_birth, birth_context, context_pair (registered collector, origin path, file identity and JSON insertion), bind_pair (retained context, pair, inventory RPC and lease drop), project_context (path validation, read, projection write and origin receipt, JCS and SHA-256), cached_context (scope, checked path, native read and NotFound status, JSON decode), check_freshness (schema fields, workflow replies and JSON equality after replacing observed_at), verify_input_identity and finish_preparation. Supply the profile schema, selection and policy to profile_scope. Bind feature_origin and selected_target to branch, role and target observations before the single local_fetch. Read origin and birth once under the full policy and serialize its scope. Pass the first original, reread digest and optional inventory call to bind_report. Serialize the returned context and use its semantic digest for the observation carried from report to response.
fn produce(
    req: &InputRequest,
    path: &str,
    config: Config,
    bytes: &[u8],
) -> Result<PreparedCheck<Value>, String> {
    req.validate(&config)?;
    if !facts::identity_text(Some(&config.host_config), &req.host_config) {
        return Err("local input source/host binding mismatch".into());
    }
    let _read_scope = crate::retention::read_scope(&req.host_root)?;
    let retention = crate::retention::Inventory::adopted(&req.host_root)?;
    let consumer = retention
        .as_ref()
        .map(|_| {
            crate::retention::unique_path(&req.host_root, "local-inputs-", "")
                .map(|path| path.file_name().unwrap().to_str().unwrap().to_string())
        })
        .transpose()?;
    let report = start::with_report_for_consumer(
        &req.host_root,
        path,
        config,
        bytes,
        "check-inputs",
        "prepared",
        consumer.as_deref(),
        |_, _| Ok((req.host_root.clone(), ())),
        |r, token, report, ()| {
            let root = &req.host_root;
            let observed = r.checkout_identity(root)?;
            let candidate = observed.head;
            let top = fs::canonicalize(&observed.top).map_err(|e| e.to_string())?;
            if top != *root {
                return Err("short check cwd must be the actual host root".into());
            }
            let committed = r.blob(root, &candidate, path)?;
            let r = committed_inputs(
                r,
                &candidate,
                bytes,
                &committed,
                (&req.profile, &req.profile_sha256),
                req.initial_profile
                    .as_ref()
                    .map(|p| (p.path.as_str(), p.sha256.as_str())),
                |runner, head, path| {
                    let bytes = runner.blob(root, head, path)?;
                    Ok((runner, sha256(&bytes)))
                },
            )?;
            let (registrations, digest) =
                start::registrations(r, root, &candidate, &req.host_config)?;
            start::registered_policy(&registrations, path, &r.config.report_directory)?;
            let input = r
                .config
                .check_inputs
                .as_ref()
                .and_then(Policy::optional_input_file)
                .map(str::to_owned);
            let observe = || match input.as_deref() {
                Some(path) => observe_input_directory(root, path),
                None => Ok(None),
            };
            let initial_input = observe()?;
            if let Some(path) = &input {
                report["optional_input_file"] = json!({"path":path,"identity":initial_input});
            }
            let verify_input = || verify_input_identity(&initial_input, observe());
            start::check_input_cleanliness(r, root, &candidate, registrations.config())?;
            let parents =
                facts::commit_parents(&r.git(root, &["cat-file", "commit", &candidate])?)?;
            let initial = physical_root(parents.len());
            let selected_profile = req.profile_for(initial)?.to_string();
            report["parents"] = json!(parents);
            report["initial"] = json!(initial);
            report["profile"] = json!(selected_profile);
            let workflow = registrations.workflow();
            let branch = observed
                .branch
                .strip_prefix("refs/heads/")
                .unwrap_or_default();
            let feature = workflow["feature_prefix"]
                .as_str()
                .is_some_and(|p| !p.is_empty() && branch.starts_with(p));
            let finish = |r: &mut start::Runner| {
                finish_preparation(
                    facts::identity_text(Some(&r.oid(root, "HEAD")?), &candidate),
                    "HEAD advanced during local preparation".to_string(),
                    r,
                    |r| {
                        start::check_input_cleanliness(
                            r,
                            root,
                            &candidate,
                            registrations.config(),
                        )?;
                        Ok(r)
                    },
                    verify_input,
                    |r| req.validate(&r.config),
                )
            };
            if initial {
                // A physical root needs no invented or missing remote base.
                finish(r)?;
                report["registry_digest"] = json!(digest);
                report["base"] = Value::Null;
                report["candidate"] = json!(candidate);
                report["check_context"] = Value::Null;
                report["scope"] = Value::Null;
                return Ok(());
            }
            let read_origin = |p: &FullPolicy| -> Result<_, String> {
                let origin_bytes =
                    fs::read(no_symlink_parents(root, &p.origin_path)?).map_err(|e| {
                        format!("missing full check origin receipt {}: {e}", p.origin_path)
                    })?;
                let origin: Value = decode(&origin_bytes)?;
                let birth_path = full_check_origin(
                    origin["schema"].as_str(),
                    origin["destination"] == json!(root),
                    origin["run_kind"].as_str(),
                    origin["birth_report"].as_str(),
                )?;
                let (birth, birth_sha256) = read_birth(
                    birth_path,
                    artifact_path(birth_path),
                    origin["birth_sha256"].as_str(),
                    |path| {
                        let bytes =
                            fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
                        let digest = sha256(&bytes);
                        Ok((bytes, digest))
                    },
                    |bytes| decode::<Value>(&bytes),
                )?;
                full_check_birth(
                    birth["status"].as_str(),
                    birth["destination"] == json!(root),
                    birth["context"]["fork_point"] == birth["base"],
                    birth["processes"].is_array(),
                )?;
                let evidence = json!({"path":p.origin_path,"sha256":sha256(&origin_bytes),
                    "birth_report":birth_path,"birth_sha256":birth_sha256});
                Ok((origin, birth, evidence))
            };
            let association = match r.config.check_inputs.as_ref() {
                Some(Policy::Full(p)) if feature => Some(read_origin(p)?),
                _ => None,
            };
            let target = if let Some((origin, birth, _)) = &association {
                let role = match r.config.check_inputs.as_ref() {
                    Some(Policy::Full(p)) => p.roles.get("feature").map(String::as_str),
                    _ => None,
                };
                let name = crate::verified_lifecycle::feature_origin(
                    branch,
                    birth["branch_ref"].as_str(),
                    birth["creation_kind"].as_str(),
                    origin["run_kind"].as_str(),
                    role,
                    birth["target_ref"]
                        .as_str()
                        .and_then(|r| r.strip_prefix("refs/heads/")),
                    workflow["integration_prefix"]
                        .as_str()
                        .is_some_and(|p| branch.starts_with(p))
                        || workflow["target_branch"] == branch,
                )?;
                let alternate = (workflow["target_branch"] != name).then_some(name);
                Some(start::selected_target(
                    workflow, alternate, "feature", true, false,
                )?)
            } else {
                workflow["target_branch"].as_str()
            };
            let (r, fetched, base) = local_fetch(
                r,
                target,
                token,
                |r, reference| {
                    r.git(root, &["check-ref-format", reference])?;
                    Ok(r)
                },
                |r, reference, fetched, spec| {
                    let remote = r.config.remote.clone();
                    report["remote"] = json!(remote);
                    report["target_ref"] = json!(reference);
                    report["fetch_ref"] = json!(fetched);
                    r.git(
                        root,
                        &[
                            "fetch",
                            "--no-tags",
                            "--no-write-fetch-head",
                            "--refmap=",
                            "--",
                            &remote,
                            spec,
                        ],
                    )?;
                    Ok(r)
                },
                |r, fetched| {
                    let oid = r.oid(root, fetched)?;
                    Ok((r, oid))
                },
            )?;
            release_fetch(
                &mut *r,
                base.as_str(),
                |r, oid| {
                    let peeled = r.oid(root, &format!("{oid}^{{commit}}"))?;
                    Ok((r, peeled))
                },
                |r, oid| {
                    r.git(root, &["update-ref", "-d", &fetched, oid])
                        .map(|_| ())
                },
            )?;
            report["fetch_ref_removed"] = json!(true);
            let profile: Value = decode(
                &fs::read(no_symlink_parents(root, &req.profile)?).map_err(|e| e.to_string())?,
            )?;
            let (scope, full) = profile_scope(
                profile["schema"].as_str(),
                &req.selection,
                r.config.check_inputs.as_ref(),
            )?;
            let context = if let Some(p) = full {
                let p = p.clone();
                let (origin, birth, evidence) = match association {
                    Some(loaded) => loaded,
                    None => read_origin(&p)?,
                };
                let (branch, fork, started) = birth_context(
                    birth["branch_ref"].as_str(),
                    r.text(root, &["symbolic-ref", "--short", "HEAD"])
                        .map(|name| name.trim().to_string()),
                    birth["context"]["fork_point"].as_str(),
                    &birth["branch_started_at"],
                    |oid| r.oid(root, &format!("{oid}^{{commit}}")),
                )?;
                let observed = OffsetDateTime::now_utc();
                let mut ctx = json!({"schema_version":2,"base":base,"candidate":candidate,"dev_tip":base,"branch_ref":branch,"fork_point":fork,"branch_started_at":started,"observed_at":observed.format(&Rfc3339).map_err(|e|e.to_string())?,"operation":"validate.delta","run_kind":origin["run_kind"],"integration_evidence":origin["integration_evidence"]});
                let pair = context_pair(
                    p.inputs_program.as_deref(),
                    origin["retained_inputs"].as_str(),
                    |program| {
                        local_pair::capture(
                            r,
                            root,
                            &req.profile,
                            &p.context_path,
                            &base,
                            &candidate,
                            registrations.config(),
                            scope.as_ref(),
                            program,
                            token,
                            report,
                        )
                    },
                    artifact_path,
                    |path| file_identity(&no_symlink_parents(root, path)?).map(|_| ()),
                )?;
                let pair_guard = pair.and_then(|(path, guard)| {
                    ctx["retained_inputs"] = Value::String(path);
                    guard
                });
                // Independent contributions and collection bind the same exact context.
                // Reuse only a matching current projection; endpoints/origin still come from this producer.
                ctx = cached_context(
                    scope.as_ref(),
                    ctx,
                    || no_symlink_parents(root, &p.context_path),
                    |path| {
                        fs::read(path)
                            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()))
                    },
                    |bytes| decode::<Value>(&bytes),
                    |previous, current| {
                        let object = previous.is_object();
                        let version_two = previous["schema_version"] == 2;
                        let fresh = |context: &Value| {
                            observation_age::check(
                                context,
                                registrations.workflow(),
                                &p.observation_age_program,
                                r.config.timeout_seconds,
                                r.config.output_limit_bytes,
                                &r.environment,
                                |command, input| {
                                    let _custody = crate::retention::forward_scope()?;
                                    let result = crate::process::run_process(root, command, input)?;
                                    Ok((result.exit_code, result.stdout_bytes, result.stderr_bytes))
                                },
                            )
                        };
                        check_freshness(
                            previous,
                            current,
                            object,
                            version_two,
                            |old| fresh(old).map_err(|e| format!("E_LOCAL_CONTEXT: {e}")),
                            |old, new| {
                                let mut comparison = old.clone();
                                comparison["observed_at"] = new["observed_at"].clone();
                                &comparison == new
                            },
                            fresh,
                        )
                    },
                )?;
                // Keep the exact producer context immutable; the configured path is its current projection.
                let retained = prepared::retain(root, "local-context", &ctx)?;
                drop(bind_pair(
                    pair_guard,
                    retention.as_ref(),
                    &retained,
                    ctx["retained_inputs"].as_str(),
                    |owner, context, pair| owner.dependencies_paths(context, &[pair.to_owned()]),
                )?);
                let context = project_context(
                    retained,
                    &p.context_path,
                    &ctx,
                    |path| fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string()),
                    |path, raw| {
                        publish(root, path, raw, true)?;
                        report["origin"] = evidence;
                        Ok(())
                    },
                    wire::digest,
                    |raw| sha256(raw),
                )?;
                report["current_observation"] = json!({"context_digest":context.semantic_digest,"unix_timestamp_nanos":observed.unix_timestamp_nanos().to_string()});
                Some(context)
            } else {
                if let Some((_, _, evidence)) = association {
                    let latest = r.text(root, &["symbolic-ref", "--short", "HEAD"])?;
                    if !facts::identity_text(Some(latest.trim()), branch) {
                        return Err("feature branch changed during local preparation".into());
                    }
                    report["origin"] = evidence;
                }
                None
            };
            finish(r)?;
            report["registry_digest"] = json!(digest);
            report["base"] = json!(base);
            report["candidate"] = json!(candidate);
            report["check_context"] = json!(context);
            report["scope"] = json!(scope);
            Ok(())
        },
    )?;
    if !facts::identity_text(report["status"].as_str(), "prepared") {
        return Err(serde_json::to_string(&report).map_err(|e| e.to_string())?);
    }
    let originals = prepared_originals(&req.host_root, &report)?;
    let first = originals.first().ok_or("report path")?;
    let digest = bind_report(
        &originals,
        &first.sha256,
        file_identity(&no_symlink_parents(&req.host_root, &first.path)?).map(|id| id.0),
        retention.map(|inventory| {
            let path = &first.path;
            move |tail: &[prepared::Original]| {
                let paths = tail.iter().map(|row| row.path.clone()).collect::<Vec<_>>();
                inventory.dependencies_paths(path, &paths)
            }
        }),
    )?;
    let mut evidence = json!({"report_path":first.path,"report_sha256":digest,"origin":report["origin"],"remote":report["remote"],"target_ref":report["target_ref"]});
    if let Some(observation) = report.get("current_observation") {
        evidence["current_observation"] = observation.clone();
    }
    if let Some(consumer) = report.get("report_consumer") {
        evidence["report_consumer"] = consumer.clone();
    }
    prepared_response(
        serde_json::to_vec(req).map_err(|e| e.to_string()),
        |raw| sha256(raw),
        &req.source,
        report["profile"].as_str(),
        report["base"].as_str(),
        report["candidate"].as_str(),
        report["initial"].as_bool(),
        || serde_json::from_value(report["check_context"].clone()).map_err(|e| e.to_string()),
        || serde_json::from_value(report["scope"].clone()).map_err(|e| e.to_string()),
        originals,
        evidence,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 30d1fac7842b3f3d9ef2dc49abbba8e91de7f69f42513a3e8b18f347ced6a97e Use request_bytes with a limited stdin reader before native request decoding and response serialization.
pub(crate) fn dispatch(args: &[String]) -> Result<String, String> {
    let raw = request_bytes(args, |limit| {
        let mut bytes = Vec::new();
        std::io::stdin()
            .take(limit)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        Ok(bytes)
    })?;
    let req: InputRequest = decode(&raw)?;
    let (config, bytes) = configuration(&req.host_root, &args[2])?;
    let p = produce(&req, &args[2], config, &bytes)?;
    Ok(serde_json::to_string(&p).map_err(|e| e.to_string())? + "\n")
}
