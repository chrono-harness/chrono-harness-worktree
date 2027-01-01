#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "worker_log.rs"]
pub mod worker_log;

verus! {
/// Compare manager output to the staged path before opening any file. A successful
/// manager exit alone does not establish which bytes the next tick will run.
pub fn loaded_worker<F>(program:Option<&str>, ambiguous:bool, staged:&str,
    expected:&str, hash:F) -> (out:Result<(),String>)
    where F:FnOnce() -> Result<String,String>,
    requires hash.requires(()),
    ensures if ambiguous || program.is_none() || program.unwrap()@ != staged@ {
        out.is_err() && out->Err_0@ == "loaded program is missing, ambiguous or differs from staged worker"@
    } else {
        (out.is_err() && hash.ensures((),Err(out->Err_0))) ||
        (exists|actual:String| #[trigger] hash.ensures((),Ok(actual)) &&
            if actual@ == expected@ { out == Ok(()) }
            else { out.is_err() && out->Err_0@ == "loaded program digest differs from staged worker"@ })
    },
{
    if ambiguous || !matches!(program,Some(p) if p == staged) {
        return Err("loaded program is missing, ambiguous or differs from staged worker".to_string());
    }
    let actual = hash()?;
    assert(hash.ensures((),Ok(actual)));
    if actual.as_str() != expected {
        return Err("loaded program digest differs from staged worker".to_string());
    }
    Ok(())
}

pub fn worker_platform(mac:bool, linux:bool) -> (out:Result<&'static str,String>)
    ensures if mac { out == Ok("macos-arm64") } else if linux { out == Ok("linux-x64") }
        else { out.is_err() && out->Err_0@ == "no release for this worker platform"@ },
{
    if mac { Ok("macos-arm64") } else if linux { Ok("linux-x64") }
    else { Err("no release for this worker platform".to_string()) }
}

pub fn worker_status<F>(expected:Option<&str>, valid:bool, observed:&str, command:F)
    -> (out:Result<(&'static str,Option<String>),String>)
    where F:FnOnce() -> String,
    requires command.requires(()),
    ensures if !valid || expected.is_none() {
        out.is_err() && out->Err_0@ == "missing or invalid committed worker platform checksum"@
    } else if expected.unwrap()@ == observed@ {
        out == Ok(("current",None))
    } else {
        out.is_ok() && out->Ok_0.0@ == "mismatch"@ && out->Ok_0.1.is_some() &&
            command.ensures((),out->Ok_0.1.unwrap())
    },
{
    let expected = match expected {
        Some(d) if valid => d,
        _ => return Err("missing or invalid committed worker platform checksum".to_string()),
    };
    if expected == observed { Ok(("current",None)) }
    else { Ok(("mismatch",Some(command()))) }
}

pub fn scheduled_root(args:&[String]) -> (root:Option<&str>)
    ensures if args.len() >= 3 && args@[1]@ == "--host-root"@ &&
        (args@[0]@ == "maintain"@ || args@[0]@ == "host-maintenance"@) {
            root.is_some() && root.unwrap()@ == args@[2]@
        } else { root.is_none() },
{
    if args.len() >= 3 && args[1].as_str() == "--host-root" &&
        (args[0].as_str() == "maintain" || args[0].as_str() == "host-maintenance") {
        Some(args[2].as_str())
    } else { None }
}
/// Only the registered invocation may report on this service, including its
/// exact scope and policy. The staged name identifies a path, not its contents.
pub fn registered_worker(binding:bool, state:bool, invocation:bool,
    registered:Option<&str>, name:&str) -> (out:Result<(),String>)
    ensures if binding && state && invocation && registered.is_some() && registered.unwrap()@ == name@ {
        out == Ok(())
    } else { out.is_err() && out->Err_0@ == "running worker differs from registered service"@ },
{
    if binding && state && invocation && matches!(registered,Some(d) if d == name) { Ok(()) }
    else { Err("running worker differs from registered service".to_string()) }
}

/// A retained service registration permits refreshing its configuration. An initial
/// install also accepts matching files left by a previously interrupted install.
pub fn service_update_allowed(registered: bool, occupied_by_other: bool) -> (accepted: bool)
    ensures accepted == (registered || !occupied_by_other),
{
    registered || !occupied_by_other
}

pub fn service_path<'a,F>(value:Option<&'a str>, control:bool, error:F) -> (out:Result<&'a str,String>)
    where F:FnOnce() -> String,
    requires error.requires(()),
    ensures match value {
        Some(s) if !control => out == Ok(s),
        _ => out.is_err() && error.ensures((),out->Err_0),
    },
{
    match value {
        Some(s) if !control => Ok(s),
        _ => Err(error()),
    }
}

pub fn release_fields<'a>(installed:bool, program:Option<&str>, digest:Option<&'a str>,
    valid_digest:bool, path:Option<&'a str>, size:Option<u64>)
    -> (out:Result<(&'a str,(&'a str,u64)),String>)
    ensures
        if !installed || program.is_none() || program.unwrap()@ != "chrono-worktree"@ {
            out.is_err() && out->Err_0@ == "no release for this worker platform"@
        } else if digest.is_none() || !valid_digest {
            out.is_err() && out->Err_0@ == "invalid worker digest"@
        } else if path.is_none() {
            out.is_err() && out->Err_0@ == "missing worker path"@
        } else if size.is_none() {
            out.is_err() && out->Err_0@ == "missing worker size"@
        } else { out == Ok((path.unwrap(),(digest.unwrap(),size.unwrap()))) },
{
    if !installed || !matches!(program,Some(p) if p == "chrono-worktree") {
        return Err("no release for this worker platform".to_string());
    }
    let hash = match digest {
        Some(d) if valid_digest => d,
        _ => return Err("invalid worker digest".to_string()),
    };
    let file = match path {
        Some(p) => p, None => return Err("missing worker path".to_string()),
    };
    match size {
        Some(n) => Ok((file,(hash,n))),
        None => Err("missing worker size".to_string()),
    }
}

pub fn source_pin<'a>(revision:Option<&'a str>, valid_oid:bool,
    package:Option<&str>, bin:Option<&str>, locked:Option<&str>) -> (out:Result<&'a str,String>)
    ensures if revision.is_none() || !valid_oid {
        out.is_err() && out->Err_0@ == "expected a full Worktree source revision"@
    } else if package.is_some() && package.unwrap()@ == "chrono-worktree"@ &&
        bin.is_some() && bin.unwrap()@ == "chrono-worktree"@ &&
        locked.is_some() && locked.unwrap()@ == "true"@ {
        out == Ok(revision.unwrap())
    } else { out.is_err() && out->Err_0@ == "expected a locked chrono-worktree package and binary"@ },
{
    let rev = match revision {
        Some(r) if valid_oid => r,
        _ => return Err("expected a full Worktree source revision".to_string()),
    };
    if !matches!(package,Some(p) if p == "chrono-worktree")
        || !matches!(bin,Some(b) if b == "chrono-worktree")
        || !matches!(locked,Some(l) if l == "true") {
        return Err("expected a locked chrono-worktree package and binary".to_string());
    }
    Ok(rev)
}

pub fn worker_input<T,B,R>(source:bool, build:B, release:R)
    -> (out:Result<(T,Option<(String,u64)>),String>)
    where B:FnOnce() -> Result<T,String>, R:FnOnce() -> Result<(T,(String,u64)),String>,
    requires source ==> build.requires(()), !source ==> release.requires(()),
    ensures match out {
        Err(e) => if source { build.ensures((),Err(e)) } else { release.ensures((),Err(e)) },
        Ok((path,None)) => source && build.ensures((),Ok(path)),
        Ok((path,Some(expected))) => !source && release.ensures((),Ok((path,expected))),
    },
{
    if source { Ok((build()?,None)) } else {
        let (path,identity) = release()?;
        Ok((path,Some(identity)))
    }
}

pub fn checked_worker<T,C>(regular:bool, expected:Option<(String,u64)>, copy:C)
    -> (out:Result<(T,String),String>)
    where C:FnOnce() -> Result<(T,String,u64),String>,
    requires regular ==> copy.requires(()),
    ensures if !regular { out.is_err() && out->Err_0@ == "worker must be a regular executable"@ }
        else { (out.is_err() && copy.ensures((),Err(out->Err_0))) ||
            (exists|tmp:T,d:String,n:u64| #[trigger] copy.ensures((),Ok((tmp,d,n))) &&
                if expected.is_none() || (expected.unwrap().0@ == d@ && expected.unwrap().1 == n) {
                    out == Ok((tmp,d))
                } else { out.is_err() && out->Err_0@ == "copied worker differs from its release"@ }) },
{
    if !regular { return Err("worker must be a regular executable".to_string()); }
    let (tmp,digest,size) = copy()?;
    if let Some((hash,bytes)) = expected {
        if hash.as_str() != digest.as_str() || bytes != size {
            return Err("copied worker differs from its release".to_string());
        }
    }
    Ok((tmp,digest))
}

pub fn unit_character(c:char, quoted:bool) -> (out:(Option<char>,char))
    ensures out.1 == c,
        out.0 == if c == '\\' || (quoted && c == '"') { Some('\\') }
            else if c == '%' || (quoted && c == '$') { Some(c) } else { None },
{
    let prefix = if c == '\\' || (quoted && c == '"') { Some('\\') }
        else if c == '%' || (quoted && c == '$') { Some(c) }
        else { None };
    (prefix,c)
}


pub fn pin_selector(selector:&str) -> (out:Result<bool,String>)
    ensures if selector@ == "--worker-pin"@ { out == Ok(false) }
        else if selector@ == "--worker-source-pin"@ { out == Ok(true) }
        else { out.is_err() && out->Err_0@ == "expected --worker-pin PATH or --worker-source-pin PATH"@ },
{
    if selector == "--worker-pin" { Ok(false) }
    else if selector == "--worker-source-pin" { Ok(true) }
    else { Err("expected --worker-pin PATH or --worker-source-pin PATH".to_string()) }
}

pub fn install_scope<'a,F>(enrolled:bool, legacy:bool, path:Option<&'a str>, read:F)
    -> (out:Result<Option<(&'a str,String)>,String>)
    where F:FnOnce(&str) -> Result<String,String>,
    requires path.is_some() ==> read.requires((path.unwrap(),)),
    ensures if enrolled && legacy {
        out.is_err() && out->Err_0@ == "legacy cleanup cannot own an enrolled checkout"@
    } else { match path {
        None => out == Ok(None),
        Some(p) if !enrolled => out.is_err() && out->Err_0@ == "maintenance scope requires automatic cleanup"@,
        Some(p) => match out {
            Ok(Some((actual,h))) => actual == p && read.ensures((p,),Ok(h)),
            Ok(None) => false,
            Err(e) => read.ensures((p,),Err(e)),
        },
    }},
{
    if enrolled && legacy { return Err("legacy cleanup cannot own an enrolled checkout".to_string()); }
    match path {
        None => Ok(None),
        Some(_) if !enrolled => Err("maintenance scope requires automatic cleanup".to_string()),
        Some(p) => Ok(Some((p,read(p)?))),
    }
}

pub fn prior_binding(scope:bool, digest:bool, same:bool, identity:bool)
    -> (out:Result<(),String>)
    ensures if (scope || digest) && !same {
        out.is_err() && out->Err_0@ == "installed maintenance scope changed or omitted; explicitly uninstall before replacing it"@
    } else if !identity {
        out.is_err() && out->Err_0@ == "inconsistent existing service registration"@
    } else { out == Ok(()) },
{
    if (scope || digest) && !same {
        return Err("installed maintenance scope changed or omitted; explicitly uninstall before replacing it".to_string());
    }
    if !identity { return Err("inconsistent existing service registration".to_string()); }
    Ok(())
}

pub fn worker_operation(enrolled:bool) -> (name:&'static str)
    ensures name@ == if enrolled { "maintain"@ } else { "host-maintenance"@ },
{
    if enrolled { "maintain" } else { "host-maintenance" }
}

pub fn service_search(enrolled:bool, colon:bool, primary:&str) -> (out:Result<Option<String>,String>)
    ensures if !enrolled { out == Ok(None) }
        else if colon { out.is_err() && out->Err_0@ == "primary checkout cannot be a PATH entry"@ }
        else { out matches Ok(Some(path)) && path@ == "/usr/bin:/bin:/usr/sbin:/sbin:"@ + primary@ + "/.chrono-harness/bin"@ },
{
    if !enrolled { return Ok(None); }
    if colon { return Err("primary checkout cannot be a PATH entry".to_string()); }
    let mut path = "/usr/bin:/bin:/usr/sbin:/sbin:".to_string();
    path.push_str(primary);
    path.push_str("/.chrono-harness/bin");
    Ok(Some(path))
}

pub fn worker_args<'a>(worker:&'a str, operation:&'a str, primary:&'a str, legacy:bool,
    scope:Option<(&'a str,&'a str)>) -> (argv:Vec<&'a str>)
    ensures argv@ == seq![worker,operation,"--host-root",primary] +
        (if legacy { seq!["--legacy"] } else { seq![] }) +
        (match scope { None => seq![], Some((s,d)) => seq!["--scope",s,"--scope-sha256",d] }),
{
    let mut args = Vec::new();
    args.push(worker);
    args.push(operation);
    args.push("--host-root");
    args.push(primary);
    if legacy { args.push("--legacy"); }
    if let Some((path,hash)) = scope {
        args.push("--scope");
        args.push(path);
        args.push("--scope-sha256");
        args.push(hash);
    }
    args
}

pub fn persist_unit<T,W,P>(write:W, publish:P) -> (out:Result<(),String>)
    where W:FnOnce() -> Result<T,String>, P:FnOnce(T) -> Result<(),String>,
    requires write.requires(()), forall|t:T| publish.requires((t,)),
    ensures (out.is_err() && write.ensures((),Err(out->Err_0))) ||
        (exists|t:T| #[trigger] write.ensures((),Ok(t)) && publish.ensures((t,),out)),
{
    let temporary = write()?;
    publish(temporary)
}

pub fn old_unit<T>(read:Result<T,(bool,String)>) -> (out:Result<Option<T>,String>)
    ensures match read {
        Ok(data) => out == Ok(Some(data)),
        Err((absent,e)) => out == if absent { Ok(None) } else { Err(e) },
    },
{
    match read {
        Ok(data) => Ok(Some(data)),
        Err((true,_)) => Ok(None),
        Err((false,e)) => Err(e),
    }
}

pub fn unit_conflict(previous:Option<&Vec<u8>>, next:&Vec<u8>) -> (other:bool)
    ensures other == (previous.is_some() && previous.unwrap()@ != next@),
{
    match previous {
        Some(data) => {
            if data.as_slice() != next.as_slice() {
                assert(data@ != next@);
                true
            } else {
                assert(data@ == next@);
                false
            }
        },
        None => false,
    }
}


#[verifier::prophetic]
pub open spec fn unit_written<W:Fn(usize) -> Result<(),String>>(write:W, i:usize) -> bool {
    exists|r:Result<(),String>| #[trigger] write.ensures((i,),r) && r.is_ok()
}

pub fn write_units<W:Fn(usize) -> Result<(),String>>(count:usize, write:W)
    -> (out:Result<(),String>)
    requires forall|i:usize| i<count ==> write.requires((i,)),
    ensures if out.is_ok() { forall|j:usize| j<count ==> unit_written(write,j) }
        else { exists|i:usize| i<count && #[trigger] write.ensures((i,),out) &&
            forall|j:usize| j<i ==> unit_written(write,j) },
{
    let mut i = 0usize;
    while i<count
        invariant i<=count, forall|j:usize| j<count ==> write.requires((j,)),
            forall|j:usize| j<i ==> unit_written(write,j),
        decreases count-i,
    {
        let result = write(i);
        assert(write.ensures((i,),result));
        if result.is_err() { return result; }
        assert(unit_written(write,i));
        i += 1;
    }
    Ok(())
}

#[verifier::prophetic]
pub open spec fn operation_succeeded<F:FnOnce() -> Result<(),String>>(f:F) -> bool {
    exists|r:Result<(),String>| #[trigger] f.ensures((),r) && r.is_ok()
}

/// Only failures after all writes may have a live service.
pub fn update_units<A,V,L,P>(written:Result<(),String>, activate:A, verify:V, stable:L, publish:P)
    -> (out:Result<(),(String,bool)>)
    where A:FnOnce() -> Result<(),String>, V:FnOnce() -> Result<(),String>,
        L:FnOnce() -> Result<(),String>, P:FnOnce() -> Result<(),String>,
    requires activate.requires(()), verify.requires(()), stable.requires(()), publish.requires(()),
    ensures match written {
        Err(e) => out == Err((e,false)),
        Ok(()) => match out {
            Ok(()) => operation_succeeded(activate) && operation_succeeded(verify) &&
                operation_succeeded(stable) && operation_succeeded(publish),
            Err((e,attempted)) => attempted && (activate.ensures((),Err(e)) ||
                (operation_succeeded(activate) && (verify.ensures((),Err(e)) ||
                    (operation_succeeded(verify) && (stable.ensures((),Err(e)) ||
                        (operation_succeeded(stable) && publish.ensures((),Err(e)))))))),
        },
    },
{
    if let Err(e) = written { return Err((e,false)); }
    let started = activate();
    if let Err(e) = started { return Err((e,true)); }
    assert(operation_succeeded(activate));
    let checked = verify();
    if let Err(e) = checked { return Err((e,true)); }
    assert(operation_succeeded(verify));
    let held = stable();
    if let Err(e) = held { return Err((e,true)); }
    assert(operation_succeeded(stable));
    let recorded = publish();
    if let Err(e) = recorded { return Err((e,true)); }
    assert(operation_succeeded(publish));
    Ok(())
}

pub fn restore_unit<T,W,R>(prior:Option<T>, write:W, remove:R) -> (out:Result<(),String>)
    where W:FnOnce(T) -> Result<(),String>, R:FnOnce() -> Result<(),String>,
    requires prior.is_some() ==> write.requires((prior.unwrap(),)), prior.is_none() ==> remove.requires(()),
    ensures match prior { Some(data) => write.ensures((data,),out), None => remove.ensures((),out) },
{
    match prior { Some(data) => write(data), None => remove() }
}

pub open spec fn append_error(errors:Seq<String>, r:Result<(),String>) -> Seq<String> {
    match r { Ok(()) => errors, Err(e) => errors.push(e) }
}

#[verifier::prophetic]
pub open spec fn restoration<R:Fn(usize) -> Result<(),String>>(restore:R, i:usize,
    before:Seq<String>, after:Seq<String>) -> bool {
    exists|r:Result<(),String>| #[trigger] restore.ensures((i,),r) && after == append_error(before,r)
}

#[verifier::prophetic]
pub open spec fn restored_prefix<R:Fn(usize) -> Result<(),String>>(initial:Seq<String>,
    restore:R, history:Seq<Seq<String>>, n:usize) -> bool {
    history.len() == n+1 && history[0] == initial &&
        forall|j:usize| j<n ==> #[trigger] restoration(restore,j,history[j as int],history[j as int+1])
}

pub fn restore_units<R:Fn(usize) -> Result<(),String>>(mut errors:Vec<String>, count:usize, restore:R)
    -> (out:Vec<String>)
    requires forall|i:usize| i<count ==> restore.requires((i,)),
    ensures exists|history:Seq<Seq<String>>| #[trigger] restored_prefix(errors@,restore,history,count) &&
        history[count as int] == out@,
{
    let ghost initial = errors@;
    let ghost mut history = seq![initial];
    let mut i = 0usize;
    while i<count
        invariant i<=count, forall|j:usize| j<count ==> restore.requires((j,)),
            restored_prefix(initial,restore,history,i), history[i as int] == errors@,
        decreases count-i,
    {
        let result = restore(i);
        if let Err(e) = result { errors.push(e); }
        proof {
            let prior = history;
            assert(errors@ == append_error(prior[i as int],result));
            history = history.push(errors@);
            assert(restoration(restore,i,prior[i as int],errors@));
            assert forall|j:usize| j<=i implies #[trigger] restoration(restore,j,history[j as int],history[j as int+1]) by {
                if j<i { assert(restoration(restore,j,prior[j as int],prior[j as int+1])); }
            }
        }
        i+=1;
    }
    errors
}


pub fn rollback_start<F>(reason:String, attempted:bool, stop:F) -> (out:Vec<String>)
    where F:FnOnce() -> Result<(),String>,
    requires attempted ==> stop.requires(()),
    ensures if attempted {
        exists|r:Result<(),String>| #[trigger] stop.ensures((),r) && out@ == append_error(seq![reason],r)
    } else { out@ == seq![reason] },
{
    let mut errors = Vec::new();
    errors.push(reason);
    if attempted {
        let r = stop();
        if let Err(e) = r { errors.push(e); }
        assert(errors@ == append_error(seq![reason],r));
    }
    errors
}

pub fn rollback_finish<A,R>(errors:Vec<String>, registered:bool, systemd:bool, activate:A, reload:R)
    -> (out:Vec<String>)
    where A:FnOnce() -> Result<(),String>, R:FnOnce() -> Result<(),String>,
    requires activate.requires(()), reload.requires(()),
    ensures if registered {
        exists|r:Result<(),String>| #[trigger] activate.ensures((),r) && out@ == append_error(errors@,r)
    } else if systemd {
        exists|r:Result<(),String>| #[trigger] reload.ensures((),r) && out@ == append_error(errors@,r)
    } else { out@ == errors@ },
{
    let mut all = errors;
    let r = if registered { activate() } else if systemd { reload() } else { return all; };
    if let Err(e) = r { all.push(e); }
    assert(all@ == append_error(errors@,r));
    all
}

pub fn completed_install<F,Q>(result:Result<(),(String,bool)>, enrolled:bool, undo:F, enqueue:Q)
    -> (out:Result<Option<bool>,String>)
    where F:FnOnce(String,bool) -> String, Q:FnOnce() -> Result<bool,String>,
    requires match result {
        Err((e,a)) => undo.requires((e,a)), Ok(()) => enrolled || enqueue.requires(()),
    },
    ensures match result {
        Err((e,a)) => out.is_err() && undo.ensures((e,a),out->Err_0),
        Ok(()) if enrolled => out == Ok(None),
        Ok(()) => match out {
            Ok(None) => false,
            Ok(Some(b)) => enqueue.ensures((),Ok(b)),
            Err(e) => enqueue.ensures((),Err(e)),
        },
    },
{
    if let Err((e,attempted)) = result { return Err(undo(e,attempted)); }
    if enrolled { Ok(None) } else { Ok(Some(enqueue()?)) }
}

pub fn service_refresh<F>(registered:bool, occupied:bool, launchd:bool, prior:bool, bootout:F)
    -> (out:Result<(),String>)
    where F:FnOnce() -> Result<(),String>,
    requires bootout.requires(()),
    ensures if !registered && occupied {
        out.is_err() && out->Err_0@ == "existing unit does not belong to this installation"@
    } else if launchd && prior { bootout.ensures((),out) } else { out == Ok(()) },
{
    if !service_update_allowed(registered,occupied) {
        return Err("existing unit does not belong to this installation".to_string());
    }
    if launchd && prior { bootout() } else { Ok(()) }
}


#[verifier::prophetic]
pub open spec fn read_ok<U,R:Fn(&U) -> Result<Option<Vec<u8>>,String>>(read:R, unit:&U) -> bool {
    exists|v:Option<Vec<u8>>| #[trigger] read.ensures((unit,),Ok(v))
}

pub fn read_units<U,R:Fn(&U) -> Result<Option<Vec<u8>>,String>>(units:&[U], read:R)
    -> (out:Result<Vec<Option<Vec<u8>>>,(usize,String)>)
    requires forall|u:U| read.requires((&u,)),
    ensures match out {
        Ok(rows) => rows.len() == units.len() && forall|j:usize| j<units.len() ==>
            read.ensures((&units@[j as int],),Ok(rows@[j as int])),
        Err((i,e)) => i<units.len() &&
            read.ensures((&units@[i as int],),Err(e)) &&
            forall|j:usize| j<i ==> #[trigger] read_ok(read,&units@[j as int]),
    },
{
    let mut rows = Vec::new();
    let mut i = 0usize;
    while i<units.len()
        invariant i<=units.len(), rows.len()==i,
            forall|u:U| read.requires((&u,)),
            forall|j:usize| j<i ==> read.ensures((&units@[j as int],),Ok(rows@[j as int])),
        decreases units.len()-i,
    {
        match read(&units[i]) {
            Ok(v) => rows.push(v),
            Err(e) => {
                assert(read.ensures((&units@[i as int],),Err(e)));
                assert forall|j:usize| j<i implies #[trigger] read_ok(read,&units@[j as int]) by {
                    assert(read.ensures((&units@[j as int],),Ok(rows@[j as int])));
                }
                return Err((i,e));
            },
        }
        i+=1;
    }
    Ok(rows)
}

pub fn occupied_units(old:&[Option<Vec<u8>>], configs:&[Vec<u8>]) -> (out:Result<bool,String>)
    ensures if old.len() != configs.len() {
        out.is_err() && out->Err_0@ == "service unit count differs from configuration"@
    } else { out == Ok(exists|i:int| 0<=i<old.len() &&
        (#[trigger] old@[i]).is_some() && old@[i].unwrap()@ != configs@[i]@) },
{
    if old.len()!=configs.len() {
        return Err("service unit count differs from configuration".to_string());
    }
    let mut i = 0usize;
    while i<old.len()
        invariant old.len()==configs.len(), i<=old.len(),
            forall|j:int| 0<=j<i ==> (#[trigger] old@[j]).is_none() || old@[j].unwrap()@ == configs@[j]@,
        decreases old.len()-i,
    {
        if unit_conflict(old[i].as_ref(),&configs[i]) {
            assert(old@[i as int].is_some());
            return Ok(true);
        }
        i+=1;
    }
    Ok(false)
}


pub fn legacy_args(args:&[String]) -> (out:(&[String],bool))
    ensures out.1 == (args.len()>0 && args@[args.len()-1]@ == "--legacy"@),
        out.0@ == if out.1 { args@.subrange(0,args.len()-1) } else { args@ },
{
    if args.len()>0 && args[args.len()-1].as_str()=="--legacy" {
        (args.split_at(args.len()-1).0,true)
    } else { (args,false) }
}

pub fn scope_args(args:&[String]) -> (out:(&[String],Option<&str>))
    ensures if args.len()>=2 && args@[args.len()-2]@ == "--scope"@ {
        out.0@ == args@.subrange(0,args.len()-2) && out.1.is_some() &&
            out.1.unwrap()@ == args@[args.len()-1]@
    } else { out.0@ == args@ && out.1.is_none() },
{
    if args.len()>=2 && args[args.len()-2].as_str()=="--scope" {
        (args.split_at(args.len()-2).0,Some(args[args.len()-1].as_str()))
    } else { (args,None) }
}

pub fn rollback_stop<L,D>(manager:&str, launch:L, disable:D) -> (out:Result<(),String>)
    where L:FnOnce() -> Result<(),String>, D:FnOnce() -> Result<(),String>,
    requires launch.requires(()), disable.requires(()),
    ensures if manager@ == "launchd"@ { launch.ensures((),out) } else { disable.ensures((),out) },
{
    if manager == "launchd" { launch() } else { disable() }
}


pub fn service_labels(legacy:bool,manager:&str) -> (out:(&'static str,&'static str))
    ensures out.0@ == if legacy { "legacy"@ } else { "chrono-worktree"@ },
        out.1@ == if manager@ == "launchd"@ { "user-login"@ } else { "user-session"@ },
{
    (if legacy { "legacy" } else { "chrono-worktree" },
     if manager == "launchd" { "user-login" } else { "user-session" })
}

pub fn unit_suffix<F>(legacy:bool, scope:Option<(&str,&str)>, render:F) -> (out:String)
    where F:FnOnce(&str,&str) -> String,
    requires scope.is_some() ==> render.requires(scope.unwrap()),
    ensures if legacy { out@ == " --legacy"@ } else {
        match scope { Some(pair) => render.ensures(pair,out), None => out@ == ""@ }
    },
{
    if legacy { return " --legacy".to_string(); }
    match scope {
        Some((path,digest)) => render(path,digest),
        None => "".to_string(),
    }
}

pub fn service_config<T,L,S>(manager:&str, launch:L, system:S) -> (out:Result<Vec<T>,String>)
    where L:FnOnce() -> Result<T,String>, S:FnOnce() -> Vec<T>,
    requires launch.requires(()), system.requires(()),
    ensures if manager@ == "launchd"@ { match out {
        Err(e) => launch.ensures((),Err(e)),
        Ok(units) => units.len()==1 && launch.ensures((),Ok(units@[0])),
    }} else { out.is_ok() && system.ensures((),out->Ok_0) },
{
    if manager == "launchd" {
        let mut units = Vec::new();
        units.push(launch()?);
        Ok(units)
    } else { Ok(system()) }
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;

#[cfg(not(verus_keep_ghost))]
// verus-boundary c6d4d15bd8f9660e1b0ee6868cd4dbf6bd883fe37517b5ad10724671b2f817bc Construct the worker command and environment, then bind its stdout and exit to service_process.
fn checked_process(
    cwd: &Path,
    program: &str,
    args: &[&str],
    extra: &[(&str, &str)],
    timeout_seconds: u64,
) -> Result<String, String> {
    let mut environment = [
        "PATH",
        "HOME",
        "MISE_DATA_DIR",
        "MISE_INSTALLS_DIR",
        "XDG_DATA_HOME",
        "XDG_CACHE_HOME",
        "TMPDIR",
    ]
    .into_iter()
    .filter_map(|key| env::var(key).ok().map(|v| (key.to_owned(), v)))
    .collect::<std::collections::BTreeMap<_, _>>();
    for &(key, value) in extra {
        environment.insert(key.to_owned(), value.to_owned());
    }
    let command = CommandSpec {
        program: program.to_string(),
        args: args.iter().map(|s| s.to_string()).collect(),
        env: environment,
        timeout_seconds,
        output_limit_bytes: 1024 * 1024,
    };
    let result = run_process(cwd, &command, &[])?;
    crate::host_service::service_process(result.exit_code, result.stdout, |code| {
        format!("{program} exited {code}: {}", result.stderr.trim())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d6b9e113d0b0f8a6b6c44bddbc6f8e6ad1cf4a00fa8006bc1ff1b54974bdd891 Map native UTF-8 conversion, control character observation and Path display into service_path.
fn path_text(path: &Path) -> Result<&str, String> {
    let value = path.to_str();
    service_path(
        value,
        value.is_some_and(|s| s.chars().any(char::is_control)),
        || format!("unsupported service path {}", path.display()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f2b2048cec34a088005b4c54a84324a91a34d3c23571a3c4c687ce9783321d5 Bind the no-follow executable metadata and handle to observed_file_identity for streaming SHA-256.
fn worker_hash(program: &Path) -> Result<String, String> {
    use std::os::unix::fs::OpenOptionsExt;
    let metadata =
        fs::symlink_metadata(program).map_err(|e| format!("{}: {e}", program.display()))?;
    crate::document::observed_file_identity(program, &metadata, || {
        fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(program)
    })
    .map(|(digest, _)| digest)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c7b7275f7fe7fc61467df653e0172017da8e43b1330578305e529d7708feef01 Extract the manager's program field from native launchctl or systemctl text and pass uniqueness, path and file IO to loaded_worker.
pub fn verify_program(
    launchd: bool,
    output: &str,
    staged: &Path,
    digest: &str,
) -> Result<(), String> {
    let expected = path_text(staged)?;
    let (path, ambiguous) = if launchd {
        let mut fields = output.lines().filter_map(|line| {
            line.strip_prefix("\tprogram = ")
                .or_else(|| line.strip_prefix("program = "))
        });
        (fields.next(), fields.next().is_some())
    } else {
        // systemctl show prints one ExecStart per line. The path itself and
        // later arguments can contain text resembling a field separator.
        let mut lines = output.lines();
        let path = lines
            .next()
            .and_then(|line| line.strip_prefix("{ path="))
            .and_then(|start| start.split_at_checked(expected.len()))
            .and_then(|(path, rest)| {
                rest.strip_prefix(" ; argv[]=")?
                    .strip_prefix(expected)?
                    .starts_with(' ')
                    .then_some(path)
            });
        (
            path,
            lines.next().is_some() || !output.trim_end().ends_with(" }"),
        )
    };
    loaded_worker(path, ambiguous, expected, digest, || worker_hash(staged))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 38c5df94805b8c618530b030378e8edea28979d22854eca8a176a92db96b80f7 Supply the registered launchd target or systemd service to manager_output and pass the actual stdout to verify_program.
pub fn verify_activation(
    state: &Path,
    launchd: bool,
    target: &str,
    staged: &Path,
    digest: &str,
) -> Result<(), String> {
    let text = if launchd {
        manager_output(state, "launchctl", &["print", target])?
    } else {
        manager_output(
            state,
            "systemctl",
            &[
                "--user",
                "show",
                "--property=ExecStart",
                "--value",
                &format!("{target}.service"),
            ],
        )?
    };
    verify_program(launchd, &text, staged, digest)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e8b9035d5cd30aac95d96250d1d6cec540347c0c5435273d7ff1267ba4ab2bf2 Read the validated relative path directly from the primary Git commit without replacement objects.
fn committed_pin(primary: &Path, pin: &str) -> Result<Vec<u8>, String> {
    crate::document::relative_path(pin)?;
    crate::publication::bootstrap_git(
        primary,
        &[
            "--no-replace-objects",
            "cat-file",
            "blob",
            &format!("HEAD:{pin}"),
        ],
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8ae41d85ef483b53e04ee1b15a0bcc5965c1c76147a704e581e7cce9ec9b9a08 Bind worker_platform and worker_status to the committed pin and staged executable. Supply scheduled with the registered program and inherited output descriptors while holding the service lease.
pub fn worker_report(args: &[String], program: &Path) -> Result<Option<serde_json::Value>, String> {
    use crate::verified_attention::agent_pending::shell_word;
    let Some(root) = scheduled_root(args) else {
        return Ok(None);
    };
    let Some(runtime) = program.parent().filter(|p| p.ends_with("runtime")) else {
        return Ok(None);
    };
    let Some(name) = program
        .file_name()
        .and_then(|s| s.to_str())
        .and_then(|s| s.strip_prefix("chrono-worktree-"))
        .filter(|s| crate::document::valid_digest(s))
    else {
        return Ok(None);
    };
    let state = runtime.parent().ok_or("missing service directory")?;
    let lock = Lease::acquire(
        &no_symlink_parents(state, "service-control.lock")?,
        None,
        false,
        false,
        None,
    )?
    .ok_or("service installation in progress; check again next round")?;
    let record: ServiceRecord = crate::document::decode(
        &fs::read(no_symlink_parents(state, "service.json")?).map_err(|e| e.to_string())?,
    )?;
    let Some(pin) = record.worker_pin.as_deref() else {
        return Ok(None);
    };
    let prefix = record
        .target
        .rsplit('/')
        .next()
        .and_then(|s| s.rsplit_once('.'))
        .ok_or("missing registered label")?
        .0;
    let layout = layout(&[
        "--host-root".into(),
        root.into(),
        "--label-prefix".into(),
        prefix.into(),
    ])?;
    let primary = crate::host_cleanup::primary_checkout(Path::new(root))?;
    let scope = record.scope.as_deref().zip(record.scope_sha256.as_deref());
    let legacy = record.provider.as_deref() == Some("legacy");
    let argv = worker_args(
        path_text(program)?,
        worker_operation(layout.enrolled),
        &primary,
        legacy,
        scope,
    );
    registered_worker(
        super::service_record_matches(
            record.manager == layout.manager,
            record.target == layout.target,
            record.files == layout.files,
        ),
        layout.state == state,
        argv[1..] == *args,
        record.loaded_sha256.as_deref(),
        name,
    )?;
    let platform = worker_platform(
        cfg!(all(target_os = "macos", target_arch = "aarch64")),
        cfg!(all(target_os = "linux", target_arch = "x86_64")),
    )?;
    let bytes = committed_pin(Path::new(&primary), pin)?;
    let config: toml::Table =
        toml::from_str(std::str::from_utf8(&bytes).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let expected = config
        .get("tools")
        .and_then(|tools| tools.get("http:chrono-worktree"))
        .and_then(|t| t.get("platforms"))
        .and_then(|p| p.get(platform))
        .and_then(|row| row.get("checksum"))
        .and_then(toml::Value::as_str)
        .and_then(|s| s.strip_prefix("sha256:"));
    let observed = worker_hash(program)?;
    let (status, command) = worker_status(
        expected,
        expected.is_some_and(crate::document::valid_digest),
        &observed,
        || {
            let suffix = unit_suffix(legacy, scope, |path, _| {
                format!(" --scope {}", shell_word(path))
            });
            format!(
                "{} host-maintenance-install --host-root {} --label-prefix {} --worker-pin {}{suffix}",
                shell_word(argv[0]),
                shell_word(&primary),
                prefix,
                shell_word(pin)
            )
        },
    )?;
    lock.stable()?;
    let mut report = json!({"status":status,"target":layout.target,"worker_pin":pin,"platform":platform,"expected_sha256":expected,"observed_sha256":observed,"refresh_command":command});
    if let Err(reason) = worker_log::scheduled(
        layout.manager,
        status == "current",
        record.loaded_program.as_deref() == Some(program) && observed == name,
        || {
            use std::os::fd::AsFd;
            let out = io::stdout()
                .as_fd()
                .try_clone_to_owned()
                .map_err(|e| e.to_string())?;
            let err = io::stderr()
                .as_fd()
                .try_clone_to_owned()
                .map_err(|e| e.to_string())?;
            worker_log::rotate(
                Path::new(&primary),
                state,
                &layout.target,
                &fs::File::from(out),
                &fs::File::from(err),
            )
        },
    ) {
        report["log_error"] = json!(reason);
    }
    Ok(Some(report))
}

// The service reads the primary checkout's committed profile, including when installed from a linked checkout.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 69afca8c3bb607b13225a105c09d85f7a8f9fd20119cf463e690acbd61a57fd4 Install the committed snapshot with chrono-distribution and supply receipt fields and digest validation to release_fields.
pub fn released_worker(
    snapshot: &Path,
    runtime: &Path,
    config: &[u8],
) -> Result<(PathBuf, (String, u64)), String> {
    fs::write(snapshot.join("mise.toml"), config).map_err(|e| e.to_string())?;
    let dir = path_text(snapshot)?;
    let receipt = checked_process(
        snapshot,
        "chrono-distribution",
        &[
            "install-http",
            "--host-root",
            dir,
            "--pin",
            "mise.toml",
            "--repository",
            "chrono-harness/chrono-harness-worktree",
            "--program",
            "chrono-worktree",
            "--reserved",
            "tools",
        ],
        &[
            ("MISE_CEILING_PATHS", path_text(runtime)?),
            ("MISE_TRUSTED_CONFIG_PATHS", dir),
        ],
        180,
    )?;
    let bound: serde_json::Value = serde_json::from_str(&receipt).map_err(|e| e.to_string())?;
    let hash = bound["sha256"].as_str();
    let (source, (digest, bytes)) = release_fields(
        bound["installed"] == true,
        bound["program"].as_str(),
        hash,
        hash.is_some_and(crate::document::valid_digest),
        bound["path"].as_str(),
        bound["size"].as_u64(),
    )?;
    Ok((PathBuf::from(source), (digest.to_owned(), bytes)))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dd4f492f3cbd0e73306b55b48c8a245b4bcfd1a011ba4a77f5707d24765abc0b Bind native TOML fields and the Git object ID validator to source_pin before invoking locked Cargo.
fn build_source_worker(config: &[u8], output: &Path) -> Result<PathBuf, String> {
    let config: toml::Table =
        toml::from_str(std::str::from_utf8(config).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let tool = config
        .get("tools")
        .and_then(|tools| tools.get("cargo:chrono-harness/chrono-harness-worktree"))
        .ok_or("missing Worktree Cargo pin")?;
    let revision = tool
        .get("version")
        .and_then(toml::Value::as_str)
        .and_then(|v| v.strip_prefix("rev:"));
    let revision = source_pin(
        revision,
        revision.is_some_and(|v| crate::facts::valid_git_oid(v.as_bytes())),
        tool.get("crate").and_then(toml::Value::as_str),
        tool.get("bin").and_then(toml::Value::as_str),
        tool.get("locked").and_then(toml::Value::as_str),
    )?;

    // Build into a fresh prefix. The service must never inherit the linked caller's executable.
    let cwd = tempfile::tempdir().map_err(|e| e.to_string())?;
    let cargo_environment: Vec<_> = ["CARGO_HOME", "RUSTUP_HOME", "RUSTUP_TOOLCHAIN"]
        .into_iter()
        .filter_map(|k| env::var(k).ok().map(|v| (k, v)))
        .collect();
    let extra: Vec<_> = cargo_environment
        .iter()
        .map(|(k, v)| (*k, v.as_str()))
        .collect();
    checked_process(
        cwd.path(),
        "cargo",
        &[
            "install",
            "--locked",
            "--git",
            "https://github.com/chrono-harness/chrono-harness-worktree",
            "--rev",
            revision,
            "--bin",
            "chrono-worktree",
            "--root",
            path_text(output)?,
            "chrono-worktree",
        ],
        &extra,
        3600,
    )?;
    Ok(output.join("bin/chrono-worktree"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5ea95c0ed98e57803ef543a40cd8d7028c4cd5c282c4e84745d981560d96a368 Bind the committed pin, no-follow file metadata and streamed copy to worker_input and checked_worker before permission and persistence IO.
fn stage_worker(
    primary: &Path,
    state: &Path,
    pin: &str,
    from_source: bool,
) -> Result<(PathBuf, String), String> {
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    let config = committed_pin(primary, pin)?;
    let runtime = no_symlink_parents(state, "runtime")?;
    fs::create_dir_all(&runtime).map_err(|e| e.to_string())?;
    let snapshot = tempfile::tempdir_in(&runtime).map_err(|e| e.to_string())?;
    let (source, expected) = worker_input(
        from_source,
        || build_source_worker(&config, snapshot.path()),
        || released_worker(snapshot.path(), &runtime, &config),
    )?;
    let input = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(source)
        .map_err(|e| e.to_string())?;
    let (temporary, observed) = checked_worker(
        input.metadata().map_err(|e| e.to_string())?.is_file(),
        expected,
        || {
            let mut temporary =
                tempfile::NamedTempFile::new_in(&runtime).map_err(|e| e.to_string())?;
            let (observed, bytes) = crate::document::copy_hashed(input, temporary.as_file_mut())?;
            Ok((temporary, observed, bytes))
        },
    )?;
    temporary
        .as_file()
        .set_permissions(fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let destination = no_symlink_parents(&runtime, &format!("chrono-worktree-{observed}"))?;
    temporary.persist(&destination).map_err(|e| e.to_string())?;
    Ok((destination, observed))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 60fb0325c2e452a5674c1ae35d0192b51322866773d06fcdea7f63cf05af35a1 Collect native Unicode characters from unit_character in unquoted mode.
fn unit_escape(value: &str) -> String {
    value
        .chars()
        .flat_map(|c| {
            let (prefix, c) = unit_character(c, false);
            prefix.into_iter().chain([c])
        })
        .collect()
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2157f6ea92680d2b8e6661955b9a2162245b132b40637048c3ea6558bde8de7f Quote the native Unicode stream escaped by unit_character in argument mode.
fn unit_arg(value: &str) -> String {
    let escaped: String = value
        .chars()
        .flat_map(|c| {
            let (prefix, c) = unit_character(c, true);
            prefix.into_iter().chain([c])
        })
        .collect();
    format!("\"{escaped}\"")
}

#[cfg(not(verus_keep_ghost))]
const INTERVAL_SECONDS: u64 = 7200;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 507edf8aaf4b5419284d4d051e497a2cdb80476e5d21c2d026717a60a031c96c Render service_config, worker_args, service_search, unit_suffix and queue_trigger using native plist conversion or systemd text.
fn config_bytes(
    layout: &ServiceLayout,
    primary: &Path,
    worker: &Path,
    requests: &Path,
    legacy: bool,
    scope: Option<(&str, &str)>,
) -> Result<Vec<Vec<u8>>, String> {
    let worker = path_text(worker)?;
    let primary = path_text(primary)?;
    let queue = path_text(requests)?;
    let label = &layout.label;
    // The staged worker has no sibling tools. Resolve the host's installed
    // programs without persisting the installing shell's search path.
    let search = service_search(layout.enrolled, primary.contains(':'), primary)?;
    let operation = worker_operation(layout.enrolled);
    service_config(
        layout.manager,
        || {
            let argv = worker_args(worker, operation, primary, legacy, scope);
            let mut value = json!({"Label":label,"ProgramArguments":argv,
                        "RunAtLoad":true,"StartInterval":INTERVAL_SECONDS,"WorkingDirectory":primary,
                        "ProcessType":"Background","StandardOutPath":layout.state.join("worker.log"),"StandardErrorPath":layout.state.join("worker.log")});
            if let Some(search) = &search {
                value["EnvironmentVariables"] = json!({"PATH":search});
            } else {
                value["WatchPaths"] = json!([queue]);
            }
            let tmp = tempfile::NamedTempFile::new_in(&layout.state).map_err(|e| e.to_string())?;
            fs::write(
                tmp.path(),
                serde_json::to_vec(&value).map_err(|e| e.to_string())?,
            )
            .map_err(|e| e.to_string())?;
            checked_process(
                &layout.state,
                if cfg!(feature = "producer-birth-test") {
                    "plutil"
                } else {
                    "/usr/bin/plutil"
                },
                &["-convert", "xml1", path_text(tmp.path())?],
                &[],
                180,
            )?;
            fs::read(tmp.path()).map_err(|e| e.to_string())
        },
        || {
            let environment = search.as_ref().map_or_else(String::new, |path| {
                let escaped = unit_escape(path).replace('"', "\\\"");
                format!("Environment=\"PATH={escaped}\"\n")
            });
            let mut units = vec![format!(
        "[Unit]\nDescription=Worktree maintenance\n[Service]\nType=oneshot\n{environment}ExecStart={} {operation} --host-root {}{}\n",
        unit_arg(worker),
        unit_arg(primary),
        unit_suffix(legacy,scope,|s,digest| format!(" --scope {} --scope-sha256 {digest}", unit_arg(s)))
    )
    .into_bytes()];
            if crate::host_service::queue_trigger(layout.enrolled) {
                units.push(
                    format!(
                        "[Path]\nPathChanged={}\n[Install]\nWantedBy=default.target\n",
                        unit_escape(queue)
                    )
                    .into_bytes(),
                );
            }
            units.push(format!("[Timer]\nOnStartupSec=60\nOnUnitActiveSec={INTERVAL_SECONDS}\n[Install]\nWantedBy=timers.target\n").into_bytes());
            units
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0bc922b73584b7487704f5fcf000034040a0b58e9284e7285d1ebba2a7066f23 Bind persist_unit to the native temporary file write and atomic persistence.
fn publish(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write;
    let parent = path.parent().ok_or("missing parent")?;
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    persist_unit(
        || {
            let mut tmp = tempfile::NamedTempFile::new_in(parent).map_err(|e| e.to_string())?;
            tmp.write_all(bytes).map_err(|e| e.to_string())?;
            Ok(tmp)
        },
        |tmp| tmp.persist(path).map(|_| ()).map_err(|e| e.to_string()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 97fe21aa6ee937b6358e574638220897174fa4dd3a8626ec37114d18bdcad889 Bind manage_service to the native bootstrap path or the ordered systemd reload and enable calls.
fn activate(layout: &ServiceLayout) -> Result<(), String> {
    crate::host_service::manage_service(
        layout.manager,
        || {
            let (domain, _) = layout
                .target
                .rsplit_once('/')
                .ok_or("invalid launchd target")?;
            stop(
                &layout.state,
                "launchctl",
                &["bootstrap", domain, path_text(&layout.files[0])?],
            )
        },
        || stop(&layout.state, "systemctl", &["--user", "daemon-reload"]),
        || systemd_triggers(layout, "enable"),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dc4cf5213383b11d59f3fc45213f991e6661ba1723dcb0a999353f32ec9cbeb4 Bind native CLI, registration, lease, file and service-manager effects to install_scope, prior_binding, read_units, occupied_units, service_refresh, write_units, update_units, completed_install and ordered rollback.
fn install_service(args: &[String]) -> Result<serde_json::Value, String> {
    use std::os::unix::fs::DirBuilderExt;
    let (options, legacy) = legacy_args(args);
    let (options, scope) = scope_args(options);
    let scope = scope.map(|path| path_text(Path::new(path))).transpose()?;
    let [host, root, namespace, prefix, selector, pin] = options else {
        return Err("expected --host-root ROOT --label-prefix PREFIX --worker-pin PATH".into());
    };
    let from_source = pin_selector(selector)?;
    let layout = layout(&[
        host.clone(),
        root.clone(),
        namespace.clone(),
        prefix.clone(),
    ])?;
    let scope = install_scope(layout.enrolled, legacy, scope, |path| {
        crate::automatic::scope::read(Path::new(path), None).map(|(_, digest)| digest)
    })?;
    let primary = PathBuf::from(crate::host_cleanup::primary_checkout(Path::new(root))?);
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&layout.state)
        .map_err(|e| e.to_string())?;
    let lock =
        Lease::exclusive_blocking(&no_symlink_parents(&layout.state, "service-control.lock")?)?;
    let record = no_symlink_parents(&layout.state, "service.json")?;
    let registered = record.try_exists().map_err(|e| e.to_string())?;
    if registered {
        let prior: ServiceRecord =
            crate::document::decode(&fs::read(&record).map_err(|e| e.to_string())?)?;
        prior_binding(
            prior.scope.is_some(),
            prior.scope_sha256.is_some(),
            prior.scope.as_deref().zip(prior.scope_sha256.as_ref())
                == scope.as_ref().map(|(p, d)| (*p, d)),
            super::service_record_matches(
                prior.manager == layout.manager,
                prior.target == layout.target,
                prior.files == layout.files,
            ),
        )?;
    }
    let home = env::var_os("HOME")
        .map(PathBuf::from)
        .ok_or("missing user home")?;
    let requests = no_symlink_parents(&layout.state, "requests")?;
    if crate::host_service::queue_trigger(layout.enrolled) {
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&requests)
            .map_err(|e| e.to_string())?;
    }
    let (worker, digest) = stage_worker(&primary, &layout.state, pin, from_source)?;
    let configs = config_bytes(
        &layout,
        &primary,
        &worker,
        &requests,
        legacy,
        scope.as_ref().map(|(p, d)| (*p, d.as_str())),
    )?;
    let old = read_units(&layout.files, |path| {
        let relative = path.strip_prefix(&home).map_err(|e| e.to_string())?;
        no_symlink_parents(&home, path_text(relative)?)?;
        old_unit(fs::read(path).map_err(|e| (e.kind() == io::ErrorKind::NotFound, e.to_string())))
    })
    .map_err(|(_, e)| e)?;
    let occupied_by_other = occupied_units(&old, &configs)?;
    service_refresh(
        registered,
        occupied_by_other,
        layout.manager == "launchd",
        old.first().is_some_and(Option::is_some),
        || bootout(&layout, |_, reason| reason),
    )?;
    let (provider, default_scope) = service_labels(legacy, layout.manager);
    let mut service = json!({"manager":layout.manager,"target":layout.target,"files":layout.files,
        "provider":provider,"scope":default_scope});
    service["interval_seconds"] = json!(INTERVAL_SECONDS);
    if let Some((path, digest)) = scope {
        service["scope"] = json!(path);
        service["scope_sha256"] = json!(digest);
    }
    service["operation"] = json!(worker_operation(layout.enrolled));
    service["loaded_program"] = json!(worker);
    service["loaded_sha256"] = json!(digest);
    if !from_source {
        service["worker_pin"] = json!(pin);
    }
    let written = write_units(layout.files.len(), |i| {
        publish(&layout.files[i], &configs[i])
    });
    let update = update_units(
        written,
        || activate(&layout),
        || {
            verify_activation(
                &layout.state,
                layout.manager == "launchd",
                &layout.target,
                &worker,
                &digest,
            )
        },
        || lock.stable(),
        || {
            publish(
                &record,
                &serde_json::to_vec(&service).map_err(|e| e.to_string())?,
            )
        },
    );
    let notification = completed_install(
        update,
        layout.enrolled,
        |reason, attempted| {
            let errors = rollback_start(reason, attempted, || {
                rollback_stop(
                    layout.manager,
                    || stop(&layout.state, "launchctl", &["bootout", &layout.target]),
                    || systemd_triggers(&layout, "disable"),
                )
            });
            let errors = restore_units(errors, old.len(), |i| {
                let path = &layout.files[i];
                restore_unit(
                    old[i].as_deref(),
                    |data| publish(path, data),
                    || remove_file(path),
                )
            });
            rollback_finish(
                errors,
                registered,
                layout.manager == "systemd",
                || activate(&layout),
                || stop(&layout.state, "systemctl", &["--user", "daemon-reload"]),
            )
            .join("; ")
        },
        || crate::host_cleanup::enqueue(&primary),
    )?;
    service["status"] = json!("installed");
    if let Some(installed) = notification {
        service["notification"] = json!({"status":"queued","service_installed":installed});
    }
    Ok(service)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9918a110e5b89dab26345f03c81b0a27cd4512c5b577fc44f2465cee56d16679 Render the original service receipt or error using service_output.
pub(crate) fn install(args: &[String]) -> crate::CliOutput {
    let (exit_code, stdout, stderr) = crate::host_service::service_output(
        install_service(args),
        |receipt| format!("{receipt}\n"),
        |reason| format!("{}\n", json!({"status":"failed","reason":reason})),
    );
    crate::CliOutput {
        exit_code,
        stdout,
        stderr,
    }
}
