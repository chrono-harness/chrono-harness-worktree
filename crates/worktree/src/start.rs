#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

fn report_lease<F>(schema:&str, policy_present:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires schema@=="chrono-worktree-config/v3"@ ==> policy_present.requires(()),
    ensures if schema@=="chrono-worktree-config/v3"@ {
        match out { Ok(lease)=>policy_present.ensures((),Ok(!lease)),Err(e)=>policy_present.ensures((),Err(e)) }
    } else {out==Ok::<bool,String>(false)},
{
    Ok(schema=="chrono-worktree-config/v3" && !policy_present()?)
}

fn dispatch_prepared<P,T,F>(prepared:Result<(P,T),String>,execute:F) -> (out:Result<(),String>)
    where F:FnOnce(T)->Result<(),String>,
    requires prepared.is_ok() ==> execute.requires((prepared->Ok_0.1,)),
    ensures match prepared {
        Err(e)=>out==Err::<(),String>(e),
        Ok((_,inputs))=>execute.ensures((inputs,),out),
    },
{
    let (_,inputs)=prepared?;
    execute(inputs)
}

fn committed_config(fetched:bool,same:bool) -> (out:Result<(),&'static str>)
    ensures if same {out.is_ok()}
        else if fetched {out==Err::<(),&str>("fetched target changed worktree configuration; adopt it before starting")}
        else {out==Err::<(),&str>("worktree configuration differs from source commit")},
{
    if same { Ok(()) }
    else if fetched {Err("fetched target changed worktree configuration; adopt it before starting")}
    else {Err("worktree configuration differs from source commit")}
}


pub enum ReportStatus { Checkpoint, Allocation, Requested, Success }
pub fn report_status(op:&str, deferred:bool) -> (kind:ReportStatus)
    ensures (kind is Checkpoint)==(op@=="checkpoint"@),
        (kind is Allocation)==(op@=="allocate"@),
        (kind is Requested)==(deferred && (op@=="maintain"@ || op@=="host-maintenance"@ ||
            op@=="preview-expired"@ || op@=="sweep-expired"@)),
{
    if op=="checkpoint" { ReportStatus::Checkpoint }
    else if op=="allocate" { ReportStatus::Allocation }
    else if deferred && (op=="maintain" || op=="host-maintenance" || op=="preview-expired" || op=="sweep-expired") {
        ReportStatus::Requested
    } else { ReportStatus::Success }
}

fn seal_required(operation:&str, successful:bool) -> (seal:bool)
    ensures seal==((operation@=="start"@ || operation@=="reconstruct"@) && successful),
{ (operation=="start" || operation=="reconstruct") && successful }

fn reconstructing(operation:&str) -> (yes:bool)
    ensures yes == (operation@ == "reconstruct"@),
{ operation == "reconstruct" }

fn tree_basis<F:FnOnce()->usize>(reconstruction:bool, same_root:bool, width:usize, requested:usize, size:F) -> (use_delta:bool)
    requires size.requires(()),
    ensures if reconstruction && same_root && width == requested {
        exists|n:usize| #[trigger] size.ensures((),n) && use_delta == (n>=1048576)
    } else { !use_delta },
{
    if !reconstruction || !same_root || width!=requested {return false;}
    let n=size();
    assert(size.ensures((),n));
    n>=1048576
}

fn announce_result(operation:&str) -> (notify:bool)
    ensures notify==(operation@=="start"@ || operation@=="reconstruct"@ || operation@=="producer-finish"@),
{ seal_required(operation,true) || operation=="producer-finish" }

pub fn write_report<T,W,S,F>(checked:Result<T,String>, write:W, sync:S, finish:F) -> (out:Result<(),String>)
    where W:FnOnce(T)->Result<T,String>, S:FnOnce(T)->Result<T,String>, F:FnOnce(T)->Result<(),String>,
    requires checked.is_ok() ==> write.requires((checked->Ok_0,)),
        forall|s:T| sync.requires((s,)), forall|s:T| finish.requires((s,)),
    ensures match checked {
        Err(e)=>out==Err::<(),String>(e),
        Ok(f)=>(out.is_err() && write.ensures((f,),Err(out->Err_0))) ||
            (exists|w:T| #[trigger] write.ensures((f,),Ok(w)) &&
                ((out.is_err() && sync.ensures((w,),Err(out->Err_0))) ||
                    (exists|s:T| #[trigger] sync.ensures((w,),Ok(s)) && finish.ensures((s,),out)))),
    },
{
    finish(sync(write(checked?)?)?)
}

pub fn publication_result<T,F>(operation:&str, inventory:bool, error:String, incomplete:F)
    -> (out:Result<T,String>)
    where F:FnOnce(String)->T,
    requires operation@=="maintain"@ && inventory ==> incomplete.requires((error,)),
    ensures if operation@=="maintain"@ && inventory {
        out.is_ok() && incomplete.ensures((error,),out->Ok_0)
    } else {out==Err::<T,String>(error)},
{
    if operation=="maintain" && inventory { Ok(incomplete(error)) } else { Err(error) }
}


fn creation_labels(reconstruct:bool) -> (out:(&'static str,&'static str))
    ensures if reconstruct { out.0@=="reconstruct"@ && out.1@=="reconstructed"@ }
        else { out.0@=="start"@ && out.1@=="created"@ },
{
    if reconstruct { ("reconstruct","reconstructed") } else { ("start","created") }
}

fn publish_origin<T,F>(success:bool, policy:Option<T>, publish:F) -> (out:Result<(),String>)
    where F:FnOnce(T)->Result<(),String>,
    requires success && policy.is_some() ==> publish.requires((policy->Some_0,)),
    ensures if success && policy.is_some() { publish.ensures((policy->Some_0,),out) } else { out.is_ok() },
{
    if success { if let Some(p)=policy { return publish(p); } }
    Ok(())
}

fn need_registry(loaded:bool, pending:bool) -> (read:bool)
    ensures read==(!loaded && !pending),
{ !loaded && !pending }

fn registry_roles() -> (roles:[&'static str;4])
    ensures roles@ == seq!["judges","projects","filemap","workflow"],
{ ["judges","projects","filemap","workflow"] }

fn registry_path<'a,F:FnOnce(&'a str)->Result<(),String>>(role:&str,path:Option<&'a str>,check:F)
    -> (out:Result<&'a str,String>)
    requires path.is_some() ==> check.requires((path.unwrap(),)),
    ensures match path {
        None=>out.is_err() && out->Err_0@=="missing "@ + role@ + " registry"@,
        Some(p)=>match out {
            Ok(s)=>s==p && check.ensures((p,),Ok(())),
            Err(e)=>check.ensures((p,),Err(e)),
        },
    },
{
    let Some(p)=path else {
        let mut e="missing ".to_string();
        e.push_str(role);
        e.push_str(" registry");
        return Err(e);
    };
    check(p)?;
    Ok(p)
}

fn queued_registry(paths:&[String],path:&str) -> (found:bool)
    ensures found == exists|i:int| 0<=i<paths.len() && (#[trigger] paths@[i])@==path@,
{
    let mut i=0;
    while i<paths.len()
        invariant i<=paths.len(), forall|j:int| 0<=j<i ==> (#[trigger] paths@[j])@!=path@,
        decreases paths.len()-i,
    {
        if paths[i].as_str()==path {return true;}
        i+=1;
    }
    false
}

fn queue_registry(mut paths:Vec<String>,path:&str,loaded:bool) -> (out:Vec<String>)
    ensures if loaded || (exists|i:int| 0<=i<paths.len() && (#[trigger] paths@[i])@==path@) {
        out@==paths@
    } else {out.len()==paths.len()+1 && out@.drop_last()==paths@ && out@.last()@==path@},
{
    if need_registry(loaded,queued_registry(&paths,path)) {
        paths.push(path.to_string());
    }
    paths
}

/// Decode each fixed document before inserting it. The caller replays these
/// steps in acquisition order and never digests a partial result.
fn insert_registry<S,D,F:FnOnce(S,String,D)->S>(state:S,path:String,decoded:Result<D,String>,insert:F)
    -> (out:Result<S,String>)
    requires forall|d:D| insert.requires((state,path,d)),
    ensures match decoded {
        Err(e)=>out.is_err() && out->Err_0@==path@ + ": "@ + e@,
        Ok(d)=>out.is_ok() && insert.ensures((state,path,d),out->Ok_0),
    },
{
    match decoded {
        Err(e)=>{
            let mut message=path;
            message.push_str(": ");
            message.push_str(e.as_str());
            Err(message)
        }
        Ok(doc)=>Ok(insert(state,path,doc)),
    }
}

fn finish_registries<S,D,T,H,L>(state:S,digest:H,load:L) -> (out:Result<(T,D),String>)
    where H:FnOnce(&S)->Result<D,String>, L:FnOnce(S)->Result<T,String>,
    requires digest.requires((&state,)), load.requires((state,)),
    ensures match out {
        Ok((v,d))=>digest.ensures((&state,),Ok(d)) && load.ensures((state,),Ok(v)),
        Err(e)=>digest.ensures((&state,),Err(e)) ||
            (exists|d:D| #[trigger] digest.ensures((&state,),Ok(d)) && load.ensures((state,),Err(e))),
    },
{
    let hash=digest(&state)?;
    Ok((load(state)?,hash))
}

fn inherited_name<F>(empty:bool, forbidden:bool, insert:F) -> (valid:bool)
    where F:FnOnce()->bool,
    requires !empty && !forbidden ==> insert.requires(()),
    ensures if empty || forbidden { !valid } else { insert.ensures((),valid) },
{ !empty && !forbidden && insert() }

fn invalid_setting(empty:bool, key_invalid:bool, value_invalid:bool) -> (reject:bool)
    ensures reject==(empty || key_invalid || value_invalid),
{ empty || key_invalid || value_invalid }

fn guard_monitor(op:&str) -> (disable:bool)
    ensures disable==(op@=="start"@ || op@=="reconstruct"@ || op@=="check-inputs"@ ||
        op@=="checkpoint"@ || op@=="publish"@ || op@=="finalize"@ ||
        op@=="allocate"@ || op@=="sync-default"@ || op@=="remove-named"@ ||
        op@=="remove-exact"@ || op@=="preview-expired"@ || op@=="sweep-expired"@ ||
        op@=="host-maintenance"@ || op@=="clean-lanes"@),
{
    op=="start" || op=="reconstruct" || op=="check-inputs" ||
        op=="checkpoint" || op=="publish" || op=="finalize" ||
        op=="allocate" || op=="sync-default" || op=="remove-named" || op=="remove-exact" ||
        op=="preview-expired" || op=="sweep-expired" || op=="host-maintenance" || op=="clean-lanes"
}

pub fn prepare_report<T,F,E>(failure:Option<String>, code:i32, explain:E, prepare:F)
    -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>, E:FnOnce(i32)->String,
    requires failure.is_none() && code==0 ==> prepare.requires(()),
        failure.is_none() && code!=0 ==> explain.requires((code,)),
    ensures match failure {
        Some(e)=>out==Err::<T,String>(e),
        None=>if code!=0 { out.is_err() && explain.ensures((code,),out->Err_0) }
            else { prepare.ensures((),out) },
    },
{
    if let Some(e)=failure { return Err(e); }
    if code!=0 { return Err(explain(code)); }
    prepare()
}


fn detached_options(root:&str, commit:&str, path:&str) -> (ok:bool)
    ensures ok==(root@=="--host-root"@ && commit@=="--commit"@ && path@=="--path"@),
{ root=="--host-root" && commit=="--commit" && path=="--path" }

fn detached_source<F>(main:bool, overlap:F) -> (out:Result<(), &'static str>)
    where F:FnOnce()->bool,
    requires main ==> overlap.requires(()),
    ensures if !main { out==Err::<(),&str>("run detached checkout from the main worktree") }
        else { (out.is_ok() && overlap.ensures((),false)) ||
            (out==Err::<(),&str>("destination overlaps a registered worktree") && overlap.ensures((),true)) },
{
    if !main { return Err("run detached checkout from the main worktree"); }
    if overlap() { return Err("destination overlaps a registered worktree"); }
    Ok(())
}

pub fn after_intent<T,F>(record:Result<(),String>, effect:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires record.is_ok() ==> effect.requires(()),
    ensures match record { Err(e)=>out==Err::<T,String>(e), Ok(())=>effect.ensures((),out) },
{
    record?;
    effect()
}

fn initial_source<F>(enabled:bool, parentless:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires enabled ==> parentless.requires(()),
    ensures if enabled { parentless.ensures((),out) } else { out==Ok::<bool,String>(false) },
{
    if enabled { parentless() } else { Ok(false) }
}

fn source_ref(branch:bool, advertised:&str, source:&str) -> (ok:bool)
    ensures ok==(branch && advertised@==source@),
{ branch && advertised==source }

fn unlocked_registration(path:bool, head:bool, reference:bool, locked:bool) -> (ok:bool)
    ensures ok==(path && head && reference && !locked),
{ path && head && reference && !locked }

pub fn new_branch<E>(code:i32, error:E) -> (out:Result<(),String>)
    where E:FnOnce(i32)->String,
    requires code!=0 && code!=1 ==> error.requires((code,)),
    ensures if code==1 { out.is_ok() }
        else if code==0 { out.is_err() && out->Err_0@=="branch already exists; preserve it and choose a new name"@ }
        else { out.is_err() && error.ensures((code,),out->Err_0) },
{
    match code {
        1=>Ok(()),
        0=>Err("branch already exists; preserve it and choose a new name".to_string()),
        n=>Err(error(n)),
    }
}

fn finish_creation<F>(keep:bool, release:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires !keep ==> release.requires(()),
    ensures if keep {out.is_ok()} else {release.ensures((),out)},
{
    if keep { Ok(()) } else { release() }
}

fn report_owner<'a,F>(is_tracked:Option<bool>,path:Option<&'a str>,prefix:F) -> (owned:bool)
    where F:FnOnce(&'a str)->bool,
    requires forall|p:&'a str| prefix.requires((p,)),
    ensures if is_tracked==Some(false) && path.is_some() {
        prefix.ensures((path.unwrap(),),owned)
    } else { !owned },
{
    match (is_tracked,path) {
        (Some(false),Some(p))=>prefix(p),
        _=>false,
    }
}

fn policy_owners<F>(listed:bool, untracked:F) -> (out:Result<(),&'static str>)
    where F:FnOnce()->bool,
    requires listed ==> untracked.requires(()),
    ensures if !listed { out==Err::<(),&str>("worktree configuration is not explicitly registered in FILEMAP") }
        else { (out.is_ok() && untracked.ensures((),true)) ||
            (out==Err::<(),&str>("worktree report directory lacks a registered untracked artifact owner") &&
                untracked.ensures((),false)) },
{
    if !listed { return Err("worktree configuration is not explicitly registered in FILEMAP"); }
    if !untracked() { return Err("worktree report directory lacks a registered untracked artifact owner"); }
    Ok(())
}


fn explicit_read<F>(declared:bool, read:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires declared ==> read.requires(()),
    ensures if declared { read.ensures((),out) } else { out.is_ok() },
{
    if declared { read() } else { Ok(()) }
}

pub fn process_record<S,T,A,B>(records:S, process:Result<T,String>, record:A, failed:B) -> (out:Result<T,String>)
    where A:FnOnce(S,&T)->Result<Option<String>,String>, B:FnOnce(S,&String),
    requires process.is_ok() ==> record.requires((records,&process->Ok_0,)),
        process.is_err() ==> failed.requires((records,&process->Err_0,)),
    ensures match process {
        Err(e)=>failed.ensures((records,&e,),()) && out==Err::<T,String>(e),
        Ok(p)=>match out {
            Ok(v)=>v==p && record.ensures((records,&p,),Ok(None)),
            Err(e)=>record.ensures((records,&p,),Err(e)) || record.ensures((records,&p,),Ok(Some(e))),
        },
    },
{
    match process {
        Err(e)=>{ failed(records,&e); Err(e) },
        Ok(p)=>{
            let failure=record(records,&p)?;
            recorded_process(p,failure)
        },
    }
}


pub enum GitRead { Standard, Literal, Immutable(Option<usize>), Index(usize), TreeDelta }

/// Keep the original failure in the receipt. Only the delta caller can
/// replace an oversized transport with a checked full listing.
fn capture_error(read:&GitRead, bound:bool, failure:Option<String>) -> (error:Option<String>)
    ensures error == if read is TreeDelta && bound {None} else {failure},
{
    if matches!(read, GitRead::TreeDelta) && bound {None} else {failure}
}

fn read_inventory<T,F:FnOnce()->Result<T,String>,D:FnOnce()->Result<T,String>>(
    bound:bool, full:F, delta:D) -> (out:Result<T,String>)
    requires bound ==> full.requires(()), !bound ==> delta.requires(()),
    ensures if bound {full.ensures((),out)} else {delta.ensures((),out)},
{ if bound {full()} else {delta()} }

fn attach_transport<T,F>(record:T, receipt:Option<(&'static str,usize)>,stderr:usize,attach:F)
    -> (out:T)
    where F:FnOnce(T,&'static str,usize,usize)->T,
    requires forall|key:&'static str,n:usize| attach.requires((record,key,n,stderr)),
    ensures match receipt {
        None=>out==record,Some((key,n))=>attach.ensures((record,key,n,stderr),out),
    },
{
    match receipt {None=>record,Some((key,n))=>attach(record,key,n,stderr)}
}

fn read_limit(read:&GitRead) -> (limit:Option<usize>)
    ensures limit == match read {
        GitRead::Immutable(n) => *n, GitRead::Index(n) => Some(*n), _ => None,
    },
{
    match read {
        GitRead::Immutable(n) => *n, GitRead::Index(n) => Some(*n), _ => None,
    }
}

// Preserve the existing receipt for a failed capture. An ordinary nonzero Git
// exit still completed capture and carries the index label.
pub fn transport_receipt(read:&GitRead, failed:bool) -> (out:Option<(&'static str,usize)>)
    ensures match read {
        GitRead::Index(n) => out == Some((if failed { "immutable_input_transport" }
            else { "index_observation_transport" }, *n)),
        GitRead::Immutable(Some(n)) => out == Some(("immutable_input_transport", *n)),
        _ => out.is_none(),
    },
{
    let limit = read_limit(read)?;
    let key = if matches!(read, GitRead::Index(_)) && !failed {
        "index_observation_transport"
    } else { "immutable_input_transport" };
    Some((key,limit))
}

pub fn git_environment<S,F>(read:&GitRead, env:S, set:F) -> (out:S)
    where F:Fn(S,&'static str,&'static str)->S,
    requires forall|s:S,k:&'static str| set.requires((s,k,"0")),
    ensures if read is Literal {
        exists|a:S,b:S,c:S|
            set.ensures((env,"GIT_LITERAL_PATHSPECS","0"),a) &&
            set.ensures((a,"GIT_GLOB_PATHSPECS","0"),b) &&
            set.ensures((b,"GIT_NOGLOB_PATHSPECS","0"),c) &&
            set.ensures((c,"GIT_ICASE_PATHSPECS","0"),out)
    } else { out == env },
{
    if !matches!(read, GitRead::Literal) { return env; }
    let a = set(env,"GIT_LITERAL_PATHSPECS","0");
    let b = set(a,"GIT_GLOB_PATHSPECS","0");
    let c = set(b,"GIT_NOGLOB_PATHSPECS","0");
    set(c,"GIT_ICASE_PATHSPECS","0")
}

pub fn check_identity_fields(fields:&[&str]) -> (out:Result<(),String>)
    ensures if fields.len()!=5 || (exists|i:int| 0 <= i < fields.len() && #[trigger] fields@[i]@==""@) {
        out.is_err() && out->Err_0@=="invalid Git checkout identity observation"@
    } else if !super::facts::git_oid(fields@[3].spec_bytes()) {
        out.is_err() && out->Err_0@=="expected full nonzero lowercase commit OID"@
    } else { out.is_ok() },
{
    if fields.len()!=5 { return Err("invalid Git checkout identity observation".to_string()); }
    let mut i=0;
    while i<fields.len()
        invariant i<=fields.len(), fields.len()==5,
            forall|j:int| 0<=j<i ==> #[trigger] fields@[j]@!=""@,
        decreases fields.len()-i,
    {
        if fields[i]=="" { return Err("invalid Git checkout identity observation".to_string()); }
        i+=1;
    }
    super::facts::full_oid(fields[3])
}

fn fresh_destination<T>(target:T, observed:Result<(),(bool,String)>) -> (out:Result<T,String>)
    ensures match observed {
        Ok(())=>out.is_err() && out->Err_0@=="destination already exists; preserve it and choose a new path"@,
        Err((true,_))=>out==Ok::<T,String>(target),
        Err((false,e))=>out==Err::<T,String>(e),
    },
{
    match observed {
        Ok(())=>Err("destination already exists; preserve it and choose a new path".to_string()),
        Err((true,_))=>Ok(target),Err((false,e))=>Err(e),
    }
}

pub fn checkout_lock(count:usize, head:bool, branch:bool, token:bool, prunable:bool) -> (ok:bool)
    ensures ok==(count==1 && head && branch && token && !prunable),
{ count==1 && head && branch && token && !prunable }

pub fn live_checkout<S,B,P>(runner:S, head:bool, branch:B, top:P) -> (out:Result<bool,String>)
    where B:FnOnce(S)->Result<(S,bool),String>, P:FnOnce(S)->Result<bool,String>,
    requires head ==> branch.requires((runner,)), forall|s:S| top.requires((s,)),
    ensures if !head {out==Ok::<bool,String>(false)}
        else { (out.is_err() && branch.ensures((runner,),Err(out->Err_0))) ||
            exists|p:(S,bool)| #[trigger] branch.ensures((runner,),Ok(p)) &&
                if p.1 { top.ensures((p.0,),out) } else { out==Ok::<bool,String>(false) } },
{
    if !head { return Ok(false); }
    let pair=branch(runner)?;
    if !pair.1 { return Ok(false); }
    top(pair.0)
}

pub fn check_untracked<F>(snapshot:Result<(),String>, inspect:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires snapshot.is_ok() ==> inspect.requires(()),
    ensures match snapshot {
        Err(e)=>out==Err::<(),String>(e),
        Ok(())=>inspect.ensures((),out),
    },
{
    snapshot?;
    inspect()
}

fn declaration_blob(entry:Option<(&str,&str)>) -> (regular:bool)
    ensures match entry {
        None=>!regular,
        Some((kind,mode))=>regular==(kind@=="blob"@ && (mode@=="100644"@ || mode@=="100755"@)),
    },
{
    match entry {
        Some((kind,mode))=>super::facts::regular_blob(kind,mode),
        None=>false,
    }
}

fn empty_declarations(code:i32, empty_stdout:bool, empty_stderr:bool) -> (empty:bool)
    ensures empty==(code==1 && empty_stdout && empty_stderr),
{ code==1 && empty_stdout && empty_stderr }

pub fn module_source<S,T,F,R>(state:S, cached:Option<T>, regular:F, empty:T, read:R)
    -> (out:Result<(S,T),String>)
    where F:FnOnce()->bool, R:FnOnce(S)->Result<(S,T),String>,
    requires cached.is_none() ==> regular.requires(()), read.requires((state,)),
    ensures match cached {
        Some(paths)=>out==Ok::<(S,T),String>((state,paths)),
        None=>(regular.ensures((),false) && out==Ok::<(S,T),String>((state,empty))) ||
            (regular.ensures((),true) && read.ensures((state,),out)),
    },
{
    if let Some(paths)=cached { return Ok((state,paths)); }
    if !regular() { return Ok((state,empty)); }
    read(state)
}

pub fn admit_gitlink<S,T,L,C,O>(enabled:bool, state:S, load:L, contains:C, observe:O)
    -> (out:Result<bool,String>)
    where L:FnOnce(S)->Result<(S,T),String>, C:FnOnce(T)->bool, O:FnOnce(S)->Result<bool,String>,
    requires enabled ==> load.requires((state,)), forall|t:T| contains.requires((t,)),
        forall|s:S| observe.requires((s,)),
    ensures if !enabled { out==Ok::<bool,String>(false) } else {
        (out.is_err() && load.ensures((state,),Err(out->Err_0))) ||
        (exists|s:S,t:T| #[trigger] load.ensures((state,),Ok((s,t))) &&
            ((contains.ensures((t,),false) && out==Ok::<bool,String>(false)) ||
             (contains.ensures((t,),true) && observe.ensures((s,),out))))
    },
{
    if !enabled { return Ok(false); }
    let (ready, paths)=load(state)?;
    assert(load.ensures((state,),Ok((ready,paths))));
    if !contains(paths) { return Ok(false); }
    observe(ready)
}

fn module_output<T,F>(code:i32, stdout_empty:bool, stderr_empty:bool, empty:T, parse:F)
    -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires parse.requires(()),
    ensures if code==1 && stdout_empty && stderr_empty { out==Ok::<T,String>(empty) }
        else { parse.ensures((),out) },
{
    if empty_declarations(code,stdout_empty,stderr_empty) { Ok(empty) } else { parse() }
}

fn live_snapshot<S,H,C>(state:S, resolve:H, check:C) -> (out:Result<(),String>)
    where H:FnOnce(S,&'static str)->Result<(S,String),String>, C:FnOnce(S,&str)->Result<(),String>,
    requires resolve.requires((state,"HEAD")), forall|s:S,h:&str| check.requires((s,h)),
    ensures (out.is_err() && resolve.ensures((state,"HEAD"),Err(out->Err_0))) ||
        (exists|s:S,h:String| #[trigger] resolve.ensures((state,"HEAD"),Ok((s,h))) &&
            (exists|text:&str| text@==h@ && #[trigger] check.ensures((s,text),out))),
{
    let (ready,head)=resolve(state,"HEAD")?;
    assert(resolve.ensures((state,"HEAD"),Ok((ready,head))));
    let text=head.as_str();
    let result=check(ready,text);
    assert(check.ensures((ready,text),result));
    result
}

/// The index is a live observation. Only request it after the selected tree loads.
fn snapshot_inputs<S,T,I,L,G>(state:S, tree:&str, load:L, git:G) -> (out:Result<(T,I),String>)
    where L:FnOnce(S,&str)->Result<(S,T),String>,
        G:FnOnce(S,[&'static str;3])->Result<I,String>,
    requires load.requires((state,tree)),
        forall|s:S| git.requires((s,["ls-files","--stage","-z"])),
    ensures (out.is_err() && load.ensures((state,tree),Err(out->Err_0))) ||
        (exists|s:S,t:T| #[trigger] load.ensures((state,tree),Ok((s,t))) &&
            match out {
                Ok((actual,index))=>actual==t && git.ensures((s,["ls-files","--stage","-z"]),Ok(index)),
                Err(e)=>git.ensures((s,["ls-files","--stage","-z"]),Err(e)),
            }),
{
    let (ready,expected)=load(state,tree)?;
    assert(load.ensures((state,tree),Ok((ready,expected))));
    let index=git(ready,["ls-files","--stage","-z"])?;
    Ok((expected,index))
}

fn clean_paths<F>(changes:Result<Vec<String>,String>, error:F) -> (out:Result<(),String>)
    where F:FnOnce(&String)->String,
    requires forall|p:&String| error.requires((p,)),
    ensures match changes {
        Err(e)=>out==Err::<(),String>(e),
        Ok(paths)=>if paths.len()==0 {out.is_ok()}
            else {out.is_err() && error.ensures((&paths@[0],),out->Err_0)},
    },
{
    let paths=changes?;
    if paths.is_empty() { Ok(()) } else { Err(error(&paths[0])) }
}

/// A malformed terminator rejects the whole inventory before any path is admitted.
fn path_inventory<S,F:Fn(S,usize,usize)->Result<S,String>>(bytes:&[u8],initial:S,visit:F)
    -> (out:Result<S,String>)
    requires forall|s:S,a:usize,b:usize| a<=b<=bytes.len() ==> visit.requires((s,a,b)),
    ensures if bytes.len()>0 && bytes@.last()!=0 {
        out.is_err() && out->Err_0@=="incomplete Git path inventory"@
    } else { match out {
        Ok(s)=>exists|trace:Seq<(usize,usize,S)>|
            #[trigger] super::facts::consumed(bytes@,false,true,initial,visit,trace) &&
            trace.last().0==bytes.len() && trace.last().2==s,
        Err(e)=>exists|trace:Seq<(usize,usize,S)>,b:usize,n:usize|
            #[trigger] super::facts::consumed(bytes@,false,true,initial,visit,trace) &&
            #[trigger] super::facts::segment(bytes@,false,trace.last().0,b,n) &&
            trace.last().0<b && visit.ensures((trace.last().2,trace.last().0,b),Err(e)),
    } },
{
    if !super::facts::complete_inventory(bytes) {return Err("incomplete Git path inventory".to_string());}
    super::facts::walk_nul(bytes,false,true,initial,visit)
}

fn inventory_member<F:FnOnce()->bool>(relative:Result<(),String>,insert:F) -> (out:Result<(),String>)
    requires relative.is_ok() ==> insert.requires(()),
    ensures match relative {
        Err(e)=>out==Err::<(),String>(e),
        Ok(())=>match out {
            Ok(())=>insert.ensures((),true),
            Err(e)=>insert.ensures((),false) && e@=="duplicate Git path"@,
        },
    },
{
    relative?;
    match super::facts::unique_entry(insert(),"duplicate Git path") {
        Ok(())=>Ok(()), Err(e)=>Err(e.to_string()),
    }
}


#[verifier::prophetic]
pub open spec fn misses<F:Fn(&String)->bool>(paths:Seq<String>, hit:F, out:Seq<String>) -> bool
    decreases paths.len(),
{
    if paths.len()==0 { out.len()==0 }
    else {
        (hit.ensures((&paths.last(),),true) && misses(paths.drop_last(),hit,out)) ||
        (hit.ensures((&paths.last(),),false) && out.len()>0 && out.last()@==paths.last()@ &&
            misses(paths.drop_last(),hit,out.drop_last()))
    }
}

pub fn pending_paths<F:Fn(&String)->bool>(paths:&[String], hit:F) -> (pending:Vec<String>)
    requires forall|p:&String| hit.requires((p,)),
    ensures misses(paths@,hit,pending@),
{
    let mut pending = Vec::new();
    let mut i = 0;
    while i < paths.len()
        invariant forall|p:&String| hit.requires((p,)), i <= paths.len(), misses(paths@.take(i as int),hit,pending@),
        decreases paths.len()-i,
    {
        let path = &paths[i];
        let found = hit(path);
        assert(paths@.take(i+1).drop_last() =~= paths@.take(i as int));
        assert(paths@.take(i+1).last() == *path);
        assert(hit.ensures((path,),found));
        if !found {
            let ghost prefix = pending@;
            pending.push(path.clone());
            assert(pending@.drop_last() =~= prefix);
            assert(pending@.last()@ == path@);
        }
        assert(misses(paths@.take(i+1),hit,pending@));
        i += 1;
    }
    assert(paths@.take(i as int) =~= paths@);
    pending
}

pub fn registry_order<T,F:Fn(&String)->Option<T>>(paths:&[String], get:F)
    -> (result:Result<Vec<(String,T)>,usize>)
    requires forall|p:&String| get.requires((p,)),
    ensures match result {
        Ok(out)=>out.len()==paths.len() && forall|i:int| 0<=i<paths.len() ==>
            (#[trigger] out@[i]).0@ == paths@[i]@ && get.ensures((&paths@[i],),Some(out@[i].1)),
        Err(i)=>i<paths.len() && get.ensures((&paths@[i as int],),None) &&
            (exists|prefix:Seq<(String,T)>| #[trigger] prefix.len()==i &&
                forall|j:int| 0<=j<i ==> (#[trigger] prefix[j]).0@==paths@[j]@ &&
                    get.ensures((&paths@[j],),Some(prefix[j].1))),
    },
{
    let mut out = Vec::with_capacity(paths.len());
    let mut i = 0;
    while i < paths.len()
        invariant forall|p:&String| get.requires((p,)), i<=paths.len(), out.len()==i,
            forall|j:int| 0<=j<i ==>
                (#[trigger] out@[j]).0@ == paths@[j]@ && get.ensures((&paths@[j],),Some(out@[j].1)),
        decreases paths.len()-i,
    {
        let path = &paths[i];
        let Some(value)=get(path) else {
            return Err(i);
        };
        out.push((path.clone(),value));
        i+=1;
    }
    Ok(out)
}

pub fn cached_input<S,T,R,W>(state:S, hit:Option<T>, read:R, save:W) -> (out:Result<T,String>)
    where R:FnOnce(S)->Result<(S,T),String>, W:FnOnce(S,&T),
    requires hit.is_none() ==> read.requires((state,)),
        forall|s:S,v:&T| save.requires((s,v)),
    ensures match hit {
        Some(value)=>out==Ok::<T,String>(value),
        None=>match out {
            Err(e)=>read.ensures((state,),Err(e)),
            Ok(v)=>exists|pair:(S,T)| #[trigger] read.ensures((state,),Ok(pair)) &&
                pair.1==v && save.ensures((pair.0,&pair.1),()),
        },
    },
{
    if let Some(value)=hit { return Ok(value); }
    let pair=read(state)?;
    save(pair.0,&pair.1);
    Ok(pair.1)
}

pub fn git_output<T,E>(code:i32, bytes:T, error:E) -> (out:Result<T,String>)
    where E:FnOnce()->String,
    requires code!=0 ==> error.requires(()),
    ensures if code==0 { out==Ok::<T,String>(bytes) }
        else { out.is_err() && error.ensures((),out->Err_0) },
{
    if code==0 { Ok(bytes) } else { Err(error()) }
}

pub fn recorded_process<T>(result:T, failure:Option<String>) -> (out:Result<T,String>)
    ensures match failure { Some(e)=>out==Err::<T,String>(e), None=>out==Ok::<T,String>(result) },
{
    match failure { Some(e)=>Err(e), None=>Ok(result) }
}

pub fn stdout_limit(limit:Option<usize>, default:usize) -> (bytes:usize)
    ensures bytes==match limit { Some(n)=>n,None=>default },
{
    match limit { Some(n)=>n,None=>default }
}

pub fn select_blob<S,T,B,G>(state:S, limit:Option<usize>, bounded:B, show:G) -> (out:Result<T,String>)
    where B:FnOnce(S,usize)->Result<T,String>, G:FnOnce(S)->Result<T,String>,
    requires limit.is_some() ==> bounded.requires((state,limit->Some_0)),
        limit.is_none() ==> show.requires((state,)),
    ensures match limit { Some(n)=>bounded.ensures((state,n),out), None=>show.ensures((state,),out) },
{
    match limit { Some(n)=>bounded(state,n), None=>show(state) }
}

pub fn sync_choice<T,B,F,D,K>(enabled:bool, branch:Option<B>, disabled:D, skipped:K, sync:F) -> (out:T)
    where F:FnOnce(B)->T, D:FnOnce()->T, K:FnOnce()->T,
    requires disabled.requires(()),skipped.requires(()),enabled && branch.is_some() ==> sync.requires((branch->Some_0,)),
    ensures if !enabled { disabled.ensures((),out) } else {
        match branch { Some(b)=>sync.ensures((b,),out), None=>skipped.ensures((),out) }
    },
{
    if !enabled {return disabled();}
    match branch {Some(b)=>sync(b), None=>skipped()}
}


/// Successful detached checkout evidence binds the sole Git registration to the requested commit.
pub fn detached_checkout_matches(requested: &str, head: &str, detached: bool,
    unique_registration: bool) -> (accepted: bool)
    ensures accepted == (requested@ == head@ && detached && unique_registration),
{
    requested == head && detached && unique_registration
}

/// A failed peel or Git deletion leaves the temporary reference unresolved in the report.
pub(crate) fn release_fetched_ref<D>(base: &str, peeled: &str, remove: D)
    -> (result: Result<(), String>)
    where D: FnOnce() -> Result<(), String>,
    requires remove.requires(()),
    ensures if base@ == peeled@ { remove.ensures((), result) }
        else { result.is_err() && result->Err_0@ == "fetched target is not a commit"@ },
{
    if base == peeled { remove() }
    else { Err("fetched target is not a commit".to_string()) }
}

#[verifier::prophetic]
pub open spec fn report_input_scope_result<S, T, R, E, O, P, C>(
    initial: S, operation: Seq<char>, publication: Option<T>,
    outputs: O, inputs: P, caller: C, out: (S, Result<Option<R>, E>),
) -> bool
    where O: FnOnce(S, T) -> (S, Result<R, E>),
        P: FnOnce(S, T) -> (S, Result<R, E>),
        C: FnOnce(S) -> (S, Result<R, E>),
{
    let selected = match out.1 {
        Ok(Some(scope)) => Some((out.0, Ok::<R, E>(scope))),
        Err(error) => Some((out.0, Err::<R, E>(error))),
        Ok(None) => None,
    };
    match selected {
        None => operation == "maintain"@ && publication.is_none() && out.0 == initial,
        Some(selected) => match publication {
            Some(publication) => if operation == "maintain"@ {
                outputs.ensures((initial, publication), selected)
            } else {
                inputs.ensures((initial, publication), selected)
            },
            None => operation != "maintain"@ && caller.ensures((initial,), selected),
        },
    }
}

/// 维护只保管子输出；普通活动保管实际发布方或调用方读取的输入。
pub fn select_report_input_scope<S, T, R, E, O, P, C>(
    state: S, operation: &str, publication: Option<T>, outputs: O, inputs: P, caller: C,
) -> (out: (S, Result<Option<R>, E>))
    where O: FnOnce(S, T) -> (S, Result<R, E>),
        P: FnOnce(S, T) -> (S, Result<R, E>),
        C: FnOnce(S) -> (S, Result<R, E>),
    requires forall|state: S, publication: T| outputs.requires((state, publication)),
        forall|state: S, publication: T| inputs.requires((state, publication)),
        forall|state: S| caller.requires((state,)),
    ensures report_input_scope_result(state, operation@, publication, outputs, inputs, caller, out),
{
    let ghost initial = state;
    let ghost original = publication;
    let maintenance = operation == "maintain";
    let selected = match publication {
        Some(publication) => if maintenance {
            outputs(state, publication)
        } else {
            inputs(state, publication)
        },
        None => if maintenance {
            return (state, Ok(None));
        } else {
            caller(state)
        },
    };
    let ghost completed = selected;
    let (state, result) = selected;
    let out = (state, match result {
        Ok(scope) => Ok(Some(scope)),
        Err(error) => Err(error),
    });
    proof {
        match original {
            Some(publication) => if maintenance {
                assert(outputs.ensures((initial, publication), completed));
            } else {
                assert(inputs.ensures((initial, publication), completed));
            },
            None => { assert(caller.ensures((initial,), completed)); },
        }
    }
    out
}

}

#[cfg(not(verus_keep_ghost))]
use crate::document::no_symlink_parents;
#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::process::{self as observation, CommandSpec, ProcessResult};
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::{Config, Start};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    path::{Path, PathBuf},
    sync::Arc,
};
#[cfg(not(verus_keep_ghost))]
use time::{OffsetDateTime, format_description::well_known::Rfc3339};

#[cfg(not(verus_keep_ghost))]
pub struct Runner {
    pub(crate) report_guard: Option<crate::ownership::DirectoryLease>,
    registration_root: PathBuf,
    registration_client: Option<Arc<crate::registration::Client>>,
    pub(crate) config: Config,
    pub(crate) birth_lease: Option<crate::ownership::Lease>,
    pub(crate) coordinator_inputs: Option<crate::retention::ReadScope>,
    pub(crate) environment: BTreeMap<String, String>,
    pub(crate) git_env: BTreeMap<String, String>,
    tool: observation::Tool,
    processes: Vec<Value>,
    reconstruction: bool,
    pub(crate) valid_retained_ref: Option<String>,
    immutable_blobs: BTreeMap<(PathBuf, String, String), Vec<u8>>,
    immutable_trees: BTreeMap<(PathBuf, String), Arc<facts::Tree>>,
}
#[cfg(not(verus_keep_ghost))]
pub struct CheckoutIdentity {
    pub top: PathBuf,
    pub common: PathBuf,
    pub metadata: PathBuf,
    pub head: String,
    pub branch: String,
}
#[cfg(not(verus_keep_ghost))]
impl Runner {
    // verus-boundary e0659bffae0658c8ef37c76838d81f7793703fa00765a3e643bf67f56773a44d Feed configuration and fetched branch observations to sync_choice before invoking Git synchronization.
    pub(crate) fn sync_default_branch(
        &mut self,
        root: &Path,
        fetched_branch: Option<&str>,
        base: &str,
    ) -> Value {
        sync_choice(
            self.config.sync_default_branch,
            fetched_branch,
            || value!({"status":"disabled"}),
            || value!({"status":"skipped","reason":"base was not fetched from the configured remote"}),
            |branch| {
                let remote = self.config.remote.clone();
                crate::default_branch::sync(self, root, &remote, branch, base)
            },
        )
    }

    // verus-boundary aa3aa4df67a019ea4b8ae6930fab8a90fa0cc1ab81f845ee9f7d19d6103bcc0a Bind registration client creation and operation-local Arc reuse to cached_input.
    pub fn registration(&mut self) -> Result<Arc<crate::registration::Client>, String> {
        let hit = self.registration_client.clone();
        cached_input(
            self,
            hit,
            |runner| {
                let client = Arc::new(crate::registration::Client::bind(
                    &runner.registration_root,
                    &runner.config,
                    &runner.environment,
                )?);
                Ok((runner, client))
            },
            |runner, client| runner.registration_client = Some(Arc::clone(client)),
        )
    }

    // verus-boundary 22008708d9c72059f28f00fc42875a76e85d51154ea1b54d9df24f14f32f6dca Send empty stdin to the same observed Git input route.
    pub(crate) fn command(&mut self, root: &Path, args: &[&str]) -> Result<ProcessResult, String> {
        self.input(root, args, &[])
    }
    // verus-boundary c61a68d7933ebb12bc77693f5a9301206a61232f5bd60b9f004310b65235225f Bind input bytes to the standard Git read and configured timeout.
    pub(crate) fn input(
        &mut self,
        root: &Path,
        args: &[&str],
        input: &[u8],
    ) -> Result<ProcessResult, String> {
        self.observe(
            root,
            args,
            input,
            GitRead::Standard,
            self.config.timeout_seconds,
        )
    }
    // verus-boundary 66b070e785829b74f7f32899aeac4aef5bd9d12c1094d77ebd31ded29bfcf8d5 Bind git_environment, read_limit, stdout_limit, transport_receipt and process_record to the native subprocess and retained streams for this operation.
    fn observe(
        &mut self,
        root: &Path,
        args: &[&str],
        input: &[u8],
        read: GitRead,
        timeout_seconds: u64,
    ) -> Result<ProcessResult, String> {
        let environment = git_environment(&read, self.git_env.clone(), |mut env, key, value| {
            env.insert(key.into(), value.into());
            env
        });
        let mut argv = vec!["--no-replace-objects".into()];
        argv.extend(args.iter().map(|s| (*s).into()));
        let spec = CommandSpec {
            program: self
                .tool
                .path
                .to_str()
                .ok_or("Git path is not UTF-8")?
                .into(),
            args: argv.clone(),
            env: environment,
            timeout_seconds,
            output_limit_bytes: self.config.output_limit_bytes,
        };
        let _custody = crate::retention::forward_scope()?;
        let result = crate::process::git_process(
            root,
            &spec,
            input,
            Some(&self.tool.sha256),
            stdout_limit(read_limit(&read), spec.output_limit_bytes),
        );
        process_record(
            &mut self.processes,
            result,
            |records, process| {
                let mut record = value!({"root":root,"argv":argv});
                record["process"] = process.compact_for_report(self.reconstruction)?;
                records.push(attach_transport(
                    record,
                    transport_receipt(&read, process.failure.is_some()),
                    self.config.output_limit_bytes,
                    |mut record, key, stdout, stderr| {
                        record[key] =
                            value!({"stdout_limit_bytes":stdout,"stderr_limit_bytes":stderr});
                        record
                    },
                ));
                Ok(capture_error(
                    &read,
                    process.stdout_bound_only,
                    process.failure.clone(),
                ))
            },
            |records, error| {
                records.push(value!({"root":root,"argv":argv,"process":null,"error":error}));
            },
        )
    }
    // verus-boundary 47c9cede9a22e71742252846574dff7d90f07717e43d650db4dde1e76c5d34b3 Pass observed Git process results to output without text conversion.
    pub(crate) fn git(&mut self, root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
        let process = self.command(root, args)?;
        Self::output(process, args)
    }
    // verus-boundary fa13f7110d0554d6b965ea9e01264462fc8898ad33b67bdf3986935fed1a7fd0 Use standard transport with the removal timeout and literal operand after the option terminator.
    pub(crate) fn remove_host_checkout(
        &mut self,
        root: &Path,
        path: &str,
        seconds: u64,
    ) -> Result<(), String> {
        let args = ["worktree", "remove", "--", path];
        let result = self.observe(root, &args, &[], GitRead::Standard, seconds)?;
        Self::output(result, &args).map(|_| ())
    }
    // verus-boundary 48a77cdfc263bbf4f67fa5f2ff8baf33983479183461c00a1259039b2e82c3ac Bind the supplied index limit to the observed process and gate returned bytes through output.
    pub(crate) fn index_observation(
        &mut self,
        root: &Path,
        args: &[&str],
        limit: usize,
    ) -> Result<Vec<u8>, String> {
        let result = self.observe(
            root,
            args,
            &[],
            GitRead::Index(limit),
            self.config.timeout_seconds,
        )?;
        Self::output(result, args)
    }
    // verus-boundary db0d4c6380bb3447f0de748c43441299d8252b57d322804b9ede7ffe540783fc Bind the literal Git read to git_environment through observe and gate returned bytes through output.
    pub fn literal_inventory(&mut self, root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
        let process = self.observe(
            root,
            args,
            &[],
            GitRead::Literal,
            self.config.timeout_seconds,
        )?;
        Self::output(process, args)
    }
    // verus-boundary 29fb984e624377c8c4b7f247990319aadc57b62debf9938d2ad40c9cee703410 Bind process status and stderr formatting to git_output.
    fn output(process: ProcessResult, args: &[&str]) -> Result<Vec<u8>, String> {
        git_output(process.exit_code, process.stdout_bytes, || {
            format!(
                "Git {} exited {}: {}",
                args[0], process.exit_code, process.stderr
            )
        })
    }
    // verus-boundary 86898541b24ef5d3da1cd9dbb163ac9aec15bb5eb37b530122c937677701c801 Decode the admitted Git stdout using native strict UTF-8.
    pub(crate) fn text(&mut self, root: &Path, args: &[&str]) -> Result<String, String> {
        String::from_utf8(self.git(root, args)?).map_err(|_| "Git output is not UTF-8".into())
    }
    // verus-boundary 92c9c973e874e367e9dc4afd4ff5d2d1fa9179c53f80fc558295f488884ff13d Bind the verified Git revision query and trimmed text to full_oid.
    pub(crate) fn oid(&mut self, root: &Path, revision: &str) -> Result<String, String> {
        let oid = self
            .text(
                root,
                &["rev-parse", "--verify", "--end-of-options", revision],
            )?
            .trim()
            .to_string();
        facts::full_oid(&oid)?;
        Ok(oid)
    }
    /// Read the current checkout identity in one Git invocation. This is a live
    /// observation, never an immutable-object cache or a cross-effect snapshot.
    // verus-boundary 7e0174b6b25b8639b0d1a7ab1cb3e6a4290a18536b7a7bec8a5317413b219078 Bind the live rev-parse request to the checkout_identity reader without caching.
    pub(crate) fn checkout_identity(&mut self, root: &Path) -> Result<CheckoutIdentity, String> {
        checkout_identity(root, |args| self.text(root, args))
    }
    // verus-boundary c0c7747e05f5c8d4b6a634b3083bd37c02b3188305e169c26e28b437c79c9eb9 Bind tree_basis to the native root and OID widths. Feed cached_input a full listing or a checked tree delta from the same report.
    pub(crate) fn tree(&mut self, root: &Path, oid: &str) -> Result<Arc<facts::Tree>, String> {
        facts::full_oid(oid)?;
        let key = (root.to_path_buf(), oid.to_owned());
        let hit = self.immutable_trees.get(&key).cloned();
        cached_input(
            self,
            hit,
            |runner| {
                let basis = runner.immutable_trees.iter().find(|((path, prior), tree)| {
                    tree_basis(
                        runner.reconstruction,
                        path == root,
                        prior.len(),
                        oid.len(),
                        || facts::listing_size(tree),
                    )
                });
                let tree = if let Some(((_, prior), entries)) = basis {
                    let prior = prior.clone();
                    let entries = Arc::clone(entries);
                    let expected = runner.oid(root, &format!("{oid}^{{tree}}"))?;
                    crate::verified_lifecycle::require_match(
                        expected.len() == oid.len(),
                        "inconsistent Git tree OID width",
                    )?;
                    let args = [
                        "diff-tree",
                        "--raw",
                        "-r",
                        "-z",
                        "--no-commit-id",
                        "--no-abbrev",
                        "--no-renames",
                        "--no-ext-diff",
                        "--no-textconv",
                        "--ignore-submodules=none",
                        "--no-relative",
                        &prior,
                        oid,
                        "--",
                    ];
                    let delta = runner.observe(
                        root,
                        &args,
                        &[],
                        GitRead::TreeDelta,
                        runner.config.timeout_seconds,
                    )?;
                    let limit = runner.config.output_limit_bytes;
                    let inventory = read_inventory(
                        delta.stdout_bound_only,
                        || {
                            let full = runner.git(root, &["ls-tree", "-rz", "--full-tree", oid])?;
                            facts::parse_tree(&full)
                        },
                        || {
                            let changes = Self::output(delta, &args)?;
                            facts::apply_tree_delta(&entries, &changes, &expected)
                        },
                    )?;
                    facts::verify_tree(inventory, &expected, limit, || {
                        runner.git(root, &["ls-tree", "-rd", "-z", "--full-tree", oid])
                    })?
                } else {
                    facts::parse_tree(&runner.git(root, &["ls-tree", "-rz", "--full-tree", oid])?)?
                };
                Ok((runner, Arc::new(tree)))
            },
            |runner, tree| {
                runner.immutable_trees.insert(key, Arc::clone(tree));
            },
        )
    }
    // verus-boundary eb82b5d3f4b5441d7f5ab319ccd09f4b86f1d2c26a44bc94399171ae2c5582cf Bind cached_input and select_blob to immutable transport limits, Git object reads and the native cache.
    pub fn blob(&mut self, root: &Path, oid: &str, path: &str) -> Result<Vec<u8>, String> {
        facts::full_oid(oid)?;
        let key = (root.to_path_buf(), oid.to_owned(), path.to_owned());
        // Only successful immutable reads can be reused within this operation.
        let hit = self.immutable_blobs.get(&key).cloned();
        cached_input(
            self,
            hit,
            |runner| {
                let limit = runner.config.immutable_input_limits.get(path).copied();
                let bytes = select_blob(
                    &mut *runner,
                    limit,
                    |r, n| {
                        facts::acquire_immutable_input(oid, path, n, |args, input, transport| {
                            let process = r.observe(
                                root,
                                args,
                                input,
                                GitRead::Immutable(transport),
                                r.config.timeout_seconds,
                            )?;
                            Self::output(process, args)
                        })
                    },
                    |r| r.git(root, &["show", &format!("{oid}:{path}")]),
                )?;
                Ok((runner, bytes))
            },
            |runner, bytes| {
                runner.immutable_blobs.insert(key, bytes.clone());
            },
        )
    }
    // verus-boundary 908c5221c0b58060e1f404972a96c4455732cbf5ce1c79f700b4b69373356bf6 Bind pending_paths and explicit reads to the cache. Replay acquired rows before registry_order checks each requested value.
    fn registry_blobs(
        &mut self,
        root: &Path,
        oid: &str,
        paths: &[String],
    ) -> Result<Vec<(String, Vec<u8>)>, String> {
        facts::full_oid(oid)?;
        let pending = pending_paths(paths, |path| {
            self.immutable_blobs
                .contains_key(&(root.to_path_buf(), oid.into(), path.clone()))
        });
        // Explicit data contracts bypass diagnostic-sized registry batching.
        crate::verified_lifecycle::recover_entries(&mut *self, pending.len(), |runner, i| {
            let path = &pending[i];
            explicit_read(
                runner.config.immutable_input_limits.contains_key(path),
                || runner.blob(root, oid, path).map(|_| ()),
            )?;
            Ok::<_, String>(runner)
        })?;
        let pending = pending_paths(&pending, |path| {
            self.immutable_blobs
                .contains_key(&(root.to_path_buf(), oid.into(), path.clone()))
        });
        let acquired = facts::acquire_registry_blobs(
            oid,
            &pending,
            self.config.output_limit_bytes,
            |args, input| {
                let process = self.input(root, args, input)?;
                Self::output(process, args)
            },
        )?;
        let count = acquired.len();
        crate::verified_lifecycle::recover_entries(
            (&mut self.immutable_blobs, acquired.into_iter()),
            count,
            |(cache, mut entries), _| {
                let (path, bytes) = entries.next().ok_or("incomplete registry batch")?;
                cache.insert((root.to_path_buf(), oid.into(), path), bytes);
                Ok::<_, String>((cache, entries))
            },
        )?;
        registry_order(paths, |path| {
            self.immutable_blobs
                .get(&(root.to_path_buf(), oid.into(), path.clone()))
                .cloned()
        })
        .map_err(|i| format!("missing registered blob after acquisition: {}", paths[i]))
    }
    // verus-boundary 237629ce304607c6a8d3344d05034df40ed1fca22fac1fb31880c98f42bafaba Supply the NUL-delimited worktree list to parse_inventory.
    pub(crate) fn inventory(
        &mut self,
        root: &Path,
    ) -> Result<Vec<BTreeMap<String, String>>, String> {
        let text = self.text(root, &["worktree", "list", "--porcelain", "-z"])?;
        parse_inventory(&text)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary eb2f74659a422ea56bc3e39987e5cb86db80df81b6e76be000bb08fc949162ab Split native rev-parse output and run check_identity_fields before joining paths.
pub(crate) fn checkout_identity(
    root: &Path,
    git: impl FnOnce(&[&str]) -> Result<String, String>,
) -> Result<CheckoutIdentity, String> {
    let observed = git(&[
        "rev-parse",
        "--show-toplevel",
        "--git-common-dir",
        "--absolute-git-dir",
        "HEAD",
        "--symbolic-full-name",
        "HEAD",
    ])?;
    let fields: Vec<_> = observed.trim_end_matches('\n').split('\n').collect();
    check_identity_fields(&fields)?;
    Ok(CheckoutIdentity {
        top: root.join(fields[0]),
        common: root.join(fields[1]),
        metadata: root.join(fields[2]),
        head: fields[3].into(),
        branch: fields[4].into(),
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c11ecece3ad44c20e49308ac638f212475ec4f66ee761b67ba0aaecf3dd5c13e Bind both levels of walk_nul to native UTF-8 fields and unique_entry to map insertion and worktree presence.
pub fn parse_inventory(text: &str) -> Result<Vec<BTreeMap<String, String>>, String> {
    facts::walk_nul(
        text.as_bytes(),
        true,
        true,
        Vec::new(),
        |mut rows, start, end| {
            let record = &text[start..end];
            let fields = facts::walk_nul(
                record.as_bytes(),
                false,
                true,
                BTreeMap::new(),
                |mut fields, a, b| {
                    let field = &record[a..b];
                    let (key, v) = field.split_once(' ').unwrap_or((field, ""));
                    facts::unique_entry(
                        fields.insert(key.into(), v.into()).is_none(),
                        "duplicate Git worktree inventory field",
                    )?;
                    Ok::<_, String>(fields)
                },
            )?;
            facts::unique_entry(
                fields.contains_key("worktree"),
                "missing Git worktree inventory path",
            )?;
            rows.push(fields);
            Ok(rows)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7c5052b46072ca0933cb45c88eab79bdba03483ca5cb89fbe6e6409d6cdff459 Supply canonical parent and literal destination metadata to fresh_destination.
fn destination(path: &Path) -> Result<PathBuf, String> {
    let parent = path.parent().ok_or("destination has no parent")?;
    let name = path.file_name().ok_or("destination has no name")?;
    let target = fs::canonicalize(parent)
        .map_err(|e| format!("destination parent: {e}"))?
        .join(name);
    let observed = fs::symlink_metadata(&target)
        .map(|_| ())
        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
    fresh_destination(target, observed)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a042c4d771b4b8c810209c3043d832d2cf50701e43a3a349df964fb1baf35f70 Bind detached_options and detached_source to CLI fields, Git inventory and native destination paths before creating the detached checkout.
pub(crate) fn detached(args: &[String]) -> Result<Value, String> {
    let [_, root_key, root, commit_key, commit, path_key, path] = args else {
        return Err("usage: chrono-worktree checkout-detached --host-root ROOT --commit OID --path DESTINATION".into());
    };
    if !detached_options(root_key, commit_key, path_key) {
        return Err("expected --host-root ROOT --commit OID --path DESTINATION".into());
    }
    facts::full_oid(commit)?;
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let config_path = ".chrono-harness/worktree.json";
    let (config, bytes) = crate::configuration(&root, config_path)?;
    if config.automatic_cleanup.is_some() {
        return Err("detached checkout requires a host-managed worktree lifecycle".into());
    }
    with_report(
        &root,
        config_path,
        config,
        &bytes,
        "checkout-detached",
        "created",
        |r, _, report| {
            let source = r.checkout_identity(&root)?;
            if fs::canonicalize(source.top).map_err(|e| e.to_string())? != root {
                return Err("host root must be the actual Git checkout root".into());
            }
            if r.blob(&root, &source.head, config_path)? != bytes {
                return Err("worktree configuration differs from source commit".into());
            }
            let target = destination(&root.join(path))?;
            let inventory = r.inventory(&root)?;
            // A linked checkout may be older than the coordinator's committed lifecycle policy.
            // This standalone entry is owned by the actual coordinator.
            detached_source(
                inventory
                    .first()
                    .and_then(|row| row.get("worktree"))
                    .map(Path::new)
                    == Some(root.as_path()),
                || {
                    inventory
                        .iter()
                        .any(|row| target.starts_with(Path::new(&row["worktree"])))
                },
            )?;
            if r.oid(&root, &format!("{commit}^{{commit}}"))? != *commit {
                return Err("requested object must itself be a commit".into());
            }
            let path = target.to_str().ok_or("destination is not UTF-8")?;
            report["base"] = value!(commit);
            report["destination"] = value!(target);
            // Reserve an absent path atomically. Git accepts the resulting empty directory.
            fs::create_dir(&target).map_err(|e| format!("reserve new destination: {e}"))?;
            r.git(&root, &["worktree", "add", "--detach", "--", path, commit])?;
            let rows = r.inventory(&root)?;
            let mut records = rows
                .iter()
                .filter(|row| row.get("worktree").is_some_and(|p| p == path));
            let row = records
                .next()
                .ok_or("missing detached worktree registration")?;
            if !detached_checkout_matches(
                commit,
                row.get("HEAD").map(String::as_str).unwrap_or(""),
                row.contains_key("detached") && !row.contains_key("branch"),
                records.next().is_none(),
            ) {
                return Err("detached worktree registration differs from requested commit".into());
            }
            let observed = r.checkout_identity(&target)?;
            if !detached_checkout_matches(
                commit,
                &observed.head,
                observed.branch == "HEAD",
                fs::canonicalize(observed.top).map_err(|e| e.to_string())? == target
                    && fs::canonicalize(observed.common).map_err(|e| e.to_string())?
                        == fs::canonicalize(source.common).map_err(|e| e.to_string())?,
            ) {
                return Err("detached checkout identity differs from registration".into());
            }
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5d79167931cf2eda0e48979ec9fef238a1171839cfdadcd93c2e0808c14b1e96 Bind checkout_lock and live_checkout to unique inventory, Git branch and physical top-level observations.
pub(crate) fn ensure_identity(
    r: &mut Runner,
    source: &Path,
    target: &Path,
    branch: &str,
    base: &str,
    token: &str,
) -> Result<(), String> {
    let inventory = r.inventory(source)?;
    let rows: Vec<_> = inventory
        .iter()
        .filter(|row| row.get("worktree").is_some_and(|s| Path::new(s) == target))
        .collect();
    let row = rows.first();
    if !checkout_lock(
        rows.len(),
        row.and_then(|m| m.get("HEAD")).map(String::as_str) == Some(base),
        row.and_then(|m| m.get("branch")) == Some(&format!("refs/heads/{branch}")),
        row.and_then(|m| m.get("locked")).map(String::as_str) == Some(token),
        row.is_some_and(|m| m.contains_key("prunable")),
    ) {
        return Err("created worktree identity or lock changed; preserve it for recovery".into());
    }
    let same = r.oid(target, "HEAD")? == base;
    if !live_checkout(
        r,
        same,
        |runner| {
            let branch_matches = runner.text(target, &["symbolic-ref", "HEAD"])?.trim()
                == format!("refs/heads/{branch}");
            Ok((runner, branch_matches))
        },
        |runner| {
            Ok(fs::canonicalize(
                runner
                    .text(target, &["rev-parse", "--show-toplevel"])?
                    .trim(),
            )
            .map_err(|e| e.to_string())?
                == target)
        },
    )? {
        return Err(
            "created checkout differs from requested clean snapshot; preserve it for recovery"
                .into(),
        );
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8659665f3b0cb7a1945ec9935834341e73ab41855fbcba778bad5ec442ede493 Bind UTF-8 slicing and native set insertion to path_inventory and inventory_member.
pub fn paths(bytes: Vec<u8>) -> Result<BTreeSet<String>, String> {
    let text = String::from_utf8(bytes).map_err(|_| "Git path is not UTF-8")?;
    path_inventory(text.as_bytes(), BTreeSet::new(), |mut paths, start, end| {
        let path = &text[start..end];
        inventory_member(crate::document::relative_path(path), || {
            paths.insert(path.to_owned())
        })?;
        Ok(paths)
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fb2a871f451c024eaedd2b1dbc04f415b8e101d6d1c2f505a47090d5d00876dc Bind the live HEAD resolution and cleanliness_at to live_snapshot.
pub fn cleanliness(r: &mut Runner, target: &Path, config: &Value) -> Result<(), String> {
    live_snapshot(
        r,
        |runner, reference| {
            let head = runner.oid(target, reference)?;
            Ok((runner, head))
        },
        |runner, head| cleanliness_at(runner, target, head, config),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 04387ed65d89cfee7b7525587ee892130f7c3d9d3b30b2d49345e3494735fbfc Run check_untracked after exact_checkout for lifecycle consumers.
pub(crate) fn cleanliness_at(
    r: &mut Runner,
    target: &Path,
    candidate: &str,
    config: &Value,
) -> Result<(), String> {
    check_untracked(exact_checkout(r, target, candidate), || {
        untracked(r, target, config)
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ff5e833ae7eeed5c61a95f9bdb3840a76712650156e3d1c87cbd6e0e5ee44f9f Use observe_checkout with separate gitlink admission disabled.
pub(crate) fn exact_checkout(r: &mut Runner, target: &Path, tree: &str) -> Result<(), String> {
    observe_checkout(r, target, tree, false)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0fdbc04f107213f71beac7f07260b3f10f96f6eaaa326141c0352895bcb592d8 Use check_untracked after a snapshot that observes declared submodules.
pub fn check_input_cleanliness(
    r: &mut Runner,
    target: &Path,
    candidate: &str,
    config: &Value,
) -> Result<(), String> {
    check_untracked(observe_checkout(r, target, candidate, true), || {
        untracked(r, target, config)
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary cd9a707b09d61b161adc370ae85a8abe8d3b62e0709d2d9dfe3a7aefad03ee2e Use snapshot_inputs before gitlink admission, lazy declaration reads and clean_paths.
fn observe_checkout(
    r: &mut Runner,
    target: &Path,
    tree: &str,
    observe_submodules: bool,
) -> Result<(), String> {
    let (expected, index) = snapshot_inputs(
        &mut *r,
        tree,
        |runner, oid| {
            let entries = runner.tree(target, oid)?;
            Ok((runner, entries))
        },
        |runner, args| runner.git(target, &args),
    )?;
    let mut declarations = None;
    let changes = facts::checkout_changes_with_gitlinks(target, &expected, &index, |path, oid| {
        let result = admit_gitlink(
            observe_submodules,
            &mut *r,
            |r| {
                let (r, paths) = module_source(
                    r,
                    declarations.take(),
                    || {
                        declaration_blob(
                            expected
                                .get(".gitmodules")
                                .map(|entry| (entry.kind.as_str(), entry.mode.as_str())),
                        )
                    },
                    BTreeSet::new(),
                    |r| {
                        let object = format!("{tree}:.gitmodules");
                        let args = [
                            "config",
                            "--no-includes",
                            "--null",
                            "--blob",
                            &object,
                            "--get-regexp",
                            r"^submodule\..*\.path$",
                        ];
                        let observed = r.command(target, &args)?;
                        let paths = module_output(
                            observed.exit_code,
                            observed.stdout_bytes.is_empty(),
                            observed.stderr.is_empty(),
                            BTreeSet::new(),
                            || {
                                Ok(facts::gitmodule_paths(&Runner::output(observed, &args)?)?
                                    .into_iter()
                                    .map(str::to_owned)
                                    .collect())
                            },
                        )?;
                        Ok((r, paths))
                    },
                )?;
                Ok((r, declarations.insert(paths)))
            },
            |paths| paths.contains(path),
            |r| {
                facts::gitlink_checkout_matches(target, path, oid, |directory, args| {
                    r.git(directory, args)
                })
            },
        );
        result.map_err(|error: String| {
            format!("E_SNAPSHOT_DIRTY: cannot verify submodule {path:?}: {error}")
        })
    });
    clean_paths(changes, |path| {
        format!(
            "E_SNAPSHOT_DIRTY: index or working tree differs from the requested snapshot at {path:?}; preserve it for recovery"
        )
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6cf241cbf3097bb06da08aeebe12c89edc04d93373472ee2c2478a878e898746 Use literal registered exclusions and feed registration results to clean_paths.
pub(crate) fn untracked(r: &mut Runner, target: &Path, config: &Value) -> Result<(), String> {
    let artifacts = facts::artifact_directories(config)?;
    let exclusions = facts::artifact_exclusions(&artifacts);
    // Read both ignored and nonignored files together. An ignore-rule change
    // between two complementary queries must not make a present file disappear.
    // Admission only needs to find unregistered work, not list every file in it.
    let mut args = vec![
        "ls-files",
        "--others",
        "--directory",
        "--no-empty-directory",
        "-z",
        "--",
        ".",
    ];
    args.extend(exclusions.iter().map(String::as_str));
    let observed: Vec<_> = paths(r.literal_inventory(target, &args)?)?
        .into_iter()
        .collect();
    let unexpected = r.registration()?.nonartifact_paths(config, &observed);
    clean_paths(unexpected, |path| {
        format!(
            "E_SNAPSHOT_DIRTY: untracked path {path:?} is outside the registered artifact directories; preserve it for recovery"
        )
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 56ed043a41f15817f91a001544389acc1826f60076ccf4619eaa180f0fbfe97f Bind the workflow's registered prefixes and actual UTF-8 suffixes to creation_target.
pub(crate) fn selected_target<'a>(
    workflow: &'a Value,
    requested: Option<&'a str>,
    kind: &str,
    has_origin: bool,
    initial: bool,
) -> Result<&'a str, &'static str> {
    let default = workflow["target_branch"]
        .as_str()
        .ok_or("missing registered target branch")?;
    let name = requested.unwrap_or_default();
    let feature = workflow["feature_prefix"]
        .as_str()
        .is_none_or(|p| name.starts_with(p));
    let integration = workflow["integration_prefix"]
        .as_str()
        .is_some_and(|p| !p.is_empty() && name.len() > p.len() && name.starts_with(p));
    crate::verified_lifecycle::creation_target(
        default,
        requested,
        kind,
        has_origin,
        initial,
        feature,
        integration,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2b1f7f7cf0bb0758d8de20b99c53664577ce029341d527d6af83d53eef91da69 Feed checkout blobs, Git parents and advertised HEAD to committed_config, initial_source, selected_target and source_ref. Gate fetch and add on after_intent, then check identity and cleanliness before finish_creation.
pub(crate) fn execute(
    r: &mut Runner,
    o: &Start,
    bytes: &[u8],
    token: &str,
    report: &mut Value,
    keep_locked: bool,
) -> Result<(), String> {
    let source = &o.root;
    let observed = r.checkout_identity(source)?;
    if fs::canonicalize(&observed.top).map_err(|e| e.to_string())? != *source {
        return Err("host root must be the actual Git checkout root".into());
    }
    let source_head = observed.head;
    report["source_commit"] = value!(source_head);
    report["creation_kind"] = value!(o.kind);
    committed_config(
        false,
        r.blob(source, &source_head, &o.config_path)? == bytes,
    )?;
    let source_config_path = r.config.host_config.clone();
    let (source_registrations, source_digest) =
        registrations(r, source, &source_head, &source_config_path)?;
    let source_workflow = source_registrations.workflow();
    let remote = r.config.remote.clone();
    // Inspect the commit object itself. A shallow clone can hide a real parent from rev-list.
    let initial = initial_source(r.config.initial_remote_default, || {
        Ok(
            crate::facts::commit_parents(&r.git(source, &["cat-file", "commit", &source_head])?)?
                .is_empty(),
        )
    })?;
    let has_origin = matches!(&r.config.check_inputs,
        Some(crate::check_inputs::Policy::Full(p)) if p.roles.contains_key(&o.kind));
    let target_branch = selected_target(
        source_workflow,
        o.base.as_deref(),
        &o.kind,
        has_origin,
        initial,
    )?;
    let target_ref = if initial {
        let (reference, advertised) = crate::default_branch::advertised_head(r, source, &remote)?
            .ok_or("initial worktree requires a symbolic remote HEAD")?;
        if !source_ref(
            reference.starts_with("refs/heads/"),
            &advertised,
            &source_head,
        ) {
            return Err(
                "initial worktree requires the remote default branch at the source commit".into(),
            );
        }
        reference
    } else {
        format!("refs/heads/{target_branch}")
    };
    r.git(source, &["check-ref-format", &target_ref])?;
    let target = destination(&o.destination)?;
    let rows = r.inventory(source)?;
    crate::verified_lifecycle::recover_entries((), rows.len(), |(), i| {
        let existing = Path::new(rows[i].get("worktree").unwrap());
        if target.starts_with(existing) {
            return Err("destination overlaps an existing worktree".to_string());
        }
        Ok(())
    })?;
    let fetch_ref = format!("refs/chrono-harness/fetch/{token}");
    let spec = format!("{target_ref}:{fetch_ref}");
    report["fetch_ref"] = value!(fetch_ref);
    report["remote"] = value!(remote);
    report["target_ref"] = value!(target_ref);
    registered_policy(
        &source_registrations,
        &o.config_path,
        &r.config.report_directory,
    )?;
    report["source_registry_digest"] = value!(source_digest);
    after_intent(crate::fetch_recovery::publish(source, report), || {
        r.git(
            source,
            &[
                "fetch",
                "--no-tags",
                "--no-write-fetch-head",
                "--refmap=",
                "--",
                &remote,
                &spec,
            ],
        )
    })?;
    let base = r.oid(source, &fetch_ref)?;
    let tree = r.oid(source, &format!("{base}^{{tree}}"))?;
    let peeled = r.oid(source, &format!("{base}^{{commit}}"))?;
    release_fetched_ref(&base, &peeled, || {
        report["base"] = value!(base);
        report["base_tree"] = value!(tree);
        r.git(
            source,
            &["update-ref", "--no-deref", "-d", &fetch_ref, &base],
        )?;
        Ok(())
    })?;
    report["fetch_ref_removed"] = value!(true);
    if initial {
        let (reference, oid) = crate::default_branch::advertised_head(r, source, &remote)?
            .ok_or("initial worktree lost the symbolic remote HEAD")?;
        if !crate::default_branch::initial_root_matches(
            &target_ref,
            &source_head,
            &base,
            &reference,
            &oid,
        ) {
            return Err("remote default branch changed during initial worktree creation".into());
        }
    }
    committed_config(true, r.blob(source, &base, &o.config_path)? == bytes)?;
    let config_path = r.config.host_config.clone();
    let (registrations, registry_digest) = registrations(r, source, &base, &config_path)?;
    let workflow = registrations.workflow();
    if workflow["target_branch"] != source_workflow["target_branch"]
        || selected_target(workflow, o.base.as_deref(), &o.kind, has_origin, initial)?
            != target_branch
    {
        return Err("fetched target changed target branch; adopt its configuration".into());
    }
    registered_policy(&registrations, &o.config_path, &r.config.report_directory)?;
    let prefix_key = format!("{}_prefix", o.kind);
    let prefix = workflow[&prefix_key]
        .as_str()
        .ok_or("missing registered branch prefix")?;
    let branch = format!("{prefix}{}", o.name);
    let other = if o.kind == "feature" {
        "integration_prefix"
    } else {
        "feature_prefix"
    };
    if prefix.is_empty()
        || workflow["target_branch"] == branch
        || workflow[other]
            .as_str()
            .is_some_and(|p| branch.starts_with(p))
    {
        return Err("created branch must have one distinct registered role".into());
    }
    let branch_ref = format!("refs/heads/{branch}");
    r.git(source, &["check-ref-format", &branch_ref])?;
    let old = r.command(source, &["show-ref", "--verify", "--quiet", &branch_ref])?;
    new_branch(old.exit_code, |n| format!("branch lookup exited {n}"))?;
    if destination(&target)? != target {
        return Err("destination changed during preparation".into());
    }
    let started = OffsetDateTime::now_utc()
        .format(&Rfc3339)
        .map_err(|e| e.to_string())?;
    report["branch_ref"] = value!(branch);
    report["destination"] = value!(target);
    report["branch_started_at"] = value!(started);
    report["registry_digest"] = value!(registry_digest);
    let path = target.to_str().ok_or("destination is not UTF-8")?;
    after_intent(crate::recovery::publish(source, report), || {
        // No existing branch reset, no inherited tracking setup, no restore recipe.
        r.git(
            source,
            &[
                "worktree",
                "add",
                "--lock",
                "--reason",
                token,
                "--no-track",
                "-b",
                &branch,
                "--",
                path,
                &base,
            ],
        )
    })?;
    ensure_identity(r, source, &target, &branch, &base, token)?;
    cleanliness(r, &target, registrations.config())?;
    report["context"] = value!({"base":base,"candidate":base,"dev_tip":base,"fork_point":base,"branch_ref":branch,"branch_started_at":started});
    finish_creation(keep_locked, || unlock(r, source, path, &branch_ref, &base))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 88838a0936a8aacd01633850d589d532cb01522316fc24c9f76e199d9cd3e406 Supply the resolved config and FILEMAP JSON to registered_policy_inputs.
pub fn registered_policy(
    registrations: &Registrations,
    policy: &str,
    report_directory: &str,
) -> Result<(), String> {
    registered_policy_inputs(
        registrations.config(),
        registrations.filemap(),
        policy,
        report_directory,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f4cac5934de6a4a741fa4deb4ff477c923231a855e8eb65715d5bf3339aebb7 Project JSON membership and the untracked directory prefix into policy_owners in diagnostic order.
pub fn registered_policy_inputs(
    config: &Value,
    filemap: &Value,
    policy: &str,
    report_directory: &str,
) -> Result<(), String> {
    let files = filemap["files"].as_array().unwrap();
    policy_owners(
        !crate::verified_lifecycle::all_recovery_rows(files.len(), |i| files[i]["path"] != policy),
        || {
            let artifacts = config["artifacts"].as_array().unwrap();
            !crate::verified_lifecycle::all_recovery_rows(artifacts.len(), |i| {
                let a = &artifacts[i];
                !report_owner(a["tracked"].as_bool(), a["path"].as_str(), |p| {
                    report_directory.starts_with(p)
                })
            })
        },
    )
    .map_err(str::to_owned)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f9a5a3e2180a735eaf212bcd2c2fabcf74a321c6b6567189a41a91c7852ccec5 Observe Git inventory after unlock and require unlocked_registration for the same path, base and branch.
pub(crate) fn unlock(
    r: &mut Runner,
    source: &Path,
    path: &str,
    branch_ref: &str,
    base: &str,
) -> Result<(), String> {
    r.git(source, &["worktree", "unlock", path])?;
    let rows = r.inventory(source)?;
    if !rows.iter().any(|row| {
        unlocked_registration(
            row.get("worktree").is_some_and(|p| p == path),
            row.get("HEAD").map(String::as_str) == Some(base),
            crate::maintenance::matches_checkout_reference(row, branch_ref),
            row.contains_key("locked"),
        )
    }) {
        return Err("worktree changed during final observation".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1948640b3d9bb35738a9db18754d385277384c08ac24edb076e65997f4a233e5 Use creation_labels and publish_origin to bind successful creation to its full input policy and native publisher.
pub(super) fn create(
    o: Start,
    config: Config,
    bytes: Vec<u8>,
    plan: Option<crate::reconstruct::Input>,
) -> Result<Value, String> {
    let (operation, success) = creation_labels(plan.is_some());
    let origin = config.check_inputs.clone();
    let report =
        with_report(
            &o.root,
            &o.config_path,
            config,
            &bytes,
            operation,
            success,
            |runner, token, report| {
                crate::automatic::create(runner, &o, &bytes, token, report, |runner, report| {
                    match plan {
                        Some(plan) => {
                            crate::reconstruct::execute(runner, &o, &bytes, token, report, plan)
                        }
                        None => execute(runner, &o, &bytes, token, report, false),
                    }
                })
            },
        )?;
    let full = match origin {
        Some(crate::check_inputs::Policy::Full(p)) => Some(p),
        _ => None,
    };
    publish_origin(report["status"] == success, full, |p| {
        crate::check_inputs::publish_origin(&o.root, &report, &p)
    })?;
    Ok(report)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 57b5c0eb3374a7eff62e52aa343e30f5cde959f08fae15f7ff537436691ae650 Forward ordinary execution and its invoking root through with_report_for_consumer without a separate consumer.
pub fn with_report(
    root: &Path,
    config_path: &str,
    config: Config,
    bytes: &[u8],
    operation: &str,
    success: &str,
    execute: impl FnOnce(&mut Runner, &str, &mut Value) -> Result<(), String>,
) -> Result<Value, String> {
    with_report_for_consumer(
        root,
        config_path,
        config,
        bytes,
        operation,
        success,
        None,
        |_, _| Ok((root.to_owned(), ())),
        |r, token, report, ()| execute(r, token, report),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 86e3f35281957f3e86835d26f61cb75284a71fb221f6cf3b5f473cb4120476ce Start with no validated ref name. Bind Git version and filesystem facts to prepare_report, report_lease and dispatch_prepared. Use report_status, seal_required, write_report and publication_result for native JSON and durable publication.
pub(crate) fn with_report_for_consumer<T>(
    root: &Path,
    config_path: &str,
    config: Config,
    bytes: &[u8],
    operation: &str,
    success: &str,
    consumer: Option<&str>,
    prepare: impl FnOnce(&mut Runner, &mut Value) -> Result<(PathBuf, T), String>,
    execute: impl FnOnce(&mut Runner, &str, &mut Value, T) -> Result<(), String>,
) -> Result<Value, String> {
    if fs::canonicalize(root).map_err(|e| e.to_string())? != root {
        return Err("host root must be canonical".into());
    }
    let (inherited, environment) = environment(&config)?;
    let mut git_env = environment.clone();
    if guard_monitor(operation) {
        // Git children keep transaction leases while they work. A detached fsmonitor
        // outlives the checkout, including when Git runs inside a preparation command.
        // Append Git's command-scope setting so nested invocations inherit it too.
        let parameters = git_env.entry("GIT_CONFIG_PARAMETERS".into()).or_default();
        if !parameters.is_empty() {
            parameters.push(' ');
        }
        parameters.push_str("'core.fsmonitor'='false'");
    }
    if [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
    ]
    .iter()
    .any(|k| environment.contains_key(*k))
    {
        return Err("Git repository redirection environment is unsupported".into());
    }
    // Tool observation retains a failed version process instead of converting it into a success.
    let _custody = crate::retention::forward_scope()?;
    let tool = observation::tool(
        &root,
        &config.git.program,
        &["--version".into()],
        &git_env,
        config.timeout_seconds,
        config.output_limit_bytes,
    )?;
    let mut tool_record = value!(&tool);
    tool_record["version"] = tool.version.compact()?;
    let mut report = value!({"schema":"chrono-worktree-report/v1","operation":operation,"status":"failed","governance":"not-evaluated","parity":"unestablished","source_root":root,"config_path":config_path,"config_sha256":sha256(&bytes),"environment":{"inherited":inherited,"effective":git_env},"tool":tool_record,"fetch_ref_removed":false,"recovery":"Failed creation preserves worktrees and branches; inspect recorded identities before recovery."});
    report["agent"] = crate::AgentIdentity::context(&config);
    let failure = tool.version.failure.clone();
    let version_code = tool.version.exit_code;
    let mut runner = Runner {
        report_guard: None,
        registration_root: root.to_path_buf(),
        registration_client: None,
        config,
        birth_lease: None,
        coordinator_inputs: None,
        environment,
        git_env,
        tool,
        processes: vec![],
        reconstruction: reconstructing(operation),
        valid_retained_ref: None,
        immutable_blobs: BTreeMap::new(),
        immutable_trees: BTreeMap::new(),
    };
    // Preparation reads and validates ownership before choosing the one report
    // producer. The durable reservation still precedes manager effects/dispatch.
    let prepared = prepare_report(
        failure,
        version_code,
        |code| format!("Git version probe exited {code}"),
        || prepare(&mut runner, &mut report),
    );
    let publication_root = prepared
        .as_ref()
        .map(|(root, _)| root.clone())
        .unwrap_or_else(|_| root.to_owned());
    let dir = no_symlink_parents(
        &publication_root,
        runner.config.report_directory.trim_end_matches('/'),
    )?;
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    // One shared business-directory lease covers this producer and its native descendants.
    // The singleton performing a maintenance round takes the exclusive lease only during expiry.
    runner.report_guard = if report_lease(&runner.config.schema, || {
        publication_root
            .join(crate::retention::POLICY_PATH)
            .try_exists()
            .map_err(|e| e.to_string())
    })? {
        Some(crate::ownership::DirectoryLease::shared(&dir)?)
    } else {
        None
    };
    let output_path = crate::retention::unique_path(&dir, &format!("{operation}-"), ".json")?;
    let name = output_path
        .file_stem()
        .ok_or("report name")?
        .to_str()
        .ok_or("report name UTF8")?
        .to_string();
    let report_path = output_path
        .strip_prefix(&publication_root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("report path UTF8")?
        .to_string();
    let report_publication = crate::retention::create_adopted(
        &publication_root,
        "lifecycle-original",
        &output_path,
        false,
        value!({"operation":operation,"outcome":"not-established"}),
    )?;
    // The publication capability and durable recovery root protect this output.
    // This caller retains only its actual inputs and child-produced originals
    // through their handoff to the completed report.
    let (_, read_scope) = select_report_input_scope(
        (),
        operation,
        report_publication.as_ref(),
        |(), publication| ((), crate::retention::published_output_scope(publication)),
        |(), publication| ((), crate::retention::publication_read_scope(publication)),
        |()| ((), crate::retention::read_scope(root)),
    );
    let _read_scope = read_scope?;
    let mut output = fs::OpenOptions::new()
        .write(true)
        .open(&output_path)
        .map_err(|e| e.to_string())?;
    report["source_root"] = value!(publication_root);
    report["report_path"] = value!(report_path);
    report["lock_reason"] = value!(name);
    let result = dispatch_prepared(prepared, |inputs| {
        execute(&mut runner, &name, &mut report, inputs)
    });
    match result {
        Ok(()) => {
            report["status"] = match report_status(operation, report["round_started"] == false) {
                ReportStatus::Checkpoint => report["checkpoint"].clone(),
                ReportStatus::Allocation => report["allocation"].clone(),
                ReportStatus::Requested => value!("maintenance-requested"),
                ReportStatus::Success => value!(success),
            }
        }
        Err(e) => report["error"] = value!(e),
    }
    if seal_required(operation, report["status"] == success) {
        // Birth sealing consumes a snapshot before its own Git observations.
        report["processes"] = value!(&runner.processes);
        if let Err(error) =
            crate::automatic::seal_birth(&mut runner, root, config_path, bytes, &report)
        {
            report["status"] = value!("failed");
            report["error"] = value!(error);
        } else {
            // Enrollment, reconstruction and sealing observe the original coordinator HEAD.
            let branch = report["target_ref"]
                .as_str()
                .and_then(|r| r.strip_prefix("refs/heads/"));
            let base = report["base"].as_str().ok_or("missing fetched base")?;
            report["default_branch_sync"] = runner.sync_default_branch(root, branch, base);
        }
    }
    report["processes"] = Value::Array(runner.processes);
    // Enrollment ownership spans the separate producer/sealing phases. A later
    // entrant may reconcile only after this owner and inherited consumers close.
    drop(runner.birth_lease.take());
    crate::recovery::protect_report_consumer(&mut report, report_publication.as_ref(), consumer)?;
    let mut data = serde_json::to_vec(&report).map_err(|e| e.to_string())?;
    data.push(b'\n');
    let checked = report_publication.as_ref().map_or(Ok(()), |publication| {
        publication.check_length(data.len() as u64)
    });
    let published = write_report(
        checked.map(|()| &mut output),
        |file| {
            file.write_all(&data).map_err(|e| e.to_string())?;
            Ok(file)
        },
        |file| {
            file.sync_all().map_err(|e| e.to_string())?;
            Ok(file)
        },
        |_| {
            if let Some(publication) = report_publication {
                publication.complete(crate::recovery::publication_outcome(&report, &data))?;
            }
            Ok(())
        },
    );
    if let Err(error) = published {
        return publication_result(
            operation,
            report["complete_inventory"].is_object(),
            error,
            |error| {
                value!({
                    "schema":report["schema"],"operation":operation,"status":"failed",
                    "report_path":report_path,"report_publication":"failed","error":error,
                    "operation_error":report["error"],"complete_inventory":report["complete_inventory"]
                })
            },
        );
    }
    crate::recovery::settle_report(&publication_root, &report)?;
    if announce_result(operation) {
        crate::maintenance_signal::announce_adopted(&publication_root, "published-handoff");
    }
    Ok(report)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fa3f0acee67c900ae2a339fd4be67d319ebefd1ba73f43799144136ede538c48 Request current policy from fixed_registrations with the caller's fixed commit.
pub fn registrations(
    r: &mut Runner,
    root: &Path,
    head: &str,
    config_path: &str,
) -> Result<(Registrations, String), String> {
    fixed_registrations(r, root, head, config_path, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7bab570e762643118f6894d164eaa05536c1c8c5b2fa4fbd02c13356d1d0a28a Supply fixed Git documents to registry_path, queue_registry, registration_route and pending_paths. Replay insert_registry before finish_registries binds the digest.
pub(crate) fn fixed_registrations(
    r: &mut Runner,
    root: &Path,
    head: &str,
    config_path: &str,
    historical: bool,
) -> Result<(Registrations, String), String> {
    use crate::verified_lifecycle::{registration_route, replay_entries};
    let resolved =
        crate::host_config::read_policy(config_path, historical, |path| r.blob(root, head, path))?;
    let values = resolved.values;
    let client = r.registration()?;
    let roles = registry_roles();
    let registries = &values[&resolved.selected]["registries"];
    let mut pending = replay_entries(Vec::new(), roles.len(), |pending, i| {
        let role = roles[i];
        let path = registry_path(
            role,
            registries[role].as_str(),
            crate::document::relative_path,
        )?;
        Ok::<_, String>(queue_registry(pending, path, values.contains_key(path)))
    })?;
    let siblings = registration_route(
        client.registered(),
        || Ok(Vec::new()),
        |_| {
            let filemap = registries["filemap"]
                .as_str()
                .ok_or("missing filemap registry")?;
            let tree = r.tree(root, head)?;
            facts::filemap_siblings(filemap, &tree)
        },
    )?;
    pending.extend(pending_paths(&siblings, |path| {
        !need_registry(values.contains_key(path), queued_registry(&pending, path))
    }));
    let rows = r.registry_blobs(root, head, &pending)?;
    let count = rows.len();
    let (values, _) = replay_entries(
        (values, rows.into_iter()),
        count,
        |(values, mut rows), _| {
            let (path, raw) = rows.next().ok_or("incomplete registry batch")?;
            let values = insert_registry(
                values,
                path,
                crate::document::json(&raw),
                |mut values, path, value| {
                    values.insert(path, value);
                    values
                },
            )?;
            Ok::<_, String>((values, rows))
        },
    )?;
    finish_registries(values, crate::document::digest, |values| {
        Registrations::load(client, values, config_path, &resolved.selected, || {
            r.tree(root, head)
        })
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8b7cf6d89878f8b0b654e1fbe546f07243e74dbcf90bcb235e4847256783971d Replay inherited names through inherited_name and check invalid_setting against the merged native environment.
pub(crate) fn environment(
    config: &Config,
) -> Result<(serde_json::Map<String, Value>, BTreeMap<String, String>), String> {
    let keys = &config.environment.inherit;
    let (inherited, mut environment, _) = crate::verified_lifecycle::replay_entries(
        (serde_json::Map::new(), BTreeMap::new(), BTreeSet::new()),
        keys.len(),
        |(mut inherited, mut environment, mut names), i| {
            let key = &keys[i];
            if !inherited_name(key.is_empty(), key.contains(['=', '\0']), || {
                names.insert(key)
            }) {
                return Err("invalid or duplicate inherited environment name".into());
            }
            match std::env::var(key) {
                Ok(v) => {
                    inherited.insert(key.clone(), value!(v));
                    environment.insert(key.clone(), v);
                }
                Err(std::env::VarError::NotPresent) => {
                    inherited.insert(key.clone(), Value::Null);
                }
                Err(_) => return Err("non-UTF8 inherited environment value".into()),
            }
            Ok::<_, String>((inherited, environment, names))
        },
    )?;
    environment.extend(config.environment.values.clone());
    if environment.iter().any(|(key, value)| {
        invalid_setting(
            key.is_empty(),
            key.contains(['=', '\0']),
            value.contains('\0'),
        )
    }) {
        return Err("invalid explicit environment entry".into());
    }
    Ok((inherited, environment))
}
