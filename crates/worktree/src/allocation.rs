#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn candidate_at<T:Copy>(same:&[T], other:&[T], i:usize) -> (out:Option<T>)
    ensures out==if i<same@.len() {Some(same@[i as int])}
        else if i<same@.len()+other@.len() {Some(other@[i as int-same@.len()])}
        else {None},
{
    if i<same.len() { return Some(same[i]); }
    let j=i-same.len();
    if j<other.len() {Some(other[j])} else {None}
}


fn ordinary_allocation(resume:bool,fresh:bool) -> (ordinary:bool)
    ensures ordinary==(!resume && !fresh),
{ !resume && !fresh }

fn reservation_state(meta:Result<bool,bool>) -> (out:Result<bool,&'static str>)
    ensures match meta {
        Ok(true)=>out==Ok::<bool,&str>(true),
        Err(true)=>out==Ok::<bool,&str>(false),
        _=>out==Err::<bool,&str>("invalid outstanding fresh allocation reservation"),
    },
{
    match meta {
        Ok(true)=>Ok(true),
        Err(true)=>Ok(false),
        _=>Err("invalid outstanding fresh allocation reservation"),
    }
}

fn preparation_modes(fresh:bool,recovering:bool,any:bool) -> (out:(bool,bool,bool))
    ensures out.0==(fresh && !recovering), out.1==(any && fresh && !recovering),
        out.2==(!any && fresh && !recovering),
{
    let prepare=fresh && !recovering;
    (prepare,any && prepare,!any && prepare)
}

fn destination_options(present:bool,registered:bool,matches:usize,unregistered:bool,peer:bool,pool:bool,
    linked:bool) -> (out:(bool,bool))
    ensures out.0==(!present && !registered && matches==0),
        out.1==(out.0 || unregistered || peer || (pool && matches==0 && linked)),
{
    let vacant=!present && !registered && matches==0;
    (vacant,vacant || unregistered || peer || (pool && matches==0 && linked))
}

fn overlap(below:bool,above:bool,same:bool,main:bool) -> (blocked:bool)
    ensures blocked==((below && (!same || main)) || (!same && above)),
{ (below && (!same || main)) || (!same && above) }

pub fn fresh_route(recovering:bool,claim:bool,selected:bool,refused:bool,changed:bool)
    -> (out:Result<bool,&'static str>)
    ensures if claim && !selected {out==Err::<bool,&str>("reserved pool checkout is not registered")}
        else if recovering && !claim && selected && changed {
            out==Err::<bool,&str>("reserved checkout branch or HEAD changed")
        } else {out==Ok::<bool,&str>(recovering || selected || !refused)},
{
    if claim && !selected { return Err("reserved pool checkout is not registered"); }
    if !recovering && !selected && refused { return Ok(false); }
    if recovering && !claim && selected && changed {
        return Err("reserved checkout branch or HEAD changed");
    }
    Ok(true)
}

fn branch_preflight(status:i32,named:bool) -> (out:Result<bool,()>)
    ensures if status==0 && named {out.is_err()} else {out==Ok::<bool,()>(status==1)},
{ if status==0 && named {Err(())} else {Ok(status==1)} }

pub fn create_directory<F,E>(status:i32,stderr:String,conflict:E,create:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>, E:FnOnce()->String,
    requires status==0 ==> conflict.requires(()), status==1 ==> create.requires(()),
    ensures if status==0 {out.is_err() && conflict.ensures((),out->Err_0)}
        else if status==1 {create.ensures((),out)}
        else {out==Err::<(),String>(stderr)},
{
    match status {0=>Err(conflict()),1=>create(),_=>Err(stderr)}
}

fn start_ref<'a>(base:&'a str,reference:&'a str) -> (out:&'a str)
    ensures out==if reference@==""@ {base} else {reference},
{ if reference=="" {base} else {reference} }

fn created_registration(head:bool,branch:bool) -> (out:Result<(),&'static str>)
    ensures if head && branch {out.is_ok()} else {
        out==Err::<(),&str>("created checkout differs from the selected base; preserve for recovery")
    },
{
    if head && branch {Ok(())}
    else {Err("created checkout differs from the selected base; preserve for recovery")}
}

fn current_registration<C,P>(branch:bool,common:C,top:P) -> (out:Result<bool,String>)
    where C:FnOnce()->Result<bool,String>, P:FnOnce()->Result<bool,String>,
    requires branch ==> common.requires(()), top.requires(()),
    ensures if !branch {out==Ok::<bool,String>(false)} else {
        (out.is_err() && common.ensures((),Err(out->Err_0))) ||
        (out==Ok::<bool,String>(false) && common.ensures((),Ok(false))) ||
        (common.ensures((),Ok(true)) && top.ensures((),out))
    },
{ Ok(branch && common()? && top()?) }


pub enum PoolStop<T> { Chosen(T), Fallback, Refused(String), Failed(String) }

pub fn pool_entry(expired:bool,search:bool,named:bool,reserved:Option<bool>,resume:bool,same:bool)
    -> (rank:Option<bool>)
    ensures rank.is_some()==(!expired && (match reserved {Some(bound)=>bound,None=>search || named}) && (!resume || same)),
        rank.is_some() ==> rank->Some_0==same,
{
    if expired || !candidate_path(search,named,reserved) || (resume && !same) {None}
    else {Some(same)}
}

fn rank_entry<T>(mut groups:(Vec<T>,Vec<T>),rank:Option<bool>,row:T) -> (out:(Vec<T>,Vec<T>))
    ensures out.0@==if rank==Some(true) {groups.0@.push(row)} else {groups.0@},
        out.1@==if rank==Some(false) {groups.1@.push(row)} else {groups.1@},
{
    match rank { Some(true)=>groups.0.push(row), Some(false)=>groups.1.push(row),None=>{} }
    groups
}

fn scan_modes(any:bool,resume:bool,fresh:bool,new_pool:bool) -> (modes:(bool,bool))
    ensures modes.0==(any && (resume || new_pool)), modes.1==(any && (!fresh || new_pool)),
{ (any && (resume || new_pool),any && (!fresh || new_pool)) }

pub fn pool_busy(recovering:bool,resume:bool,new_pool:bool) -> (out:Result<bool,&'static str>)
    ensures if recovering {out==Err::<bool,&str>("reserved checkout initialization is busy")}
        else {out==Ok::<bool,&str>(resume || new_pool)},
{
    if recovering {Err("reserved checkout initialization is busy")} else {Ok(resume || new_pool)}
}

fn peer_current<F>(same_path:bool, common:F, head:bool, prunable:bool) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires same_path ==> common.requires(()),
    ensures if !same_path {out==Ok::<bool,String>(false)}
        else { (out.is_err() && common.ensures((),Err(out->Err_0))) ||
            (exists|same:bool| #[trigger] common.ensures((),Ok(same)) && out==Ok::<bool,String>(same && head && !prunable)) },
{
    Ok(same_path && common()? && head && !prunable)
}

fn expired_peer(now:u64,timestamp:u64,limit:u64) -> (expired:bool)
    ensures expired==(now as int > timestamp as int + limit as int),
{ now>timestamp && now-timestamp>limit }

pub enum Rejection { Named, CheckBranch, Abort, Skip }
pub fn rejection(named:bool, recent:bool, dirty:bool, search:bool, same:bool) -> (route:Rejection)
    ensures (route is Named)==(named && recent),
        (route is CheckBranch)==(named && !recent && dirty),
        (route is Abort)==(!(named && (recent || dirty)) && (!search || same)),
        (route is Skip)==(!(named && (recent || dirty)) && search && !same),
{
    if named && recent {Rejection::Named}
    else if named && dirty {Rejection::CheckBranch}
    else if !search || same {Rejection::Abort}
    else {Rejection::Skip}
}

fn capture_reason(preparing:bool,same:bool,marked:bool) -> (out:Option<&'static str>)
    ensures out==if preparing && !same {Some(if marked {"stale"} else {"head_older_than_4h"})} else {None},
{
    if preparing && !same {Some(if marked {"stale"} else {"head_older_than_4h"})} else {None}
}

pub fn switch_checkout<T,F>(coordinator:bool,lease:bool,stable:bool,clean:bool,switch:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires coordinator && lease && stable && clean ==> switch.requires(()),
    ensures if coordinator && lease && stable && clean {switch.ensures((),out)}
        else {out.is_err() && out->Err_0@=="allocation lost its lease, identity or clean checkout"@},
{
    if !allocation_can_switch(coordinator,lease,stable,clean) {
        return Err("allocation lost its lease, identity or clean checkout".to_string());
    }
    switch()
}

pub fn vacant_target(refusal:Option<String>,occupied:bool) -> (out:Result<(),String>)
    ensures match refusal {
        Some(e)=>out==Err::<(),String>(e),
        None=>if occupied {out.is_err() && out->Err_0@=="occupied destination cannot be claimed"@}
            else {out.is_ok()},
    },
{
    if let Some(reason)=refusal {return Err(reason);}
    if occupied {return Err("occupied destination cannot be claimed".to_string());}
    Ok(())
}

pub fn new_space(sample:Result<(u64,u64),String>,percent:u8) -> (out:Result<(),String>)
    ensures match sample {
        Err(e)=>out==Err::<(),String>(e),
        Ok((total,free))=>if total==0 || (free as int)*100 < (total as int)*(percent as int) {
            out.is_err() && out->Err_0@=="insufficient available disk space for a new worktree"@
        } else {out.is_ok()},
    },
{
    let (total,free)=sample?;
    if total==0 || insufficient_disk(free,total,percent) {
        return Err("insufficient available disk space for a new worktree".to_string());
    }
    Ok(())
}


fn disk_options(min:&str, hint:&str, flag:&str, allow:&str, count:usize) -> (ok:bool)
    ensures ok==(min@=="--minimum-available-percent"@ && hint@=="--low-disk-remedy"@ &&
        flag@=="--allow-low-disk"@ && (allow@=="0"@ || allow@=="1"@) && count>0 && count%2==0),
{
    min=="--minimum-available-percent" && hint=="--low-disk-remedy" &&
        flag=="--allow-low-disk" && (allow=="0" || allow=="1") && count>0 && count%2==0
}

fn disk_path(flag:&str,path:&str) -> (ok:bool)
    ensures ok==(flag@=="--path"@ && path@!=""@),
{ flag=="--path" && path!="" }

fn percent(parsed:Option<u8>) -> (out:Option<u8>)
    ensures out==if parsed.is_some() && parsed->Some_0<=100 {parsed} else {None},
{ match parsed {Some(p) if p<=100=>Some(p), _=>None} }

pub fn admission_fields(kind:&str,name:&str,target:&str,base:&str,allow:&str)
    -> (out:Result<bool,(u8,&'static str)>)
    ensures out==if kind@==""@ {Err((64u8,"WORKTREE_INIT_MISSING_KIND"))}
        else if name@==""@ {Err((65u8,"WORKTREE_INIT_MISSING_NAME"))}
        else if target@==""@ {Err((66u8,"WORKTREE_INIT_MISSING_TARGET"))}
        else if base@==""@ {Err((67u8,"WORKTREE_INIT_MISSING_BASE"))}
        else if allow@=="0"@ || allow@=="1"@ {Ok(allow@=="1"@)}
        else {Err((64u8,"WORKTREE_INIT_INVALID_ALLOW_LOW_DISK"))},
{
    if kind=="" {return Err((64,"WORKTREE_INIT_MISSING_KIND"));}
    if name=="" {return Err((65,"WORKTREE_INIT_MISSING_NAME"));}
    if target=="" {return Err((66,"WORKTREE_INIT_MISSING_TARGET"));}
    if base=="" {return Err((67,"WORKTREE_INIT_MISSING_BASE"));}
    if allow=="0" || allow=="1" {Ok(allow=="1")}
    else {Err((64,"WORKTREE_INIT_INVALID_ALLOW_LOW_DISK"))}
}

pub fn disk_pair<E,F>(check:F) -> (out:Result<(),E>)
    where F:Fn(bool)->Result<(),E>,
    requires check.requires((false,)), check.requires((true,)),
    ensures (out.is_err() && check.ensures((false,),out)) ||
        (check.ensures((false,),Ok(())) && check.ensures((true,),out)),
{
    check(false)?;
    check(true)
}

pub fn notify_refusal<E,F>(result:Result<(),E>,notify:F) -> (out:Result<(),E>)
    where F:FnOnce()->(),
    requires result.is_err() ==> notify.requires(()),
    ensures out==result, out.is_err() ==> notify.ensures((),()),
{
    if result.is_err() { notify(); }
    result
}

fn disk_output<T>(result:Result<T,(u8,String)>,backend:bool) -> (out:(u8,Option<T>,Option<String>))
    ensures match result {
        Ok(t)=>out==(0u8,Some(t),None::<String>),
        Err((code,message))=>out.0==code && out.1.is_none() &&
            out.2==if backend && code==78 {None} else {Some(message)},
    },
{
    match result {
        Ok(t)=>(0,Some(t),None),
        Err((code,message))=>(code,None,if backend && code==78 {None} else {Some(message)}),
    }
}

fn checked_capacity<T,F>(refused:bool, payload:T, explain:F) -> (out:Result<T,(u8,String)>)
    where F:FnOnce(T)->String,
    requires refused ==> explain.requires((payload,)),
    ensures if refused {out.is_err() && out->Err_0.0==73 && explain.ensures((payload,),out->Err_0.1)}
        else {out==Ok::<T,(u8,String)>(payload)},
{ if refused { Err((73,explain(payload))) } else { Ok(payload) } }

fn block_bytes(blocks:u64,unit:u64) -> (out:Option<u64>)
    ensures out.is_some()==((blocks as int)*(unit as int)<=u64::MAX),
        out.is_some() ==> out->Some_0==(blocks as int)*(unit as int),
{
    proof {
        vstd::arithmetic::mul::lemma_mul_upper_bound(blocks as int,u64::MAX as int,unit as int,u64::MAX as int);
    }
    let size=(blocks as u128)*(unit as u128);
    if size>u64::MAX as u128 {None} else {Some(size as u64)}
}

/// A malformed or unrepresentable sample never becomes a low-space override.
pub fn disk_capacity(total:u64,free:u64,unit:u64) -> (out:Result<(u64,u64),bool>)
    ensures out==Err::<(u64,u64),bool>(false) <==> total==0 || free>total || unit==0,
        out==Err::<(u64,u64),bool>(true) <==> total>0 && free<=total && unit>0 &&
            ((total as int)*(unit as int)>u64::MAX || (free as int)*(unit as int)>u64::MAX),
        out.is_ok() ==> out->Ok_0.0==(total as int)*(unit as int) &&
            out->Ok_0.1==(free as int)*(unit as int),
{
    if total==0 || free>total || unit==0 {return Err(false);}
    let Some(bytes)=block_bytes(total,unit) else {return Err(true);};
    let Some(available)=block_bytes(free,unit) else {return Err(true);};
    Ok((bytes,available))
}


pub fn owned_resume<F>(prepared:bool,file:bool,read:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires prepared && file ==> read.requires(()),
    ensures if prepared && file {read.ensures((),out)} else {out==Ok::<bool,String>(false)},
{ if prepared && file {read()} else {Ok(false)} }

pub fn validate_preparation<T>(fields:Option<T>,retained:bool,reason:&'static str)
    -> (out:Result<Option<T>,&'static str>)
    ensures if fields.is_none() && retained {out==Err::<Option<T>,&str>(reason)}
        else {out==Ok::<Option<T>,&str>(fields)},
{
    if fields.is_none() && retained { Err(reason) } else { Ok(fields) }
}


fn preparation_source<'a,T>(prepared_resume:bool,resume:Option<T>,fresh:Option<T>,base:&'a str,reference:&'a str)
    -> (out:(Option<T>,&'a str))
    ensures out.0==if prepared_resume {resume} else {fresh},
        out.1==if reference@==""@ {base} else {reference},
{
    (if prepared_resume {resume} else {fresh},if reference=="" {base} else {reference})
}

fn reserve_retry(fresh:bool,coordinator:bool) -> (ok:bool)
    ensures ok==(fresh && coordinator),
{ fresh && coordinator }

fn create_pending<F>(outcome:&str,write:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires outcome@!="reused"@ ==> write.requires(()),
    ensures if outcome@=="reused"@ {out.is_ok()} else {write.ensures((),out)},
{
    if outcome=="reused" {Ok(())} else {write()}
}

pub fn complete_preparation<F>(prepared:Result<(),String>,retry:bool,remove:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires prepared.is_ok() && retry ==> remove.requires(()),
    ensures match prepared {
        Err(e)=>out==Err::<(),String>(e),
        Ok(())=>if retry {remove.ensures((),out)} else {out.is_ok()},
    },
{
    prepared?;
    if retry { remove() } else { Ok(()) }
}


fn local_setting<T,F>(code:i32,stderr:String, read:F) -> (out:Result<Option<T>,String>)
    where F:FnOnce()->T,
    requires code==0 ==> read.requires(()),
    ensures if code==0 {out.is_ok() && out->Ok_0.is_some() && read.ensures((),out->Ok_0->Some_0)}
        else if code==1 {out==Ok::<Option<T>,String>(None)}
        else {out==Err::<Option<T>,String>(stderr)},
{
    match code {0=>Ok(Some(read())),1=>Ok(None),_=>Err(stderr)}
}

fn registered_candidate<F>(locked:bool,prunable:bool,physical:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires !locked && !prunable ==> physical.requires(()),
    ensures if locked || prunable { out==Ok::<bool,String>(false) } else {physical.ensures((),out)},
{ if locked || prunable {Ok(false)} else {physical()} }

fn registered_identity(common:bool,top:bool,head:bool,branch:bool) -> (ok:bool)
    ensures ok==(common && top && head && branch),
{ common && top && head && branch }

fn may_reassign<F>(same:bool,pending:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires !same ==> pending.requires(()),
    ensures if same {out.is_ok()} else {
        (out.is_ok() && pending.ensures((),Ok(false))) ||
        (out.is_err() && (pending.ensures((),Err(out->Err_0)) ||
            (pending.ensures((),Ok(true)) && out->Err_0@=="previous lane initialization is incomplete"@)))
    },
{
    if !same && pending()? {return Err("previous lane initialization is incomplete".to_string());}
    Ok(())
}

fn registered_ancestry(selected:bool, status:i32) -> (out:Result<bool,bool>)
    ensures if status==0 {out==Ok::<bool,bool>(true)}
        else if selected && status==1 {out==Ok::<bool,bool>(false)}
        else {out==Err::<bool,bool>(status==1)},
{
    if incompatible_resume(selected,status) {return Ok(false);}
    if status==0 { Ok(true) } else { Err(status==1) }
}

pub fn preparation_result(failure:bool,code:i32,complete:bool) -> (out:Result<bool,()>)
    ensures out==Ok::<bool,()>(false) <==> !failure && code==78,
        out==Ok::<bool,()>(true) <==> !failure && code==0 && complete,
        out.is_err() <==> failure || (code!=78 && (code!=0 || !complete)),
{
    if !failure && code==78 {return Ok(false);}
    if failure || code!=0 || !complete {return Err(());}
    Ok(true)
}

fn enabled_file(meta:Result<bool,(bool,String)>) -> (out:Result<bool,Option<String>>)
    ensures match meta {
        Ok(true)=>out==Ok::<bool,Option<String>>(true),
        Ok(false)=>out==Err::<bool,Option<String>>(None),
        Err((true,_))=>out==Ok::<bool,Option<String>>(false),
        Err((false,e))=>out==Err::<bool,Option<String>>(Some(e)),
    },
{
    match meta {Ok(true)=>Ok(true),Ok(false)=>Err(None),Err((true,_))=>Ok(false),Err((false,e))=>Err(Some(e))}
}

fn argument<T>(arg:&str,source:T,path:T,branch:T,literal:T) -> (out:T)
    ensures out==if arg@=="{source}"@ {source} else if arg@=="{path}"@ {path}
        else if arg@=="{branch}"@ {branch} else {literal},
{
    if arg=="{source}" {source} else if arg=="{path}" {path}
    else if arg=="{branch}" {branch} else {literal}
}

fn executed(code:i32, failure:bool) -> (ok:bool)
    ensures ok==(code==0 && !failure),
{ code==0 && !failure }

pub fn pending_retry<F>(meta:Result<bool,(bool,String)>,read:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires meta==Ok::<bool,(bool,String)>(true) ==> read.requires(()),
    ensures match meta {
        Err((missing,e))=>out==if missing {Ok(false)} else {Err(e)},
        Ok(file)=>(file && out==Ok::<bool,String>(true) && read.ensures((),Ok(true))) ||
            (out.is_err() && ((file && read.ensures((),Err(out->Err_0))) ||
                ((!file || read.ensures((),Ok(false))) &&
                    out->Err_0@=="incomplete initialization belongs to a different HEAD"@))),
    },
{
    match meta {
        Err((true,_))=>Ok(false), Err((false,e))=>Err(e),
        Ok(file)=>{
            if !file || !read()? {return Err("incomplete initialization belongs to a different HEAD".to_string());}
            Ok(true)
        },
    }
}

pub fn prepare_step<F>(retry:bool,on_resume:bool,run:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires retry || on_resume ==> run.requires(()),
    ensures if retry || on_resume {run.ensures((),out)} else {out.is_ok()},
{ if retry || on_resume {run()} else {Ok(())} }

pub fn prepared_identity(branch:bool,base:bool,metadata:bool,common:bool,top:bool) -> (ok:bool)
    ensures ok==(branch && base && metadata && common && top),
{ metadata && registered_identity(common,top,base,branch) }

pub fn release_reservation<C,I,A,R>(coordinator:C,initialization:I,attachment:A,remove:R) -> (out:Result<(),String>)
    where C:FnOnce()->Result<(),String>, I:FnOnce()->Result<(),String>,
        A:FnOnce()->Result<(),String>, R:FnOnce()->Result<(),String>,
    requires coordinator.requires(()), initialization.requires(()), attachment.requires(()), remove.requires(()),
    ensures coordinator.ensures((),out) && out.is_err() ||
        (coordinator.ensures((),Ok(())) && ((initialization.ensures((),out) && out.is_err()) ||
            (initialization.ensures((),Ok(())) && ((attachment.ensures((),out) && out.is_err()) ||
                (attachment.ensures((),Ok(())) && remove.ensures((),out)))))),
{
    coordinator()?;
    initialization()?;
    attachment()?;
    remove()
}



pub fn request_mode(mode:&str, selection:&str) -> (out:(bool,bool,bool,bool))
    ensures out.0==(mode@=="resume-registered"@ || mode@=="resume-prepared"@),
        out.1==(mode@=="resume-prepared"@), out.2==(mode@=="create-prepared"@),
        out.3==(mode@=="resume-registered"@ && selection@=="first-registered"@),
{
    let registered=mode=="resume-registered";
    let prepared=mode=="resume-prepared";
    (registered || prepared,prepared,mode=="create-prepared",registered && selection=="first-registered")
}

fn request_options(keys:bool, selection:&str, first:bool, disk:&str, name:&str, slash:bool, base:&str, dash:bool)
    -> (ok:bool)
    ensures ok==(keys && (selection@=="any"@ || selection@=="exact"@ || first) &&
        (disk@=="0"@ || disk@=="1"@) && name@!=""@ && !slash && base@!=""@ && !dash),
{
    keys && (selection=="any" || selection=="exact" || first) &&
        (disk=="0" || disk=="1") && name!="" && !slash && base!="" && !dash
}

pub fn contributor_command(resume:bool, prepared:bool, fresh:bool) -> (cmd:Option<(&'static str,u64)>)
    ensures if resume || fresh {
        cmd.is_some() && if prepared || fresh { cmd->Some_0==("--preparation",1800u64) }
            else { cmd->Some_0==("--resume-check",120u64) }
    } else { cmd.is_none() },
{
    if !resume && !fresh { None }
    else if prepared || fresh { Some(("--preparation",1800)) }
    else { Some(("--resume-check",120)) }
}

fn allow_policy(auto:bool, listed:bool, nested:bool, namespace:&str, compound:bool,
    key:bool, reuse:u64, limit:u64, percent:u64) -> (ok:bool)
    ensures ok==(!auto && listed && !nested && namespace@!=""@ && !compound &&
        key && reuse<limit && percent<=100),
{ !auto && listed && !nested && namespace!="" && !compound && key && reuse<limit && percent<=100 }

fn unsupported_resume<F>(resume:bool,selection:&str,regular:F) -> (skip:bool)
    where F:FnOnce()->bool,
    requires resume && selection@=="exact"@ ==> regular.requires(()),
    ensures if resume && selection@=="exact"@ { regular.ensures((),!skip) } else { !skip },
{ resume && selection=="exact" && !regular() }

pub fn allocation_source<F>(same:bool, config:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires same ==> config.requires(()),
    ensures out.is_ok() ==> same && config.ensures((),Ok(true)),
        out.is_err() ==> (same && config.ensures((),Err(out->Err_0))) ||
            ((!same || config.ensures((),Ok(false))) &&
                out->Err_0@=="allocation inputs differ from the invoking checkout"@),
{
    if !same || !config()? { return Err("allocation inputs differ from the invoking checkout".to_string()); }
    Ok(())
}

fn maintenance_route<T>(resume:bool,fresh:bool,started:bool,notification:Option<T>) -> (route:(bool,Option<T>))
    ensures route.0==((resume || fresh) && started),
        route.1==if resume || fresh {None} else {notification},
{
    if resume || fresh { (started,None) } else { (false,notification) }
}

fn preflight(joined:bool, stderr:bool, stdout:bool, exit:i32) -> (out:Result<bool,&'static str>)
    ensures if joined && stderr && stdout { out==Ok::<bool,&str>(exit==0) }
        else {out==Err::<bool,&str>("incomplete Git observation during base preflight")},
{
    if !joined || !stderr || !stdout { return Err("incomplete Git observation during base preflight"); }
    Ok(exit==0)
}

fn fetch_target<'a>(remote:&str, configured:&str, branch:&'a str) -> (out:Option<&'a str>)
    ensures out==if remote@==configured@ {Some(branch)} else {None},
{ if remote==configured {Some(branch)} else {None} }

fn base_route(observe:bool, listed:bool) -> (route:(bool,bool))
    ensures route.0==(listed && observe), route.1==(listed && !observe),
{ (listed && observe,listed && !observe) }

fn advertised_base(actual:&str, expected:&str) -> (out:Result<(),&'static str>)
    ensures if actual@==expected@ {out.is_ok()} else {out==Err::<(),&str>("remote base requires refresh")},
{ if actual==expected {Ok(())} else {Err("remote base requires refresh")} }


fn maintenance_args(flag:&str, root:&str) -> (ok:bool)
    ensures ok==(flag@=="--host-root"@ && root@!=""@),
{ flag=="--host-root" && root!="" }

fn refusal_arg(flag:&str, file:&str) -> (ok:bool)
    ensures ok==(flag@=="--refusal-file"@ && file@!=""@),
{ flag=="--refusal-file" && file!="" }

fn initialization_args(host:&str, root:&str, key:&str, path:&str, separator:&str, program:&str) -> (ok:bool)
    ensures ok==(host@=="--host-root"@ && root@!=""@ && key@=="--path"@ && path@!=""@ &&
        separator@=="--"@ && program@!=""@),
{ maintenance_args(host,root) && key=="--path" && path!="" && separator=="--" && program!="" }

fn send_descriptor<F>(fits:bool, stable:F) -> (out:Result<u8,String>)
    where F:FnOnce()->Result<usize,String>,
    requires fits ==> stable.requires(()),
    ensures if !fits { out.is_err() && out->Err_0@=="maintenance lease descriptor does not fit"@ }
        else { (out==Ok::<u8,String>(0) && stable.ensures((),Ok(1))) ||
            (out.is_err() && (stable.ensures((),Err(out->Err_0)) ||
                (out->Err_0@=="incomplete maintenance lease transfer"@ &&
                    exists|n:usize| n!=1 && stable.ensures((),Ok(n))))) },
{
    if !fits { return Err("maintenance lease descriptor does not fit".to_string()); }
    if stable()? != 1 { return Err("incomplete maintenance lease transfer".to_string()); }
    Ok(0)
}

pub fn lease_result<T,F>(result:Result<u8,String>, target:Option<T>, record:F)
    -> (out:(u8,Option<(String,Option<String>)>))
    where F:FnOnce(T,&String)->Result<(),String>,
    requires result.is_err() && target.is_some() ==> record.requires((target->Some_0,&result->Err_0)),
    ensures match result {
        Ok(code)=>out==(code,None::<(String,Option<String>)>),
        Err(e)=>out.0==73 && match target {
            None=>out.1==Some((e,None::<String>)),
            Some(t)=>exists|r:Result<(),String>| #[trigger] record.ensures((t,&e),r) &&
                match r { Ok(())=>out.1.is_none(), Err(w)=>out.1==Some((e,Some(w))) },
        },
    },
{
    match result {
        Ok(code)=>(code,None),
        Err(e)=>match target {
            None=>(73,Some((e,None))),
            Some(t)=>{
                let saved=record(t,&e);
                assert(record.ensures((t,&e),saved));
                match saved {
                    Ok(())=>(73,None),
                    Err(write)=>(73,Some((e,Some(write)))),
                }
            },
        },
    }
}

pub fn initialized<T,F>(valid:bool, child:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires valid ==> child.requires(()),
    ensures if valid { child.ensures((),out) }
        else { out.is_err() && out->Err_0@=="invalid checkout initialization lock owner or link count"@ },
{
    if !valid { return Err("invalid checkout initialization lock owner or link count".to_string()); }
    child()
}

/// The checkout lease must still be stable after the child exits. Preserve
/// the allocator's low byte of the exit code or negated Unix signal.
pub fn initialization_status<F>(child:Result<(Option<i32>,Option<i32>),String>, stable:F)
    -> (out:Result<u8,String>)
    where F:FnOnce()->Result<(),String>,
    requires child.is_ok() ==> stable.requires(()),
    ensures match child {
        Err(e) => out == Err::<u8,String>(e),
        Ok((code,signal)) => (out.is_err() && stable.ensures((),Err(out->Err_0))) ||
            (stable.ensures((),Ok(())) && match code {
                Some(n) => out.is_ok() && out->Ok_0 == n as int % 256,
                None => match signal {
                    Some(n) => out.is_ok() && out->Ok_0 == -(n as int) % 256,
                    None => out.is_err() && out->Err_0@ == "missing initialization status"@,
                },
            }),
    },
{
    let (code,signal) = child?;
    stable()?;
    let value = match code {
        Some(n) => n as i64,
        None => match signal {
            Some(n) => -(n as i64),
            None => return Err("missing initialization status".to_string()),
        },
    };
    // Adding a multiple of 256 keeps the same low byte for negative signals.
    let positive = (value + 0x1_0000_0000i64) as u64;
    Ok((positive % 256) as u8)
}

fn initialization_name(directory:&str, digest:&str) -> (name:String)
    ensures name@ == directory@ + "/"@ + digest@ + ".lock"@,
{
    let mut name = directory.to_string();
    name.push_str("/");
    name.push_str(digest);
    name.push_str(".lock");
    name
}

fn lock_parent<P,M>(parent:Option<P>, private:bool, make:M) -> (out:Result<(),String>)
    where M:FnOnce(P,u32)->Result<(),String>,
    requires parent.is_some() ==> make.requires((parent->Some_0,if private {0o700u32} else {0o777u32})),
    ensures match parent {
        None => out.is_err() && (out->Err_0)@ ==
            if private { "invalid host lease parent"@ } else { "invalid lock parent"@ },
        Some(p) => make.ensures((p,if private {0o700u32} else {0o777u32}),out),
    },
{
    match parent {
        None => Err(if private { "invalid host lease parent".to_string() }
            else { "invalid lock parent".to_string() }),
        Some(p) => make(p,if private {0o700u32} else {0o777u32}),
    }
}

pub fn acquire_pair<T,W,C,I>(wait:bool, blocking:W, attempt:C, initialize:I) -> (out:Result<(T,T),String>)
    where W:FnOnce()->Result<T,String>, C:FnOnce()->Result<Option<T>,String>, I:FnOnce()->Result<Option<T>,String>,
    requires wait ==> blocking.requires(()), !wait ==> attempt.requires(()), initialize.requires(()),
    ensures match out {
        Ok((a,b))=>(if wait { blocking.ensures((),Ok(a)) } else { attempt.ensures((),Ok(Some(a))) }) &&
            initialize.ensures((),Ok(Some(b))),
        Err(e)=>(if wait { blocking.ensures((),Err(e)) } else { attempt.ensures((),Err(e)) ||
                (attempt.ensures((),Ok(None)) && e@=="host maintenance is busy"@) }) ||
            ((exists|a:T| if wait {blocking.ensures((),Ok(a))} else {attempt.ensures((),Ok(Some(a)))}) &&
                (initialize.ensures((),Err(e)) || (initialize.ensures((),Ok(None)) && e@=="checkout initialization is busy"@))),
    },
{
    let coordinator=if wait { blocking()? } else {
        match attempt()? { Some(a)=>a, None=>return Err("host maintenance is busy".to_string()) }
    };
    proof {
        assert(exists|a:T| if wait {blocking.ensures((),Ok(a))} else {attempt.ensures((),Ok(Some(a)))}) by {
            assert(if wait {blocking.ensures((),Ok(coordinator))} else {attempt.ensures((),Ok(Some(coordinator)))});
        }
    }
    match initialize()? {
        Some(b)=>Ok((coordinator,b)),
        None=>Err("checkout initialization is busy".to_string()),
    }
}

fn dedicated_directory<T,F>(directory:Option<T>, common:T, equal:F) -> (out:Result<T,&'static str>)
    where F:FnOnce(&T,&T)->bool,
    requires directory.is_some() ==> equal.requires((&directory->Some_0,&common)),
    ensures match directory {
        None=>out==Err::<T,&str>("missing maintenance directory"),
        Some(d)=>(out==Ok::<T,&str>(d) && equal.ensures((&d,&common),false)) ||
            (out==Err::<T,&str>("host maintenance requires a dedicated state directory") && equal.ensures((&d,&common),true)),
    },
{
    let Some(d)=directory else { return Err("missing maintenance directory"); };
    if equal(&d,&common) { return Err("host maintenance requires a dedicated state directory"); }
    Ok(d)
}

fn attribution<T,F>(count:usize, record:F) -> (out:Option<T>)
    where F:FnOnce()->T,
    requires count>0 ==> record.requires(()),
    ensures if count==0 { out.is_none() } else { out.is_some() && record.ensures((),out->Some_0) },
{ if count==0 { None } else { Some(record()) } }

pub fn valid_stale_key(key:&[u8]) -> (valid:bool)
    ensures valid==(key@.len()>0 && forall|i:int| 0<=i<key@.len()==>
        (48<=key@[i]<=57 || 65<=key@[i]<=90 || 97<=key@[i]<=122 || key@[i]==45)),
{
    let mut i=0;
    while i<key.len()
        invariant i<=key.len(), forall|j:int| 0<=j<i==>
            (48<=key@[j]<=57 || 65<=key@[j]<=90 || 97<=key@[j]<=122 || key@[j]==45),
        decreases key.len()-i,
    {
        let b=key[i];
        if !((48<=b && b<=57) || (65<=b && b<=90) || (97<=b && b<=122) || b==45) { return false; }
        i+=1;
    }
    i>0
}

/// Allocation takes a live observation of HEAD age and a marker bound to the same HEAD.
pub fn allocatable_head(same: bool, marked: bool, age: u64, reuse: u64, limit: u64) -> (accept: bool)
    ensures accept == ((reuse < limit) && (age <= limit) && (same || marked || (age > reuse))),
{
    (reuse < limit) && (age <= limit) && (same || marked || (age > reuse))
}
/// Only the owner's single-link coordinator lock can be transferred to a selector.
pub fn transferable_maintenance_lock(owner: u32, caller: u32, links: u64) -> (allowed: bool)
    ensures allowed == (owner == caller && links == 1),
{
    owner == caller && links == 1
}
/// A possible reuse defers disk admission to the checkout owner.
pub fn immediate_disk_check(overridden: bool, reuse_any: bool, existing_directory: bool) -> (immediate: bool)
    ensures immediate == (!overridden && !reuse_any && !existing_directory),
{
    !overridden && !reuse_any && !existing_directory
}

/// A backend override still needs an immediate sample for its disk receipts.
pub fn defer_backend_disk(overridden: bool, reuse_any: bool, existing_directory: bool) -> (defer: bool)
    ensures
        defer == (!overridden && (reuse_any || existing_directory)),
        overridden ==> !defer,
{
    !overridden && (reuse_any || existing_directory)
}

/// Both sides of the percentage comparison fit the widened integer type.
pub fn insufficient_disk(free: u64, total: u64, percent: u8) -> (low: bool)
    ensures low == ((free as int) * 100 < (total as int) * (percent as int)),
{
    proof {
        vstd::arithmetic::mul::lemma_mul_upper_bound(total as int, u64::MAX as int, percent as int, u8::MAX as int);
    }
    (free as u128) * 100 < (total as u128) * (percent as u128)
}

/// The caller may override a refusal only for an insufficient sample.
pub fn disk_decision(free: u64, total: u64, percent: u8, allow: bool) -> (outcome: (bool, bool))
    ensures
        outcome.0 == (!allow && (free as int) * 100 < (total as int) * (percent as int)),
        outcome.1 == (allow && (free as int) * 100 < (total as int) * (percent as int)),
        !(outcome.0 && outcome.1),
{
    let low = insufficient_disk(free, total, percent);
    (low && !allow, low && allow)
}
/// Exact requests use their named path. A pool can require a unique branch registration
/// or explicitly select the first eligible match in Git's inventory order.
pub fn resume_selection(any: bool, exact_match: bool, branch_matches: usize, first_registered: bool) -> (eligible: bool)
    ensures eligible == (if !any { exact_match } else if first_registered { branch_matches > 0 } else { branch_matches == 1 }),
{
    if !any { exact_match } else if first_registered { branch_matches > 0 } else { branch_matches == 1 }
}
/// Resume owns the selected registration only with its lease, branch and recovery state.
pub fn registered_resume(selected: bool, lease: bool, requested_branch: bool, recovery: bool) -> (owned: bool)
    ensures owned == (selected && lease && requested_branch && !recovery),
{
    selected && lease && requested_branch && !recovery
}
/// A resume provider owns an ancestry refusal only when its registered checkout is selected
/// and Git has positively reported that the requested base is not an ancestor.
pub fn incompatible_resume(selected: bool, ancestry_status: i32) -> (refused: bool)
    ensures refused == (selected && ancestry_status == 1),
{
    selected && ancestry_status == 1
}
/// Only a registered checkout without an outstanding allocation can own base preflight.
pub fn registered_preflight(selected: bool, prepared: bool, recovering: bool) -> (owned: bool)
    ensures owned == (selected && !prepared && !recovering),
{
    selected && !prepared && !recovering
}
/// A selected contributor can perform Git base preflight for a vacant new checkout
/// or an ordinary registered resume. A retained allocation must recover its own base.
pub fn contributor_base_preflight(registered: bool, prepared: bool, vacant_fresh: bool, recovering: bool) -> (owned: bool)
    ensures owned == (!recovering && !prepared && (registered || vacant_fresh)),
{
    registered_preflight(registered, prepared, recovering) || (vacant_fresh && !prepared && !recovering)
}
/// An exact fresh provider may report an existing destination outside the Git inventory.
pub fn unregistered_destination(exact: bool, preparing: bool, registered: bool, exists: bool) -> (refusal: bool)
    ensures refusal == (exact && preparing && !registered && exists),
{
    exact && preparing && !registered && exists
}
/// The prepared allocator owns an implicit pool selection until a requested branch is registered.
/// A retained reservation takes precedence over the newly attached branch on retry.
pub fn fresh_selection(exact: bool, matching_branches: usize, reserved: bool) -> (selected: bool)
    ensures selected == (exact || matching_branches == 0 || reserved),
{
    exact || matching_branches == 0 || reserved
}
/// A retained claim selects its physical registration. Otherwise exact selection is confined to the named path.
pub fn candidate_path(pool: bool, named: bool, reserved: Option<bool>) -> (selected: bool)
    ensures selected == match reserved { Some(matches) => matches, None => pool || named },
{
    match reserved { Some(matches) => matches, None => pool || named }
}
/// An existing reservation binds the retry to this destination. Otherwise both the path
/// and the registration must be available before the selected provider may prepare the checkout.
pub fn prepared_destination(selected: bool, coordinator: bool, available: bool, reserved: bool) -> (owned: bool)
    ensures owned == (selected && coordinator && (available || reserved)),
{
    selected && coordinator && (available || reserved)
}
/// Reassignment may dispatch a branch change only with both current leases, a stable
/// attachment and a checkout observed without staged, unstaged or untracked work.
pub fn allocation_can_switch(coordinator: bool, path_lease: bool, same_attachment: bool, clean: bool) -> (allowed: bool)
    ensures allowed == (coordinator && path_lease && same_attachment && clean),
{
    coordinator && path_lease && same_attachment && clean
}
}

#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use native::{Policy as AllocationPolicy, head_timestamp, record_disk, record_disk_for_target};

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    Policy, acquire_maintenance, admission, config_value, contributor_allocation, disk_check,
    initialization_command, initialization_lock, lock_path, run,
};

#[path = "pool_claim.rs"]
mod pool_claim;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::pool_claim::{self, Claim, Reservation};
    use crate::document::{no_symlink_parents, relative_path, sha256};
    use crate::ownership::Lease;
    use crate::process::{self, CommandSpec};
    use crate::start::{CheckoutIdentity, Runner};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::collections::BTreeMap;
    use std::ffi::OsStr;
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::time::{SystemTime, UNIX_EPOCH};

    #[derive(Clone, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Policy {
        namespace: String,
        pub(crate) kinds: Vec<String>,
        pins: Vec<String>,
        stale_config_key: String,
        reuse_after_seconds: u64,
        pub(crate) maximum_age_seconds: u64,
        minimum_available_percent: u64,
        maintenance_lock: String,
        initialization_locks: String,
        #[serde(default)]
        preparation: Vec<Command>,
        #[serde(default)]
        attribution_identity_env: Vec<String>,
        #[serde(default)]
        notification: Option<Command>,
        #[serde(default)]
        pub(crate) retained_ignored_directories: Vec<String>,
        #[serde(default)]
        pub(crate) index_observation_limit_bytes: Option<usize>,
        #[serde(default)]
        pub(crate) removal_timeout_seconds: Option<u64>,
    }

    #[derive(Clone, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Command {
        program: String,
        args: Vec<String>,
        timeout_seconds: u64,
        #[serde(default)]
        on_resume: bool,
        #[serde(default)]
        when_file: Option<String>,
    }

    type Row = BTreeMap<String, String>;

    struct Request<'a> {
        root: PathBuf,
        target: PathBuf,
        branch: String,
        base: &'a str,
        requested_path: &'a str,
        any: bool,
        first_registered: bool,
        allow_low_disk: bool,
        resume_check: Option<Command>,
        prepared_resume: bool,
        fresh_prepare: Option<Command>,
    }

    /// Hand the kernel lease to the process that will select and prepare the checkout.
    // verus-boundary 7e049f510f04b1f0eae99f1ff3fc6b2f243c1ce7617957dffa1f42fecc59fb0f Parse CLI fields with maintenance_args and render send_maintenance results as CLI exits.
    pub(crate) fn acquire_maintenance(args: &[String]) -> crate::CliOutput {
        let result = match args {
            [option, root] if super::maintenance_args(option, root) => {
                send_maintenance(Path::new(root))
            }
            _ => {
                return crate::CliOutput {
                    exit_code: 64,
                    stdout: String::new(),
                    stderr: "expected acquire-maintenance-lease --host-root ROOT\n".into(),
                };
            }
        };
        match result {
            Ok(exit_code) => crate::CliOutput {
                exit_code,
                stdout: String::new(),
                stderr: String::new(),
            },
            Err(reason) => crate::CliOutput {
                exit_code: 73,
                stdout: String::new(),
                stderr: format!("{reason}\n"),
            },
        }
    }

    // verus-boundary 5c1c84816beee35a4e802b070c275aab1034dbc180cf80a0247835c32dd8e795 Bind private lease metadata to transferable_maintenance_lock and send_descriptor to stable SCM_RIGHTS transmission.
    fn send_maintenance(root: &Path) -> Result<u8, String> {
        use rustix::net::{SendAncillaryBuffer, SendAncillaryMessage, SendFlags, sendmsg};
        use std::{
            io::IoSlice,
            mem::MaybeUninit,
            os::{fd::AsFd, unix::fs::MetadataExt},
        };

        let (config, _) = crate::publication::committed_configuration(root)?;
        let policy = config
            .allocation
            .ok_or("host allocation locks are not declared")?;
        let common = crate::publication::git_common_dir(root, None)?;
        let Some(lease) = private_lease(&common, &policy.maintenance_lock)? else {
            return Ok(75);
        };
        let file = lease.capability()?;
        let metadata = file.metadata().map_err(|e| e.to_string())?;
        if !super::transferable_maintenance_lock(
            metadata.uid(),
            unsafe { libc::getuid() },
            metadata.nlink(),
        ) {
            return Err("invalid maintenance lock".into());
        }
        let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(1))];
        let mut control = SendAncillaryBuffer::new(&mut space);
        let descriptors = [file.as_fd()];
        super::send_descriptor(
            control.push(SendAncillaryMessage::ScmRights(&descriptors)),
            || {
                lease.stable()?;
                sendmsg(
                    std::io::stdout(),
                    &[IoSlice::new(b"L")],
                    &mut control,
                    SendFlags::empty(),
                )
                .map_err(|e| e.to_string())
            },
        )
    }

    // verus-boundary 8580701d1c7d15d00d9bb0ea8a3f170bb49fc5743a10f7ec1d74db84ee39b824 Route parsed fields through refusal_arg and initialization_args. Use lease_result for the child status and exclusive refusal file write.
    pub(crate) fn initialization_command(args: &[String]) -> crate::CliOutput {
        let usage = "expected with-initialization-lease --host-root ROOT --path PATH [--refusal-file FILE] -- PROGRAM [ARG...]";
        let failure = |exit_code, message: &str| crate::CliOutput {
            exit_code,
            stdout: String::new(),
            stderr: format!("{message}\n"),
        };
        let [host_key, root, path_key, path, rest @ ..] = args else {
            return failure(64, usage);
        };
        let (refusal_file, child) = match rest {
            [key, file, rest @ ..] if super::refusal_arg(key, file) => (Some(file), rest),
            _ => (None, rest),
        };
        let [separator, program, child_args @ ..] = child else {
            return failure(64, usage);
        };
        if !super::initialization_args(host_key, root, path_key, path, separator, program) {
            return failure(64, usage);
        }
        // Only lease errors write a new refusal. Child exit 73 is passed through.
        let (exit_code, diagnostic) = super::lease_result(
            run_initialization(Path::new(root), Path::new(path), program, child_args),
            refusal_file,
            |file, reason| {
                use std::io::Write;
                std::fs::File::create_new(file)
                    .and_then(|mut output| output.write_all(reason.as_bytes()))
                    .map_err(|e| e.to_string())
            },
        );
        match diagnostic {
            None => crate::CliOutput {
                exit_code,
                stdout: String::new(),
                stderr: String::new(),
            },
            Some((reason, None)) => failure(exit_code, &reason),
            Some((reason, Some(error))) => failure(
                exit_code,
                &format!("{reason}\ncould not record refusal: {error}"),
            ),
        }
    }

    // verus-boundary cf6fa366c9aaec7e3a836902cf917f1b0832d13c707df4ca0d0172c82732e5c2 Pass physical lease metadata through transferable_maintenance_lock and initialized before invoking the OS child. Use initialization_status to recheck stability before returning the Unix status byte.
    fn run_initialization(
        root: &Path,
        path: &Path,
        program: &str,
        args: &[String],
    ) -> Result<u8, String> {
        use std::os::unix::{fs::MetadataExt, process::ExitStatusExt};

        let (config, _) = crate::publication::committed_configuration(root)?;
        let policy = config
            .allocation
            .ok_or("host allocation locks are not declared")?;
        let common = crate::publication::git_common_dir(root, None)?;
        let checkout = crate::document::physical_path(path).map_err(|e| e.to_string())?;
        let lease = policy
            .initialization_lease(&common, &checkout)?
            .ok_or("checkout initialization is busy")?;
        let metadata = lease.capability()?.metadata().map_err(|e| e.to_string())?;
        super::initialized(
            super::transferable_maintenance_lock(
                metadata.uid(),
                unsafe { libc::getuid() },
                metadata.nlink(),
            ),
            || {
                // The historical allocator holds the lease in its waiting parent.
                let status = std::process::Command::new(program)
                    .args(args)
                    .status()
                    .map_err(|e| format!("could not start initialization command {program}: {e}"))
                    .map(|status| (status.code(), status.signal()));
                super::initialization_status(status, || lease.stable())
            },
        )
    }

    /// The existing allocator owns successful and deferred requests and emits their receipts.
    // verus-boundary 0f93405a648bdddd7395f9f7920db9202fc1e7d69fdf13803c4b641509e15a30 Render the preflight disk_output status and diagnostic in a native CliOutput without emitting a report.
    pub(crate) fn admission(args: &[String]) -> crate::CliOutput {
        let (exit_code, _, message) = super::disk_output(admission_result(args), false);
        crate::CliOutput {
            exit_code,
            stdout: String::new(),
            stderr: message.map(|m| format!("{m}\n")).unwrap_or_default(),
        }
    }

    // verus-boundary 553be665dbb9e327bb3598af1b6bb4eabdcdb5635ee519fe6b9f5f42603d3938 Bind parsed CLI fields to percent and admission_fields, native path observations to immediate_disk_check, and ordered disk_pair failures to notify_refusal.
    fn admission_result(args: &[String]) -> Result<(), (u8, String)> {
        let [
            root_flag,
            root,
            kind_flag,
            kind,
            name_flag,
            name,
            path_flag,
            target,
            base_flag,
            base,
            selection_flag,
            selection,
            override_flag,
            override_value,
            threshold_flag,
            threshold,
            remedy_flag,
            remedy,
        ] = args
        else {
            return Err((64, "invalid allocation-admission options".into()));
        };
        if [
            root_flag,
            kind_flag,
            name_flag,
            path_flag,
            base_flag,
            selection_flag,
            override_flag,
            threshold_flag,
            remedy_flag,
        ]
        .map(String::as_str)
            != [
                "--host-root",
                "--kind",
                "--name",
                "--path",
                "--base",
                "--selection",
                "--allow-low-disk",
                "--minimum-available-percent",
                "--low-disk-remedy",
            ]
            || !matches!(selection.as_str(), "exact" | "any")
        {
            return Err((64, "invalid allocation-admission options".into()));
        }
        let percent = super::percent(threshold.parse::<u8>().ok())
            .ok_or_else(|| (64, "invalid minimum available percentage".to_string()))?;
        let allow = super::admission_fields(kind, name, target, base, override_value)
            .map_err(|(code, e)| (code, e.to_owned()))?;
        let root = Path::new(root)
            .canonicalize()
            .map_err(|e| (1, format!("HOST_CLEANUP_FAILED {e}")))?;
        let target = root.join(target);
        if !super::immediate_disk_check(allow, selection == "any", target.is_dir()) {
            return Ok(());
        }
        let result = super::disk_pair(|second| {
            disk_admission(if second { &target } else { &root }, percent, remedy)
        });
        super::notify_refusal(result, || {
            let _ = crate::host_cleanup::enqueue(&root);
        })
    }

    /// Read-only backend check. The invoking allocator owns any maintenance notification.
    // verus-boundary c2a031bdfe1674844ca760d546db095312b5a469b9a4977b66013e5bc92fbde1 Render disk_output for the read-only backend, preserving a silent deferred exit and withholding partial output.
    pub(crate) fn disk_check(args: &[String]) -> crate::CliOutput {
        let (exit_code, stdout, message) = super::disk_output(disk_reports(args), true);
        crate::CliOutput {
            exit_code,
            stdout: stdout.unwrap_or_default(),
            stderr: message.map(|m| format!("{m}\n")).unwrap_or_default(),
        }
    }

    // verus-boundary 4cac2ada588334906aa9b368a4a27a5e7609d7f51e1714c2b5ecf76f247356be Apply disk_options, percent, disk_path and defer_backend_disk before replay_entries processes native path pairs and serializes only complete JSON reports.
    fn disk_reports(args: &[String]) -> Result<String, (u8, String)> {
        let usage = || (64, "invalid check-disk options".to_string());
        let [min, threshold, hint, remedy, flag, allow, paths @ ..] = args else {
            return Err(usage());
        };
        if !super::disk_options(min, hint, flag, allow, paths.len()) {
            return Err(usage());
        }
        let threshold = super::percent(threshold.parse::<u8>().ok()).ok_or_else(usage)?;
        let paths = match paths {
            [option, value, paths @ ..] if option == "--reuse-any" => {
                let [first, host, second, destination] = paths else {
                    return Err(usage());
                };
                if !matches!(value.as_str(), "0" | "1")
                    || !super::disk_path(first, host)
                    || !super::disk_path(second, destination)
                {
                    return Err(usage());
                }
                if super::defer_backend_disk(
                    allow == "1",
                    value == "1",
                    Path::new(destination).is_dir(),
                ) {
                    return Err((78, String::new()));
                }
                paths
            }
            _ => paths,
        };
        crate::verified_lifecycle::replay_entries(
            String::new(),
            paths.len() / 2,
            |mut reports, i| {
                let pair = &paths[2 * i..2 * i + 2];
                if !super::disk_path(&pair[0], &pair[1]) {
                    return Err(usage());
                }
                let path = std::path::absolute(&pair[1])
                    .map_err(|e| (1, format!("HOST_CLEANUP_FAILED {e}")))?;
                let mut report =
                    checked_sample(&path, Path::new(&pair[1]), threshold, remedy, allow == "1")?;
                report["event"] = json!("worktree_disk");
                reports.push_str(&report.to_string());
                reports.push('\n');
                Ok(reports)
            },
        )
    }

    // verus-boundary cad691ff60b84081b5778a676997302fea7cfc0fcef8bfafd210675dae391770 Forward the physical path as its own label to checked_sample without override and discard the successful JSON payload.
    fn disk_admission(path: &Path, threshold: u8, remedy: &str) -> Result<(), (u8, String)> {
        checked_sample(path, path, threshold, remedy, false).map(|_| ())
    }

    // verus-boundary 1549cb1e926a6859e3bd2257ec5405c05fe205bd8763f7b47dabc508e7288c68 Supply the native display label and low-space diagnostic to checked_capacity after sample_disk succeeds.
    fn checked_sample(
        path: &Path,
        label: &Path,
        threshold: u8,
        remedy: &str,
        allow: bool,
    ) -> Result<Value, (u8, String)> {
        let (refused, mut payload) = sample_disk(path, threshold, allow)?;
        payload["path"] = json!(label);
        super::checked_capacity(refused, payload, |payload| {
            format!(
                "WORKTREE_LOW_DISK {payload}; need at least {threshold}% available space; {remedy}"
            )
        })
    }

    // verus-boundary f1ce10b7dec33582c69a8c6c42a373a168cf9416ebde9026ad444dccf7f50d34 Pass statvfs observations from the nearest existing ancestor through disk_capacity and disk_decision. Serialize measured paths and display percentages as native JSON.
    fn sample_disk(
        path: &Path,
        threshold: u8,
        override_low: bool,
    ) -> Result<(bool, Value), (u8, String)> {
        let parent = path.ancestors().find(|p| p.exists()).ok_or_else(|| {
            (
                1,
                format!(
                    "HOST_CLEANUP_FAILED no existing ancestor for {}",
                    path.display()
                ),
            )
        })?;
        let stat =
            rustix::fs::statvfs(parent).map_err(|e| (1, format!("HOST_CLEANUP_FAILED {e}")))?;
        let total = u64::from(stat.f_blocks);
        let free = u64::from(stat.f_bavail);
        let (total_bytes, available_bytes) =
            super::disk_capacity(total, free, u64::from(stat.f_frsize)).map_err(|overflow| {
                (
                    1,
                    if overflow {
                        "HOST_CLEANUP_FAILED disk size overflow".to_string()
                    } else {
                        format!(
                            "HOST_CLEANUP_FAILED invalid disk usage for {}",
                            parent.display()
                        )
                    },
                )
            })?;
        let (refused, overridden) = super::disk_decision(free, total, threshold, override_low);
        Ok((
            refused,
            json!({"path":path,"measured_path":parent,"total_bytes":total_bytes,
                        "available_bytes":available_bytes,"available_percent":100.0*(available_bytes as f64)/(total_bytes as f64),
                        "overridden":overridden}),
        ))
    }

    // verus-boundary 40c4f3c6540a1506dd8d113b3b4cb216652d988bbba4f28158446dc3215fe821 Supply the allocator report to allocation_reply and render the selected native JSON receipt, optional advisory and process diagnostic.
    pub(crate) fn contributor_allocation(args: &[String]) -> crate::CliOutput {
        // Exit 78 hands an unmodified selection to the host's existing allocator.
        use crate::verified_lifecycle::{AllocationReply, advisory_text, allocation_reply};
        let report = match run(args) {
            Ok(report) => report,
            Err(error) => {
                return crate::CliOutput {
                    exit_code: 2,
                    stdout: String::new(),
                    stderr: format!("E_WORKTREE: {error}\n"),
                };
            }
        };
        let reason = report["contributor_refusal"].as_str();
        match allocation_reply(
            reason,
            report["contributor_started"] == true,
            report["fresh_conflict"] == true,
            report["status"].as_str(),
            report["prepared"].is_object(),
        ) {
            AllocationReply::Refused(exit_code, reason) => {
                let mut stderr = format!("WORKTREE_FAILED {reason}\n");
                if let Ok(routes) = std::env::var("CHRONO_WORKTREE_REFUSAL_ROUTES") {
                    stderr = advisory_text(
                        stderr,
                        crate::contributor::refusal_advisory(args, &routes).map(|a| a.stderr),
                    );
                }
                crate::CliOutput {
                    exit_code,
                    stdout: disk_stdout(&report),
                    stderr,
                }
            }
            AllocationReply::Unavailable => crate::CliOutput {
                exit_code: 78,
                stdout: String::new(),
                stderr: String::new(),
            },
            AllocationReply::Prepared => {
                let receipt = json!({"event":"worktree_init","status":"succeeded","path":report["path"],
                    "branch":report["branch"],"base_revision":report["requested_base"],"removed_worktrees":[],
                    "validation":report["validation"],"preparation":report["prepared"],"maintenance":report["maintenance"]});
                crate::CliOutput {
                    exit_code: 0,
                    stdout: contributor_stdout(&report, &receipt),
                    stderr: String::new(),
                }
            }
            AllocationReply::Claimed => {
                let receipt = json!({"event":"worktree_init","status":"claimed","path":report["path"],
                    "branch":report["branch"],"base_revision":report["base_revision"],"removed_worktrees":[],
                    "previous_branch":report["previous_branch"],"previous_head":report["previous_head"],
                    "reuse_reason":report["reuse_reason"],"candidate_refusals":report["candidate_refusals"],
                    "maintenance":report["maintenance"],"preparation":report["prepared"]});
                crate::CliOutput {
                    exit_code: 0,
                    stdout: contributor_stdout(&report, &receipt),
                    stderr: String::new(),
                }
            }
            AllocationReply::Reused => {
                let receipt = json!({"event":"worktree_init","status":"reused","path":report["path"],
                    "branch":report["branch"],"base_revision":report["base_revision"],"removed_worktrees":[],
                    "candidate_refusals":report["candidate_refusals"],"maintenance":report["maintenance"]});
                crate::CliOutput {
                    exit_code: 0,
                    stdout: contributor_stdout(&report, &receipt),
                    stderr: String::new(),
                }
            }
            AllocationReply::Failed => crate::CliOutput {
                exit_code: 2,
                stdout: String::new(),
                stderr: if args.first().is_some_and(|mode| mode == "create-prepared") {
                    format!(
                        "WORKTREE_FAILED {} (report {})\n",
                        report["error"], report["report_path"]
                    )
                } else {
                    format!("WORKTREE_FAILED {report}\n")
                },
            },
        }
    }

    // verus-boundary 133bb3f74c18a1d95dceed78a70e110353d02942d023b9e02dab4aed081a470b Render the native JSON receipt after disk samples using contributor_line.
    fn contributor_stdout(report: &Value, receipt: &Value) -> String {
        crate::verified_lifecycle::contributor_line(disk_stdout(report), &receipt.to_string())
    }

    // verus-boundary 9909b8f60631e20e9a77daba407620220aa7958d899323ec506bb66e883f93ac Pass the JSON disk array and serializer to sample_lines.
    fn disk_stdout(report: &Value) -> String {
        let samples = report["disk"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        crate::verified_lifecycle::sample_lines(samples.len(), |i| samples[i].to_string())
    }

    // verus-boundary ee467f95c2c74236d6b854e27a5d77dc2c1c222817dc08cbc9f10ecfe3ee1b07 Use request_mode, request_options, contributor_command, allow_policy, unsupported_resume, allocation_source and maintenance_route. Replay native selectors and paths before dispatch.
    pub(crate) fn run(args: &[String]) -> Result<Value, String> {
        let [
            mode,
            root_key,
            root,
            kind_key,
            kind,
            name_key,
            name,
            path_key,
            path,
            base_key,
            base,
            selection_key,
            selection,
            disk_key,
            override_disk,
            identity_options @ ..,
        ] = args
        else {
            return Err("expected allocate --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1".into());
        };
        let (resume, prepared_resume, fresh, first_registered) =
            super::request_mode(mode, selection);
        let keys = [
            root_key,
            kind_key,
            name_key,
            path_key,
            base_key,
            selection_key,
            disk_key,
        ]
        .map(String::as_str)
            == [
                "--host-root",
                "--kind",
                "--name",
                "--path",
                "--base",
                "--selection",
                "--allow-low-disk",
            ];
        if !super::request_options(
            keys,
            selection,
            first_registered,
            override_disk,
            name,
            name.contains('/'),
            base,
            base.starts_with('-'),
        ) {
            return Err("invalid allocation arguments".into());
        }
        let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
        let config_path = ".chrono-harness/worktree.json";
        let (config, bytes) = crate::configuration(&root, config_path)?;
        let mut policy = config
            .allocation
            .clone()
            .ok_or("host allocation policy is missing")?;
        let (identity_options, mut check) = if let Some((command_flag, timeout_seconds)) =
            super::contributor_command(resume, prepared_resume, fresh)
        {
            let split = identity_options
                .iter()
                .position(|s| s == command_flag)
                .ok_or("missing host preparation command")?;
            let (selectors, command) = identity_options.split_at(split);
            let [_, program, arguments @ ..] = command else {
                return Err("missing host preparation program".into());
            };
            if program.is_empty() {
                return Err("missing host preparation program".into());
            }
            (
                selectors,
                Some(Command {
                    program: program.clone(),
                    args: arguments.to_vec(),
                    timeout_seconds,
                    on_resume: false,
                    when_file: None,
                }),
            )
        } else {
            (identity_options, None)
        };
        if !identity_options.is_empty() {
            use crate::verified_attention::agent_pending;
            if !agent_pending::accept_identity_options(!policy.attribution_identity_env.is_empty())
            {
                return Err("allocation identity specified in both policy and arguments".into());
            }
            crate::verified_lifecycle::recover_entries(
                &mut policy.attribution_identity_env,
                identity_options.chunks(2).len(),
                |env, i| {
                    let [flag, selector, ..] = &identity_options[i * 2..] else {
                        return Err("missing allocation identity selector".to_string());
                    };
                    if flag != "--identity-env"
                        || !agent_pending::valid_selector(selector.as_bytes())
                    {
                        return Err("invalid allocation identity selector".to_string());
                    }
                    env.push(selector.clone());
                    Ok(env)
                },
            )?;
        }
        if !super::allow_policy(
            config.automatic_cleanup.is_some(),
            policy.kinds.contains(kind),
            kind.contains('/'),
            &policy.namespace,
            policy.namespace.contains('/'),
            super::valid_stale_key(policy.stale_config_key.as_bytes()),
            policy.reuse_after_seconds,
            policy.maximum_age_seconds,
            policy.minimum_available_percent,
        ) {
            return Err("invalid host allocation policy or branch kind".into());
        }
        let paths = policy
            .pins
            .iter()
            .chain([&policy.maintenance_lock, &policy.initialization_locks]);
        crate::verified_lifecycle::recover_entries(
            paths,
            policy.pins.len() + 2,
            |mut paths, _| {
                relative_path(paths.next().ok_or("missing allocation path")?)?;
                Ok::<_, String>(paths)
            },
        )?;
        let target = root.join(path);
        if super::unsupported_resume(resume, selection, || {
            target.join(".git").is_file() && !target.is_symlink()
        }) {
            return Ok(json!({"contributor_started":false}));
        }
        let parent = fs::canonicalize(target.parent().ok_or("missing destination parent")?)
            .map_err(|e| e.to_string())?;
        let target = parent.join(target.file_name().ok_or("missing destination name")?);
        let resume_check = if resume { check.take() } else { None };
        let req = Request {
            root: root.clone(),
            target,
            branch: format!("{}/{kind}/{name}", policy.namespace),
            base,
            requested_path: path,
            any: selection == "any" || first_registered,
            first_registered,
            allow_low_disk: override_disk == "1",
            resume_check,
            prepared_resume,
            fresh_prepare: check,
        };
        crate::start::with_report(
            &root,
            config_path,
            config,
            &bytes,
            "allocate",
            "created",
            |r, _, report| {
                let source = r.checkout_identity(&req.root)?;
                super::allocation_source(
                    source.top.canonicalize().map_err(|e| e.to_string())? == req.root,
                    || Ok(r.blob(&req.root, &source.head, config_path)? == bytes),
                )?;
                let rows = r.inventory(&req.root)?;
                let main = PathBuf::from(
                    rows.first()
                        .and_then(|row| row.get("worktree"))
                        .ok_or("empty worktree inventory")?,
                );
                let result = allocate(r, &req, &policy, &main, &source.common, report);
                let (enqueue, notify) = super::maintenance_route(
                    req.resume_check.is_some(),
                    req.fresh_prepare.is_some(),
                    report["contributor_started"] == true,
                    policy.notification.as_ref(),
                );
                if enqueue {
                    report["maintenance"] = match crate::host_cleanup::enqueue(&main) {
                        Ok(installed) => {
                            json!({"status":"queued","service_installed":installed})
                        }
                        Err(reason) => json!({"status":"unavailable","reason":reason}),
                    };
                } else if let Some(command) = notify {
                    report["maintenance"] = match command.execute(r, &main, &main, &req.branch) {
                        Ok(()) => json!({"status":"queued"}),
                        Err(reason) => json!({"status":"unavailable","reason":reason}),
                    };
                }
                result
            },
        )
    }

    // verus-boundary 1c6b63293a9b86ae4537dfff1d4931d3a080994907039f9b9a20b8cddf45f5c4 Supply the checked parent and recursive Unix creation to lock_parent for the ordinary lock.
    pub(crate) fn lock_path(common: &Path, relative: &str) -> Result<PathBuf, String> {
        let path = no_symlink_parents(common, relative)?;
        super::lock_parent(path.parent(), false, create_parent)?;
        Ok(path)
    }

    // verus-boundary 42cad7a744084033b86262b57eaebbbcefbd1ae0bd9d37a0090db88e77c8368e Create the native directory tree with the requested mode subject to umask.
    fn create_parent(dir: &Path, mode: u32) -> Result<(), String> {
        use std::os::unix::fs::DirBuilderExt;
        fs::DirBuilder::new()
            .recursive(true)
            .mode(mode)
            .create(dir)
            .map_err(|e| e.to_string())
    }

    // verus-boundary d49d0b24f411eda9facdc6edd5c53b66a1e3423f5bc7f867149d65fe18ffc2b0 Pass the validated lock path to the existing nonblocking Lease acquisition.
    fn lock(common: &Path, relative: &str) -> Result<Option<Lease>, String> {
        Lease::acquire(&lock_path(common, relative)?, None, true, true, None)
    }

    // verus-boundary 03f25e77851d4495bff6d3f50a9595420ee763e94eb4b11e8783544ce67cda7d Encode SHA256 of the native path bytes in the declared lock directory.
    fn initialization_relative(directory: &str, path: &Path) -> String {
        super::initialization_name(directory, &sha256(path.as_os_str().as_bytes()))
    }

    // verus-boundary 3c69fab388b8d5224416f2047923c954bcf36a207f7f9eec168dc3b6a048dedc Resolve the per-path lock with initialization_relative and private_lease.
    pub(crate) fn initialization_lock(
        common: &Path,
        directory: &str,
        path: &Path,
    ) -> Result<Option<Lease>, String> {
        private_lease(common, &initialization_relative(directory, path))
    }

    // verus-boundary ccb9ce0f154bbdddd930d8eb4d22b5057527ad710c1a13f4ecfb68c82b18e994 Create the private parent with mode 0700 below no_symlink_parents and acquire the native private file lease.
    fn private_lease(common: &Path, relative: &str) -> Result<Option<Lease>, String> {
        let path = no_symlink_parents(common, relative)?;
        super::lock_parent(path.parent(), true, create_parent)?;
        Lease::private_file(&path)
    }

    impl Policy {
        // verus-boundary ce9315acccb8a0b733950d144a0f12597e50085eb9af7011338d219fbbd72864 Perform the blocking Lease acquisition on the configured maintenance lock path.
        pub(crate) fn wait_for_coordinator(&self, common: &Path) -> Result<Lease, String> {
            Lease::exclusive_blocking(&lock_path(common, &self.maintenance_lock)?)
        }

        // verus-boundary 4c8f6013feb8a167c29845060571af16d95a6b01213b20a3702c3ff9fcd54149 Forward the configured maintenance lock to nonblocking lock.
        pub(crate) fn coordinator_lease(&self, common: &Path) -> Result<Option<Lease>, String> {
            lock(common, &self.maintenance_lock)
        }
        // verus-boundary c844041060ed62e6342f87eb569ac539606a61524ffeb3709f5682187959da61 Bind the checkout path and configured initialization directory to initialization_lock.
        pub(crate) fn initialization_lease(
            &self,
            common: &Path,
            path: &Path,
        ) -> Result<Option<Lease>, String> {
            initialization_lock(common, &self.initialization_locks, path)
        }
        // verus-boundary 4610ed964eb7a87a2f19fc079a47cd7ba527cf022634a346b17a5a4468c51088 Supply blocking, nonblocking and physical checkout lease calls to acquire_pair.
        pub fn checkout_leases(
            &self,
            common: &Path,
            path: &Path,
            wait_for_maintenance: bool,
        ) -> Result<(Lease, Lease), String> {
            super::acquire_pair(
                wait_for_maintenance,
                || self.wait_for_coordinator(common),
                || self.coordinator_lease(common),
                || self.initialization_lease(common, path),
            )
        }
        // verus-boundary 26cc0294cf0d38eb94f442bc62757cba1d47ce661672f797fa8b15f949fb8fdf Require dedicated_directory on the native parent of the resolved maintenance lock.
        pub(crate) fn queue_directory(&self, common: &Path) -> Result<PathBuf, String> {
            let lock = no_symlink_parents(common, &self.maintenance_lock)?;
            Ok(super::dedicated_directory(lock.parent(), common, |d, c| d == c)?.to_owned())
        }
        // verus-boundary 604a7be3f067a22eb68982ffeb6d5f2813578793cc38c20ac9fce15bddc479b8 Use attribution to gate native identity recording and render the returned observation or failure.
        fn attribute(
            &self,
            path: &Path,
            common: &Path,
            branch: &str,
            created: bool,
            report: &mut Value,
        ) {
            if let Some(result) = super::attribution(self.attribution_identity_env.len(), || {
                crate::verified_attention::agent_pending::record_allocation(
                    path,
                    common,
                    branch,
                    created,
                    &self.attribution_identity_env,
                )
            }) {
                report["attribution"] = match result {
                    Ok(observation) => observation,
                    Err(error) => json!({"recorded":false,"reason":error.to_string()}),
                };
            }
        }

        // verus-boundary a2118e0e749d2154ed94ea2142f7eb6cdaaedad0f31e02a69b0ee044b43b8774 Use valid_stale_key on the raw configured bytes before formatting the Git branch key.
        pub(crate) fn stale_key(&self, branch: &str) -> Result<String, String> {
            if !super::valid_stale_key(self.stale_config_key.as_bytes()) {
                return Err("invalid host stale marker setting".into());
            }
            Ok(format!("branch.{branch}.{}", self.stale_config_key))
        }
    }

    // verus-boundary 29bf774b5cda908edd0765b9e1545799f48184474c982e791a81344e0c61d8fd Apply base_route, advertised_base and fetch_target to native Git remote inventory, tracking OID and fetch results.
    fn resolve_base<'a>(
        r: &mut Runner,
        main: &Path,
        requested: &'a str,
        observe_only: bool,
    ) -> Result<(String, String, Option<&'a str>), String> {
        let mut fetched_branch = None;
        // A named remote may be configured before its first fetch.
        if let Some((remote, branch)) = requested.split_once('/') {
            let (inspect, fetch) = super::base_route(
                observe_only,
                r.text(main, &["remote"])?
                    .lines()
                    .any(|name| name == remote),
            );
            if inspect || fetch {
                let remote_ref = format!("refs/heads/{branch}");
                r.git(main, &["check-ref-format", &remote_ref])?;
                if inspect {
                    let advertised = r.text(
                        main,
                        &[
                            "ls-remote",
                            "--refs",
                            "--exit-code",
                            "--",
                            remote,
                            &remote_ref,
                        ],
                    )?;
                    let tracking = format!("refs/remotes/{remote}/{branch}");
                    super::advertised_base(
                        advertised.trim(),
                        &format!("{}\t{}", r.oid(main, &tracking)?, remote_ref),
                    )?;
                } else {
                    let mapping = format!("+{remote_ref}:refs/remotes/{remote}/{branch}");
                    r.git(
                        main,
                        &[
                            "fetch",
                            "--no-tags",
                            "--no-write-fetch-head",
                            "--",
                            remote,
                            &mapping,
                        ],
                    )?;
                }
                fetched_branch = super::fetch_target(remote, &r.config.remote, branch);
            }
        }
        let reference = r
            .text(
                main,
                &[
                    "rev-parse",
                    "--symbolic-full-name",
                    "--verify",
                    "--end-of-options",
                    requested,
                ],
            )?
            .trim()
            .to_owned();
        let base = r.oid(main, &format!("{requested}^{{commit}}"))?;
        Ok((base, reference, fetched_branch))
    }

    // A selected host may supply its recovery instruction for a Git preflight refusal.
    // Recheck an unresolved base using Git's actual fetch and revision diagnostics.
    // verus-boundary 76d9021a8c03a7c5398cfdb1f8f44249c010e02b53cdc43d000579b6c3764461 Use preflight for complete Git observations before reporting a refusal and base_route and fetch_target for configured remote fetches.
    fn contributor_base<'a>(
        r: &mut Runner,
        req: &Request<'a>,
        policy: &Policy,
        report: &mut Value,
        recovery: &str,
    ) -> Result<(String, String, Option<&'a str>), String> {
        let mut command = |r: &mut Runner, argv: &[&str]| -> Result<String, String> {
            let result = r.command(&req.root, argv)?;
            if super::preflight(
                result.owned_work_joined,
                result.stderr_complete,
                result.stdout_complete,
                result.exit_code,
            )? {
                return Ok(result.stdout.trim().to_owned());
            }
            let reason = result.stderr.trim();
            let failure = json!({
                "event":"worktree_init", "status":"failed", "stage":"preflight",
                "branch":req.branch, "path":req.target, "target":req.target,
                "base_revision":req.base, "removed_worktrees":[], "reason":reason,
                "cleanup_error":null, "recovery_result":null, "recovery_action":recovery,
                "retained_material":{"branch":req.branch, "path":req.target}
            });
            let requested = req.root.join(req.requested_path);
            record_disk_for_target(
                &req.root,
                (&requested, Path::new(req.requested_path)),
                policy.minimum_available_percent as u8,
                req.allow_low_disk,
                report,
            )?;
            report["contributor_refusal"] = json!(failure.to_string());
            // No allocation was started. The caller still receives its pending advisory.
            Err(reason.to_owned())
        };
        let mut fetched = None;
        if let Some((remote, branch)) = req.base.split_once('/') {
            if super::base_route(
                false,
                command(r, &["remote"])?.lines().any(|name| name == remote),
            )
            .1
            {
                command(
                    r,
                    &["fetch", "--prune", "--no-write-fetch-head", "--", remote],
                )?;
                fetched = super::fetch_target(remote, &r.config.remote, branch);
            }
        }
        let oid = command(
            r,
            &[
                "rev-parse",
                "--verify",
                "--end-of-options",
                &format!("{}^{{commit}}", req.base),
            ],
        )?;
        crate::facts::full_oid(&oid)?;
        let reference = command(
            r,
            &[
                "rev-parse",
                "--symbolic-full-name",
                "--verify",
                "--end-of-options",
                req.base,
            ],
        )?;
        Ok((oid, reference, fetched))
    }

    // verus-boundary 5e78655aaeeb2a0faaae946f70596c268a7dc6e9af15d083e4391e812ecb1c71 Supply Git inventory, lease, disk and attachment facts to reservation_state, pool_entry, rank_entry, candidate_at and recover_entries. Use pool_busy, rejection, fresh_route, switch_checkout, new_space and create_directory before the checked preparation and release callbacks.
    fn allocate(
        r: &mut Runner,
        req: &Request,
        policy: &Policy,
        main: &Path,
        common: &Path,
        report: &mut Value,
    ) -> Result<(), String> {
        let branch_ref = format!("refs/heads/{}", req.branch);
        r.git(main, &["check-ref-format", &branch_ref])?;
        // Existing allocation resolves its base before examining candidates. Exact resume first
        // establishes eligibility so falling through does not fetch or otherwise advance a ref.
        let ordinary =
            super::ordinary_allocation(req.resume_check.is_some(), req.fresh_prepare.is_some());
        let early_base = if ordinary {
            Some(resolve_base(r, &req.root, req.base, false)?)
        } else {
            None
        };
        let source_common = common.canonicalize().map_err(|e| e.to_string())?;
        let maintenance = lock(&source_common, &policy.maintenance_lock)?;
        let initialization = policy.initialization_lease(&source_common, &req.target)?;
        let rows = r.inventory(main)?;
        let matches_requested = |row: &&Row| row.get("branch") == Some(&branch_ref);
        let selected_registration = if req.resume_check.is_some() {
            let exact = rows.iter().skip(1).any(|row| {
                Path::new(&row["worktree"]) == req.target && row.get("branch") == Some(&branch_ref)
            });
            let count = rows.iter().skip(1).filter(matches_requested).count();
            let eligible = super::resume_selection(req.any, exact, count, req.first_registered);
            if !eligible || maintenance.is_none() {
                return Ok(());
            }
            eligible
        } else {
            false
        };
        // Reserve this exact request before Git can create a directory, a ref or a checkout.
        // A retained reservation routes a retry back here, even when the first checkout was partial.
        let reservation = no_symlink_parents(
            &source_common,
            &initialization_relative(&policy.initialization_locks, &req.target),
        )?
        .with_extension("fresh");
        let recovering = super::reservation_state(
            fs::symlink_metadata(&reservation)
                .map(|m| m.is_file())
                .map_err(|e| e.kind() == std::io::ErrorKind::NotFound),
        )
        .map_err(|e| {
            report["fresh_conflict"] = json!(true);
            e.to_owned()
        })?;
        let matching_branches = rows.iter().filter(matches_requested).count();
        let fresh_selected = super::fresh_selection(!req.any, matching_branches, recovering);
        let (preparing, new_pool, named) =
            super::preparation_modes(req.fresh_prepare.is_some(), recovering, req.any);
        let named_peer = named
            && rows.iter().skip(1).any(|row| {
                Path::new(&row["worktree"]) == req.target
                    && row
                        .get("branch")
                        .is_some_and(|branch| branch != &branch_ref)
            });
        let Some(initialization) = initialization else {
            if req.fresh_prepare.is_some() && fresh_selected {
                report["fresh_conflict"] = json!(true);
            }
            return Err("destination initialization is busy".into());
        };
        if recovering {
            if !super::reserve_retry(req.fresh_prepare.is_some(), maintenance.is_some()) {
                report["fresh_conflict"] = json!(true);
                return Err("retry the reserved host preparation for this destination".into());
            }
            report["contributor_started"] = json!(true);
        }
        let mut unregistered = false;
        let vacant_fresh = if req.fresh_prepare.is_some() {
            let registered = rows
                .iter()
                .any(|row| Path::new(&row["worktree"]) == req.target);
            let exists = match fs::symlink_metadata(&req.target) {
                Ok(_) => true,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
                Err(e) => return Err(e.to_string()),
            };
            unregistered = super::unregistered_destination(!req.any, preparing, registered, exists);
            let (vacant, available) = super::destination_options(
                exists,
                registered,
                matching_branches,
                unregistered,
                named_peer,
                new_pool,
                new_pool
                    && matching_branches == 0
                    && rows
                        .iter()
                        .skip(1)
                        .any(|row| Path::new(&row["worktree"]) == req.target),
            );
            if !super::prepared_destination(
                fresh_selected,
                maintenance.is_some(),
                available,
                recovering,
            ) {
                return Ok(());
            }
            vacant
        } else {
            false
        };
        let (base, base_ref, fetched_branch) = match early_base {
            Some(resolved) => resolved,
            None => match resolve_base(r, &req.root, req.base, true) {
                Ok(resolved) => resolved,
                Err(error) => {
                    if !super::contributor_base_preflight(
                        selected_registration,
                        req.prepared_resume,
                        vacant_fresh,
                        recovering,
                    ) {
                        return Err(error);
                    }
                    let Ok(recovery) = std::env::var("CHRONO_WORKTREE_BASE_RECOVERY") else {
                        return Err(error);
                    };
                    contributor_base(r, req, policy, report, &recovery)?
                }
            },
        };
        let reservation_identity = format!("{}\n{}\n", branch_ref, base);
        let reserved = if recovering {
            Some(
                pool_claim::read(&reservation, &branch_ref, &base)?
                    .ok_or("outstanding allocation reservation disappeared")?,
            )
        } else {
            None
        };
        let mut claim = match reserved {
            Some(Reservation::Claimed(record)) if req.any || record.path == req.target => {
                Some(record)
            }
            Some(Reservation::Claimed(_)) => return Err("retry the original pool selection".into()),
            _ => None,
        };
        if unregistered {
            // Read the current leaf under the coordinator and destination leases. A link must
            // never be opened as a contributor checkout, even when its target is a directory.
            let meta = fs::symlink_metadata(&req.target).map_err(|e| e.to_string())?;
            let reason = if meta.is_dir() {
                "repository_identity"
            } else {
                "missing_or_linked_tree"
            };
            return refuse_contributor(req, policy, report, reason.into());
        }
        if rows.iter().any(|row| {
            let other = Path::new(&row["worktree"]);
            super::overlap(
                req.target.starts_with(other),
                other.starts_with(&req.target),
                req.target == other,
                other == main,
            )
        }) {
            return Err("destination overlaps a registered worktree".into());
        }
        let expected = policy
            .pins
            .iter()
            .map(|pin| r.blob(main, &base, pin).map(|bytes| (pin.clone(), bytes)))
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        let occupied = match fs::symlink_metadata(&req.target) {
            Ok(m) => {
                if m.is_symlink() {
                    return Err("destination is a symbolic link".into());
                }
                true
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => return Err(e.to_string()),
        };
        if occupied
            && !rows
                .iter()
                .any(|row| Path::new(&row["worktree"]) == req.target)
        {
            return Err("occupied destination is not a registered checkout".into());
        }
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_secs();
        let mut selected = None;
        let mut expired = std::collections::BTreeSet::new();
        let mut requested_refusal = None;
        let mut refusals = vec![];
        if maintenance.is_some() {
            use super::{PoolStop, Rejection};
            use crate::verified_lifecycle::{recover_entries, replay_entries};
            let (scan_peers, search_pool) = super::scan_modes(
                req.any,
                req.resume_check.is_some(),
                req.fresh_prepare.is_some(),
                new_pool,
            );
            let peers = rows.get(1..).unwrap_or_default();
            if scan_peers {
                // Expiry observations precede selection, even for a matching branch.
                let observed = recover_entries(
                    (&mut *r, &mut expired, &mut refusals),
                    peers.len(),
                    |state, i| {
                        let row = &peers[i];
                        if matches_requested(&row) {
                            return Ok(state);
                        }
                        let (runner, expired, refusals) = state;
                        let path = Path::new(&row["worktree"]);
                        let _peer = if path == req.target {
                            None
                        } else {
                            let Some(lease) = policy
                                .initialization_lease(&source_common, path)
                                .map_err(Some)?
                            else {
                                return Err(None);
                            };
                            Some(lease)
                        };
                        let identity = runner.checkout_identity(path).map_err(Some)?;
                        if !super::peer_current(
                            identity.top == path,
                            || {
                                Ok(identity.common.canonicalize().map_err(|e| e.to_string())?
                                    == source_common)
                            },
                            row.get("HEAD") == Some(&identity.head),
                            row.contains_key("prunable"),
                        )
                        .map_err(Some)?
                        {
                            return Err(None);
                        }
                        let timestamp = head_timestamp(runner, path).map_err(Some)?;
                        if super::expired_peer(now, timestamp, policy.maximum_age_seconds) {
                            expired.insert(path);
                            refusals.push(json!({"path":path,"reason":format!("expired_maintenance_pending:{}",path.display())}));
                        }
                        Ok((runner, expired, refusals))
                    },
                );
                match observed {
                    Ok(()) => {}
                    Err(None) => return Ok(()),
                    Err(Some(e)) => return Err(e),
                }
            }
            // Stable partition retains Git inventory order within each group.
            let (priority, others) =
                replay_entries((Vec::new(), Vec::new()), peers.len(), |groups, i| {
                    let row = &peers[i];
                    let path = Path::new(&row["worktree"]);
                    let rank = super::pool_entry(
                        expired.contains(path),
                        search_pool,
                        path == req.target,
                        claim.as_ref().map(|record| path == record.path),
                        req.resume_check.is_some(),
                        matches_requested(&row),
                    );
                    Ok::<_, String>(super::rank_entry(groups, rank, row))
                })?;
            let count = priority.len() + others.len();
            let scan = recover_entries(
                (&mut *r, &mut claim, &mut requested_refusal, &mut refusals),
                count,
                |state, i| {
                    let (runner, claim, requested_refusal, refusals) = state;
                    let row = super::candidate_at(&priority, &others, i)
                        .ok_or_else(|| PoolStop::Failed("missing allocation candidate".into()))?;
                    let path = Path::new(&row["worktree"]);
                    let candidate_lock = if path == req.target {
                        None
                    } else {
                        match policy
                            .initialization_lease(&source_common, path)
                            .map_err(PoolStop::Failed)?
                        {
                            Some(lease) => Some(lease),
                            None => {
                                match super::pool_busy(
                                    recovering,
                                    req.resume_check.is_some(),
                                    new_pool,
                                ) {
                                    Err(e) => return Err(PoolStop::Failed(e.into())),
                                    Ok(true) => return Err(PoolStop::Fallback),
                                    Ok(false) => {
                                        refusals.push(json!({"path":path,"reason":"active initialization lease"}));
                                        return Ok((runner, claim, requested_refusal, refusals));
                                    }
                                }
                            }
                        }
                    };
                    match inspect(
                        runner,
                        main,
                        &source_common,
                        row,
                        &branch_ref,
                        &base,
                        &expected,
                        policy,
                        now,
                        preparing,
                        claim.as_ref(),
                        selected_registration,
                    ) {
                        Ok(Inspection::IncompatibleBase) => {
                            Err(PoolStop::Refused("incompatible_base".into()))
                        }
                        Ok(Inspection::Eligible(identity, same, marked)) => {
                            if let Some(reason) = super::capture_reason(preparing, same, marked) {
                                *claim = Some(
                                    Claim::capture(
                                        &branch_ref,
                                        &base,
                                        path,
                                        &identity.metadata,
                                        &identity.branch,
                                        &identity.head,
                                        reason,
                                        refusals,
                                    )
                                    .map_err(PoolStop::Failed)?,
                                );
                            }
                            Err(PoolStop::Chosen((
                                path.to_owned(),
                                identity,
                                same,
                                candidate_lock,
                            )))
                        }
                        Err(reason) => {
                            let route = super::rejection(
                                named_peer,
                                reason == "head_recent",
                                named_peer
                                    && reason
                                        == format!("reuse_requires_clean_tree:{}", path.display()),
                                search_pool,
                                matches_requested(&row),
                            );
                            match route {
                                Rejection::Named => Err(PoolStop::Refused(reason)),
                                Rejection::CheckBranch => {
                                    let existing = runner
                                        .command(
                                            main,
                                            &["show-ref", "--verify", "--quiet", &branch_ref],
                                        )
                                        .map_err(PoolStop::Failed)?;
                                    Err(PoolStop::Refused(if existing.exit_code == 0 {
                                        format!(
                                            "allocation_failed:{}:branch_already_exists:{}",
                                            path.display(),
                                            req.branch
                                        )
                                    } else {
                                        reason
                                    }))
                                }
                                Rejection::Abort => Err(PoolStop::Failed(reason)),
                                Rejection::Skip => {
                                    if path == req.target {
                                        *requested_refusal = Some(reason.clone());
                                    }
                                    let mut refusal = json!({"path":path,"reason":reason});
                                    if new_pool {
                                        refusal["branch"] = json!(
                                            row.get("branch").map(String::as_str).unwrap_or("HEAD")
                                        );
                                    }
                                    refusals.push(refusal);
                                    Ok((runner, claim, requested_refusal, refusals))
                                }
                            }
                        }
                    }
                },
            );
            match scan {
                Ok(()) => {}
                Err(PoolStop::Chosen(candidate)) => selected = Some(candidate),
                Err(PoolStop::Fallback) => return Ok(()),
                Err(PoolStop::Refused(reason)) => {
                    return refuse_contributor(req, policy, report, reason);
                }
                Err(PoolStop::Failed(error)) => return Err(error),
            }
        }
        if let Some(check) = &req.resume_check {
            let Some((path, identity, true, _)) = selected.as_ref() else {
                return Ok(());
            };
            let pending = identity.metadata.join("chrono-worktree-allocation-pending");
            let metadata = fs::symlink_metadata(&pending);
            let ours = super::owned_resume(
                req.prepared_resume,
                metadata.as_ref().is_ok_and(|m| m.is_file()),
                || {
                    Ok(fs::read(&pending).map_err(|e| e.to_string())?
                        == format!(
                            "resume-prepared\n{}\n{}\n{}\n",
                            identity.branch, identity.head, base
                        )
                        .as_bytes())
                },
            )?;
            let occupied = !matches!(metadata,Err(e) if e.kind()==std::io::ErrorKind::NotFound);
            if !super::registered_resume(
                selected_registration,
                maintenance.is_some(),
                identity.branch == branch_ref,
                occupied && !ours,
            ) {
                return Ok(());
            }
            if ours {
                report["contributor_started"] = json!(true);
            }
            if req.prepared_resume {
                let reference = super::start_ref(&base, &base_ref);
                let Some(fields) = super::validate_preparation(
                    check.preparation(r, main, path, "check", &base, reference)?,
                    ours,
                    "host declined its unfinished resume preparation",
                )?
                else {
                    return Ok(());
                };
                report["validation"] = fields;
                if !ours {
                    use std::io::Write;
                    let mut marker = fs::File::create_new(&pending).map_err(|e| e.to_string())?;
                    report["contributor_started"] = json!(true);
                    writeln!(
                        marker,
                        "resume-prepared\n{}\n{}\n{}",
                        identity.branch, identity.head, base
                    )
                    .and_then(|()| marker.sync_all())
                    .map_err(|e| e.to_string())?;
                }
            } else if check.execute(r, path, main, &req.branch).is_err() {
                return Ok(());
            }
            report["contributor_started"] = json!(true);
        }
        if let Some(command) = &req.fresh_prepare {
            if !recovering {
                let branch = r.command(main, &["show-ref", "--verify", "--quiet", &branch_ref])?;
                match super::branch_preflight(branch.exit_code, named_peer) {
                    Err(()) => {
                        let reason = format!(
                            "allocation_failed:{}:branch_already_exists:{}",
                            req.target.display(),
                            req.branch
                        );
                        return refuse_contributor(req, policy, report, reason);
                    }
                    Ok(false) => return Ok(()),
                    Ok(true) => {}
                }
            }
            if !super::fresh_route(
                recovering,
                claim.is_some(),
                selected.is_some(),
                occupied || requested_refusal.is_some(),
                selected
                    .as_ref()
                    .is_some_and(|(_, id, same, _)| !same || id.head != base),
            )? {
                return Ok(());
            }
            let reference = super::start_ref(&base, &base_ref);
            let destination = selected
                .as_ref()
                .map(|(p, _, _, _)| p.as_path())
                .unwrap_or(&req.target);
            let Some(fields) = super::validate_preparation(
                command.preparation(r, main, destination, "check", &base, reference)?,
                recovering,
                "host declined a reserved preparation",
            )?
            else {
                return Ok(());
            };
            report["validation"] = fields;
            report["requested_base"] = json!(req.base);
            if !recovering {
                use std::io::Write;
                if let Some(record) = &claim {
                    pool_claim::create(&reservation, record)?;
                    report["contributor_started"] = json!(true);
                } else {
                    let mut marker =
                        fs::File::create_new(&reservation).map_err(|e| e.to_string())?;
                    report["contributor_started"] = json!(true);
                    marker
                        .write_all(reservation_identity.as_bytes())
                        .and_then(|_| marker.sync_all())
                        .map_err(|e| e.to_string())?;
                }
            }
        }
        if report["contributor_started"] == true {
            record_disk(
                &req.root,
                &req.target,
                policy.minimum_available_percent as u8,
                req.allow_low_disk,
                report,
            )?;
        }
        report["event"] = json!("worktree_init");
        report["base_revision"] = json!(base);
        report["branch"] = json!(req.branch);
        report["removed_worktrees"] = json!([]);
        report["candidate_refusals"] = json!(refusals);
        let (path, outcome, held) = match selected {
            Some((path, identity, true, held)) => {
                report["previous_head"] = json!(identity.head);
                (path, "reused", held)
            }
            Some((path, identity, false, held)) => {
                let current = r.checkout_identity(&path)?;
                let stable_attachment = super::prepared_identity(
                    current.branch == identity.branch,
                    current.head == identity.head,
                    current.metadata == identity.metadata,
                    current.common == identity.common,
                    current.top == identity.top,
                );
                if let Some(record) = &claim {
                    record.attachment(
                        &current.top,
                        &current.metadata,
                        &current.branch,
                        &current.head,
                    )?;
                }
                let path_lease = held.as_ref().unwrap_or(&initialization);
                let clean = r
                    .git(
                        &path,
                        &["status", "--porcelain=v1", "--untracked-files=normal"],
                    )?
                    .is_empty();
                let coordinator = maintenance
                    .as_ref()
                    .is_some_and(|lease| lease.stable().is_ok());
                super::switch_checkout(
                    coordinator,
                    path_lease.stable().is_ok(),
                    stable_attachment,
                    clean,
                    || {
                        r.git(
                            &path,
                            &[
                                "switch",
                                "--no-overwrite-ignore",
                                "--no-track",
                                "-c",
                                &req.branch,
                                &base,
                            ],
                        )
                    },
                )?;
                report["previous_head"] = json!(identity.head);
                policy.attribute(&path, &source_common, &branch_ref, false, report);
                report["previous_branch"] =
                    json!(identity.branch.trim_start_matches("refs/heads/"));
                (path, "claimed", held)
            }
            None => {
                super::vacant_target(requested_refusal, occupied)?;
                if maintenance.is_none() {
                    report["maintenance_busy"] = json!(true);
                }
                if !req.allow_low_disk {
                    let parent = req.target.parent().ok_or("invalid destination")?;
                    super::disk_pair(|second| {
                        let sample = rustix::fs::statvfs(if second { parent } else { main })
                            .map(|s| (u64::from(s.f_blocks), u64::from(s.f_bavail)))
                            .map_err(|e| e.to_string());
                        super::new_space(sample, policy.minimum_available_percent as u8)
                    })?;
                }
                let target = req.target.to_str().ok_or("destination is not UTF-8")?;
                let existing =
                    r.command(main, &["show-ref", "--verify", "--quiet", &branch_ref])?;
                super::create_directory(
                    existing.exit_code,
                    existing.stderr,
                    || format!("branch already exists: {}", req.branch),
                    || fs::create_dir(&req.target).map_err(|e| e.to_string()),
                )?;
                // Git selects the configured branch tracking mode from the symbolic base.
                let start = super::start_ref(&base, &base_ref);
                let mut add = vec!["worktree", "add"];
                let native_attribution = !policy.attribution_identity_env.is_empty();
                if native_attribution {
                    add.push("--no-checkout");
                }
                add.extend(["-b", &req.branch, "--", target, start]);
                r.git(main, &add)?;
                let identity = r.checkout_identity(&req.target)?;
                super::created_registration(identity.head == base, identity.branch == branch_ref)?;
                if native_attribution {
                    if !super::current_registration(
                        true,
                        || {
                            Ok(identity.common.canonicalize().map_err(|e| e.to_string())?
                                == source_common)
                        },
                        || Ok(identity.top.canonicalize().map_err(|e| e.to_string())? == req.target),
                    )? {
                        return Err("newly registered checkout identity differs".into());
                    }
                    policy.attribute(&req.target, &source_common, &branch_ref, true, report);
                    r.git(
                        &req.target,
                        &["reset", "--hard", "--no-recurse-submodules", "HEAD"],
                    )?;
                    r.git(
                        &req.target,
                        &[
                            "hook",
                            "run",
                            "--ignore-missing",
                            "post-checkout",
                            "--",
                            &"0".repeat(identity.head.len()),
                            &identity.head,
                            "1",
                        ],
                    )?;
                }
                (req.target.clone(), "succeeded", None)
            }
        };
        report["path"] = json!(path);
        let current = r.checkout_identity(&path)?;
        if !super::current_registration(
            current.branch == branch_ref,
            || Ok(fs::canonicalize(&current.common).map_err(|e| e.to_string())? == source_common),
            || Ok(current.top.canonicalize().map_err(|e| e.to_string())? == path),
        )? {
            return Err("allocated worktree identity differs".into());
        }
        if let Some(record) = &claim {
            record.attachment(
                &current.top,
                &current.metadata,
                &current.branch,
                &current.head,
            )?;
            report["previous_branch"] =
                json!(record.previous_branch.trim_start_matches("refs/heads/"));
            report["previous_head"] = json!(record.previous_head);
            report["reuse_reason"] = json!(record.reuse_reason);
            report["candidate_refusals"] = json!(record.refusals);
        }
        check_pins(&path, &expected)?;
        // Persist pending initialization on the physical Git attachment. A failed
        // restore can then be completed by a repeated request for this same lane.
        let pending = current.metadata.join("chrono-worktree-allocation-pending");
        let identity = if req.prepared_resume {
            format!(
                "resume-prepared\n{}\n{}\n{}\n",
                current.branch, current.head, base
            )
        } else {
            format!("{}\n{}\n", current.branch, current.head)
        };
        super::create_pending(outcome, || {
            use std::io::Write;
            let mut marker = fs::File::create_new(&pending).map_err(|e| e.to_string())?;
            marker
                .write_all(identity.as_bytes())
                .and_then(|()| marker.sync_all())
                .map_err(|e| e.to_string())
        })?;
        let retry = super::pending_retry(
            fs::symlink_metadata(&pending)
                .map(|m| m.is_file())
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
            || Ok(fs::read(&pending).map_err(|e| e.to_string())? == identity.as_bytes()),
        )?;
        let (preparation, reference) = super::preparation_source(
            req.prepared_resume,
            req.resume_check.as_ref(),
            req.fresh_prepare.as_ref(),
            &base,
            &base_ref,
        );
        let prepared = if let Some(command) = preparation {
            let prepared = command
                .preparation(r, main, &path, "prepare", &base, reference)?
                .ok_or("host declined an active preparation")?;
            check_pins(&path, &expected)?;
            report["prepared"] = prepared;
            Ok(())
        } else {
            crate::verified_lifecycle::recover_entries(
                &mut *r,
                policy.preparation.len(),
                |runner, i| {
                    let cmd = &policy.preparation[i];
                    super::prepare_step(retry, cmd.on_resume, || {
                        cmd.execute(runner, &path, main, &req.branch)
                    })?;
                    Ok(runner)
                },
            )
        };
        super::complete_preparation(prepared, retry, || {
            fs::remove_file(pending).map_err(|e| e.to_string())
        })?;
        if let Some(lease) = &held {
            lease.stable()?;
        }
        let key = format!("branch.{}.{}", req.branch, policy.stale_config_key);
        if config_value(r, main, &key)?.as_deref() == Some(&current.head) {
            r.git(main, &["config", "--local", "--unset-all", &key])?;
        }
        if outcome == "reused" {
            policy.attribute(&path, &source_common, &branch_ref, false, report);
        }
        if req.fresh_prepare.is_some() {
            let end = r.checkout_identity(&path)?;
            if !super::prepared_identity(
                end.branch == branch_ref,
                end.head == base,
                end.metadata == current.metadata,
                end.common == current.common,
                end.top == current.top,
            ) {
                return Err("prepared checkout identity changed".into());
            }
            super::release_reservation(
                || {
                    maintenance
                        .as_ref()
                        .ok_or("missing coordinator lease")?
                        .stable()
                },
                || initialization.stable(),
                || {
                    if let Some(record) = &claim {
                        record.attachment(&end.top, &end.metadata, &end.branch, &end.head)?;
                    }
                    Ok(())
                },
                || fs::remove_file(reservation).map_err(|e| e.to_string()),
            )?;
            report["allocation"] = json!(if claim.is_some() {
                "claimed"
            } else {
                "succeeded"
            });
        } else {
            report["allocation"] = json!(outcome);
        }
        if ordinary {
            report["default_branch_sync"] = r.sync_default_branch(main, fetched_branch, &base);
        }
        Ok(())
    }

    // verus-boundary 5e839ce60614f6e193a8a9737a5ea6b9c0780e5f2db903aa47f4d6e719ee4a8a Forward the ordinary target as both measured and displayed path to record_disk_for_target.
    pub fn record_disk(
        root: &Path,
        target: &Path,
        minimum: u8,
        allow: bool,
        report: &mut Value,
    ) -> Result<(), String> {
        record_disk_for_target(root, (target, target), minimum, allow, report)
    }

    // verus-boundary 9f9ea84493baa93ef74b53380b207de88863dada91a3769c36ffa5e50a793362 Supply root and target disk observations to disk_events and store the completed JSON pair.
    pub fn record_disk_for_target(
        root: &Path,
        target: (&Path, &Path),
        minimum: u8,
        allow: bool,
        report: &mut Value,
    ) -> Result<(), String> {
        let events = crate::verified_lifecycle::disk_events(allow, |second| {
            let (path, label) = crate::verified_lifecycle::disk_subject(second, root, target);
            let (_, mut sample) =
                sample_disk(path, minimum, true).map_err(|(_, message)| message)?;
            sample["event"] = json!("worktree_disk");
            sample["path"] = json!(label);
            Ok(sample)
        })?;
        if let Some(events) = events {
            report["disk"] = json!(events);
        }
        Ok(())
    }

    // verus-boundary 0e56074e9f295a3b10ca105c2a887acd3a3f029299f3d989e0b8888ec4704fa6 Supply the requested path and disk result to contributor_refusal and publish the native report field.
    fn refuse_contributor(
        req: &Request,
        policy: &Policy,
        report: &mut Value,
        reason: String,
    ) -> Result<(), String> {
        report["contributor_started"] = json!(true);
        let requested = req.root.join(req.requested_path);
        let recorded = record_disk_for_target(
            &req.root,
            (&requested, Path::new(req.requested_path)),
            policy.minimum_available_percent as u8,
            req.allow_low_disk,
            report,
        );
        crate::verified_lifecycle::contributor_refusal(recorded, reason, |r| {
            report["contributor_refusal"] = json!(r)
        })
    }

    // verus-boundary b062c4df72b9dcef1e410863fee1372dddeb6b7cafe4fa34dc0769005002b8f3 Feed Git config exit and stderr to local_setting. Trim native stdout only on success.
    pub(crate) fn config_value(
        r: &mut Runner,
        root: &Path,
        key: &str,
    ) -> Result<Option<String>, String> {
        let cmd = r.command(root, &["config", "--local", "--get", key])?;
        super::local_setting(cmd.exit_code, cmd.stderr, || cmd.stdout.trim().to_owned())
    }

    // verus-boundary 8465254bfaf7676092f4a68575bb52cce02d812edc8bacca0b743de1ccd9a14d Use recover_entries over the ordered pin map. Resolve each path and compare file bytes with the requested blob.
    fn check_pins(path: &Path, expected: &BTreeMap<String, Vec<u8>>) -> Result<(), String> {
        crate::verified_lifecycle::recover_entries(
            expected.iter(),
            expected.len(),
            |mut pins, _| {
                let (name, bytes) = pins.next().ok_or("missing pin")?;
                let file = no_symlink_parents(path, name)?;
                if fs::read(file).map_err(|e| e.to_string())? != *bytes {
                    return Err(format!("incompatible pin {name}"));
                }
                Ok(pins)
            },
        )
    }

    // verus-boundary 2a3325fcbfa6d55aff2e22c6c5b7d7639603fd93a7913fd481e884a68db26c5d Parse the native Git HEAD committer timestamp as unsigned decimal seconds.
    pub fn head_timestamp(r: &mut Runner, path: &Path) -> Result<u64, String> {
        r.text(path, &["show", "-s", "--format=%ct", "HEAD"])?
            .trim()
            .parse::<u64>()
            .map_err(|e| e.to_string())
    }

    enum Inspection {
        Eligible(CheckoutIdentity, bool, bool),
        IncompatibleBase,
    }

    // verus-boundary 5d963265716bfa2a3ac2d978afd4f6a3f227457aff88cb86d8277d3a830abe6d Apply registered_candidate, registered_identity, recover_entries, may_reassign, allocatable_head and registered_ancestry to Git and physical checkout observations.
    fn inspect(
        r: &mut Runner,
        main: &Path,
        common: &Path,
        row: &Row,
        branch_ref: &str,
        base: &str,
        pins: &BTreeMap<String, Vec<u8>>,
        policy: &Policy,
        now: u64,
        new_pool: bool,
        reserved: Option<&Claim>,
        selected_registration: bool,
    ) -> Result<Inspection, String> {
        let path = Path::new(&row["worktree"]);
        let branch = row
            .get("branch")
            .and_then(|b| b.strip_prefix("refs/heads/"))
            .ok_or(if new_pool {
                "detached_head"
            } else {
                "detached candidate"
            })?;
        if !super::registered_candidate(
            row.contains_key("locked"),
            row.contains_key("prunable"),
            || Ok(path.canonicalize().map_err(|e| e.to_string())? == path),
        )? {
            return Err("locked, prunable or linked candidate".into());
        }
        let id = r.checkout_identity(path)?;
        let same_common = id.common.canonicalize().map_err(|e| e.to_string())? == common;
        if !super::registered_identity(
            same_common,
            same_common && id.top.canonicalize().map_err(|e| e.to_string())? == path,
            Some(&id.head) == row.get("HEAD"),
            Some(&id.branch) == row.get("branch"),
        ) {
            return Err("registered worktree identity differs".into());
        }
        let operations = [
            "MERGE_HEAD",
            "CHERRY_PICK_HEAD",
            "REVERT_HEAD",
            "rebase-merge",
            "rebase-apply",
            "BISECT_START",
            "sequencer",
            "index.lock",
        ];
        crate::verified_lifecycle::recover_entries((), operations.len(), |(), i| {
            let name = operations[i];
            if id
                .metadata
                .join(name)
                .try_exists()
                .map_err(|e| e.to_string())?
            {
                return Err("worktree has an active Git operation".into());
            }
            Ok::<(), String>(())
        })?;
        let same = id.branch == branch_ref;
        if let Some(claim) = reserved {
            if claim.attachment(path, &id.metadata, &id.branch, &id.head)?
                == pool_claim::Attachment::Target
            {
                check_pins(path, pins)?;
                return Ok(Inspection::Eligible(id, true, false));
            }
        }
        let timestamp = head_timestamp(r, path)?;
        super::may_reassign(same, || {
            id.metadata
                .join("chrono-worktree-allocation-pending")
                .try_exists()
                .map_err(|e| e.to_string())
        })?;
        let stale = config_value(
            r,
            main,
            &format!("branch.{branch}.{}", policy.stale_config_key),
        )?
        .as_deref()
            == Some(&id.head);
        let age = now.saturating_sub(timestamp);
        if !super::allocatable_head(
            same,
            stale,
            age,
            policy.reuse_after_seconds,
            policy.maximum_age_seconds,
        ) {
            return Err(if new_pool && age <= policy.reuse_after_seconds {
                "head_recent".into()
            } else {
                "HEAD is outside its permitted reuse window".into()
            });
        }
        check_pins(path, pins).map_err(|reason| {
            if new_pool {
                if let Some(pin) = reason.strip_prefix("incompatible pin ") {
                    return format!("incompatible_pin:{pin}");
                }
            }
            reason
        })?;
        if same {
            let ancestry = r.command(path, &["merge-base", "--is-ancestor", base, "HEAD"])?;
            match super::registered_ancestry(selected_registration, ancestry.exit_code) {
                Ok(true) => {}
                Ok(false) => return Ok(Inspection::IncompatibleBase),
                Err(true) => return Err("existing lane has an incompatible base".into()),
                Err(false) => {
                    return Err(format!(
                        "cannot determine registered checkout ancestry: {}",
                        ancestry.stderr
                    ));
                }
            }
        } else if !r
            .git(
                path,
                &["status", "--porcelain=v1", "--untracked-files=normal"],
            )?
            .is_empty()
        {
            return Err(if new_pool {
                format!("reuse_requires_clean_tree:{}", path.display())
            } else {
                "reassignment requires a clean checkout".into()
            });
        }
        Ok(Inspection::Eligible(id, same, stale))
    }

    impl Command {
        // verus-boundary 9ae7ccab0ad8a6679aca7bc6850337cfe885745b558586b3cf95f5e9794ee511 Use preparation_result to separate refusal, incomplete observations and process failure before decoding the native JSON object.
        fn preparation(
            &self,
            r: &Runner,
            main: &Path,
            path: &Path,
            phase: &str,
            base: &str,
            reference: &str,
        ) -> Result<Option<Value>, String> {
            let mut args = self.args.clone();
            for value in [
                phase,
                main.to_str().ok_or("non-UTF8 donor")?,
                path.to_str().ok_or("non-UTF8 destination")?,
                base,
                reference,
            ] {
                args.push(value.to_owned());
            }
            let spec = CommandSpec {
                program: self.program.clone(),
                args,
                env: r.environment.clone(),
                timeout_seconds: self.timeout_seconds,
                output_limit_bytes: r.config.output_limit_bytes,
            };
            let result = process::observed(main, &spec, &[], None, spec.output_limit_bytes, None)?;
            match super::preparation_result(
                result.failure.is_some(),
                result.exit_code,
                result.stdout_complete,
            ) {
                Ok(false) => return Ok(None),
                Ok(true) => {}
                Err(()) => {
                    return Err(format!(
                        "host {phase} failed ({}): {}",
                        result.exit_code, result.stderr
                    ));
                }
            }
            let fields: Value = serde_json::from_slice(&result.stdout_bytes)
                .map_err(|e| format!("invalid host {phase} result: {e}"))?;
            if !fields.is_object() {
                return Err(format!("host {phase} did not return an object"));
            }
            Ok(Some(fields))
        }
        // verus-boundary 9d181051c6d10717eecb558d4e4a6fea90b884651c8b7548d478364a97f469ab Bind enabled_file to native metadata and argument to OS strings. Check observed command status with executed.
        fn execute(
            &self,
            r: &Runner,
            target: &Path,
            source: &Path,
            branch: &str,
        ) -> Result<(), String> {
            if let Some(relative) = &self.when_file {
                let path = no_symlink_parents(target, relative)?;
                let meta = fs::symlink_metadata(path)
                    .map(|m| m.is_file())
                    .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
                match super::enabled_file(meta) {
                    Ok(true) => {}
                    Ok(false) => return Ok(()),
                    Err(None) => {
                        return Err(format!("preparation condition is not a file: {relative}"));
                    }
                    Err(Some(e)) => return Err(e),
                }
            }
            let args = self
                .args
                .iter()
                .map(|arg| {
                    super::argument(
                        arg,
                        source.as_os_str(),
                        target.as_os_str(),
                        OsStr::new(branch),
                        OsStr::new(arg),
                    )
                    .to_str()
                    .map(str::to_owned)
                    .ok_or("non-UTF8 preparation argument")
                })
                .collect::<Result<Vec<_>, _>>()?;
            let spec = CommandSpec {
                program: self.program.clone(),
                args,
                env: r.environment.clone(),
                timeout_seconds: self.timeout_seconds,
                output_limit_bytes: r.config.output_limit_bytes,
            };
            let result =
                process::observed(target, &spec, &[], None, spec.output_limit_bytes, None)?;
            if !super::executed(result.exit_code, result.failure.is_some()) {
                return Err(format!(
                    "host preparation {} failed: {} {}",
                    self.program, result.exit_code, result.stderr
                ));
            }
            Ok(())
        }
    }
}
