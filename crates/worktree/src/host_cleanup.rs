//! Clean removal of attached, registered contributor checkouts.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "host_legacy_round.rs"]
mod host_legacy_round;
#[cfg(verus_keep_ghost)]
pub use host_legacy_round::preview_lanes_expired;
#[cfg(not(verus_keep_ghost))]
pub use native::preview_lanes_expired;

#[cfg(verus_keep_ghost)]
#[path = "host_manifest.rs"]
mod manifest;
#[cfg(verus_keep_ghost)]
pub use manifest::manifest_eligible;
#[cfg(not(verus_keep_ghost))]
pub use native::manifest_eligible;

verus! {
pub fn host_argument(args:&[String]) -> (out:Result<&str,String>)
    ensures if args.len()==2 && args@[0]@ == "--host-root"@ {
        out.is_ok() && out->Ok_0@ == args@[1]@
    } else { out.is_err() && out->Err_0@ == "expected --host-root ROOT"@ },
{
    if args.len()==2 && args[0].as_str()=="--host-root" { Ok(args[1].as_str()) }
    else { Err("expected --host-root ROOT".to_string()) }
}

pub fn allocation_queue<P,T,F>(enrolled:bool, allocation:Option<P>, resolve:F)
    -> (out:Result<T,String>)
    where F:FnOnce(P) -> Result<T,String>,
    requires !enrolled && allocation.is_some() ==> resolve.requires((allocation.unwrap(),)),
    ensures if enrolled { out.is_err() && out->Err_0@ == "cleanup is assigned to the enrolled worktree owner"@ }
    else { match allocation {
        None => out.is_err() && out->Err_0@ == "host allocation policy is missing"@,
        Some(p) => resolve.ensures((p,),out),
    }},
{
    if enrolled { return Err("cleanup is assigned to the enrolled worktree owner".to_string()); }
    match allocation {
        Some(p) => resolve(p),
        None => Err("host allocation policy is missing".to_string()),
    }
}

pub fn request_id(bytes:[u8;16]) -> (out:[u8;16])
    ensures out@[6] == (bytes@[6] & 0x0fu8) | 0x40u8,
        out@[8] == (bytes@[8] & 0x3fu8) | 0x80u8,
        forall|i:int| 0<=i<16 && i!=6 && i!=8 ==> #[trigger] out@[i] == bytes@[i],
{
    let mut id=bytes;
    id[6]=(id[6] & 0x0f) | 0x40;
    id[8]=(id[8] & 0x3f) | 0x80;
    id
}

pub fn submit_request<F>(id:[u8;16], installed:bool, create:F) -> (out:Result<bool,String>)
    where F:FnOnce([u8;16]) -> Result<(),String>,
    requires create.requires((id,)),
    ensures match out {
        Ok(b) => b == installed && create.ensures((id,),Ok(())),
        Err(e) => create.ensures((id,),Err(e)),
    },
{
    create(id)?;
    Ok(installed)
}


pub open spec fn event_digit(b:u8) -> bool {
    48<=b<=57 || 65<=b<=70 || 97<=b<=102
}

pub fn event_name(name:&[u8]) -> (ok:bool)
    ensures ok == (name.len()==32 &&
        forall|i:int| 0<=i<32 ==> event_digit(#[trigger] name@[i])),
{
    if name.len()!=32 { return false; }
    let mut i=0usize;
    while i<32
        invariant name.len()==32, i<=32, forall|j:int| 0<=j<i ==> event_digit(#[trigger] name@[j]),
        decreases 32-i,
    {
        let b=name[i];
        if !((b>=48 && b<=57) || (b>=65 && b<=70) || (b>=97 && b<=102)) {
            assert(!event_digit(name@[i as int]));
            return false;
        }
        i+=1;
    }
    true
}

pub fn event_candidate(file:bool, bytes:u64, links:u64) -> (ok:bool)
    ensures ok == (file && bytes==0 && links==1),
{
    file && bytes==0 && links==1
}

pub fn event_identity(dev:u64, ino:u64, observed_dev:u64, observed_ino:u64, file:bool, bytes:u64)
    -> (out:Result<(),String>)
    ensures if dev==observed_dev && ino==observed_ino && file && bytes==0 {
        out == Ok(())
    } else { out.is_err() && out->Err_0@ == "queued event identity changed"@ },
{
    if dev!=observed_dev || ino!=observed_ino || !file || bytes!=0 {
        return Err("queued event identity changed".to_string());
    }
    Ok(())
}

#[verifier::prophetic]
pub open spec fn visited_event<T,F:Fn(&T)->Result<(),String>>(visit:F, entry:&T) -> bool {
    exists|r:Result<(),String>| #[trigger] visit.ensures((entry,),r) && r.is_ok()
}

pub fn event_pass<T,F:Fn(&T) -> Result<(),String>>(entries:&[T],visit:F)
    -> (out:Result<(),String>)
    requires forall|t:T| visit.requires((&t,)),
    ensures if out.is_ok() {
        forall|j:usize| j<entries.len() ==> visited_event(visit,&entries@[j as int])
    } else {
        exists|i:usize| i<entries.len() && #[trigger] visit.ensures((&entries@[i as int],),out) &&
            forall|j:usize| j<i ==> visited_event(visit,&entries@[j as int])
    },
{
    let mut i=0usize;
    while i<entries.len()
        invariant i<=entries.len(), forall|t:T| visit.requires((&t,)),
            forall|j:usize| j<i ==> visited_event(visit,&entries@[j as int]),
        decreases entries.len()-i,
    {
        let r=visit(&entries[i]);
        assert(visit.ensures((&entries@[i as int],),r));
        if r.is_err() { return r; }
        assert(visited_event(visit,&entries@[i as int]));
        i+=1;
    }
    Ok(())
}

/// Publish the zero acknowledgement first. Revalidate the entire snapshot
/// before unlinking its first entry. Never acknowledge a partial pass.
pub fn finish_events<P,V,D>(success:bool,count:usize,publish:P,verify:V,delete:D)
    -> (out:Result<usize,String>)
    where P:Fn(usize)->Result<(),String>, V:FnOnce()->Result<(),String>, D:FnOnce()->Result<(),String>,
    requires publish.requires((0usize,)), publish.requires((count,)),
        verify.requires(()),delete.requires(()),
    ensures
        (out.is_err() && publish.ensures((0usize,),Err(out->Err_0))) ||
        (publish.ensures((0usize,),Ok(())) &&
            if !success || count==0 { out==Ok(0usize) } else {
                (out.is_err() && verify.ensures((),Err(out->Err_0))) ||
                (verify.ensures((),Ok(())) && (
                    (out.is_err() && delete.ensures((),Err(out->Err_0))) ||
                    (delete.ensures((),Ok(())) && match out {
                        Ok(n) => n==count && publish.ensures((count,),Ok(())),
                        Err(e) => publish.ensures((count,),Err(e)),
                    })
                ))
            }),
{
    publish(0)?;
    if !success || count==0 { return Ok(0); }
    verify()?;
    delete()?;
    publish(count)?;
    Ok(count)
}

pub fn status_record<T,D>(read:Result<Vec<u8>,(bool,String)>, absent:T, decode:D) -> (out:Result<T,String>)
    where D:FnOnce(&Vec<u8>)->Result<T,String>,
    requires read.is_ok() ==> decode.requires((&read->Ok_0,)),
    ensures match read {
        Err((true,_)) => out==Ok(absent),
        Err((false,e)) => out==Err(e),
        Ok(bytes) => decode.ensures((&bytes,),out),
    },
{
    match read {
        Err((true,_)) => Ok(absent),
        Err((false,e)) => Err(e),
        Ok(bytes) => decode(&bytes),
    }
}

pub fn pending_events<I,F>(read:Result<I,(bool,bool,String)>,count:F) -> (out:Result<usize,String>)
    where F:FnOnce(I)->Result<usize,String>,
    requires read.is_ok() ==> count.requires((read->Ok_0,)),
    ensures match read {
        Err((missing,not_directory,e)) => out == if missing || not_directory { Ok(0usize) } else { Err(e) },
        Ok(entries) => count.ensures((entries,),out),
    },
{
    match read {
        Err((missing,not_directory,e)) => if missing || not_directory { Ok(0) } else { Err(e) },
        Ok(entries) => count(entries),
    }
}


pub fn nested_path(same:bool, below:bool) -> (nested:bool)
    ensures nested == (below && !same),
{ !same && below }

pub fn linked_path(caller:bool, primary:bool) -> (linked:bool)
    ensures linked == (!caller && !primary),
{ !caller && !primary }

pub fn exact_destination(absolute:bool,caller:bool,primary:bool) -> (out:Result<(),String>)
    ensures if absolute && !caller && !primary { out==Ok(()) }
        else { out.is_err() && out->Err_0@ == "expected an absolute path to a different linked checkout"@ },
{
    if !absolute || !linked_path(caller,primary) {
        return Err("expected an absolute path to a different linked checkout".to_string());
    }
    Ok(())
}

pub fn exact_registration<T>(first:Option<T>,duplicate:bool,prunable:bool,locked:bool,
    head:Option<&str>,expected:&str) -> (out:Result<T,String>)
    ensures if first.is_none() { out.is_err() && out->Err_0@ == "requested path is not registered"@ }
        else if duplicate || prunable || locked { out.is_err() && out->Err_0@ == "expected one live unlocked registration"@ }
        else if head.is_none() || head.unwrap()@ != expected@ {
            out.is_err() && out->Err_0@ == "checkout no longer matches the confirmed HEAD"@
        } else { out==Ok(first.unwrap()) },
{
    let row=match first { Some(item)=>item, None=>return Err("requested path is not registered".to_string()) };
    if duplicate || prunable || locked {
        return Err("expected one live unlocked registration".to_string());
    }
    if !matches!(head,Some(id) if id==expected) {
        return Err("checkout no longer matches the confirmed HEAD".to_string());
    }
    Ok(row)
}

/// Keep at most the first hit and stop on ambiguity.
pub fn exact_hits<T,F:Fn(&T)->bool>(rows:&[T],matches:F) -> (out:(Option<&T>,bool))
    requires forall|row:T| matches.requires((&row,)),
    ensures match out {
        (None,duplicate) => !duplicate &&
            forall|i:usize| i<rows.len() ==> matches.ensures((&rows@[i as int],),false),
        (Some(row),duplicate) => exists|i:usize| i<rows.len() && row==&rows@[i as int] &&
            #[trigger] matches.ensures((&rows@[i as int],),true) &&
            (forall|j:usize| j<i ==> matches.ensures((&rows@[j as int],),false)) &&
            (if duplicate { exists|j:usize| i<j<rows.len() && matches.ensures((&rows@[j as int],),true) }
             else { forall|j:usize| i<j<rows.len() ==> matches.ensures((&rows@[j as int],),false) }),
    },
{
    let mut i=0usize;
    let mut first=None;
    while i<rows.len()
        invariant i<=rows.len(), forall|row:T| matches.requires((&row,)),
            match first {
                None=>forall|j:usize| j<i ==> matches.ensures((&rows@[j as int],),false),
                Some(k)=>k<i && matches.ensures((&rows@[k as int],),true) &&
                    forall|j:usize| j<i && j!=k ==> matches.ensures((&rows@[j as int],),false),
            },
        decreases rows.len()-i,
    {
        if matches(&rows[i]) {
            match first {
                Some(k)=>return (Some(&rows[k]),true),
                None=>first=Some(i),
            }
        }
        i+=1;
    }
    match first { None=>(None,false), Some(k)=>(Some(&rows[k]),false) }
}

pub fn name_outcome(count:usize, primary:bool, caller:bool) -> (out:(u8,&'static str,&'static str))
    ensures if count==0 {
        out.0==65 && out.1@=="not_found"@ && out.2@=="no registered worktree has this directory name"@
    } else if count>1 {
        out.0==66 && out.1@=="ambiguous"@ && out.2@=="matches multiple registered paths: "@
    } else if primary || caller {
        out.0==67 && out.1@=="main_or_invoking_worktree"@ &&
            out.2@==if primary { "the main checkout cannot be removed"@ } else { "the invoking checkout cannot be removed"@ }
    } else { out.0==0 && out.1@=="batch_refused"@ && out.2@=="another name in the batch was refused"@ },
{
    if count==0 { return (65,"not_found","no registered worktree has this directory name"); }
    if count!=1 { return (66,"ambiguous","matches multiple registered paths: "); }
    if primary { return (67,"main_or_invoking_worktree","the main checkout cannot be removed"); }
    if caller { return (67,"main_or_invoking_worktree","the invoking checkout cannot be removed"); }
    (0,"batch_refused","another name in the batch was refused")
}

#[verifier::prophetic]
pub open spec fn named_observation<T,U,F:Fn(usize)->(Result<T,u8>,U)>(resolve:F,j:usize,item:U) -> bool {
    exists|r:Result<T,u8>| #[trigger] resolve.ensures((j,),(r,item))
}

#[verifier::prophetic]
pub open spec fn named_target<T,U,F:Fn(usize)->(Result<T,u8>,U)>(resolve:F,j:usize,item:U) -> bool {
    exists|t:T| #[trigger] resolve.ensures((j,),(Ok(t),item))
}

#[verifier::prophetic]
pub open spec fn first_refusal<T,U,F:Fn(usize)->(Result<T,u8>,U)>(resolve:F,items:Seq<U>,code:u8) -> bool {
    exists|k:usize| k<items.len() && #[trigger] resolve.ensures((k,),(Err(code),items[k as int])) &&
        forall|j:usize| j<k ==> named_target(resolve,j,items[j as int])
}

/// Keep diagnostics for every name. A single rejection suppresses all targets.
pub fn name_batch<T,U,F:Fn(usize)->(Result<T,u8>,U)>(count:usize,resolve:F)
    -> (out:(Result<Vec<T>,u8>,Vec<U>))
    requires forall|i:usize| i<count ==> resolve.requires((i,)),
    ensures out.1.len()==count,
        forall|j:usize| j<count ==> named_observation(resolve,j,out.1@[j as int]),
        match out.0 {
            Ok(rows)=>count>0 && rows.len()==count && forall|j:usize| j<count ==>
                resolve.ensures((j,),(Ok(rows@[j as int]),out.1@[j as int])),
            Err(code)=>if count==0 { code==64 } else { first_refusal(resolve,out.1@,code) },
        },
{
    let mut i=0usize;
    let mut rows=Vec::new();
    let mut items=Vec::new();
    let mut first=None;
    while i<count
        invariant i<=count, items.len()==i, forall|j:usize| j<count ==> resolve.requires((j,)),
            forall|j:usize| j<i ==> named_observation(resolve,j,items@[j as int]),
            rows.len()<=i,
            forall|j:usize| j<rows.len() ==> resolve.ensures((j,),(Ok(rows@[j as int]),items@[j as int])),
            match first {
                None=>rows.len()==i,
                Some(code)=>rows.len()<i && resolve.ensures((rows.len(),),(Err(code),items@[rows.len() as int])),
            },
        decreases count-i,
    {
        let (r,item)=resolve(i);
        items.push(item);
        assert(resolve.ensures((i,),(r,items@[i as int])));
        assert(named_observation(resolve,i,items@[i as int]));
        match (first,r) {
            (None,Ok(row))=>rows.push(row),
            (None,Err(code))=>first=Some(code),
            (Some(prior),Err(code)) if prior!=0=>first=Some(host_name_batch_exit(prior,code)),
            _=>(),
        }
        i+=1;
    }
    if count==0 { return (Err(64),items); }
    match first {
        None=>return (Ok(rows),items),
        Some(code)=>{
            assert forall|j:usize| j<rows.len() implies named_target(resolve,j,items@[j as int]) by {
                assert(resolve.ensures((j,),(Ok(rows@[j as int]),items@[j as int])));
            }
            assert(rows.len()<count && resolve.ensures((rows.len(),),(Err(code),items@[rows.len() as int])));
            assert(first_refusal(resolve,items@,code));
            return (Err(code),items);
        }
    }
}

pub fn attached_branch(branch:&str, detached:bool, present:bool) -> (out:bool)
    ensures out == (branch@=="HEAD"@ && detached && !present),
{ branch=="HEAD" && detached && !present }

pub fn registered_checkout<F>(top:bool,common:F,head:bool,detached:bool,local:bool,branch:bool)
    -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires top ==> common.requires(()),
    ensures match out {
        Ok(()) => top && common.ensures((),Ok(true)) && head && (detached || (local && branch)),
        Err(e) => (top && common.ensures((),Err(e))) ||
            (e@=="worktree identity differs from registration"@ &&
                (!top || common.ensures((),Ok(false)) ||
                (common.ensures((),Ok(true)) && (!head || (!detached && (!local || !branch)))))),
    },
{
    if !top || !common()? || !head || (!detached && (!local || !branch)) {
        return Err("worktree identity differs from registration".to_string());
    }
    Ok(())
}

pub fn registration_pointer<F>(regular:bool,read:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires regular ==> read.requires(()),
    ensures if !regular { out.is_err() && out->Err_0@ == "linked checkout needs its physical registration pointer"@ }
        else { match out {
            Ok(()) => read.ensures((),Ok(true)),
            Err(e) => read.ensures((),Err(e)) ||
                (read.ensures((),Ok(false)) && e@ == "checkout registration backlink changed"@),
        }},
{
    if !regular { return Err("linked checkout needs its physical registration pointer".to_string()); }
    if !read()? { return Err("checkout registration backlink changed".to_string()); }
    Ok(())
}

pub fn pending_marker<T>(observation:Result<T,(bool,String)>) -> (out:Result<Option<T>,String>)
    ensures match observation {
        Ok(t)=>out==Ok(Some(t)), Err((true,_))=>out==Ok(None), Err((false,e))=>out==Err(e),
    },
{
    match observation {
        Ok(t)=>Ok(Some(t)), Err((true,_))=>Ok(None), Err((false,e))=>Err(e),
    }
}

pub fn release_marker<'a>(branch:Option<&'a str>,local:bool,named:bool,regular:bool,correct_length:bool)
    -> (out:Option<&'a str>)
    ensures out == if local && named && regular && correct_length { branch } else { None },
{
    if !local || !named || !regular || !correct_length { return None; }
    branch
}

pub fn saved_base<'a>(base:Option<&'a str>, head:&str, valid:bool) -> (out:Option<&'a str>)
    ensures out == match base { Some(b) if b@ != head@ && valid => Some(b), _ => None },
{
    match base { Some(b) if b != head && valid => Some(b), _ => None }
}

pub fn saved_ancestry<F>(saved:Option<&str>,head:&str,command:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<(i32,String),String>,
    requires command.requires(()),
    ensures if saved.is_none() || saved.unwrap()@ != head@ { out == Ok(false) }
        else { (out.is_err() && command.ensures((),Err(out->Err_0))) ||
            (exists|code:i32,message:String| #[trigger] command.ensures((),Ok((code,message))) &&
                if code==0 { out==Ok(true) } else if code==1 { out==Ok(false) }
                else { out.is_err() && out->Err_0@ == "cannot verify saved allocation ancestry: "@ + message@ }) },
{
    if !matches!(saved, Some(s) if s==head) { return Ok(false); }
    let (code,message)=command()?;
    if code==0 { return Ok(true); }
    if code==1 { return Ok(false); }
    let mut error="cannot verify saved allocation ancestry: ".to_string();
    error.push_str(message.as_str());
    Err(error)
}

pub fn physical_primary<T>(primary:Option<T>) -> (out:Result<T,String>)
    ensures match primary {
        None => out.is_err() && out->Err_0@=="empty worktree inventory"@,
        Some(root) => out==Ok(root),
    },
{
    match primary { Some(root)=>Ok(root), None=>Err("empty worktree inventory".to_string()) }
}

pub fn bare_directories<T,F>(common:bool,metadata:bool,resolve:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<(T,bool),String>,
    requires common && metadata ==> resolve.requires(()),
    ensures if !common || !metadata {
        out.is_err() && out->Err_0@=="bare primary Git directories must be absolute"@
    } else { match out {
        Ok(path)=>resolve.ensures((),Ok((path,true))),
        Err(e)=>resolve.ensures((),Err(e)) || (e@=="bare primary Git directory differs from its common directory"@ &&
            exists|t:T| #[trigger] resolve.ensures((),Ok((t,false)))),
    }},
{
    if !common || !metadata {
        return Err("bare primary Git directories must be absolute".to_string());
    }
    let (path,matches)=resolve()?;
    if !matches { return Err("bare primary Git directory differs from its common directory".to_string()); }
    Ok(path)
}


#[derive(Clone,Copy)]
pub enum Selection<'a> {
    Expired,
    Names(&'a str),
    Exact(&'a str,&'a str),
}

pub fn cleanup_request(args:&[String]) -> (out:Result<(&str,&str,Selection,Option<&str>),String>)
    ensures
        out.is_ok() == (args.len()>=3 && args@[1]@=="--host-root"@ && (
            (args.len()==3 && args@[0]@=="host-maintenance"@) ||
            (args.len()==5 && ((args@[0]@=="remove-named"@ && args@[3]@=="--names"@) ||
                ((args@[0]@=="sweep-expired"@ || args@[0]@=="preview-expired"@) && args@[3]@=="--base"@))) ||
            (args.len()==7 && args@[0]@=="remove-exact"@ && args@[3]@=="--path"@ && args@[5]@=="--expected-head"@))),
        match out {
            Err(e)=>e@=="invalid host cleanup arguments"@,
            Ok((op,root,choice,base)) => op@==args@[0]@ && root@==args@[2]@ &&
                match choice {
                    Selection::Names(n)=>op@=="remove-named"@ && n@==args@[4]@ && base.is_none(),
                    Selection::Exact(p,h)=>op@=="remove-exact"@ && p@==args@[4]@ && h@==args@[6]@ && base.is_none(),
                    Selection::Expired=>base.is_some() && (if op@=="host-maintenance"@ {
                        base.unwrap()@=="HEAD"@
                    } else { (op@=="sweep-expired"@ || op@=="preview-expired"@) && base.unwrap()@==args@[4]@ }),
                },
        },
{
    if args.len()>=3 && args[1].as_str()=="--host-root" {
        let op=args[0].as_str();
        let root=args[2].as_str();
        if args.len()==3 && op=="host-maintenance" {
            return Ok((op,root,Selection::Expired,Some("HEAD")));
        }
        if args.len()==5 {
            if op=="remove-named" && args[3].as_str()=="--names" {
                return Ok((op,root,Selection::Names(args[4].as_str()),None));
            }
            if (op=="sweep-expired" || op=="preview-expired") && args[3].as_str()=="--base" {
                return Ok((op,root,Selection::Expired,Some(args[4].as_str())));
            }
        }
        if args.len()==7 && op=="remove-exact" && args[3].as_str()=="--path" && args[5].as_str()=="--expected-head" {
            return Ok((op,root,Selection::Exact(args[4].as_str(),args[6].as_str()),None));
        }
    }
    Err("invalid host cleanup arguments".to_string())
}

pub fn round_arguments(args:&[String]) -> (out:Result<&str,String>)
    ensures if args.len()==3 && args@[0]@=="host-maintenance"@ && args@[1]@=="--host-root"@ {
        out.is_ok() && out->Ok_0@==args@[2]@
    } else { out.is_err() && out->Err_0@=="expected --host-root ROOT"@ },
{
    if args.len()==3 && args[0].as_str()=="host-maintenance" && args[1].as_str()=="--host-root" {
        Ok(args[2].as_str())
    } else { Err("expected --host-root ROOT".to_string()) }
}

pub fn cleanup_busy(explicit:bool,full:bool) -> (reject:bool)
    ensures reject == (explicit || full),
{ explicit || full }

pub fn cleanup_origin(worker:bool, top:bool, main:bool) -> (out:Result<(),String>)
    ensures if !top { out.is_err() && out->Err_0@=="cleanup checkout or committed policy changed"@ }
        else if worker && !main { out.is_err() && out->Err_0@=="maintenance worker must run from the main checkout"@ }
        else { out==Ok(()) },
{
    if !top { return Err("cleanup checkout or committed policy changed".to_string()); }
    if worker && !main { return Err("maintenance worker must run from the main checkout".to_string()); }
    Ok(())
}

pub fn cleanup_authority<T>(enrolled:bool, allocation:Option<T>) -> (out:Result<T,String>)
    ensures if enrolled { out.is_err() && out->Err_0@=="cleanup is assigned to the enrolled worktree owner"@ }
        else { match allocation {
            None=>out.is_err() && out->Err_0@=="host allocation policy is missing"@,
            Some(policy)=>out==Ok(policy),
        }},
{
    if enrolled { return Err("cleanup is assigned to the enrolled worktree owner".to_string()); }
    match allocation {
        None=>Err("host allocation policy is missing".to_string()),
        Some(policy)=>Ok(policy),
    }
}

pub fn cleanup_outcome(previous:u64, explicit:bool, retained:bool, failed:bool) -> (code:u64)
    ensures code == if failed {74u64} else if explicit && retained && previous<73 {73u64} else {previous},
{
    if failed { 74 } else if explicit && retained && previous<73 { 73 } else { previous }
}

pub fn complete_round<T,L,F>(queue:Option<T>, code:u64, stable:L, finish:F)
    -> (out:Result<Option<usize>,String>)
    where L:FnOnce()->Result<(),String>, F:FnOnce(T,bool)->Result<usize,String>,
    requires queue.is_some() ==> stable.requires(()) && finish.requires((queue.unwrap(),code==0)),
    ensures match queue {
        None=>out==Ok(None),
        Some(q)=>match out {
            Ok(None)=>false,
            Ok(Some(n))=>stable.ensures((),Ok(())) && finish.ensures((q,code==0),Ok(n)),
            Err(e)=>stable.ensures((),Err(e)) ||
                (stable.ensures((),Ok(())) && finish.ensures((q,code==0),Err(e))),
        },
    },
{
    let q=match queue { Some(q)=>q, None=>return Ok(None) };
    stable()?;
    Ok(Some(finish(q,code==0)?))
}


#[verifier::prophetic]
pub open spec fn round_step<S,T,F:Fn(S,usize)->(S,T,bool,bool)>(
    visit:F, explicit:bool, i:usize, before:S, after:S, item:T, start:u64, end:u64) -> bool {
    exists|retained:bool,failed:bool|
        #[trigger] visit.ensures((before,i),(after,item,retained,failed)) &&
        end == if failed { 74u64 } else if explicit && retained && start<73 { 73u64 } else { start }
}

#[verifier::prophetic]
pub open spec fn round_prefix<S,T,F:Fn(S,usize)->(S,T,bool,bool)>(
    visit:F, explicit:bool, initial:S, states:Seq<S>, codes:Seq<u64>, items:Seq<T>, i:usize) -> bool {
    states.len()==i+1 && codes.len()==i+1 && items.len()==i && states[0]==initial && codes[0]==0 &&
    forall|j:usize| j<i ==> #[trigger] round_step(visit,explicit,j,
        states[j as int],states[j as int+1],items[j as int],codes[j as int],codes[j as int+1])
}

pub fn round_items<S,T,F:Fn(S,usize)->(S,T,bool,bool)>(
    initial:S, count:usize, explicit:bool, visit:F) -> (out:(Vec<T>,u64))
    requires forall|s:S,i:usize| i<count ==> visit.requires((s,i)),
    ensures exists|states:Seq<S>, codes:Seq<u64>|
        #[trigger] round_prefix(visit,explicit,initial,states,codes,out.0@,count) &&
            codes[count as int]==out.1,
{
    let mut i=0usize;
    let mut state=initial;
    let mut items=Vec::new();
    let mut code=0u64;
    let ghost mut states=seq![initial];
    let ghost mut codes=seq![0u64];
    while i<count
        invariant i<=count, forall|s:S,j:usize| j<count ==> visit.requires((s,j)),
            round_prefix(visit,explicit,initial,states,codes,items@,i),
            states[i as int]==state, codes[i as int]==code,
        decreases count-i,
    {
        let ghost old_items=items@;
        let (next,item,kept,failed)=visit(state,i);
        let next_code=cleanup_outcome(code,explicit,kept,failed);
        items.push(item);
        proof {
            assert(round_step(visit,explicit,i,state,next,item,code,next_code));
            let prior=states;
            let exits=codes;
            states=states.push(next);
            codes=codes.push(next_code);
            assert forall|j:usize| j<=i implies #[trigger] round_step(visit,explicit,j,
                states[j as int],states[j as int+1],items@[j as int],codes[j as int],codes[j as int+1]) by {
                if j<i { assert(round_step(visit,explicit,j,prior[j as int],prior[j as int+1],
                    old_items[j as int],exits[j as int],exits[j as int+1])); }
            }
        }
        state=next;
        code=next_code;
        i+=1;
    }
    let out=(items,code);
    assert(round_prefix(visit,explicit,initial,states,codes,out.0@,count));
    assert(codes[count as int]==out.1);
    assert(exists|ss:Seq<S>,cc:Seq<u64>| #[trigger] round_prefix(visit,explicit,initial,ss,cc,out.0@,count) &&
        cc[count as int]==out.1);
    out
}

pub fn checkout_path(same:bool,bare:bool) -> (out:Result<(),String>)
    ensures if same { out==Ok(()) } else { out.is_err() && out->Err_0@ ==
        if bare { "maintenance worker must run from the bare primary"@ } else { "checkout path changed"@ } },
{
    if same { return Ok(()); }
    if bare { Err("maintenance worker must run from the bare primary".to_string()) }
    else { Err("checkout path changed".to_string()) }
}

pub fn bare_fields<'a>(fields:&[&'a str]) -> (out:Result<(&'a str,&'a str),String>)
    ensures if fields.len()==3 && fields@[0]@=="true"@ {
        out==Ok((fields@[1],fields@[2]))
    } else { out.is_err() && out->Err_0@=="invalid bare primary Git identity"@ },
{
    if fields.len()==3 && fields[0]=="true" { Ok((fields[1],fields[2])) }
    else { Err("invalid bare primary Git identity".to_string()) }
}

pub fn cleanup_policy<F>(observed:&[u8], expected:&[u8], base:Option<&str>, confirm:F)
    -> (out:Result<(),String>)
    where F:FnOnce(&str)->Result<(),String>,
    requires base.is_some() ==> confirm.requires((base.unwrap(),)),
    ensures if observed@!=expected@ {
        out.is_err() && out->Err_0@=="cleanup checkout or committed policy changed"@
    } else { match base { None => out==Ok(()), Some(b)=>confirm.ensures((b,),out) } },
{
    if !super::facts::equal_bytes(observed,expected) {
        return Err("cleanup checkout or committed policy changed".to_string());
    }
    match base { None=>Ok(()), Some(b)=>confirm(b) }
}

pub fn open_queue<T,F>(worker:bool, open:F) -> (out:Result<Option<T>,String>)
    where F:FnOnce()->Result<T,String>,
    requires worker ==> open.requires(()),
    ensures if worker { match out {
        Ok(Some(q))=>open.ensures((),Ok(q)), Ok(None)=>false, Err(e)=>open.ensures((),Err(e)),
    }} else { out==Ok(None) },
{
    if worker { Ok(Some(open()?)) } else { Ok(None) }
}

pub fn round_result(code:u64) -> (out:Result<(),String>)
    ensures if code==0 { out==Ok(()) }
        else { out.is_err() && out->Err_0@=="one or more requested worktrees retained"@ },
{
    if code!=0 { return Err("one or more requested worktrees retained".to_string()); }
    Ok(())
}

pub fn cleanup_modes(op:&str, selection:Selection, cutoff:u64) -> (out:(bool,bool,bool,u64))
    ensures out.0==(op@=="host-maintenance"@), out.1==!(selection is Expired),
        out.2==(op@=="preview-expired"@), out.3==if op@=="clean-lanes"@ {cutoff} else {0u64},
{
    (op=="host-maintenance", !matches!(selection,Selection::Expired),
        op=="preview-expired", if op=="clean-lanes" {cutoff} else {0})
}

pub fn physical_directory(directory:bool,dev:u64,ino:u64) -> (out:Result<(u64,u64),String>)
    ensures if directory { out==Ok((dev,ino)) }
        else { out.is_err() && out->Err_0@=="expected physical checkout directory"@ },
{
    if !directory { return Err("expected physical checkout directory".to_string()); }
    Ok((dev,ino))
}

pub fn prepare_retained<F>(exists:i32,create:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires exists==1 ==> create.requires(()),
    ensures if exists==0 { out==Ok(()) }
        else if exists==1 { create.ensures((),out) }
        else { out.is_err() && out->Err_0@=="could not inspect retained ref"@ },
{
    match exists {
        0=>Ok(()),
        1=>create(),
        _=>Err("could not inspect retained ref".to_string()),
    }
}

pub fn check_retained<F>(symbolic:i32,expected:&str,resolve:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<String,String>,
    requires symbolic==1 ==> resolve.requires(()),
    ensures if symbolic!=1 { out.is_err() && out->Err_0@=="retention ref identity changed"@ }
        else { (out.is_err() && resolve.ensures((),Err(out->Err_0))) ||
            exists|oid:String| #[trigger] resolve.ensures((),Ok(oid)) &&
                if oid@==expected@ { out==Ok(()) }
                else { out.is_err() && out->Err_0@=="retention ref identity changed"@ } },
{
    if symbolic!=1 || resolve()?.as_str()!=expected {
        return Err("retention ref identity changed".to_string());
    }
    Ok(())
}

/// A retained tree accepts only unique leaves. The native map supplies
/// the component split and the previous entry, if any.
pub fn tree_insert<S,T,D,L>(state:S, split:Option<T>, descend:D, leaf:L)
    -> (out:Result<(),String>)
    where D:FnOnce(S,T)->Result<(),String>, L:FnOnce(S)->bool,
    requires match split { Some(t)=>descend.requires((state,t)), None=>leaf.requires((state,)) },
    ensures match split {
        Some(t)=>descend.ensures((state,t),out),
        None=>match out {
            Ok(())=>leaf.ensures((state,),false),
            Err(e)=>leaf.ensures((state,),true) && e@=="duplicate retained file"@,
        },
    },
{
    if let Some(parts)=split { return descend(state,parts); }
    if leaf(state) { return Err("duplicate retained file".to_string()); }
    Ok(())
}

pub fn stored_tree<T:Copy,F>(exit:i32,stderr:&str,oid:T,validate:F) -> (out:Result<T,String>)
    where F:FnOnce(T)->Result<(),String>,
    requires exit==0 ==> validate.requires((oid,)),
    ensures if exit!=0 { out.is_err() && out->Err_0@=="could not store retained file tree: "@+stderr@ }
        else { match out {
            Ok(id)=>id==oid && validate.ensures((oid,),Ok(())),
            Err(e)=>validate.ensures((oid,),Err(e)),
        }},
{
    if exit!=0 {
        let mut message="could not store retained file tree: ".to_string();
        message.push_str(stderr);
        return Err(message);
    }
    validate(oid)?;
    Ok(oid)
}

pub fn ignored_mode<F>(name:&str,declared:bool,stat:F) -> (out:Result<&'static str,String>)
    where F:FnOnce()->Result<(bool,u32),String>,
    requires declared ==> stat.requires(()),
    ensures if !declared {
        out.is_err() && out->Err_0@=="ignored file requires preservation in the checkout: "@+name@
    } else {
        (out.is_err() && stat.ensures((),Err(out->Err_0))) ||
        exists|regular:bool,mode:u32| #[trigger] stat.ensures((),Ok((regular,mode))) &&
            if !regular { out.is_err() && out->Err_0@=="ignored path needs its original checkout: "@+name@ }
            else { out.is_ok() && out->Ok_0@==if mode & 0o111u32 != 0 { "100755"@ } else { "100644"@ } }
    },
{
    if !declared {
        let mut message="ignored file requires preservation in the checkout: ".to_string();
        message.push_str(name);
        return Err(message);
    }
    let (regular,mode)=stat()?;
    if !regular {
        let mut message="ignored path needs its original checkout: ".to_string();
        message.push_str(name);
        return Err(message);
    }
    if mode & 0o111u32 != 0 { Ok("100755") } else { Ok("100644") }
}

pub fn custody_ready<S,F>(state:S,exists:bool,init:F) -> (out:Result<S,String>)
    where F:FnOnce(S)->Result<S,String>,
    requires !exists ==> init.requires((state,)),
    ensures if exists { out==Ok(state) } else { init.ensures((state,),out) },
{
    if !exists { init(state) } else { Ok(state) }
}

pub fn custody_identity<F>(own:bool,bare:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires own ==> bare.requires(()),
    ensures match out {
        Ok(())=>own && bare.ensures((),Ok(true)),
        Err(e)=>(own && bare.ensures((),Err(e))) ||
            (e@=="ignored custody must be its own bare local repository"@ && (!own || bare.ensures((),Ok(false)))),
    },
{
    if !own || !bare()? { return Err("ignored custody must be its own bare local repository".to_string()); }
    Ok(())
}

pub fn blob_count(paths:usize,ids:usize) -> (out:Result<(),String>)
    ensures if paths==ids { out==Ok(()) } else { out.is_err() && out->Err_0@=="ignored blob count mismatch"@ },
{
    if paths!=ids { return Err("ignored blob count mismatch".to_string()); }
    Ok(())
}

pub fn metadata_copy<F,D>(directory:bool,regular:bool,copy:F,descend:D) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,D:FnOnce()->Result<(),String>,
    requires directory ==> descend.requires(()), !directory && regular ==> copy.requires(()),
    ensures if directory { descend.ensures((),out) } else if regular { copy.ensures((),out) }
        else { out.is_err() && out->Err_0@=="checkout metadata contains a non-regular path"@ },
{
    if directory { return descend(); }
    if regular { return copy(); }
    Err("checkout metadata contains a non-regular path".to_string())
}

pub fn unique_backlink<T>(mut matches:Vec<T>) -> (out:Option<T>)
    ensures out==if matches.len()==1 {Some(matches@[0])} else {None},
{
    if matches.len()==1 { matches.pop() } else { None }
}

/// Distinguish absence from lookup failure and a non-directory replacement.
pub fn recovery_path(observed:Result<bool,(bool,String)>)
    -> (out:Result<Option<bool>,String>)
    ensures out==match observed {
        Ok(true)=>Ok(Some(true)), Ok(false)=>Ok(None),
        Err((true,_))=>Ok(Some(false)), Err((false,e))=>Err(e),
    },
{
    match observed {
        Ok(true)=>Ok(Some(true)), Ok(false)=>Ok(None),
        Err((true,_))=>Ok(Some(false)), Err((false,e))=>Err(e),
    }
}

pub fn intent_matches<R,C>(same:bool,residue:bool,registration:R,checkout:C)
    -> (out:Result<bool,String>)
    where R:FnOnce()->Result<bool,String>,C:FnOnce()->Result<bool,String>,
    requires same ==> registration.requires(()), same && residue ==> checkout.requires(()),
    ensures if !same { out==Ok(false) } else {
        (out.is_err() && registration.ensures((),Err(out->Err_0))) ||
        (out==Ok(false) && registration.ensures((),Ok(false))) ||
        (registration.ensures((),Ok(true)) && if residue { checkout.ensures((),out) } else { out==Ok(true) })
    },
{
    if !same || !registration()? { return Ok(false); }
    if residue { checkout() } else { Ok(true) }
}

pub fn recovery_branch(branch:Option<&str>,local:bool,exit:i32,observed:&str,detached:bool)
    -> (out:Option<bool>)
    ensures out==match branch {
        Some(b)=>if exit==0 && local && observed@==b@ { Some(false) } else { None },
        None=>if exit==1 && detached { Some(true) } else { None },
    },
{
    match branch {
        Some(b) if exit==0 && local && observed==b=>Some(false),
        None if exit==1 && detached=>Some(true),
        _=>None,
    }
}

pub fn verify_ignored_ref(actual:&str,expected:&str) -> (out:Result<(),String>)
    ensures if actual@==expected@ { out==Ok(()) }
        else { out.is_err() && out->Err_0@=="ignored tree retention changed"@ },
{
    if actual!=expected { return Err("ignored tree retention changed".to_string()); }
    Ok(())
}

/// A successful copy alone never authorizes moving the original checkout.
pub fn preserve_residue<C,R,L,H,M>(residue:bool,copy:C,current:R,coordinator:L,holder:H,relocate:M)
    -> (out:Result<(),String>)
    where C:FnOnce()->Result<(),String>, R:FnOnce()->Result<bool,String>,
        L:FnOnce()->Result<(),String>, H:FnOnce()->Result<(),String>, M:FnOnce()->Result<(),String>,
    requires copy.requires(()),current.requires(()),coordinator.requires(()),holder.requires(()),
        residue ==> relocate.requires(()),
    ensures
        (out.is_err() && copy.ensures((),out)) ||
        (copy.ensures((),Ok(())) && (
            (out.is_err() && (current.ensures((),Err(out->Err_0)) ||
                (current.ensures((),Ok(false)) && out->Err_0@=="registration changed during metadata preservation"@))) ||
            (current.ensures((),Ok(true)) && (
                (out.is_err() && coordinator.ensures((),out)) ||
                (coordinator.ensures((),Ok(())) && (
                    (out.is_err() && holder.ensures((),out)) ||
                    (holder.ensures((),Ok(())) && if residue { relocate.ensures((),out) } else { out==Ok(()) })
                ))
            ))
        )),
{
    copy()?;
    if !current()? { return Err("registration changed during metadata preservation".to_string()); }
    coordinator()?;
    holder()?;
    if residue { relocate()?; }
    Ok(())
}

pub fn move_residue<I,M>(missing:bool,identity:I,rename:M) -> (out:Result<(),String>)
    where I:FnOnce()->Result<bool,String>, M:FnOnce()->Result<(),String>,
    requires missing ==> identity.requires(()) && rename.requires(()),
    ensures (!missing && out.is_err() && out->Err_0@=="checkout changed before preservation"@) ||
        (missing && ((out.is_err() && identity.ensures((),Err(out->Err_0))) ||
            (identity.ensures((),Ok(false)) && out.is_err() && out->Err_0@=="checkout changed before preservation"@) ||
            (identity.ensures((),Ok(true)) && rename.ensures((),out)))),
{
    if !missing || !identity()? { return Err("checkout changed before preservation".to_string()); }
    rename()
}

pub fn removal_gate(recovery:bool,eligible:bool,leased:bool,attached:bool,pending:bool)
    -> (out:Result<(),String>)
    ensures if eligible && leased && attached && !pending { out==Ok(()) }
        else { out.is_err() && out->Err_0@==if recovery {
            "checkout or registration changed before unregistering"@
        } else { "pending source, changed lease or changed attachment"@ } },
{
    if host_removal_allowed(eligible,leased,attached,pending) { return Ok(()); }
    if recovery { Err("checkout or registration changed before unregistering".to_string()) }
    else { Err("pending source, changed lease or changed attachment".to_string()) }
}

pub fn confirm_removal<S,I,R>(state:S,recovery:bool,present_path:bool,registered:I,retained:R)
    -> (out:Result<(),String>)
    where I:FnOnce(S)->Result<(S,bool),String>,R:FnOnce(S)->Result<bool,String>,
    requires !present_path ==> registered.requires((state,)), forall|s:S| retained.requires((s,)),
    ensures
        match out {
            Ok(())=>!present_path && exists|s:S| #[trigger] registered.ensures((state,),Ok((s,false))) && retained.ensures((s,),Ok(true)),
            Err(e)=>(!present_path && (registered.ensures((state,),Err(e)) ||
                exists|s:S| #[trigger] registered.ensures((state,),Ok((s,false))) && retained.ensures((s,),Err(e)))) ||
                (e@==(if recovery { "registration recovery could not be confirmed"@ }
                    else { "removal or retained branch could not be confirmed"@ }) &&
                (present_path || (exists|s:S| #[trigger] registered.ensures((state,),Ok((s,true)))) ||
                    (exists|s:S| #[trigger] registered.ensures((state,),Ok((s,false))) && retained.ensures((s,),Ok(false))))),
        },
{
    if !present_path {
        let (next,present)=registered(state)?;
        if !present && retained(next)? { return Ok(()); }
    }
    if recovery { Err("registration recovery could not be confirmed".to_string()) }
    else { Err("removal or retained branch could not be confirmed".to_string()) }
}

pub enum RemovalRoute { Live, Recover, Keep(&'static str) }

pub fn removal_route(registered:bool,nested:bool,locked:bool,prunable:bool,named:bool)
    -> (out:Result<RemovalRoute,String>)
    ensures if !registered || nested { out.is_err() && out->Err_0@=="registration changed or contains a nested checkout"@ }
        else if locked { out==Ok(RemovalRoute::Keep("locked registration")) }
        else if prunable && named { out==Ok(RemovalRoute::Recover) }
        else if prunable { out==Ok(RemovalRoute::Keep("prunable registration requires named recovery")) }
        else { out==Ok(RemovalRoute::Live) },
{
    if !registered || nested { return Err("registration changed or contains a nested checkout".to_string()); }
    if locked { return Ok(RemovalRoute::Keep("locked registration")); }
    if !prunable { return Ok(RemovalRoute::Live); }
    if named { Ok(RemovalRoute::Recover) }
    else { Ok(RemovalRoute::Keep("prunable registration requires named recovery")) }
}

#[verifier::prophetic]
pub open spec fn first_marker<F:Fn(&str)->Result<bool,String>>(names:Seq<&str>,observe:F,result:Result<bool,String>,name:Option<&str>) -> bool {
    exists|k:usize| k<names.len() && (name.is_some() ==> name==Some(names[k as int])) &&
        #[trigger] observe.ensures((names[k as int],),result) &&
        forall|j:usize| j<k ==> observe.ensures((names[j as int],),Ok(false))
}

pub fn unfinished<'a,F:Fn(&str)->Result<bool,String>>(names:&[&'a str],observe:F)
    -> (out:Result<Option<&'a str>,String>)
    requires forall|s:&str| observe.requires((s,)),
    ensures match out {
        Ok(None)=>forall|i:usize| i<names.len() ==> observe.ensures((names@[i as int],),Ok(false)),
        Ok(Some(name))=>first_marker(names@,observe,Ok(true),Some(name)),
        Err(e)=>first_marker(names@,observe,Err(e),None),
    },
{
    let mut i=0usize;
    while i<names.len()
        invariant i<=names.len(),forall|s:&str| observe.requires((s,)),
            forall|j:usize| j<i ==> observe.ensures((names@[j as int],),Ok(false)),
        decreases names.len()-i,
    {
        let observation=observe(names[i]);
        assert(observe.ensures((names@[i as int],),observation));
        match observation {
            Err(e)=>{
                assert(first_marker(names@,observe,Err(e),None));
                return Err(e);
            },
            Ok(true)=>{
                assert(first_marker(names@,observe,Ok(true),Some(names@[i as int])));
                return Ok(Some(names[i]));
            },
            Ok(false)=>(),
        }
        i+=1;
    }
    Ok(None)
}

pub fn age_retention(now:u64,stamp:u64,floor:u64,maximum:u64) -> (reason:Option<&'static str>)
    ensures if floor!=0 && now>stamp+floor && now<=stamp+maximum {
        reason==Some("HEAD age below configured host removal threshold")
    } else if now<=stamp+floor || now<=stamp+maximum { reason==Some("HEAD age below removal threshold") }
    else { reason.is_none() },
{
    let old=clean_lanes_expired(now,stamp,floor);
    let expired=clean_lanes_expired(now,stamp,maximum);
    if floor!=0 && old && !expired { return Some("HEAD age below configured host removal threshold"); }
    if !old || !expired { return Some("HEAD age below removal threshold"); }
    None
}

pub fn removal_age<C,H>(named:bool,clock:C,head:H,floor:u64,maximum:u64)
    -> (out:Result<Option<&'static str>,String>)
    where C:FnOnce()->Result<u64,String>, H:FnOnce()->Result<u64,String>,
    requires clock.requires(()),head.requires(()),
    ensures if named { out==Ok(None) } else { match out {
        Err(e) => clock.ensures((),Err(e)) || (exists|now:u64| #[trigger] clock.ensures((),Ok(now)) && head.ensures((),Err(e))),
        Ok(reason) => exists|now:u64,stamp:u64| clock.ensures((),Ok(now)) && head.ensures((),Ok(stamp)) &&
            (if floor!=0 && now>stamp+floor && now<=stamp+maximum {
                reason==Some("HEAD age below configured host removal threshold")
            } else if now<=stamp+floor || now<=stamp+maximum { reason==Some("HEAD age below removal threshold") }
            else { reason.is_none() }),
    } },
{
    if named { return Ok(None); }
    Ok(age_retention(clock()?,head()?,floor,maximum))
}

pub fn observation_limit(limit:usize) -> (out:Result<usize,String>)
    ensures if 0<limit<=67108864 { out==Ok(limit) }
        else { out.is_err() && out->Err_0@=="invalid Git index observation limit"@ },
{
    if limit==0 || limit>67108864 { return Err("invalid Git index observation limit".to_string()); }
    Ok(limit)
}

pub open spec fn visible_tag(bytes:Seq<u8>,i:int) -> bool {
    i>0 && bytes[i-1]!=0 || bytes[i]==0 || bytes[i]==72
}

/// Empty records are ignored. Only the first byte of each nonempty
/// NUL-delimited index record may classify the entry.
pub fn visible_index(bytes:&[u8]) -> (ok:bool)
    ensures ok==(forall|i:int| 0<=i<bytes.len() ==> visible_tag(bytes@,i)),
{
    let mut i=0usize;
    while i<bytes.len()
        invariant i<=bytes.len(), forall|j:int| 0<=j<i ==> visible_tag(bytes@,j),
        decreases bytes.len()-i,
    {
        if (i==0 || bytes[i-1]==0) && bytes[i]!=0 && bytes[i]!=72 {
            assert(!visible_tag(bytes@,i as int));
            return false;
        }
        i+=1;
    }
    true
}

/// Git supplies the relation for the exact tip and retained HEAD. Only a
/// non-ancestor needs a new ref. Unknown ancestry must stop removal.
#[verifier::prophetic]
pub open spec fn tip_result<'a,S,V,Q,R>(s:S, oid:&'a str, head:&'a str,
    validate:V, query:Q, retain:R, out:Result<S,String>) -> bool
    where V:Fn(&'a str)->Result<(),String>,
          Q:Fn(S,&'a str,&'a str)->Result<(S,i32),String>,
          R:Fn(S,&'a str)->Result<S,String>,
{
    (out.is_err() && validate.ensures((oid,),Err(out->Err_0))) ||
    (validate.ensures((oid,),Ok(())) && if oid@ == head@ { out == Ok(s) } else {
        (out.is_err() && query.ensures((s,oid,head),Err(out->Err_0))) ||
        exists|next:S,code:i32| #[trigger] query.ensures((s,oid,head),Ok((next,code))) &&
            if code == 0 { out == Ok(next) }
            else if code == 1 { retain.ensures((next,oid),out) }
            else { out.is_err() && out->Err_0@ == "could not verify reflog retention"@ }
    })
}

fn preserve_tip<'a,S,V,Q,R>(s:S, oid:&'a str, head:&'a str,
    validate:&V, query:&Q, retain:&R) -> (out:Result<S,String>)
    where V:Fn(&'a str)->Result<(),String>,
          Q:Fn(S,&'a str,&'a str)->Result<(S,i32),String>,
          R:Fn(S,&'a str)->Result<S,String>,
    requires validate.requires((oid,)), query.requires((s,oid,head)),
        forall|t:S| retain.requires((t,oid)),
    ensures tip_result(s,oid,head,*validate,*query,*retain,out),
{
    validate(oid)?;
    if oid == head { return Ok(s); }
    let (next,code) = query(s,oid,head)?;
    assert(query.ensures((s,oid,head),Ok((next,code))));
    match code {
        0 => Ok(next),
        1 => retain(next,oid),
        _ => Err("could not verify reflog retention".to_string()),
    }
}

/// Every earlier tip has succeeded before we inspect the next one.
pub fn preserve_history<'a,S,V,Q,R>(initial:S, tips:&[&'a str], head:&'a str,
    validate:V, query:Q, retain:R) -> (out:Result<S,String>)
    where V:Fn(&'a str)->Result<(),String>,
          Q:Fn(S,&'a str,&'a str)->Result<(S,i32),String>,
          R:Fn(S,&'a str)->Result<S,String>,
    requires forall|id:&'a str| validate.requires((id,)),
        forall|s:S,id:&'a str| query.requires((s,id,head)),
        forall|s:S,id:&'a str| retain.requires((s,id)),
    ensures exists|states:Seq<S>| states.len() > 0 && states[0] == initial &&
        states.len() <= tips.len()+1 &&
        (forall|j:int| 0 <= j < states.len()-1 ==>
            #[trigger] tip_result(states[j],tips@[j],head,validate,query,retain,Ok(states[j+1]))) &&
        match out {
            Ok(last) => states.len() == tips.len()+1 && states.last() == last,
            Err(e) => states.len() <= tips.len() &&
                tip_result(states.last(),tips@[states.len()-1],head,validate,query,retain,Err(e)),
        },
{
    let mut s = initial;
    let mut i = 0usize;
    let ghost mut states = seq![initial];
    while i < tips.len()
        invariant
            i <= tips.len(), states.len() == i+1, states[0] == initial, states[i as int] == s,
            forall|id:&'a str| validate.requires((id,)),
            forall|t:S,id:&'a str| query.requires((t,id,head)),
            forall|t:S,id:&'a str| retain.requires((t,id)),
            forall|j:int| 0 <= j < i ==>
                #[trigger] tip_result(states[j],tips@[j],head,validate,query,retain,Ok(states[j+1])),
        decreases tips.len()-i,
    {
        let next = preserve_tip(s,tips[i],head,&validate,&query,&retain)?;
        proof {
            let before = states;
            states = states.push(next);
            assert forall|j:int| 0 <= j <= i implies
                #[trigger] tip_result(states[j],tips@[j],head,validate,query,retain,Ok(states[j+1])) by {
                if j < i {
                    assert(tip_result(before[j],tips@[j],head,validate,query,retain,Ok(before[j+1])));
                }
            }
        }
        s = next;
        i += 1;
    }
    Ok(s)
}

pub fn intent_directories<T,E,F:FnOnce()->Result<T,E>>(checkout:Result<T,E>,admin:F)
    -> (out:Result<(T,T),E>)
    requires admin.requires(()),
    ensures match checkout {
        Err(e) => out == Err::<(T,T),E>(e),
        Ok(a) => match out {
            Err(e) => admin.ensures((),Err(e)),
            Ok((first,second)) => first==a && admin.ensures((),Ok(second)),
        },
    },
{
    Ok((checkout?,admin()?))
}

pub fn persist_intent<T,E,S,P>(written:Result<T,E>,sync:S,publish:P) -> (out:Result<(),E>)
    where S:FnOnce(&T)->Result<(),E>, P:FnOnce(T)->Result<(),E>,
    requires forall|t:&T| sync.requires((t,)), forall|t:T| publish.requires((t,)),
    ensures match written {
        Err(e) => out == Err::<(),E>(e),
        Ok(file) => (out.is_err() && sync.ensures((&file,),out)) ||
            (sync.ensures((&file,),Ok(())) && publish.ensures((file,),out)),
    },
{
    let file = written?;
    sync(&file)?;
    publish(file)
}

/// Do not even attempt native removal unless persistence returned success.
pub fn recorded_removal<W,D>(write:W,remove:D) -> (out:Result<(),String>)
    where W:FnOnce()->Result<(),String>,D:FnOnce()->Result<(),String>,
    requires write.requires(()),remove.requires(()),
    ensures (out.is_err() && write.ensures((),out)) ||
        (write.ensures((),Ok(())) && remove.ensures((),out)),
{
    write()?;
    remove()
}

pub fn source_status<F>(flags:&[u8],observe:F) -> (out:Result<Option<&'static str>,String>)
    where F:FnOnce()->Result<bool,String>,
    requires observe.requires(()),
    ensures if forall|i:int| 0<=i<flags.len() ==> visible_tag(flags@,i) {
        match out {
            Err(e)=>observe.ensures((),Err(e)),
            Ok(None)=>observe.ensures((),Ok(false)),
            Ok(Some(reason))=>reason@=="pending tracked or untracked source"@ && observe.ensures((),Ok(true)),
        }
    } else { out==Ok(Some("index contains hidden, unmerged, or sparse paths")) },
{
    if !visible_index(flags) { return Ok(Some("index contains hidden, unmerged, or sparse paths")); }
    if observe()? { return Ok(Some("pending tracked or untracked source")); }
    Ok(None)
}

pub fn preview_or_store<T,C,H,F>(preview:bool,coordinator:C,holder:H,store:F)
    -> (out:Result<Option<T>,String>)
    where C:FnOnce()->Result<(),String>,H:FnOnce()->Result<(),String>,F:FnOnce()->Result<T,String>,
    requires if preview { coordinator.requires(()) && holder.requires(()) } else { store.requires(()) },
    ensures if preview { match out {
        Ok(t)=>t.is_none() && coordinator.ensures((),Ok(())) && holder.ensures((),Ok(())),
        Err(e)=>coordinator.ensures((),Err(e)) || (coordinator.ensures((),Ok(())) && holder.ensures((),Err(e))),
    }} else { match out {
        Ok(Some(t))=>store.ensures((),Ok(t)),Ok(None)=>false,Err(e)=>store.ensures((),Err(e)),
    }},
{
    if preview { coordinator()?; holder()?; return Ok(None); }
    Ok(Some(store()?))
}

pub fn retained_checkout<F>(detached:bool,branch:&str,pin:F) -> (out:Result<String,String>)
    where F:FnOnce()->Result<String,String>,
    requires detached ==> pin.requires(()),
    ensures if detached { pin.ensures((),out) } else { out.is_ok() && out->Ok_0@==branch@ },
{
    if detached { pin() } else { Ok(branch.to_string()) }
}

pub fn unchanged_source(head:&str,next_head:&str,branch:&str,next_branch:&str,metadata:bool,
    before:Option<&str>,after:Option<&str>) -> (out:(bool,bool))
    ensures out.0==(head@==next_head@ && branch@==next_branch@ && metadata),
        out.1==match (before,after) { (None,None)=>false,(Some(a),Some(b))=>a@!=b@,_=>true },
{
    let attached=head==next_head && branch==next_branch && metadata;
    let changed=match (before,after) { (None,None)=>false,(Some(a),Some(b))=>a!=b,_=>true };
    (attached,changed)
}

pub fn backlink<F>(directory:bool,read:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires directory ==> read.requires(()),
    ensures if directory { read.ensures((),out) } else { out==Ok(false) },
{
    if !directory { return Ok(false); }
    read()
}

pub fn preview_directory<F>(directory:bool,same_device:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires directory ==> same_device.requires(()),
    ensures match out {
        Ok(())=>directory && same_device.ensures((),Ok(true)),
        Err(e)=>(directory && same_device.ensures((),Err(e))) ||
            (e@=="repository_identity"@ && (!directory || same_device.ensures((),Ok(false)))),
    },
{
    if !directory || !same_device()? { return Err("repository_identity".to_string()); }
    Ok(())
}

pub fn preview_registration<F>(same:bool,head:&str,read:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<String,String>,
    requires same ==> read.requires(()),
    ensures if !same { out.is_err() && out->Err_0@=="repository_identity"@ }
        else { (out.is_err() && read.ensures((),Err(out->Err_0))) ||
            exists|observed:String| #[trigger] read.ensures((),Ok(observed)) &&
                if observed@==head@ { out==Ok(()) }
                else { out.is_err() && out->Err_0@=="registration_changed"@ } },
{
    if !same { return Err("repository_identity".to_string()); }
    if read()?.as_str()!=head { return Err("registration_changed".to_string()); }
    Ok(())
}

pub fn preview_admin<T,F>(foreign:bool,locate:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<Option<T>,String>,
    requires !foreign ==> locate.requires(()),
    ensures if foreign { out.is_err() && out->Err_0@=="foreign_repository"@ }
        else { match out {
            Ok(t)=>locate.ensures((),Ok(Some(t))),
            Err(e)=>locate.ensures((),Err(e)) || (locate.ensures((),Ok(None)) && e@=="git_backlink"@),
        }},
{
    if foreign { return Err("foreign_repository".to_string()); }
    match locate()? { Some(t)=>Ok(t),None=>Err("git_backlink".to_string()) }
}

pub fn preview_item<F>(nested:bool,now:u64,fraction:bool,cutoff:u64,observe:F)
    -> (out:Result<(&'static str,&'static str),String>)
    where F:FnOnce()->Result<u64,String>,
    requires !nested ==> observe.requires(()),
    ensures if nested { out.is_err() && out->Err_0@=="nested_worktree"@ }
        else { (out.is_err() && observe.ensures((),Err(out->Err_0))) ||
            exists|t:u64| #[trigger] observe.ensures((),Ok(t)) &&
                if now>t+cutoff || (fraction && now==t+cutoff) {
                    out==Ok(("would_remove","head_older_than_6h"))
                } else { out==Ok(("retained","HEAD age below removal threshold")) } },
{
    if nested { return Err("nested_worktree".to_string()); }
    if preview_lanes_expired(now,fraction,observe()?,cutoff) { Ok(("would_remove","head_older_than_6h")) }
    else { Ok(("retained","HEAD age below removal threshold")) }
}

pub open spec fn lane_form(args:Seq<String>,start:int,end:int) -> bool {
    0<=start && end<=args.len() && (end==start+4 || end==start+6) &&
    args[start]@=="--host-root"@ && args[start+2]@=="--base"@ && args[start+3]@!=""@ &&
    (end==start+4 || (args[start+4]@=="--report-base"@ && args[start+5]@!=""@))
}

pub fn lane_request(args:&[String]) -> (out:Option<(&str,&str,&str,bool,bool)>)
    ensures ({
        let force=args.len()>0 && args@[args.len()-1]@=="--force"@;
        let legacy=force && args@[0]@=="--legacy"@;
        let start=if legacy {1int} else {0int};
        let end=if force {args@.len()-1} else {args@.len() as int};
        out.is_some()==lane_form(args@,start,end) &&
        match out {
            Some((root,base,label,f,l))=>f==force && l==legacy &&
                root@==args@[start+1]@ && base@==args@[start+3]@ && label@==args@[end-1]@,
            None=>true,
        }
    }),
{
    if args.len()<4 { return None; }
    let force=args[args.len()-1].as_str()=="--force";
    let legacy=force && args[0].as_str()=="--legacy";
    let start=if legacy {1usize} else {0usize};
    let end=if force {args.len()-1} else {args.len()};
    if (end!=start+4 && end!=start+6) || args[start].as_str()!="--host-root" ||
        args[start+2].as_str()!="--base" || args[start+3].as_str()=="" ||
        (end==start+6 && (args[start+4].as_str()!="--report-base" || args[start+5].as_str()=="")) {
        return None;
    }
    Some((args[start+1].as_str(),args[start+3].as_str(),args[end-1].as_str(),force,legacy))
}

pub fn legacy_request(args:&[String]) -> (out:Result<(&str,Option<&str>,Option<&str>,bool),String>)
    ensures out.is_ok()==(args.len()>=6 && args@[1]@=="--legacy"@ && args@[2]@=="--host-root"@ &&
            ((args@[0]@=="remove-named"@ && args@[4]@=="--names"@ &&
                (args.len()==6 || (args.len()==7 && args@[6]@=="--force"@))) ||
            (args@[0]@=="sweep-expired"@ && args@[4]@=="--base"@ && args@[5]@!=""@ &&
                (args.len()==6 || (args.len()==8 && args@[6]@=="--report-base"@ && args@[7]@!=""@))))),
        match out {
            Err(e)=>e@=="invalid explicit cleanup arguments"@,
            Ok((root,names,base,force))=>root@==args@[3]@ && force==(args.len()==7) &&
                if args@[0]@=="remove-named"@ { names.is_some() && names.unwrap()@==args@[5]@ && base.is_none() }
                else { base.is_some() && base.unwrap()@==args@[5]@ && names.is_none() },
        },
{
    if args.len()>=6 && args[1].as_str()=="--legacy" && args[2].as_str()=="--host-root" {
        if args[0].as_str()=="remove-named" && args[4].as_str()=="--names" &&
            (args.len()==6 || (args.len()==7 && args[6].as_str()=="--force")) {
            return Ok((args[3].as_str(),Some(args[5].as_str()),None,args.len()==7));
        }
        if args[0].as_str()=="sweep-expired" && args[4].as_str()=="--base" && args[5].as_str()!="" &&
            (args.len()==6 || (args.len()==8 && args[6].as_str()=="--report-base" && args[7].as_str()!="")) {
            return Ok((args[3].as_str(),None,Some(args[5].as_str()),false));
        }
    }
    Err("invalid explicit cleanup arguments".to_string())
}

pub fn lane_action<'a>(outcome:Option<&'a str>,reason:Option<&'a str>) -> (out:(&'a str,Option<&'a str>))
    ensures match outcome {
        Some(o) if o@=="removed"@ || o@=="would_remove"@ => out==(o,Some("head_older_than_6h")),
        Some(o) if o@=="retained"@ && reason.is_some() && reason.unwrap()@=="HEAD age below removal threshold"@ =>
            out==("skipped",Some("head_not_older_than_6h")),
        Some(o) if o@=="retained"@ || o@=="skipped"@ => out==("skipped",reason),
        _=>out==("failed",reason),
    },
{
    match outcome {
        Some(o) if o=="removed" || o=="would_remove" => (o,Some("head_older_than_6h")),
        Some(o) if o=="retained" && matches!(reason,Some(r) if r=="HEAD age below removal threshold") =>
            ("skipped",Some("head_not_older_than_6h")),
        Some(o) if o=="retained" || o=="skipped" => ("skipped",reason),
        _=>("failed",reason),
    }
}

pub fn receipt_code(classified:Option<u64>,success:bool,full:bool) -> (code:u64)
    ensures code==match classified { Some(c)=>c,None=>if success {0u64} else if full {74u64} else {69u64} },
{
    match classified {Some(c)=>c,None=>if success {0} else if full {74} else {69}}
}

pub fn receipt_bucket(outcome:&str) -> (bucket:usize)
    ensures bucket==if outcome@=="removed"@ {0usize} else if outcome@=="failed"@ {1usize} else {2usize},
{
    if outcome=="removed" {0} else if outcome=="failed" {1} else {2}
}

pub fn unregister_checkout<F>(leased:bool,attached:bool,pending:bool,unregister:F)
    -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires leased && attached && !pending ==> unregister.requires(()),
    ensures if leased && attached && !pending { unregister.ensures((),out) }
        else { out.is_err() && out->Err_0@=="checkout or registration changed before unregistering"@ },
{
    removal_gate(true,true,leased,attached,pending)?;
    unregister()
}

pub fn recovery_ref<F>(same:bool,head:&str,resolve:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<String,String>,
    requires same ==> resolve.requires(()),
    ensures if !same { out==Ok(false) } else {
        (out.is_err() && resolve.ensures((),Err(out->Err_0))) ||
        exists|oid:String| #[trigger] resolve.ensures((),Ok(oid)) && out==Ok(oid@==head@)
    },
{
    if !same { return Ok(false); }
    Ok(resolve()?.as_str()==head)
}

pub fn lane_dispatch<T,L,C,P>(legacy:bool,force:bool,old:L,clean:C,preview:P)
    -> (out:Result<T,String>)
    where L:FnOnce()->Result<T,String>,C:FnOnce()->Result<T,String>,P:FnOnce()->Result<T,String>,
    requires legacy && force ==> old.requires(()), !legacy && force ==> clean.requires(()),
        !force ==> preview.requires(()),
    ensures if !force { preview.ensures((),out) } else if legacy { old.ensures((),out) }
        else { clean.ensures((),out) },
{
    if !force { preview() } else if legacy { old() } else { clean() }
}

pub fn receipt_mode(args:&[String]) -> (out:(bool,bool,bool))
    ensures out.0==(args.len()>0 && args@[0]@=="remove-named"@),
        out.1==(args.len()>1 && args@[1]@=="--legacy"@),
        out.2==(args.len()>0 && args@[0]@=="preview-expired"@),
{
    (args.len()>0 && args[0].as_str()=="remove-named",args.len()>1 && args[1].as_str()=="--legacy",
        args.len()>0 && args[0].as_str()=="preview-expired")
}

pub fn receipt_error<T,F>(result:Result<T,String>,legacy:bool,named:bool,report:F)
    -> (out:Result<T,String>)
    where F:FnOnce(String)->T,
    requires result.is_err() && (!legacy || named) ==> report.requires((result->Err_0,)),
    ensures match result {
        Ok(t)=>out==Ok(t),
        Err(e)=>if legacy && !named { out==Err(e) } else { out.is_ok() && report.ensures((e,),out->Ok_0) },
    },
{
    match result {
        Ok(t)=>Ok(t),
        Err(e) if legacy && !named=>Err(e),
        Err(e)=>Ok(report(e)),
    }
}

pub open spec fn identity_refusal(reason:Seq<char>) -> bool {
    reason=="repository_identity"@ || reason=="nested_worktree"@ || reason=="foreign_repository"@ ||
        reason=="git_backlink"@ || reason=="registration_changed"@
}

pub fn refused_identity(reason:&str) -> (out:bool)
    ensures out==identity_refusal(reason@),
{
    reason=="repository_identity" || reason=="nested_worktree" || reason=="foreign_repository" ||
        reason=="git_backlink" || reason=="registration_changed"
}

/// Age is measured in elapsed whole seconds from the registered commit.
pub fn clean_lanes_expired(now: u64, head: u64, cutoff: u64) -> (expired: bool)
    ensures expired == (now as int - head as int > cutoff as int),
{
    now.saturating_sub(head) > cutoff
}


/// The report label is metadata. Git receives the original sweep command and base.
pub fn host_sweep_summary_command(args: &[String]) -> (command: &[String])
    ensures command@ == if args.len() == 7 && (args@[0]@ == "sweep-expired"@ || args@[0]@ == "preview-expired"@)
        && args@[1]@ == "--host-root"@ && args@[3]@ == "--base"@
        && args@[5]@ == "--report-base"@ && args@[6]@.len() > 0 {
        args@.subrange(0, 5)
    } else { args@ },
{
    if args.len() == 7 && (args[0].as_str() == "sweep-expired" || args[0].as_str() == "preview-expired")
        && args[1].as_str() == "--host-root" && args[3].as_str() == "--base"
        && args[5].as_str() == "--report-base" && !args[6].is_empty() {
        args.split_at(5).0
    } else {
        args
    }
}

/// Each observation is required before dispatching native removal. The leases
/// are retained by the caller across the Git operation.
pub fn host_removal_allowed(eligible: bool, leased: bool, attached: bool, pending_source: bool) -> (allowed: bool)
    ensures allowed == (eligible && leased && attached && !pending_source),
{
    eligible && leased && attached && !pending_source
}

/// Named selections return the first refusal in argument order.
pub fn host_name_batch_exit(first: u8, next: u8) -> (exit: u8)
    ensures first != 0 ==> exit == first,
            first == 0 ==> exit == next,
            (exit == 0) == (first == 0 && next == 0),
{
    if first == 0 { next } else { first }
}

/// A failed worker takes precedence over a started round. Busy is a successful observation.
pub fn host_round_outcome(successful: bool, started: bool) -> (out: (u8, &'static str))
    ensures !successful ==> out.0 == 1 && out.1@ == "failed"@,
            successful && started ==> out.0 == 0 && out.1@ == "succeeded"@,
            successful && !started ==> out.0 == 0 && out.1@ == "busy"@,
{
    if !successful { (1, "failed") }
    else if started { (0, "succeeded") }
    else { (0, "busy") }
}

/// A queue read preserves the submitted document on the stream selected by its result.
pub fn host_status_stream<S>(result: Result<S, S>, empty: S) -> (out: (u8, S, S))
    ensures match result {
        Ok(document) => out == (0u8, document, empty),
        Err(reason) => out == (1u8, empty, reason),
    },
{
    match result {
        Ok(document) => (0, document, empty),
        Err(reason) => (1, empty, reason),
    }
}

/// A lease or an absent service never suppresses a successfully published request.
pub fn host_notification_outcome(published: bool) -> (result: (u8, &'static str))
    ensures published ==> result.0 == 0 && result.1@ == "queued"@,
            !published ==> result.0 == 1 && result.1@ == "unavailable"@,
{
    if published { (0, "queued") } else { (1, "unavailable") }
}
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
pub use native::select_exact;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use native::{
    Decision, RemovalIntent, consume_request, explicit_item, guarded_disposal, legacy_delete,
    legacy_due, maintenance_output, manifest_dispatch, manifest_input, manifest_root, now_seconds,
    registered_entry, removal_confirmed, remove_entry, repair_pointer, settle_requests,
};
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    Directory, clean_lanes, clean_manifest, enqueue, legacy_round, notify, primary_checkout,
    queue_for_checkout, receipt, round_receipt, run, status,
};

#[cfg(not(verus_keep_ghost))]
#[path = ""]
mod native {
    use crate::allocation::Policy;
    use crate::ownership::Lease;
    use crate::publication::committed_configuration;
    use crate::start::{CheckoutIdentity, Runner};
    use serde_json::{Value, json};
    use std::os::unix::fs::MetadataExt;
    use std::{
        collections::{BTreeMap, BTreeSet},
        path::{Path, PathBuf},
        time::{SystemTime, UNIX_EPOCH},
    };
    type Row = BTreeMap<String, String>;
    const CONFIG: &str = ".chrono-harness/worktree.json";
    const SIX_HOURS: u64 = 6 * 60 * 60;

    enum Outcome {
        Retained(String),
        Removed,
        WouldRemove,
    }

    // verus-boundary 317780fbc969c2f2ca64875e5dbdad61bb28c28ff40e93c98e1d5ef727558709 Encode the host_argument and enqueue outcome using host_notification_outcome for the notification JSON response.
    pub(crate) fn notify(args: &[String]) -> crate::CliOutput {
        let published = super::host_argument(args).and_then(|root| enqueue(Path::new(root)));
        let (exit_code, status) = super::host_notification_outcome(published.is_ok());
        let receipt = match published {
            Ok(installed) => json!({"status":status,"service_installed":installed}),
            Err(reason) => json!({"status":status,"reason":reason}),
        };
        crate::CliOutput {
            exit_code,
            stdout: format!("{receipt}\n"),
            stderr: String::new(),
        }
    }

    // verus-boundary b90ac1e1f350e86c58f063c122f06fe171cde5982ae647340f2488d237dbdbd0 Read the primary committed configuration and bind allocation_queue to the configured queue directory.
    pub(crate) fn queue_for_checkout(root: &Path) -> Result<PathBuf, String> {
        let common = crate::publication::git_common_dir(root, None)?;
        // The primary checkout owns the worker even when the caller is on another branch.
        let (config, _) = committed_configuration(&common)?;
        super::allocation_queue(
            config.automatic_cleanup.is_some(),
            config.allocation,
            |policy| policy.queue_directory(&common),
        )
    }

    // verus-boundary 514061183fe4a529762786717645029b26ae799e7551e5d8a226ba384844ec8c Supply OS entropy and native exclusive file creation to request_id and submit_request.
    pub(crate) fn enqueue(root: &Path) -> Result<bool, String> {
        use std::io::Read;
        use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};

        let state = queue_for_checkout(root)?;
        let requests = crate::document::no_symlink_parents(&state, "requests")?;
        std::fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&requests)
            .map_err(|e| e.to_string())?;
        let installed = state.join("service.json").is_file();
        let mut id = [0u8; 16];
        std::fs::File::open("/dev/urandom")
            .and_then(|mut random| random.read_exact(&mut id))
            .map_err(|e| e.to_string())?;
        // The queue protocol uses the simple hexadecimal form of a version 4 UUID.
        super::submit_request(super::request_id(id), installed, |id| {
            std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(requests.join(hex::encode(id)))
                .map(|_| ())
                .map_err(|e| e.to_string())
        })
    }

    // verus-boundary ef7ffc1f61c5a2a4403e212042eb63ec525b4f9244473349a6ec8090cbc99f0a Pass native path, read errors and JSON decoding to status_record.
    fn optional_record(state: &Path, name: &str) -> Result<Value, String> {
        let path = crate::document::no_symlink_parents(state, name)?;
        super::status_record(
            std::fs::read(&path).map_err(|e| {
                (
                    e.kind() == std::io::ErrorKind::NotFound,
                    format!("{}: {e}", path.display()),
                )
            }),
            Value::Null,
            |bytes| serde_json::from_slice(bytes).map_err(|e| format!("{}: {e}", path.display())),
        )
    }

    // verus-boundary f9430adb1287737209216022bdc5c3e34be0b6fa18290423ec2298a691bf8467 Bind service and status records plus the filesystem directory stream to pending_events and JSON.
    fn read_status(root: &Path) -> Result<Value, String> {
        let state = queue_for_checkout(root)?;
        let service = optional_record(&state, "service.json")?;
        let last_run = optional_record(&state, "status.json")?;
        let requests = crate::document::no_symlink_parents(&state, "requests")?;
        let pending = super::pending_events(
            std::fs::read_dir(&requests).map_err(|e| {
                (
                    e.kind() == std::io::ErrorKind::NotFound,
                    e.kind() == std::io::ErrorKind::NotADirectory,
                    e.to_string(),
                )
            }),
            |mut entries| {
                entries
                    .try_fold(0usize, |n, entry| entry.map(|_| n + 1))
                    .map_err(|e| e.to_string())
            },
        )?;
        Ok(json!({"service":service,"last_run":last_run,"pending":pending}))
    }

    // verus-boundary 910b1b341287278ce0a6cf6de2fd826bb444bcc6c7f26647f34809b88767f11f Bind host_argument and the native status read to host_status_stream and JSON output.
    pub(crate) fn status(args: &[String]) -> crate::CliOutput {
        let result = super::host_argument(args).and_then(|root| read_status(Path::new(root)));
        let document = result
            .map(|receipt| format!("{receipt}\n"))
            .map_err(|reason| {
                let receipt = json!({"status":"failed","reason":reason});
                format!("{receipt}\n")
            });
        let (exit_code, stdout, stderr) = super::host_status_stream(document, String::new());
        crate::CliOutput {
            exit_code,
            stdout,
            stderr,
        }
    }

    use super::{Selection, refused_identity};
    // verus-boundary 3e48376633d075e96a65cdac6d9af7baaf2a0b6a9f7160a7d864319f7e3da37a Forward cleanup_request arguments to the host path and report adapter.
    pub(crate) fn run(args: &[String]) -> Result<Value, String> {
        let (operation, root, selection, base) = super::cleanup_request(args)?;
        run_cleanup(operation, Path::new(root), selection, base)
    }

    // verus-boundary 37b68e1f9eedc3b3c092f88556a4d9a27030b6b0ea3e7afe901424b78bd5cdfd Feed canonical paths and Git output to checkout_path, bare_fields and bare_directories.
    fn bare_primary_identity(
        r: &mut Runner,
        root: &Path,
        primary: &Path,
    ) -> Result<(PathBuf, String), String> {
        super::checkout_path(
            primary.canonicalize().map_err(|e| e.to_string())? == root,
            true,
        )?;
        let observed = r.text(
            root,
            &[
                "rev-parse",
                "--is-bare-repository",
                "--path-format=absolute",
                "--git-common-dir",
                "--absolute-git-dir",
            ],
        )?;
        let fields: Vec<_> = observed.lines().collect();
        let (common, metadata) = super::bare_fields(&fields)?;
        let (common, metadata) = (Path::new(common), Path::new(metadata));
        let common = super::bare_directories(common.is_absolute(), metadata.is_absolute(), || {
            let common = common.canonicalize().map_err(|e| e.to_string())?;
            let same = metadata.canonicalize().map_err(|e| e.to_string())? == common;
            Ok((common, same))
        })?;
        Ok((common, r.oid(root, "HEAD^{commit}")?))
    }

    // verus-boundary dde86b847237156aa506070efc49e75f956baee4bbe7a946753395d0b3795b3c Bind Git inventory, native lease, removal and JSON to cleanup_modes, cleanup_authority, cleanup_origin, cleanup_policy, cleanup_busy, open_queue, round_items, complete_round and round_result.
    fn run_cleanup(
        operation: &str,
        root: &Path,
        selection: Selection<'_>,
        base: Option<&str>,
    ) -> Result<Value, String> {
        let (worker, explicit, preview, cutoff) =
            super::cleanup_modes(operation, selection, SIX_HOURS);
        let root = root.canonicalize().map_err(|e| e.to_string())?;
        let (config, bytes) = committed_configuration(&root)?;
        let policy = super::cleanup_authority(
            config.automatic_cleanup.is_some(),
            config.allocation.clone(),
        )?;
        crate::start::with_report(
            &root,
            CONFIG,
            config,
            &bytes,
            operation,
            "cleaned",
            |r, _, report| {
                let inventory = r.inventory(&root)?;
                let primary = super::physical_primary(inventory.first())?;
                let main = Path::new(
                    primary
                        .get("worktree")
                        .ok_or("primary worktree path missing")?,
                );
                let (common, head) = if worker && primary.contains_key("bare") {
                    bare_primary_identity(r, &root, main)?
                } else {
                    let source = r.checkout_identity(&root)?;
                    super::cleanup_origin(
                        worker,
                        source.top.canonicalize().map_err(|e| e.to_string())? == root,
                        root == main,
                    )?;
                    (
                        source.common.canonicalize().map_err(|e| e.to_string())?,
                        source.head,
                    )
                };
                super::cleanup_policy(&r.blob(&root, &head, CONFIG)?, &bytes, base, |base| {
                    r.oid(&root, &format!("{base}^{{commit}}")).map(|_| ())
                })?;
                let selected = match selection {
                    Selection::Expired => linked_checkouts(&inventory, &root, main),
                    Selection::Names(names) => {
                        select(&inventory, &root, main, Some(names), report)?
                    }
                    Selection::Exact(path, head) => {
                        report["expected_head"] = json!(head);
                        report["expected_path"] = json!(path);
                        vec![select_exact(&inventory, &root, main, path, head)?]
                    }
                };
                let Some(coordinator) = policy.coordinator_lease(&common)? else {
                    report["round_started"] = json!(false);
                    report["requests_consumed"] = json!(0);
                    if super::cleanup_busy(explicit, cutoff != 0) {
                        report["classified_exit"] = json!(73);
                        report["items"]=json!(selected.iter().map(|row|json!({"path":row.get("worktree"),"outcome":"retained","reason":"host maintenance is busy"})).collect::<Vec<_>>());
                        return Err("host maintenance is busy".into());
                    }
                    return Ok(());
                };
                report["round_started"] = json!(true);
                let queue = super::open_queue(worker, || {
                    Requests::open(&policy.queue_directory(&common)?)
                })?;
                let (results, classified_exit) =
                    super::round_items(r, selected.len(), explicit, |r, i| {
                        let row = selected[i];
                        let path = Path::new(&row["worktree"]);
                        let mut item =
                            json!({"path":path,"head":row.get("HEAD"),"branch":row.get("branch")});
                        let outcome = remove(
                            r,
                            &root,
                            &common,
                            path,
                            row,
                            &policy,
                            explicit,
                            preview,
                            cutoff,
                            &coordinator,
                            &mut item,
                        );
                        let retained = matches!(outcome, Ok(Outcome::Retained(_)));
                        let failed = outcome.is_err();
                        match outcome {
                            Ok(Outcome::WouldRemove) => item["outcome"] = json!("would_remove"),
                            Ok(Outcome::Removed) => item["outcome"] = json!("removed"),
                            Ok(Outcome::Retained(reason)) => {
                                item["outcome"] = json!("retained");
                                item["reason"] = json!(reason);
                            }
                            Err(reason) => {
                                item["outcome"] = json!("failed");
                                item["reason"] = json!(reason);
                                item["root_exists"] = json!(path.try_exists().ok());
                            }
                        }
                        (r, item, retained, failed)
                    });
                report["retained_ignored_repository"] =
                    json!(common.join("chrono-worktree-retained-files.git"));
                report["items"] = json!(results);
                report["classified_exit"] = json!(classified_exit);
                if let Some(consumed) = super::complete_round(
                    queue,
                    classified_exit,
                    || coordinator.stable(),
                    |queue, success| queue.finish(report, success),
                )? {
                    report["requests_consumed"] = json!(consumed);
                    report["event"] = json!("worktree_maintenance");
                }
                super::round_result(classified_exit)
            },
        )
    }

    // verus-boundary f91fa0a3c009ace20d7d45fdddde5e0de3c02c564a9bde9a29f8673ec5863f10 Decode bootstrap Git porcelain bytes through the native inventory parser.
    fn read_inventory(root: &Path) -> Result<Vec<Row>, String> {
        let inventory = crate::publication::bootstrap_git(
            root,
            &[
                "--no-replace-objects",
                "worktree",
                "list",
                "--porcelain",
                "-z",
            ],
        )?;
        crate::start::parse_inventory(std::str::from_utf8(&inventory).map_err(|e| e.to_string())?)
    }

    // verus-boundary c5ae71fd4c47aa8b307ea7723a94264b29412fef544d5ec52eb09dcab5d61812 Bind the first native worktree row to physical_primary.
    pub(crate) fn primary_checkout(root: &Path) -> Result<String, String> {
        let rows = read_inventory(root)?;
        super::physical_primary(rows.first().and_then(|row| row.get("worktree")).cloned())
    }

    // verus-boundary c970775080ea8a3212484825d12c2449a60ef81e6ed8d63b61c42206984f6d89 Read and UTF-8 decode bootstrap Git stdout with replacement objects disabled.
    fn read_git(root: &Path, args: &[&str]) -> Result<String, String> {
        let mut command = vec!["--no-replace-objects"];
        command.extend_from_slice(args);
        let bytes = crate::publication::bootstrap_git(root, &command)?;
        String::from_utf8(bytes).map_err(|_| "Git output is not UTF-8".into())
    }

    // Resolve a missing checkout pointer from the independent Git backlink.
    // verus-boundary 16c6b0aaffb697f3663fa1eb8a34e67640824ae5ae9854f3a2dff243d94ed2e8 Use backlink and unique_backlink on native directory entries and Git pointer text.
    fn linked_admin(common: &Path, pointer: &Path) -> Result<Option<PathBuf>, String> {
        let registrations = crate::document::no_symlink_parents(common, "worktrees")?;
        let mut matches = Vec::new();
        for entry in std::fs::read_dir(&registrations).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let metadata = entry.path();
            if super::backlink(
                entry.file_type().map_err(|e| e.to_string())?.is_dir(),
                || {
                    let backlink = crate::document::no_symlink_parents(&metadata, "gitdir")?;
                    Ok(std::fs::read_to_string(backlink)
                        .is_ok_and(|s| Path::new(s.trim_end_matches('\n')) == pointer))
                },
            )? {
                matches.push(metadata);
            }
        }
        Ok(super::unique_backlink(matches))
    }

    // verus-boundary 2eed391d91dc8cfe00410fcd2af9a14dafd5c1985c382d6777ad5befa73f3261 Bind lstat, physical paths and Git reads to attached_identity, preview_directory, preview_admin and preview_registration.
    fn preview_head<'a>(common: &Path, path: &Path, row: &'a Row) -> Result<&'a str, String> {
        let head = row.get("HEAD").ok_or("registration_changed")?;
        crate::facts::full_oid(head)?;
        let pointer = path.join(".git");
        match pointer.symlink_metadata() {
            Ok(_) => {
                attached_identity(common, path, row, |path| {
                    crate::start::checkout_identity(path, |args| read_git(path, args))
                })
                .map_err(|_| "repository_identity")?;
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                if let Ok(metadata) = path.symlink_metadata() {
                    let parent = path.parent().ok_or("repository_identity")?;
                    super::preview_directory(metadata.is_dir(), || {
                        Ok(metadata.dev() == parent.metadata().map_err(|e| e.to_string())?.dev())
                    })?;
                }
                let foreign = ["HEAD", "objects", "refs"]
                    .iter()
                    .all(|name| path.join(name).symlink_metadata().is_ok());
                let metadata = super::preview_admin(foreign, || linked_admin(common, &pointer))?;
                for name in ["HEAD", "commondir"] {
                    let file = crate::document::no_symlink_parents(&metadata, name)?;
                    if !file.is_file() {
                        return Err("repository_identity".into());
                    }
                }
                let observed = read_git(
                    &metadata,
                    &["rev-parse", "--path-format=absolute", "--git-common-dir"],
                )?;
                super::preview_registration(
                    Path::new(observed.trim_end()) == common,
                    head,
                    || {
                        Ok(read_git(
                            &metadata,
                            &["rev-parse", "--verify", "--end-of-options", "HEAD^{commit}"],
                        )?
                        .trim_end()
                        .to_owned())
                    },
                )?;
            }
            Err(error) => return Err(error.to_string()),
        }
        Ok(head)
    }

    #[path = "host_legacy_round.rs"]
    mod legacy;
    use super::clean_lanes_expired;
    pub(crate) use legacy::legacy_round;
    pub use legacy::preview_lanes_expired;
    use legacy::{LegacySelection, dispose_registered, legacy_explicit};
    #[path = "host_manifest.rs"]
    mod manifest;
    #[cfg(feature = "producer-birth-test")]
    pub use legacy::{
        consume_request, explicit_item, guarded_disposal, legacy_delete, legacy_due,
        maintenance_output, removal_confirmed, repair_pointer, settle_requests,
    };
    pub(crate) use manifest::clean_manifest;
    pub use manifest::manifest_eligible;
    #[cfg(feature = "producer-birth-test")]
    pub use manifest::{
        Decision, manifest_dispatch, manifest_input, manifest_root, registered_entry, remove_entry,
    };

    // verus-boundary fea083a86c41fd6d8c8addec723189874d71e2a88524ed958a019b85a15110d6 Use physical_primary, preview_item and round_items with the native inventory, clock, Git timestamp and JSON fields.
    fn preview_lanes(root: &Path, base: &str) -> Result<Value, String> {
        let root = root.canonicalize().map_err(|error| error.to_string())?;
        let caller = crate::start::checkout_identity(&root, |args| read_git(&root, args))?;
        if caller
            .top
            .canonicalize()
            .map_err(|error| error.to_string())?
            != root
        {
            return Err("host root must be a checkout root".into());
        }
        let common = caller
            .common
            .canonicalize()
            .map_err(|error| error.to_string())?;
        let rows = read_inventory(&root)?;
        let main = Path::new(&super::physical_primary(rows.first())?["worktree"]);
        crate::facts::full_oid(
            read_git(
                main,
                &[
                    "rev-parse",
                    "--verify",
                    "--end-of-options",
                    &format!("{base}^{{commit}}"),
                ],
            )?
            .trim(),
        )?;
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?;
        let (items, code) = super::round_items((), rows.len() - 1, false, |(), i| {
            let row = &rows[i + 1];
            let path = Path::new(&row["worktree"]);
            let observation = super::preview_item(
                nested_checkout(&rows, path),
                now.as_secs(),
                now.subsec_nanos() != 0,
                SIX_HOURS,
                || {
                    let registered = preview_head(&common, path, row)?;
                    let head = read_git(main, &["show", "-s", "--format=%ct", registered])?;
                    head.trim()
                        .parse::<u64>()
                        .map_err(|error| error.to_string())
                },
            );
            let failed = observation.is_err();
            let item = match observation {
                Ok((outcome, reason)) => json!({"path":path,"outcome":outcome,"reason":reason}),
                Err(reason) => json!({"path":path,"outcome":"failed","reason":reason}),
            };
            ((), item, false, failed)
        });
        Ok(if code != 0 {
            json!({"status":"failed","items":items,"classified_exit":74})
        } else {
            json!({"status":"cleaned","items":items})
        })
    }

    // verus-boundary 53e1927b0dfb186176f0caef3f9dcb57fb59bd23b39c6f603113232fbc7faa43 Bind CLI arguments and host outputs to lane_request, lane_dispatch, lane_action and receipt_code.
    pub(crate) fn clean_lanes(args: &[String]) -> crate::CliOutput {
        let Some((root, base, label, force, legacy)) = super::lane_request(args) else {
            return crate::CliOutput {
                exit_code: 64,
                stdout: String::new(),
                stderr: "usage: chrono-worktree clean-lanes --host-root ROOT --base REV [--report-base LABEL] [--force]\n       chrono-worktree clean-lanes --legacy --host-root ROOT --base REV [--report-base LABEL] --force\n".into(),
            };
        };
        let result = super::lane_dispatch(
            legacy,
            force,
            || legacy_explicit(Path::new(root), None, Some(base), true),
            || {
                run_cleanup(
                    "clean-lanes",
                    Path::new(root),
                    Selection::Expired,
                    Some(base),
                )
            },
            || preview_lanes(Path::new(root), base),
        );
        let report = match result {
            Ok(report) => report,
            Err(error) => {
                return crate::CliOutput {
                    exit_code: 74,
                    stdout: String::new(),
                    stderr: format!("CLEAN_LANES_FAILED {}\n", error.trim_end()),
                };
            }
        };
        let success = report["status"] == "cleaned";
        let exit_code =
            super::receipt_code(report["classified_exit"].as_u64(), success, true) as u8;
        let mut stdout = String::new();
        let mut count = 0;
        for item in report["items"].as_array().into_iter().flatten() {
            let (action, reason) =
                super::lane_action(item["outcome"].as_str(), item["reason"].as_str());
            let line = json!({"event":"clean_lanes_item","kind":"stale_worktree","path":item["path"],
                "branch":null,"head":null,"action":action,"reason":reason});
            stdout.push_str(&format!("{line}\n"));
            count += 1;
        }
        let mut summary = json!({"event":"clean_lanes_summary","status":if success {"succeeded"} else {"failed"},
            "mode":if force {"force"} else {"dry_run"},"scope":"full","item_count":count,"base_revision":label});
        if let Some(path) = report["report_path"].as_str() {
            summary["report_path"] = json!(path);
        }
        stdout.push_str(&format!("{summary}\n"));
        crate::CliOutput {
            exit_code,
            stdout,
            stderr: report["error"]
                .as_str()
                .map(|error| format!("{}\n", error.trim_end()))
                .unwrap_or_default(),
        }
    }

    // verus-boundary e454c0a1d19f011f0c8c58510a84b27f4adf76a61601cbabcabff18a1026e526 Map native report fields through round_arguments and host_round_outcome to JSON streams.
    pub(crate) fn round_receipt(args: &[String]) -> crate::CliOutput {
        let result = (|| -> Result<Value, String> {
            let root = super::round_arguments(args)?;
            let primary = primary_checkout(Path::new(root))?;
            run(&[args[0].clone(), args[1].clone(), primary])
        })();
        match result {
            Ok(report) => {
                let successful = crate::successful_report_status(report["status"].as_str());
                let started = report["round_started"].as_bool().unwrap_or(false);
                let (exit_code, status) = super::host_round_outcome(successful, started);
                let receipt = json!({
                    "event":"worktree_maintenance","status":status,
                    "items":report.get("items").cloned().unwrap_or_else(|| json!([])),
                    "requests_consumed":report.get("requests_consumed").cloned().unwrap_or_else(|| json!(0)),
                    "report_path":report["report_path"],"error":report["error"]
                });
                crate::CliOutput {
                    exit_code,
                    stdout: format!("{receipt}\n"),
                    stderr: String::new(),
                }
            }
            Err(reason) => {
                let receipt = json!({"status":"failed","reason":reason});
                crate::CliOutput {
                    exit_code: 1,
                    stdout: String::new(),
                    stderr: format!("{receipt}\n"),
                }
            }
        }
    }

    // verus-boundary 3b4975c21dafd2a81dc70b807db175eb0fe13ac2a665438962853eb3685958f1 Map receipt_mode, legacy_request, receipt_error, receipt_code and receipt_bucket to native commands and JSON streams.
    pub(crate) fn receipt(args: &[String]) -> crate::CliOutput {
        let (named, legacy, preview) = super::receipt_mode(args);
        let result = if legacy {
            super::legacy_request(args).and_then(|(root, names, base, force)| {
                legacy_explicit(Path::new(root), names, base, force)
            })
        } else {
            run(super::host_sweep_summary_command(args))
        };
        let report = match super::receipt_error(
            result,
            legacy,
            named,
            |error| json!({"status":"failed","error":error,"classified_exit":69}),
        ) {
            Ok(report) => report,
            Err(error) => {
                return crate::CliOutput {
                    exit_code: 74,
                    stdout: String::new(),
                    stderr: format!("CLEAN_LANES_FAILED {}\n", error.trim_end()),
                };
            }
        };
        let success = report["status"] == "cleaned";
        let code = super::receipt_code(report["classified_exit"].as_u64(), success, false) as u8;
        let mut lines = String::new();
        let mut counts = [0u64; 3];
        for item in report["items"].as_array().into_iter().flatten() {
            let outcome = item["outcome"].as_str().unwrap_or("failed");
            let mut entry = item.clone();
            if named {
                if entry["name"].is_null() {
                    entry["name"] = json!(
                        item["path"]
                            .as_str()
                            .and_then(|path| Path::new(path).file_name())
                            .and_then(|p| p.to_str())
                    );
                }
                entry["error"] = item["reason"].clone();
                if legacy {
                    entry = json!({"name":entry["name"],"path":item["path"],
                        "outcome":if outcome == "main_or_invoking_worktree" { "main_worktree" } else { outcome },
                        "error":if outcome == "removed" { Value::Null } else { item["reason"].clone() }});
                }
                if !entry["retained_ignored_ref"].is_null() {
                    entry["retained_ignored_repository"] =
                        report["retained_ignored_repository"].clone();
                }
            } else {
                entry["event"] = json!("clean_lanes_item");
                entry["kind"] = json!("stale_worktree");
                entry["action"] = json!(outcome);
                if legacy {
                    entry.as_object_mut().unwrap().remove("outcome");
                    entry["branch"] = Value::Null;
                    entry["head"] = Value::Null;
                }
            }
            counts[super::receipt_bucket(outcome)] += 1;
            lines.push_str(&format!("{entry}\n"));
        }
        if named {
            lines.push_str(&format!(
                "WORKTREE_REMOVE_RESULT exit={code} removed={} failed={} refused={}\n",
                counts[0], counts[1], counts[2]
            ));
        } else {
            let mode = if preview { "dry_run" } else { "force" };
            let mut summary = json!({"event":"clean_lanes_summary","status":if success{"succeeded"}else{"failed"},"mode":mode,"scope":"lanes_only","item_count":counts.iter().sum::<u64>(),"base_revision":args.last()});
            if !legacy {
                summary["report_path"] = report["report_path"].clone();
            }
            lines.push_str(&format!("{summary}\n"));
        }
        crate::CliOutput {
            exit_code: code,
            stdout: lines,
            stderr: report["error"]
                .as_str()
                .map(|s| format!("{s}\n"))
                .unwrap_or_default(),
        }
    }

    struct Requests {
        root: PathBuf,
        markers: Vec<(PathBuf, u64, u64)>,
    }

    impl Requests {
        // verus-boundary 536f130fa2597f34fdafc4b24de35215467f921e82d901c2d91217a1077ab9ab Filter native directory names and lstat observations through event_name and event_candidate.
        fn open(root: &Path) -> Result<Self, String> {
            use std::os::unix::fs::MetadataExt;
            let directory = crate::document::no_symlink_parents(root, "requests")?;
            std::fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
            let mut markers = Vec::new();
            for entry in std::fs::read_dir(directory).map_err(|e| e.to_string())? {
                let entry = entry.map_err(|e| e.to_string())?;
                let name = entry.file_name();
                let Some(name) = name.to_str() else {
                    continue;
                };
                if !super::event_name(name.as_bytes()) {
                    continue;
                }
                let meta = entry.path().symlink_metadata().map_err(|e| e.to_string())?;
                if super::event_candidate(meta.is_file(), meta.len(), meta.nlink()) {
                    markers.push((entry.path(), meta.dev(), meta.ino()));
                }
            }
            Ok(Self {
                root: root.to_owned(),
                markers,
            })
        }
        // verus-boundary aa8f682be9d7cb3b6b44c1f2601d67a0081847bc8194cb26dda4b14a961b796b Bind finish_events and event_pass to status file persistence, event_identity and unlink.
        fn finish(self, report: &Value, success: bool) -> Result<usize, String> {
            use std::os::unix::fs::MetadataExt;
            let publish = |consumed: usize| -> Result<(), String> {
                use std::io::Write;
                let state = json!({"event":"worktree_maintenance","status":if success{"succeeded"}else{"failed"},"items":report["items"],"report_path":report["report_path"],"requests_consumed":consumed});
                let mut file =
                    tempfile::NamedTempFile::new_in(&self.root).map_err(|e| e.to_string())?;
                serde_json::to_writer(file.as_file_mut(), &state).map_err(|e| e.to_string())?;
                file.write_all(b"\n").map_err(|e| e.to_string())?;
                file.as_file().sync_all().map_err(|e| e.to_string())?;
                file.persist(self.root.join("status.json"))
                    .map_err(|e| e.to_string())?;
                Ok(())
            };
            super::finish_events(
                success,
                self.markers.len(),
                publish,
                || {
                    super::event_pass(&self.markers, |(path, dev, ino)| {
                        let meta = path.symlink_metadata().map_err(|e| e.to_string())?;
                        super::event_identity(
                            *dev,
                            *ino,
                            meta.dev(),
                            meta.ino(),
                            meta.is_file(),
                            meta.len(),
                        )
                    })
                },
                || {
                    super::event_pass(&self.markers, |(path, _, _)| {
                        std::fs::remove_file(path).map_err(|e| e.to_string())
                    })
                },
            )
        }
    }

    // verus-boundary 3ee00efd052f75536fc2efd0189c4bef68c45d6d3662eff3017cc9b33669b441 Read the system clock and convert elapsed Unix time to whole seconds.
    pub fn now_seconds() -> Result<u64, String> {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|duration| duration.as_secs())
            .map_err(|e| e.to_string())
    }

    // verus-boundary 5cb991799dfed56f185ede7f2949389858d2d3f290d8921d0dc7bb5acd519ce2 Apply nested_path to native component and equality observations over Git rows.
    fn nested_checkout(rows: &[Row], path: &Path) -> bool {
        rows.iter().any(|row| {
            let other = Path::new(&row["worktree"]);
            super::nested_path(other == path, other.starts_with(path))
        })
    }

    // verus-boundary 8d3fdf7780f3b2603de9881b84e6a429bf03f7ea00c8c249d51d4f8c68504f19 Filter Git rows with linked_path using native caller and primary path equality.
    fn linked_checkouts<'a>(rows: &'a [Row], root: &Path, main: &Path) -> Vec<&'a Row> {
        rows.iter()
            .filter(|row| {
                let path = Path::new(&row["worktree"]);
                super::linked_path(path == root, path == main)
            })
            .collect()
    }

    // verus-boundary 2c47424bcabf208ad4a518982cd6c70e3ba074a5d9f4c67581aeeb42b484a03f Bind full_oid and native path and row observations to exact_destination, exact_hits and exact_registration.
    pub fn select_exact<'a>(
        rows: &'a [Row],
        root: &Path,
        main: &Path,
        path: &str,
        head: &str,
    ) -> Result<&'a Row, String> {
        crate::facts::full_oid(head)?;
        let target = Path::new(path);
        super::exact_destination(target.is_absolute(), target == root, target == main)?;
        let (row, duplicate) =
            super::exact_hits(rows, |row| row.get("worktree").is_some_and(|p| p == path));
        super::exact_registration(
            row,
            duplicate,
            row.is_some_and(|r| r.contains_key("prunable")),
            row.is_some_and(|r| r.contains_key("locked")),
            row.and_then(|r| r.get("HEAD")).map(String::as_str),
            head,
        )
    }

    // verus-boundary 5c765fd8120e056a5f39f4a6e8a6f9078106f51a2aaad3b69faf6561fa0c2eb0 Bind whitespace, deduplication, native basename matches and JSON to linked_checkouts, name_batch and name_outcome.
    fn select<'a>(
        rows: &'a [Row],
        root: &Path,
        main: &Path,
        names: Option<&str>,
        report: &mut Value,
    ) -> Result<Vec<&'a Row>, String> {
        let Some(names) = names else {
            return Ok(linked_checkouts(rows, root, main));
        };
        let mut seen = BTreeSet::new();
        let names: Vec<_> = names
            .split_whitespace()
            .filter(|name| seen.insert(*name))
            .collect();
        let (targets, outcomes) = super::name_batch(names.len(), |i| {
            let name = names[i];
            let matches: Vec<_> = rows
                .iter()
                .filter(|row| {
                    row.get("worktree")
                        .is_some_and(|p| Path::new(p).file_name().is_some_and(|v| v == name))
                })
                .collect();
            let row = match matches.as_slice() {
                [row] => Some(*row),
                _ => None,
            };
            let path = row.map(|r| Path::new(&r["worktree"]));
            let (code, outcome, message) =
                super::name_outcome(matches.len(), path == Some(main), path == Some(root));
            let target = row.filter(|_| code == 0).ok_or(code);
            let reason = if code == 66 {
                let paths = matches
                    .iter()
                    .map(|r| r["worktree"].as_str())
                    .collect::<Vec<_>>();
                format!("{message}{}", paths.join(", "))
            } else {
                message.to_string()
            };
            (
                target,
                json!({"name":name,"path":path,"outcome":outcome,"reason":reason}),
            )
        });
        targets.map_err(|code| {
            report["classified_exit"] = json!(code);
            report["items"] = json!(outcomes);
            "requested checkout names could not all be resolved".to_string()
        })
    }

    // verus-boundary 0d75605d314e2495ca38cd219363d6b015a8a4d402913fc7d458ebf6476de55c Bind the Git and filesystem observations to checkout_path, registration_pointer, attached_branch and registered_checkout.
    fn attached_identity(
        common: &Path,
        path: &Path,
        row: &Row,
        observe: impl FnOnce(&Path) -> Result<CheckoutIdentity, String>,
    ) -> Result<(CheckoutIdentity, bool), String> {
        super::checkout_path(
            path.canonicalize().map_err(|e| e.to_string())? == path,
            false,
        )?;
        let id = observe(path)?;
        let pointer = path.join(".git");
        super::registration_pointer(
            pointer
                .symlink_metadata()
                .map_err(|e| e.to_string())?
                .is_file(),
            || {
                let backlink = std::fs::read_to_string(id.metadata.join("gitdir"))
                    .map_err(|e| e.to_string())?;
                Ok(Path::new(backlink.trim_end_matches('\n')) == pointer)
            },
        )?;
        let detached = super::attached_branch(
            &id.branch,
            row.contains_key("detached"),
            row.contains_key("branch"),
        );
        super::registered_checkout(
            id.top.canonicalize().map_err(|e| e.to_string())? == path,
            || {
                id.common
                    .canonicalize()
                    .map(|p| p == common)
                    .map_err(|e| e.to_string())
            },
            row.get("HEAD") == Some(&id.head),
            detached,
            id.branch.starts_with("refs/heads/"),
            row.get("branch") == Some(&id.branch),
        )?;
        Ok((id, detached))
    }

    const ALLOCATION_PENDING: &str = "chrono-worktree-allocation-pending";

    // Ownership leases exclude a running initializer. A stale marker for this
    // exact saved commit is the owner's explicit release of the attached branch.
    // verus-boundary acc5d4f5574d61a3ab6236de4ba3387961aa7448769fe4c17b560781fd6075d7 Pass marker metadata, parsed bytes, OID and Git observations through pending_marker, release_marker, saved_base and saved_ancestry.
    fn allocation_released(
        r: &mut Runner,
        root: &Path,
        metadata: &Path,
        branch: Option<&str>,
        head: &str,
        policy: &Policy,
        named: bool,
    ) -> Result<bool, String> {
        let path = metadata.join(ALLOCATION_PENDING);
        let Some(file) = super::pending_marker(
            path.symlink_metadata()
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )?
        else {
            return Ok(true);
        };
        let Some(branch) = super::release_marker(
            branch,
            branch.is_some_and(|b| b.starts_with("refs/heads/")),
            named,
            file.is_file(),
            branch.is_some_and(|b| file.len() == (b.len() + head.len() + 2) as u64),
        ) else {
            return Ok(false);
        };
        let bytes = std::fs::read(&path).map_err(|e| e.to_string())?;
        let base = std::str::from_utf8(&bytes).ok().and_then(|text| {
            text.strip_prefix(branch)?
                .strip_prefix('\n')?
                .strip_suffix('\n')
        });
        let Some(base) = super::saved_base(
            base,
            head,
            base.is_some_and(|b| crate::facts::full_oid(b).is_ok()),
        ) else {
            return Ok(false);
        };
        let key = policy.stale_key(branch.trim_start_matches("refs/heads/"))?;
        super::saved_ancestry(
            crate::allocation::config_value(r, root, &key)?.as_deref(),
            head,
            || {
                let ancestry = r.command(root, &["merge-base", "--is-ancestor", base, head])?;
                Ok((ancestry.exit_code, ancestry.stderr))
            },
        )
    }

    // verus-boundary cc12da8bb3555d8c65c6953e381b59807f95e87c5daa1ff81c1afca994570053 Bind Git, leases and journal I/O to removal_route, unfinished, removal_age, source_status, preview_or_store, preserve_history, unchanged_source, removal_gate, recorded_removal and confirm_removal.
    fn remove(
        r: &mut Runner,
        root: &Path,
        common: &Path,
        path: &Path,
        row: &Row,
        policy: &Policy,
        named: bool,
        preview: bool,
        age_floor: u64,
        coordinator: &Lease,
        item: &mut Value,
    ) -> Result<Outcome, String> {
        let Some(checkout) = policy.initialization_lease(common, path)? else {
            return Ok(Outcome::Retained("checkout initialization is busy".into()));
        };
        let inventory = r.inventory(root)?;
        use super::RemovalRoute;
        let registered = inventory.contains(row);
        match super::removal_route(
            registered,
            registered && nested_checkout(&inventory, path),
            row.contains_key("locked"),
            row.contains_key("prunable"),
            named,
        )? {
            RemovalRoute::Live => (),
            RemovalRoute::Keep(reason) => return Ok(Outcome::Retained(reason.into())),
            RemovalRoute::Recover => {
                return recover_registration(
                    r,
                    root,
                    common,
                    path,
                    row,
                    policy,
                    coordinator,
                    &checkout,
                    item,
                );
            }
        }
        let (id, detached) =
            attached_identity(common, path, row, |path| r.checkout_identity(path))?;
        let pointer = path.join(".git");
        if let Some(marker) = super::unfinished(
            &[
                "MERGE_HEAD",
                "CHERRY_PICK_HEAD",
                "REVERT_HEAD",
                "rebase-merge",
                "rebase-apply",
                "BISECT_START",
                "sequencer",
                "index.lock",
            ],
            |name| {
                id.metadata
                    .join(name)
                    .try_exists()
                    .map_err(|e| e.to_string())
            },
        )? {
            return Ok(Outcome::Retained(format!("unfinished operation: {marker}")));
        }
        if !allocation_released(
            r,
            root,
            &id.metadata,
            Some(&id.branch),
            &id.head,
            policy,
            named,
        )? {
            return Ok(Outcome::Retained(format!(
                "unfinished operation: {ALLOCATION_PENDING}"
            )));
        }
        let age_reason = super::removal_age(
            named,
            now_seconds,
            || {
                r.text(path, &["show", "-s", "--format=%ct", &id.head])?
                    .trim()
                    .parse::<u64>()
                    .map_err(|e| e.to_string())
            },
            age_floor,
            policy.maximum_age_seconds,
        )?;
        if let Some(reason) = age_reason {
            return Ok(Outcome::Retained(reason.into()));
        }
        // Git can suppress modified files marked assume-unchanged or skip-worktree.
        let limit = policy
            .index_observation_limit_bytes
            .unwrap_or(r.config.output_limit_bytes);
        let limit = super::observation_limit(limit)?;
        let flags = r.index_observation(path, &["ls-files", "-v", "-z"], limit)?;
        if let Some(reason) = super::source_status(&flags, || {
            let other = r.git(
                path,
                &[
                    "-c",
                    "core.fsmonitor=false",
                    "status",
                    "--porcelain=v1",
                    "-z",
                    "--untracked-files=all",
                    "--ignore-submodules=none",
                ],
            )?;
            Ok(!other.is_empty())
        })? {
            return Ok(Outcome::Retained(reason.into()));
        }
        let custody =
            crate::document::no_symlink_parents(common, "chrono-worktree-retained-files.git")?;
        let files = match ignored_files(r, path, &policy.retained_ignored_directories, limit) {
            Ok(observation) => observation,
            Err(reason)
                if reason.starts_with("ignored file requires preservation")
                    || reason.starts_with("ignored path needs its original checkout") =>
            {
                return Ok(Outcome::Retained(reason));
            }
            Err(error) => return Err(error),
        };
        // Preview checks the same declared ignored paths without creating a custody
        // repository, retaining refs, journaling intent or calling Git removal.
        let Some(original) = super::preview_or_store(
            preview,
            || coordinator.stable(),
            || checkout.stable(),
            || store_ignored(r, path, &custody, files),
        )?
        else {
            return Ok(Outcome::WouldRemove);
        };
        if let Some(tree) = &original {
            let reference = format!("refs/chrono-worktree/retained-ignored/{tree}");
            retain_ref(r, &custody, &reference, tree)?;
            item["retained_ignored_repository"] = json!(custody);
            item["retained_ignored_ref"] = json!(reference);
        }
        let retained_head = super::retained_checkout(detached, &id.branch, || {
            let name = format!("refs/chrono-worktree/retained-head/{}", id.head);
            retain_ref(r, root, &name, &id.head)?;
            Ok(name)
        })?;
        // A checkout-private HEAD reflog vanishes with the registration. Keep
        // locally unique past tips when the current retained head cannot reach them.
        let reflog = r.text(path, &["reflog", "show", "--format=%H", "HEAD"])?;
        let unique: BTreeSet<_> = reflog.lines().collect();
        let tips: Vec<_> = unique.into_iter().collect();
        let r = super::preserve_history(
            r,
            &tips,
            &id.head,
            crate::facts::full_oid,
            |runner, oid, head| {
                let reply = runner.command(root, &["merge-base", "--is-ancestor", oid, head])?;
                Ok((runner, reply.exit_code))
            },
            |runner, oid| {
                retain_ref(
                    runner,
                    root,
                    &format!("refs/chrono-worktree/retained-head/{oid}"),
                    oid,
                )?;
                Ok(runner)
            },
        )?;
        let stable = r.checkout_identity(path)?;
        let files = ignored_files(r, path, &policy.retained_ignored_directories, limit)?;
        let current = store_ignored(r, path, &custody, files)?;
        let (attached, pending) = super::unchanged_source(
            &id.head,
            &stable.head,
            &id.branch,
            &stable.branch,
            id.metadata == stable.metadata,
            original.as_deref(),
            current.as_deref(),
        );
        let leased = coordinator.stable().is_ok() && checkout.stable().is_ok();
        super::removal_gate(false, age_reason.is_none(), leased, attached, pending)?;
        if !allocation_released(
            r,
            root,
            &stable.metadata,
            Some(&stable.branch),
            &stable.head,
            policy,
            named,
        )? {
            return Ok(Outcome::Retained(format!(
                "unfinished operation: {ALLOCATION_PENDING}"
            )));
        }
        let relative = path.to_str().ok_or("non-UTF8 checkout")?;
        let stamp = RemovalIntent::new(
            path,
            &id.metadata,
            &id.head,
            &retained_head,
            item["retained_ignored_ref"].as_str(),
        )?;
        let timeout = policy
            .removal_timeout_seconds
            .unwrap_or(r.config.timeout_seconds);
        super::recorded_removal(
            || stamp.save(&id.metadata),
            || {
                if let Err(error) = r.remove_host_checkout(root, relative, timeout) {
                    item["git_directory"] = json!(id.metadata);
                    item["git_pointer_exists"] = json!(pointer.try_exists().ok());
                    item["retained_head_ref"] = json!(retained_head);
                    item["registration"] = json!(r.inventory(root).ok().and_then(|rows| {
                        rows.into_iter()
                            .find(|entry| entry.get("worktree") == row.get("worktree"))
                    }));
                    return Err(error);
                }
                Ok(())
            },
        )?;
        super::confirm_removal(
            r,
            false,
            path.try_exists().map_err(|e| e.to_string())?,
            |r| {
                let present = r.inventory(root)?.iter().any(|row| {
                    row.get("worktree")
                        .is_some_and(|p| PathBuf::from(p) == path)
                });
                Ok((r, present))
            },
            |r| Ok(r.oid(root, &retained_head)? == id.head),
        )?;
        Ok(Outcome::Removed)
    }

    const INTENT: &str = "chrono-worktree-host-removal.json";

    #[derive(serde::Serialize, serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct RemovalIntent {
        path: PathBuf,
        head: String,
        retained_head: String,
        ignored_ref: Option<String>,
        checkout_identity: (u64, u64),
        registration_identity: (u64, u64),
    }

    // verus-boundary 5817b416a2c668d7bd3e942ff3927d566ca9925039849c6b3f36eeed25ededfb Apply physical_directory to native symlink metadata and Unix identity fields.
    fn directory_identity(path: &Path) -> Result<(u64, u64), String> {
        let meta = path.symlink_metadata().map_err(|e| e.to_string())?;
        super::physical_directory(meta.is_dir(), meta.dev(), meta.ino())
    }

    impl RemovalIntent {
        // verus-boundary cc9cd1277d9d4cab779d7643c944b7d70d794f3c3881c11be745fa9ec9c8b8aa Copy native removal intent fields with intent_directories and both directory_identity observations.
        pub fn new(
            path: &Path,
            metadata: &Path,
            head: &str,
            retained_head: &str,
            ignored_ref: Option<&str>,
        ) -> Result<Self, String> {
            let (checkout_identity, registration_identity) =
                super::intent_directories(directory_identity(path), || {
                    directory_identity(metadata)
                })?;
            Ok(Self {
                path: path.to_owned(),
                head: head.to_owned(),
                retained_head: retained_head.to_owned(),
                ignored_ref: ignored_ref.map(str::to_owned),
                checkout_identity,
                registration_identity,
            })
        }

        // verus-boundary da518adf543c96c7adc4e66fc44822c6b4bb0c2c960440eeef8004925bc3053e Bind persist_intent to serialization, sync and publication via a temporary file beside its target.
        pub fn save(&self, metadata: &Path) -> Result<(), String> {
            let path = crate::document::no_symlink_parents(metadata, INTENT)?;
            let mut file = tempfile::NamedTempFile::new_in(metadata).map_err(|e| e.to_string())?;
            let written = serde_json::to_writer(file.as_file_mut(), self)
                .map(|()| file)
                .map_err(|e| e.to_string());
            super::persist_intent(
                written,
                |file| file.as_file().sync_all().map_err(|e| e.to_string()),
                |file| file.persist(path).map(drop).map_err(|e| e.to_string()),
            )
        }
    }

    /// A failed native removal can unlink .git before it finishes deleting the
    /// payload. Preserve every remaining byte and let Git remove only the now
    /// absent worktree registration. A prunable row alone never authorizes this.
    // verus-boundary 4adf7ea52f5045d30e7aaa8e41108783776677a1bcd9e760551fb34ef1d5b3a5 Bind Git and filesystem evidence to recovery_path, pending_marker, intent_matches, recovery_branch, recovery_ref, preserve_residue, move_residue, unregister_checkout and confirm_removal.
    fn recover_registration(
        r: &mut Runner,
        root: &Path,
        common: &Path,
        path: &Path,
        row: &Row,
        policy: &Policy,
        coordinator: &Lease,
        checkout: &Lease,
        item: &mut Value,
    ) -> Result<Outcome, String> {
        let refused = |reason: &str| Ok(Outcome::Retained(reason.into()));
        let parent = path.parent().ok_or("checkout has no physical parent")?;
        if parent.canonicalize().map_err(|e| e.to_string())? != parent {
            return refused("checkout parent changed");
        }
        let Some(residue) = super::recovery_path(
            path.symlink_metadata()
                .map(|m| m.is_dir())
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )?
        else {
            return refused("checkout is not a physical directory");
        };
        let pointer = path.join(".git");
        if super::pending_marker(
            pointer
                .symlink_metadata()
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )?
        .is_some()
        {
            return refused("checkout contains a Git pointer or replacement repository");
        }
        let Some(metadata) = linked_admin(common, &pointer)? else {
            return refused("registration backlink must uniquely identify this checkout");
        };
        let metadata = metadata.as_path();
        let intent_path = crate::document::no_symlink_parents(metadata, INTENT)?;
        let Some(bytes) = super::pending_marker(
            std::fs::read(&intent_path)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )?
        else {
            return refused("registration has no interrupted host removal");
        };
        let intent: RemovalIntent = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
        if !super::intent_matches(
            intent.path == path,
            residue,
            || Ok(intent.registration_identity == directory_identity(metadata)?),
            || Ok(intent.checkout_identity == directory_identity(path)?),
        )? {
            return refused("interrupted removal identifies a different checkout");
        }
        let native_common = r.text(
            metadata,
            &["rev-parse", "--path-format=absolute", "--git-common-dir"],
        )?;
        let head = row.get("HEAD").ok_or("registration has no HEAD")?;
        let branch = row.get("branch");
        if !super::recovery_ref(Path::new(native_common.trim_end()) == common, head, || {
            r.oid(metadata, "HEAD")
        })? {
            return refused("registered source identity changed");
        }
        let observed = r.command(metadata, &["symbolic-ref", "--quiet", "HEAD"])?;
        let retained = match super::recovery_branch(
            branch.map(String::as_str),
            branch.is_some_and(|b| b.starts_with("refs/heads/")),
            observed.exit_code,
            observed.stdout.trim_end(),
            row.contains_key("detached"),
        ) {
            Some(false) => branch.ok_or("registration has no branch")?.clone(),
            Some(true) => format!("refs/chrono-worktree/retained-head/{head}"),
            None => return refused("registered branch differs from its metadata"),
        };
        if !super::recovery_ref(
            intent.head == *head && intent.retained_head == retained,
            head,
            || r.oid(root, &retained),
        )? {
            return refused("registered HEAD needs its retained reference");
        }
        if let Some(reference) = &intent.ignored_ref {
            let tree = reference
                .strip_prefix("refs/chrono-worktree/retained-ignored/")
                .ok_or("invalid retained ignored tree")?;
            crate::facts::full_oid(tree)?;
            let custody =
                crate::document::no_symlink_parents(common, "chrono-worktree-retained-files.git")?;
            super::verify_ignored_ref(&r.oid(&custody, reference)?, tree)?;
            item["retained_ignored_repository"] = json!(custody);
            item["retained_ignored_ref"] = json!(reference);
        }
        // Even an interrupted index transaction is retained in the original
        // registration until its owner has completed it.
        if super::unfinished(
            &[
                "index.lock",
                "MERGE_HEAD",
                "CHERRY_PICK_HEAD",
                "REVERT_HEAD",
                "rebase-merge",
                "rebase-apply",
                "BISECT_START",
                "sequencer",
            ],
            |name| metadata.join(name).try_exists().map_err(|e| e.to_string()),
        )?
        .is_some()
        {
            return refused("checkout metadata contains an unfinished operation");
        }
        if !allocation_released(
            r,
            root,
            metadata,
            branch.map(String::as_str),
            head,
            policy,
            true,
        )? {
            return refused("checkout metadata contains an unfinished allocation");
        }
        // Preserve the entire administration directory as well: the index and
        // HEAD reflog can contain work that a branch reference does not cover.
        let keeper = tempfile::Builder::new()
            .prefix(".chrono-worktree-recovery-")
            .tempdir_in(parent)
            .map_err(|e| e.to_string())?
            .keep();
        item["recovery_directory"] = json!(keeper);
        super::preserve_residue(
            residue,
            || copy_metadata(metadata, &keeper.join("git-metadata")),
            || Ok(r.inventory(root)?.contains(row) && r.oid(metadata, "HEAD")? == *head),
            || coordinator.stable(),
            || checkout.stable(),
            || {
                super::move_residue(
                    matches!(pointer.symlink_metadata(),Err(e) if e.kind()==std::io::ErrorKind::NotFound),
                    || Ok(directory_identity(path)? == intent.checkout_identity),
                    || std::fs::rename(path, keeper.join("checkout")).map_err(|e| e.to_string()),
                )
            },
        )?;
        let pending_source =
            !matches!(path.symlink_metadata(), Err(e) if e.kind()==std::io::ErrorKind::NotFound);
        let leased = coordinator.stable().is_ok() && checkout.stable().is_ok();
        let attached = r.inventory(root)?.contains(row)
            && r.oid(metadata, "HEAD")? == *head
            && directory_identity(metadata)? == intent.registration_identity;
        super::unregister_checkout(leased, attached, pending_source, || {
            let relative = path.to_str().ok_or("non-UTF8 checkout")?;
            r.git(root, &["worktree", "remove", "--", relative])
                .map(|_| ())
        })?;
        super::confirm_removal(
            r,
            true,
            false,
            |r| {
                let present = r
                    .inventory(root)?
                    .iter()
                    .any(|entry| entry.get("worktree") == row.get("worktree"));
                Ok((r, present))
            },
            |r| Ok(r.oid(root, &retained)? == *head),
        )?;
        Ok(Outcome::Removed)
    }

    // verus-boundary e50d210eeb1e741ae247a153e9ffe2713f4e7867253ca858cca53bb004894499 Apply metadata_copy to native directory enumeration, recursive descent and regular file copying.
    fn copy_metadata(source: &Path, destination: &Path) -> Result<(), String> {
        std::fs::create_dir(destination).map_err(|e| e.to_string())?;
        for entry in std::fs::read_dir(source).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let target = destination.join(entry.file_name());
            let file_type = entry.file_type().map_err(|e| e.to_string())?;
            super::metadata_copy(
                file_type.is_dir(),
                file_type.is_file(),
                || {
                    std::fs::copy(entry.path(), &target)
                        .map(|_| ())
                        .map_err(|e| e.to_string())
                },
                || copy_metadata(&entry.path(), &target),
            )?;
        }
        Ok(())
    }

    // verus-boundary f906ce84b17756b95914227b443efc24a9106c6c2f49ec6f1baa06bf82ffc836 Bind native show-ref, conditional update-ref and symbolic-ref observations to prepare_retained and check_retained.
    fn retain_ref(r: &mut Runner, root: &Path, reference: &str, oid: &str) -> Result<(), String> {
        let exists = r.command(root, &["show-ref", "--verify", "--quiet", reference])?;
        super::prepare_retained(exists.exit_code, || {
            r.git(
                root,
                &[
                    "update-ref",
                    "--no-deref",
                    reference,
                    oid,
                    &"0".repeat(oid.len()),
                ],
            )
            .map(|_| ())
        })?;
        let symbolic = r.command(root, &["symbolic-ref", "--quiet", reference])?;
        super::check_retained(symbolic.exit_code, oid, || r.oid(root, reference))
    }

    #[derive(Default)]
    pub(crate) struct Directory {
        entries: BTreeMap<String, (String, String)>,
        directories: BTreeMap<String, Directory>,
    }

    impl Directory {
        // verus-boundary 35f7e629803ec655685dccaa1340467b29fc3ff6c1e9ce696396851609e62b06 Use tree_insert to dispatch native path components to child maps or unique file entries.
        pub(crate) fn insert(&mut self, path: &str, mode: &str, oid: &str) -> Result<(), String> {
            super::tree_insert(
                self,
                path.split_once('/'),
                |dir, (first, rest)| {
                    dir.directories
                        .entry(first.to_owned())
                        .or_default()
                        .insert(rest, mode, oid)
                },
                |dir| {
                    dir.entries
                        .insert(path.to_owned(), (mode.to_owned(), oid.to_owned()))
                        .is_some()
                },
            )
        }

        // verus-boundary 39651a6c8582566b82c93eb29e80247e045fe93a3989221892d880e1f19d5aea Serialize ordered native Git tree entries and apply stored_tree to the mktree exit, error and OID.
        pub(crate) fn store(self, r: &mut Runner, path: &Path) -> Result<String, String> {
            let mut input = Vec::new();
            for (name, (mode, oid)) in self.entries {
                input.extend_from_slice(format!("{mode} blob {oid}\t{name}\0").as_bytes());
            }
            for (name, dir) in self.directories {
                let oid = dir.store(r, path)?;
                input.extend_from_slice(format!("040000 tree {oid}\t{name}\0").as_bytes());
            }
            let result = r.input(path, &["mktree", "-z"], &input)?;
            super::stored_tree(
                result.exit_code,
                &result.stderr,
                result.stdout.trim(),
                |oid| crate::facts::full_oid(oid).map(|_| ()),
            )
            .map(str::to_owned)
        }
    }

    // verus-boundary b8e3214252097eb55f287351fdb06047fa26d5efef35857e709720c7817dd020 Check configured roots with event_pass and dispatch native NUL records and Unix metadata through ignored_mode.
    fn ignored_files(
        r: &mut Runner,
        path: &Path,
        roots: &[String],
        limit: usize,
    ) -> Result<Vec<(String, &'static str)>, String> {
        use std::os::unix::fs::PermissionsExt;
        super::event_pass(roots, |root| {
            crate::document::relative_path(root).map(|_| ())
        })?;
        let data = r.index_observation(
            path,
            &[
                "ls-files",
                "--others",
                "--ignored",
                "--exclude-standard",
                "-z",
            ],
            limit,
        )?;
        let text = std::str::from_utf8(&data)
            .map_err(|_| "ignored path is not UTF-8; checkout retained")?;
        text.split_terminator('\0')
            .map(|name| {
                let declared = roots
                    .iter()
                    .any(|prefix| Path::new(name).starts_with(prefix));
                let mode = super::ignored_mode(name, declared, || {
                    let file = crate::document::no_symlink_parents(path, name)?;
                    let meta = file.symlink_metadata().map_err(|e| e.to_string())?;
                    Ok((meta.is_file(), meta.permissions().mode()))
                })?;
                Ok((name.to_owned(), mode))
            })
            .collect()
    }

    // verus-boundary d40c9e3a1dc9312acaf297305b6a9f55ffb123b869655ce9fdc564192f6a6c33 Bind the private Git database to custody_ready and custody_identity and feed hash-object batches to replay_entries, blob_count and tree_insert.
    fn store_ignored(
        r: &mut Runner,
        path: &Path,
        custody: &Path,
        files: Vec<(String, &'static str)>,
    ) -> Result<Option<String>, String> {
        if files.is_empty() {
            return Ok(None);
        }
        // Ignored bytes belong to this clone. The host repository's refs and
        // transport never have access to this independent object database.
        let r = super::custody_ready(r, custody.try_exists().map_err(|e| e.to_string())?, |r| {
            let format = r.text(path, &["rev-parse", "--show-object-format"])?;
            let custody_path = custody.to_str().ok_or("non-UTF8 local custody path")?;
            r.git(
                path,
                &[
                    "init",
                    "--bare",
                    "--template=",
                    &format!("--object-format={}", format.trim()),
                    "--",
                    custody_path,
                ],
            )?;
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(custody, std::fs::Permissions::from_mode(0o700))
                .map_err(|e| e.to_string())?;
            Ok(r)
        })?;
        let actual = r.text(custody, &["rev-parse", "--absolute-git-dir"])?;
        super::custody_identity(Path::new(actual.trim_end()) == custody, || {
            Ok(r.text(custody, &["rev-parse", "--is-bare-repository"])?
                .trim()
                == "true")
        })?;
        let (tree, r) = crate::verified_lifecycle::replay_entries(
            (Directory::default(), r),
            files.len().div_ceil(64),
            |(tree, r), i| {
                let start = i * 64;
                let batch = &files[start..files.len().min(start + 64)];
                let mut argv = vec!["hash-object", "-w", "--no-filters", "--"];
                let paths = batch
                    .iter()
                    .map(|(name, _)| path.join(name))
                    .collect::<Vec<_>>();
                for file in &paths {
                    argv.push(file.to_str().ok_or("non-UTF8 ignored file")?);
                }
                let result = r.text(custody, &argv)?;
                let ids: Vec<_> = result.lines().collect();
                super::blob_count(batch.len(), ids.len())?;
                let tree =
                    crate::verified_lifecycle::replay_entries(tree, batch.len(), |mut tree, i| {
                        let (name, mode) = &batch[i];
                        crate::facts::full_oid(ids[i])?;
                        tree.insert(name, mode, ids[i])?;
                        Ok::<_, String>(tree)
                    })?;
                Ok::<_, String>((tree, r))
            },
        )?;
        Ok(Some(tree.store(r, custody)?))
    }
}
