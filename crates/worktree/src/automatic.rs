//! Opt-in lifecycle cleanup with explicit terminal and kernel-quiescent cache phases.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::facts;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
#[path = "automatic/owner_deployment.rs"]
mod owner_deployment;
pub use owner_deployment::{absent_attachment_conflict, known_absent_enrollment};

verus! {

fn value_step(index:usize,count:usize,known:bool,nonempty:bool,repeated:bool) -> (next:Result<usize,&'static str>)
    ensures if index+1<count && known && nonempty && !repeated {next.is_ok() && next->Ok_0==index+2}
        else {next==Err::<usize,&str>("unknown, repeated or missing lifecycle argument")},
{
    if index>=count || count-index<2 || !known || !nonempty || repeated {
        return Err("unknown, repeated or missing lifecycle argument");
    }
    Ok(index+2)
}


pub fn scope_allowed(op:&str,scope:bool,digest:bool,path:bool) -> (ok:bool)
    ensures ok==((!digest || scope) && (!scope || op@=="maintain"@) &&
        (op@!="maintain"@ || !path) && (op@!="migrate"@ || path)),
{ (!digest || scope) && (!scope || op=="maintain") && (op!="maintain" || !path) && (op!="migrate" || path) }

pub fn bootstrap_allowed(op:&str,config:bool,result:bool,digest:bool,path:bool) -> (ok:bool)
    ensures ok==if op@=="deploy-owner"@ {config && result && digest && !path}
        else if op@=="bootstrap"@ {config && !result && !digest && !path}
        else {!config && !result && !digest},
{
    if op=="deploy-owner" {config && result && digest && !path}
    else if op=="bootstrap" {config && !result && !digest && !path}
    else {!config && !result && !digest}
}

fn use_allowed(op:&str,path:bool,unit:bool,collect:bool,operation:bool,retained:bool,
    cache:bool,fixtures:bool,producer:bool) -> (ok:bool)
    ensures ok==((!unit || (op@=="check"@ && !collect)) && (!path || op@!="check"@)
        && (operation==(op@=="use"@)) && (!retained || op@=="finish"@)
        && (!(cache || fixtures || producer) || op@=="migrate"@)),
{
    (!unit || (op=="check" && !collect)) && (!path || op!="check")
        && (operation==(op=="use")) && (!retained || op=="finish")
        && (!(cache || fixtures || producer) || op=="migrate")
}

fn terminal_option(adopt:bool,op:&str) -> (valid:bool)
    ensures valid==if adopt {op@=="migrate"@} else {op@=="finish"@},
{ if adopt {op=="migrate"} else {op=="finish"} }

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum ManagedRequest<'a> { Check, Bootstrap(&'a str), Registered(&'a str) }

/// Scope follows the selected command. A named operation can have the same
/// spelling as a built-in scope and still requires an enrolled worktree.
pub fn managed_request<'a>(op:&str, policy:Option<&'a str>, name:Option<&'a str>)
    -> (out:Option<(ManagedRequest<'a>, &'a str)>)
    ensures if op@=="check"@ {
        out matches Some((ManagedRequest::Check, scope)) && scope@=="validate.delta"@
    } else if op@=="bootstrap"@ {
        match policy {
            Some(path) => out matches Some((ManagedRequest::Bootstrap(p), scope))
                && p==path && scope@=="bootstrap.build"@,
            None => out is None,
        }
    } else if op@=="use"@ {
        match name {
            Some(id) => out==Some((ManagedRequest::Registered(id),id)),
            None => out is None,
        }
    } else { out is None },
{
    if op=="check" { return Some((ManagedRequest::Check,"validate.delta")); }
    if op=="bootstrap" { return Some((ManagedRequest::Bootstrap(policy?),"bootstrap.build")); }
    if op=="use" { let id=name?; return Some((ManagedRequest::Registered(id),id)); }
    None
}

pub fn managed_entry(request:&ManagedRequest, entry:Option<usize>, main:bool)
    -> (out:Result<Option<usize>,&'static str>)
    ensures if entry is Some || (main && !(request is Registered)) {
        out==Ok::<Option<usize>,&str>(entry)
    } else {
        out==Err::<Option<usize>,&str>("managed use requires an enrolled worktree")
    },
{
    if entry.is_none() && (!main || matches!(request,ManagedRequest::Registered(_))) {
        return Err("managed use requires an enrolled worktree");
    }
    Ok(entry)
}

pub fn managed_command<'a,T,C,B,U>(request:&ManagedRequest<'a>, check:C, bootstrap:B, registered:U)
    -> (out:T)
    where C:FnOnce()->T, B:FnOnce(&'a str)->T, U:FnOnce(&'a str)->T,
    requires match *request {
        ManagedRequest::Check => check.requires(()),
        ManagedRequest::Bootstrap(path) => bootstrap.requires((path,)),
        ManagedRequest::Registered(id) => registered.requires((id,)),
    },
    ensures match *request {
        ManagedRequest::Check => check.ensures((),out),
        ManagedRequest::Bootstrap(path) => bootstrap.ensures((path,),out),
        ManagedRequest::Registered(id) => registered.ensures((id,),out),
    },
{
    match request {
        ManagedRequest::Check => check(),
        ManagedRequest::Bootstrap(path) => bootstrap(path),
        ManagedRequest::Registered(id) => registered(id),
    }
}

fn cache_start(vacant:bool,anchor:bool,adopted:bool) -> (admit:bool)
    ensures admit==(vacant && anchor && adopted),
{ vacant && anchor && adopted }

fn unsealed_birth(birth:bool,sealed:bool,recovered:bool) -> (reconcile:bool)
    ensures reconcile==(birth && !sealed && !recovered),
{ birth && !sealed && !recovered }

fn next_custody(pending:bool,published:bool) -> (advance:bool)
    ensures advance==(!pending || published),
{ !pending || published }

fn sync_after(op:&str,artifacts:bool,finished:bool) -> (sync:bool)
    ensures sync==(op@=="finish"@ && !artifacts && finished),
{ op=="finish" && !artifacts && finished }

pub fn reminder(known:bool,agent:bool,all:bool,shown:usize) -> (choice:(bool,bool))
    ensures choice.0==if known {agent} else {all}, choice.1==(choice.0 && shown<64),
{
    let required=if known {agent} else {all};
    (required,required && shown<64)
}

// The count is over matching rows, not positions in the input. Each step
// preserves the accumulated output or appends this row before advancing.
#[verifier::prophetic]
spec fn reminder_step<T,S,F:Fn(&T)->(bool,bool),W:Fn(S,&T)->S>(
    known:bool, flags:F, write:W, row:&T, prev:(usize,S), next:(usize,S),
) -> bool {
    exists|pair:(bool,bool)| #[trigger] flags.ensures((row,),pair) &&
        if (if known { pair.0 } else { pair.1 }) {
            next.0 == prev.0 + 1 &&
                if prev.0 < 64 { write.ensures((prev.1,row),next.1) } else { next.1 == prev.1 }
        } else { next == prev }
}

#[verifier::prophetic]
spec fn reminder_prefix<T,S,F:Fn(&T)->(bool,bool),W:Fn(S,&T)->S>(
    known:bool, rows:&[T], flags:F, write:W, initial:S, trace:Seq<(usize,S)>, n:usize,
) -> bool {
    trace.len()==n+1 && trace[0]==(0usize,initial) &&
    forall|i:int| 0<=i<n ==> #[trigger] reminder_step(
        known,flags,write,&rows@[i],trace[i],trace[i+1])
}

#[verifier::prophetic]
spec fn reminder_end<S,M:FnOnce(S,usize)->S,U:FnOnce(S)->S>(
    last:(usize,S), complete:bool, summary:M, scope:U, text:S, out:S,
) -> bool {
    (if last.0>64 { summary.ensures((last.1,last.0),text) } else { last.1==text }) &&
    (if complete { out==text } else { scope.ensures((text,),out) })
}

fn render_reminders<T,S,F,W,M,U>(
    rows:Option<&[T]>, known:bool, complete:bool, initial:S,
    flags:F, write:W, summary:M, scope:U,
) -> (out:S)
    where F:Fn(&T)->(bool,bool), W:Fn(S,&T)->S, M:FnOnce(S,usize)->S, U:FnOnce(S)->S,
    requires
        forall|row:&T| flags.requires((row,)),
        forall|s:S,row:&T| write.requires((s,row)),
        forall|s:S,n:usize| n>64 ==> summary.requires((s,n)),
        forall|s:S| scope.requires((s,)),
    ensures match rows {
        None => out==initial,
        Some(items) => exists|trace:Seq<(usize,S)>, text:S|
            reminder_prefix(known,items,flags,write,initial,trace,items.len()) &&
            #[trigger] reminder_end(trace.last(),complete,summary,scope,text,out),
    },
{
    let rows = match rows { Some(rows)=>rows, None=>return initial };
    let mut total=0usize;
    let mut text=initial;
    let mut i=0usize;
    let ghost mut trace=seq![(total,text)];
    while i<rows.len()
        invariant total<=i<=rows.len(),
            reminder_prefix(known,rows,flags,write,initial,trace,i),
            trace[i as int]==(total,text),
            forall|r:&T| flags.requires((r,)),
            forall|s:S,r:&T| write.requires((s,r)),
        decreases rows.len()-i,
    {
        let row=&rows[i];
        let pair=flags(row);
        assert(flags.ensures((row,),pair));
        let (required,show)=reminder(known,pair.0,pair.1,total);
        if required { total+=1; }
        if show { text=write(text,row); }
        proof {
            let before=trace;
            assert(reminder_step(known,flags,write,row,before[i as int],(total,text)));
            trace=before.push((total,text));
            assert forall|j:int| 0<=j<=i implies #[trigger] reminder_step(
                known,flags,write,&rows@[j],trace[j],trace[j+1]) by {
                if j<i { assert(reminder_step(known,flags,write,&rows@[j],before[j],before[j+1])); }
            }
        }
        i+=1;
    }
    assert(trace.last()==(total,text));
    if total>64 { text=summary(text,total); }
    let out=if complete { text } else { scope(text) };
    assert(reminder_prefix(known,rows,flags,write,initial,trace,rows.len()));
    assert(reminder_end(trace.last(),complete,summary,scope,text,out));
    out
}

// Preserve every exact match, including identical actions under different keys.
type NamedAction<'a,T> = (&'a T, Option<&'a str>);

spec fn matches_through<'a,T>(before:Seq<&'a T>, actions:Seq<NamedAction<'a,T>>, name:&str, n:nat)
    -> Seq<&'a T>
    decreases n,
{
    if n == 0 { before } else {
        let prior = matches_through(before, actions, name, (n-1) as nat);
        let action = actions[n-1];
        if action.1.is_some() && action.1.unwrap()@ == name@ { prior.push(action.0) } else { prior }
    }
}

fn append_matches<'a,T>(mut found:Vec<&'a T>, actions:Vec<NamedAction<'a,T>>, name:&str)
    -> (out:Vec<&'a T>)
    ensures out@ == matches_through(found@, actions@, name, actions@.len()),
{
    let ghost initial = found@;
    let mut i = 0;
    while i < actions.len()
        invariant i <= actions.len(), found@ == matches_through(initial, actions@, name, i as nat),
        decreases actions.len() - i,
    {
        let (action, operation) = actions[i];
        if let Some(op) = operation {
            if op == name { found.push(action); }
        }
        proof { reveal_with_fuel(matches_through, 2); }
        assert(found@ == matches_through(initial, actions@, name, (i+1) as nat));
        i += 1;
    }
    found
}

#[verifier::prophetic]
spec fn action_step<'a,T,F:Fn(&'a T)->Option<Vec<NamedAction<'a,T>>>>(
    row:&'a T, project:F, name:&str, before:Seq<&'a T>, after:Seq<&'a T>,
) -> bool {
    exists|a:Vec<NamedAction<'a,T>>| #[trigger] project.ensures((row,), Some(a))
        && after == matches_through(before, a@, name, a@.len())
}

#[verifier::prophetic]
spec fn action_prefix<'a,T,F:Fn(&'a T)->Option<Vec<NamedAction<'a,T>>>>(
    items:&'a [T], project:F, name:&str, initial:Seq<&'a T>, states:Seq<Seq<&'a T>>,
) -> bool {
    states.len() > 0 && states[0] == initial && states.len() <= items.len()+1 &&
        forall|i:int| 0<=i<states.len()-1 ==> #[trigger] action_step(
            &items@[i],project,name,states[i],states[i+1])
}

#[verifier::prophetic]
spec fn scanned<'a,T,F:Fn(&'a T)->Option<Vec<NamedAction<'a,T>>>>(
    rows:Option<&'a [T]>, project:F, name:&str, initial:Seq<&'a T>, out:Result<Vec<&'a T>,&'static str>,
) -> bool {
    match rows {
        None => out == Err::<Vec<&T>,&str>("missing consuming command registrations"),
        Some(items) => exists|states:Seq<Seq<&'a T>>| #[trigger] action_prefix(items,project,name,initial,states) &&
            match out {
                Ok(v) => states.len() == items.len()+1 && v@ == states.last(),
                Err(e) => states.len() <= items.len() && e == "missing registered actions"
                    && project.ensures((&items@[states.len()-1],),None),
            },
    }
}

fn scan_actions<'a,T,F:Fn(&'a T)->Option<Vec<NamedAction<'a,T>>>>(
    rows:Option<&'a [T]>, project:F, name:&str, first:Vec<&'a T>,
) -> (out:Result<Vec<&'a T>,&'static str>)
    requires forall|row:&'a T| project.requires((row,)),
    ensures scanned(rows,project,name,first@,out),
{
    let Some(items) = rows else { return Err("missing consuming command registrations"); };
    let mut found = first;
    let ghost mut states = seq![first@];
    let mut i = 0;
    while i < items.len()
        invariant rows == Some(items), i <= items.len(), states.len() == i+1, states[0] == first@, states[i as int] == found@,
            forall|row:&'a T| project.requires((row,)),
            forall|j:int| 0<=j<i ==> #[trigger] action_step(&items@[j],project,name,states[j],states[j+1]),
        decreases items.len() - i,
    {
        let Some(actions) = project(&items[i]) else {
            assert(action_prefix(rows.unwrap(),project,name,first@,states));
            assert(project.ensures((&rows.unwrap()@[states.len()-1],),None));
            assert(scanned(rows,project,name,first@,Err::<Vec<&T>,&str>("missing registered actions")));
            return Err("missing registered actions");
        };
        found = append_matches(found, actions, name);
        assert(action_step(&items@[i as int],project,name,states[i as int],found@));
        proof {
            let previous = states;
            states = states.push(found@);
            assert forall|j:int| 0<=j<=i implies #[trigger] action_step(
                &items@[j],project,name,states[j],states[j+1]) by {
                if j<i { assert(previous[j+1]==states[j+1]); }
            }
        }
        i += 1;
    }
    assert(action_prefix(rows.unwrap(),project,name,first@,states));
    assert(scanned(rows,project,name,first@,Ok::<Vec<&T>,&str>(found)));
    Ok(found)
}

fn lookup_action<'a,T,F:Fn(&'a T)->Option<Vec<NamedAction<'a,T>>> + Copy>(
    projects:Option<&'a [T]>, scripts:Option<&'a [T]>, name:&str, project:F,
) -> (out:Result<&'a T,&'static str>)
    requires forall|row:&'a T| project.requires((row,)),
    ensures exists|p:Result<Vec<&'a T>,&'static str>| #[trigger] scanned(projects,project,name,seq![],p)
        && match p {
            Err(e) => out == Err::<&T,&str>(e),
            Ok(first) => exists|s:Result<Vec<&'a T>,&'static str>| #[trigger] scanned(scripts,project,name,first@,s)
                && match s {
                    Err(e) => out == Err::<&T,&str>(e),
                    Ok(all) => if all.len()==1 {out == Ok::<&T,&str>(all@[0])}
                        else {out == Err::<&T,&str>("managed use requires one exact registered project/script operation")},
                },
        },
{
    let selected = scan_actions(projects, project, name, Vec::new())?;
    let selected = scan_actions(scripts, project, name, selected)?;
    registered_operation(selected)
}

pub fn registered_operation<T>(items:Vec<T>) -> (out:Result<T,&'static str>)
    ensures if items@.len()==1 {out==Ok::<T,&str>(items@[0])} else {
        out==Err::<T,&str>("managed use requires one exact registered project/script operation")},
{
    let mut found=items;
    if found.len()!=1 {return Err("managed use requires one exact registered project/script operation");}
    Ok(found.pop().unwrap())
}

fn registered_tool<'a,T,F>(tools:&'a [T],matches:F) -> (out:Result<&'a T,&'static str>)
    where F:Fn(&T)->bool,
    requires forall|t:&T| matches.requires((t,)),
    ensures match out {
        Ok(t)=>exists|i:int| 0<=i<tools@.len() && *t==tools@[i] &&
            matches.ensures((t,),true) && (forall|j:int| 0<=j<i ==> matches.ensures((&tools@[j],),false)),
        Err(e)=>e=="consuming tool is not registered" &&
            (forall|j:int| 0<=j<tools@.len() ==> matches.ensures((&tools@[j],),false)),
    },
{
    let mut i=0usize;
    while i<tools.len()
        invariant i<=tools@.len(),forall|t:&T| matches.requires((t,)),
            forall|j:int| 0<=j<i ==> matches.ensures((&tools@[j],),false),
        decreases tools@.len()-i,
    {
        let tool=&tools[i];
        if matches(tool) {return Ok(tool);}
        i+=1;
    }
    Err("consuming tool is not registered")
}

/// A missing program takes precedence over any argument decoding error.
fn action_inputs<'a,T,F,P,D>(
    tools: Option<&'a [T]>, matches: F, program: P, decode: D,
) -> (out: Result<(&'a str, Vec<String>), String>)
    where F: Fn(&T) -> bool, P: FnOnce(&'a T) -> Option<&'a str>,
          D: FnOnce() -> Result<Vec<String>,String>,
    requires forall|t:&T| matches.requires((t,)),
        forall|t:&'a T| program.requires((t,)),
        decode.requires(()),
    ensures match tools {
        None => out.is_err() && out->Err_0@ == "missing registered tools"@,
        Some(rows) =>
            (out.is_err() && out->Err_0@ == "consuming tool is not registered"@
                && forall|j:int| 0 <= j < rows.len() ==> matches.ensures((&rows@[j],),false))
            || exists|i:int| 0 <= i < rows.len()
                && #[trigger] matches.ensures((&rows@[i],),true)
                && (forall|j:int| 0 <= j < i ==> matches.ensures((&rows@[j],),false))
                && match out {
                    Ok((path,args)) => program.ensures((&rows@[i],),Some(path))
                        && decode.ensures((),Ok(args)),
                    Err(e) => (program.ensures((&rows@[i],),None) && e@ == "registered program"@)
                        || ((exists|path:&str| program.ensures((&rows@[i],),Some(path)))
                            && decode.ensures((),Err(e))),
                },
    },
{
    let Some(rows) = tools else { return Err("missing registered tools".to_string()); };
    let tool = match registered_tool(rows, matches) {
        Ok(t) => t,
        Err(e) => return Err(e.to_string()),
    };
    let path = program(tool);
    let result = selected_inputs(path, decode);
    proof {
        if path.is_some() {
            assert(program.ensures((tool,),Some(path.unwrap())));
        }
    }
    result
}

pub fn selected_inputs<'a,D:FnOnce()->Result<Vec<String>,String>>(
    program:Option<&'a str>, decode:D,
) -> (out:Result<(&'a str,Vec<String>),String>)
    requires program.is_some() ==> decode.requires(()),
    ensures match program {
        None => out.is_err() && out->Err_0@ == "registered program"@,
        Some(path) => match out {
            Ok((p,args)) => p == path && decode.ensures((),Ok(args)),
            Err(e) => decode.ensures((),Err(e)),
        },
    },
{
    let Some(path) = program else { return Err("registered program".to_string()); };
    Ok((path, decode()?))
}

fn bootstrap_location(relative:Result<(),String>,path:&[u8]) -> (out:Result<(),String>)
    ensures match relative {
        Err(err)=>out==Err::<(),String>(err),
        Ok(())=>if super::rebind::path_within_spec(path@,b".chrono-harness/ci/"@) {
            out.is_ok()
        } else { out.is_err() && out->Err_0@=="bootstrap configuration must be a registered CI policy"@ },
    },
{
    relative?;
    if !super::rebind::path_within(path,b".chrono-harness/ci/") {
        return Err("bootstrap configuration must be a registered CI policy".to_string());
    }
    Ok(())
}

fn bootstrap_entry<'a>(schema:Option<&str>,participation:bool,script:Option<&'a str>)
    -> (out:Result<&'a str,String>)
    ensures if !participation || schema.is_none() || schema->Some_0@!="chrono-bootstrap/v1"@ {
        out.is_err() && out->Err_0@=="bootstrap has not adopted participation"@
    } else { match script {
        None=>out.is_err() && out->Err_0@=="bootstrap entrypoint script"@,
        Some(path)=>out==Ok::<&str,String>(path),
    } },
{
    if !matches!(schema,Some(s) if s=="chrono-bootstrap/v1") || !participation {
        return Err("bootstrap has not adopted participation".to_string());
    }
    match script {
        Some(path)=>Ok(path),
        None=>Err("bootstrap entrypoint script".to_string()),
    }
}

/// Check both owners before reading any script bytes. A policy's FILEMAP
/// entry supplies no authority for its script, even at the same commit.
fn bootstrap_script<'a,F,V>(relative:Result<(),String>,policy:&'a str,script:&'a str,head:&'a str,
    registered:F,verify:V) -> (out:Result<(),String>)
    where F:Fn(&'a str)->Result<(),String>, V:FnOnce(&'a str,&'a str)->Result<(),String>,
    requires
        relative.is_ok() ==> registered.requires((policy,)),
        relative.is_ok() && registered.ensures((policy,),Ok(())) ==> registered.requires((script,)),
        relative.is_ok() && registered.ensures((policy,),Ok(())) && registered.ensures((script,),Ok(()))
            ==> verify.requires((head,script)),
    ensures match relative {
        Err(e)=>out==Err::<(),String>(e),
        Ok(())=>(out.is_err() && registered.ensures((policy,),out)) ||
            (registered.ensures((policy,),Ok(())) && ((out.is_err() && registered.ensures((script,),out))
                || (registered.ensures((script,),Ok(())) && verify.ensures((head,script),out)))),
    },
{
    relative?;
    registered(policy)?;
    registered(script)?;
    verify(head,script)
}

fn bootstrap_bytes(local:&[u8], committed:Result<Vec<u8>,String>, mismatch:&str)
    -> (out:Result<(),String>)
    ensures match committed {
        Err(e)=>out==Err::<(),String>(e),
        Ok(bytes)=>if local@==bytes@ {out.is_ok()} else {out.is_err() && out->Err_0@==mismatch@},
    },
{
    let bytes=committed?;
    if facts::equal_bytes(local,&bytes) {Ok(())} else {Err(mismatch.to_string())}
}

fn bootstrap_argv<'a>(script:&'a str,root:&'a str,policy:&'a str) -> (out:Vec<&'a str>)
    ensures out@==seq![script,root,policy],
{
    let mut argv=Vec::new();
    argv.push(script);
    argv.push(root);
    argv.push(policy);
    argv
}

fn attachment_from_git<T,F:FnOnce(String)->Result<T,String>>(metadata:Result<String,String>,bind:F)
    -> (out:Result<T,String>)
    requires metadata.is_ok() ==> bind.requires((metadata->Ok_0,)),
    ensures match metadata { Err(e)=>out==Err::<T,String>(e), Ok(m)=>bind.ensures((m,),out) },
{ bind(metadata?) }

fn canonical_adopted(operation:&str,argv:&[String]) -> (ok:bool)
    ensures ok==(operation@=="worktree.check"@ && argv@.len()==1 && argv@[0]@=="check"@),
{ operation=="worktree.check" && argv.len()==1 && argv[0].as_str()=="check" }

/// The participation query describes the base check. Selection belongs to
/// the invocation and must survive the handoff to that same command.
pub fn check_arguments(collect:bool,unit:Option<&str>) -> (argv:Vec<String>)
    ensures
        argv@.len() == (if collect {2nat} else if unit.is_some() {3} else {1}),
        argv@[0]@ == "check"@,
        collect ==> argv@[1]@ == "--collect"@,
        !collect && unit.is_some() ==> argv@[1]@ == "--unit"@ && argv@[2]@ == unit.unwrap()@,
{
    let mut argv=Vec::new();
    argv.push("check".to_string());
    if collect {
        argv.push("--collect".to_string());
    } else if let Some(name)=unit {
        argv.push("--unit".to_string());
        argv.push(name.to_string());
    }
    argv
}

pub fn participating_check<T,F>(built:Result<T,String>,query:F) -> (out:Result<T,String>)
    where F:FnOnce(&T)->Result<Option<(String,Vec<String>)>,String>,
    requires built.is_ok() ==> query.requires((&built.unwrap(),)),
    ensures match built {
        Err(e) => out == Err::<T,String>(e),
        Ok(command) => exists|answer:Result<Option<(String,Vec<String>)>,String>|
            #[trigger] query.ensures((&command,),answer) && match answer {
                Err(e) => out == Err::<T,String>(e),
                Ok(None) => out.is_err() && out->Err_0@ ==
                    "canonical check has not adopted worktree participation"@,
                Ok(Some((op,args))) =>
                    if op@=="worktree.check"@ && args@.len()==1 && args@[0]@=="check"@ {
                        out == Ok::<T,String>(command)
                    } else {
                        out.is_err() && out->Err_0@ ==
                            "canonical participation must declare worktree.check with check argv"@
                    },
            },
    },
{
    let command=built?;
    let reply=query(&command);
    let Some((op,args))=reply? else {
        return Err("canonical check has not adopted worktree participation".to_string());
    };
    if !canonical_adopted(&op,&args) {
        return Err("canonical participation must declare worktree.check with check argv".to_string());
    }
    Ok(command)
}


fn resumes_import(status:&str,kind:Option<&str>,receipt:bool) -> (ok:bool)
    ensures ok==(status@=="active"@ && kind.is_some() && kind->Some_0@=="import"@ && receipt),
{ status=="active" && matches!(kind,Some(k) if k=="import") && receipt }

pub fn explicit_generation(same:bool,cache:bool,head:bool,artifacts:bool,uses:usize,pending:bool)
    -> (allow:bool)
    ensures allow==(same && !cache && head && !artifacts && uses==0 && !pending),
{ same && !cache && head && !artifacts && uses==0 && !pending }

fn explicit_admission(attempts:usize,caches:usize,pending:bool,branch:bool,retained:bool) -> (admit:bool)
    ensures admit==(attempts==0 && caches==0 && !pending && branch && retained),
{ attempts==0 && caches==0 && !pending && branch && retained }

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum RemovalAction { Dispose, ClearPending, KeepPending }

pub fn removal_action(cleaned:bool,absent:bool,removed:bool,unattempted:bool) -> (action:RemovalAction)
    ensures action==if cleaned && absent && removed {RemovalAction::Dispose}
        else if unattempted {RemovalAction::ClearPending} else {RemovalAction::KeepPending},
{
    if cleaned && absent && removed {RemovalAction::Dispose}
    else if unattempted {RemovalAction::ClearPending} else {RemovalAction::KeepPending}
}

fn admitted_attempt(path:bool,token:bool,terminal:bool) -> (valid:bool)
    ensures valid==(path && token && terminal),
{ path && token && terminal }

// Both publication and recovery must leave the pending record intact on rejection.
pub fn record_disposal<O,E,A,F:FnOnce()->Result<u64,String>>(
    owner:Option<O>, enrollment:Option<E>, existing:bool, attempts:&mut Vec<A>,
    attempt:A, status:&mut String, disposed_at:&mut Option<u64>, clock:F,
) -> (out:Result<(O,E),String>)
    requires clock.requires(()),
    ensures
        out.is_err() ==> final(attempts)@==old(attempts)@ && final(status)@==old(status)@
            && *final(disposed_at)==*old(disposed_at),
        out.is_ok() ==> owner==Some(out->Ok_0.0) && enrollment==Some(out->Ok_0.1)
            && final(attempts)@==seq![attempt] && final(status)@=="disposed"@
            && final(disposed_at).is_some() && clock.ensures((),Ok(final(disposed_at).unwrap())),
        if owner.is_none() {out.is_err() && out->Err_0@=="missing enrollment owner"@}
        else if enrollment.is_none() {out.is_err() && out->Err_0@=="invalid enrollment"@}
        else if old(attempts)@.len()!=(if existing {1int} else {0int}) {
            out.is_err() && out->Err_0@=="conflicting disposal attempt or enrollment status"@
        } else {out.is_err() ==> clock.ensures((),Err(out->Err_0))},
{
    let Some(owner)=owner else {return Err("missing enrollment owner".to_string());};
    let Some(enrollment)=enrollment else {return Err("invalid enrollment".to_string());};
    if attempts.len()!=(if existing {1usize} else {0usize}) {
        return Err("conflicting disposal attempt or enrollment status".to_string());
    }
    let seconds=clock()?;
    if existing {attempts[0]=attempt;} else {attempts.push(attempt);}
    assert(attempts@ =~= seq![attempt]);
    *status="disposed".to_string();
    *disposed_at=Some(seconds);
    Ok((owner,enrollment))
}

fn original_removal(schema:bool,cleanup:bool,cleaned:bool,absent:bool,removed:bool,manual:bool,
    source:bool,config:bool,digest:bool,destination:bool,branch:bool,head:bool,retained:bool,
    report:bool,token:bool,address:bool) -> (valid:bool)
    ensures valid==(schema && cleanup && cleaned && absent && removed && manual && source &&
        config && digest && destination && branch && head && retained && report && token && address),
{
    schema && cleanup && cleaned && absent && removed && manual && source &&
        config && digest && destination && branch && head && retained && report && token && address
}

fn recover_attempt(count:usize,terminal:bool,pending:bool,path:bool,token:bool,receipt:bool)
    -> (existing:Result<bool,&'static str>)
    ensures if count==0 && terminal && pending {existing==Ok::<bool,&str>(false)}
        else if count==1 && path && token && receipt {existing==Ok::<bool,&str>(true)}
        else {existing==Err::<bool,&str>("conflicting disposal attempt or enrollment status")},
{
    if count==0 && terminal && pending {return Ok(false);}
    if count==1 && path && token && receipt {return Ok(true);}
    Err("conflicting disposal attempt or enrollment status")
}

/// Filesystem syntax and the digest format come from the same native
/// projections as the producer. Both are mandatory before matching rows.
pub(crate) fn recorded_tool<'a>(path:Option<(&'a str,bool,bool,bool)>, hash:Option<(&'a str,bool)>)
    -> (out:(Option<&'a str>,Option<&'a str>))
    ensures out.0 == match path {
            Some((p,true,true,false)) => Some(p),
            _ => None,
        },
        out.1 == match hash {
            Some((d,true)) => Some(d),
            _ => None,
        },
{
    let path = match path {
        Some((text,absolute,name,nul)) if literal_path(absolute,nul) && name => Some(text),
        _ => None,
    };
    let hash = match hash { Some((d,true)) => Some(d), _ => None };
    (path,hash)
}

/// Resolve the observation against the recorded tool, without consulting
/// today's installation. Missing JSON fields cannot supply an identity.
pub(crate) struct GitProcess<'a> {
    pub(crate) exit: Option<i64>,
    pub(crate) failure_is_null: Option<bool>,
    pub(crate) joined: Option<bool>,
    pub(crate) executable: Option<&'a str>,
    pub(crate) digest: Option<&'a str>,
}

pub(crate) open spec fn recorded_git(
    path:Option<&str>, hash:Option<&str>, p:&GitProcess,
) -> bool {
    p.exit == Some(0i64) && p.failure_is_null == Some(true) && p.joined == Some(true)
        && path is Some && hash is Some
        && facts::names(p.executable,path.unwrap()@) && facts::names(p.digest,hash.unwrap()@)
}

pub(crate) fn git_process(path:Option<&str>, hash:Option<&str>, p:&GitProcess) -> (accept:bool)
    ensures accept == recorded_git(path,hash,p),
{
    let (Some(exe),Some(sha)) = (path,hash) else { return false; };
    p.exit == Some(0) && p.failure_is_null == Some(true) && p.joined == Some(true)
        && facts::identity_text(p.executable,exe) && facts::identity_text(p.digest,sha)
}

/// Match the original program and every argument in order. A missing
/// outer command cannot describe either checkout or removal.
pub(crate) fn git_invocation<T,F:Fn(&T,&T)->bool>(
    program:&T, command:Option<&[T]>, actual:Option<&[T]>, same:F,
) -> (out:Option<bool>)
    requires forall|a:&T,b:&T| same.requires((a,b)),
        forall|a:&T,b:&T,r:bool| #[trigger] same.ensures((a,b),r) ==> r == (*a == *b),
    ensures match command {
        None => out == None::<bool>,
        Some(args) => match actual {
            None => out == Some(false),
            Some(argv) => out == Some(argv@ == seq![*program] + args@),
        }
    },
{
    let Some(args) = command else { return None; };
    let Some(argv) = actual else { return Some(false); };
    if argv.len() == 0 || argv.len()-1 != args.len() || !same(program,&argv[0]) {
        return Some(false);
    }
    let mut i = 0usize;
    while i < args.len()
        invariant command == Some(args), actual == Some(argv),
            i <= args.len(), argv.len() == args.len()+1, argv@[0] == *program,
            forall|j:int| 0 <= j < i ==> argv@[j+1] == args@[j],
            forall|a:&T,b:&T| same.requires((a,b)),
            forall|a:&T,b:&T,r:bool| #[trigger] same.ensures((a,b),r) ==> r == (*a == *b),
        decreases args.len()-i,
    {
        let equal = same(&args[i],&argv[i+1]);
        assert(same.ensures((&args[i as int],&argv[i+1]),equal));
        if !equal {
            assert(argv@[i+1] != args@[i as int]);
            assert((seq![*program] + args@)[i+1] == args@[i as int]);
            assert(argv@ != seq![*program] + args@);
            return Some(false);
        }
        i += 1;
    }
    assert(argv@ =~= seq![*program] + args@);
    Some(true)
}

pub(crate) struct RemovalArguments {
    pub(crate) exact:bool,
    pub(crate) checkout:bool,
    pub(crate) checkout_cwd:bool,
    pub(crate) observed:bool,
    pub(crate) complete:bool,
    pub(crate) digest:bool,
    pub(crate) length:bool,
    pub(crate) coordinator:bool,
    pub(crate) coordinator_cwd:bool,
    pub(crate) remove:bool,
}

/// Only a successful, joined invocation of the recorded tool can provide
/// an observation. An unreadable argument list on that invocation is fatal.
pub(crate) fn removal_step<F:FnOnce()->Option<RemovalArguments>>(
    path:Option<&str>, hash:Option<&str>, p:&GitProcess, args:F,
) -> (out:Result<(bool,bool),String>)
    requires recorded_git(path,hash,p) ==> args.requires(()),
    ensures if !recorded_git(path,hash,p) { out == Ok::<_,String>((false,false)) }
        else { exists|reply:Option<RemovalArguments>| #[trigger] args.ensures((),reply) &&
            match reply {
                None => out matches Err(e) && e@ == "missing Git command arguments"@,
                Some(a) => out == Ok::<_,String>((
                    a.exact && a.checkout && a.checkout_cwd && a.observed && a.complete && a.digest && a.length,
                    a.exact && a.coordinator && a.coordinator_cwd && a.remove)),
            }
        },
{
    if !git_process(path,hash,p) { return Ok((false,false)); }
    let Some(a) = args() else { return Err("missing Git command arguments".to_string()); };
    if !a.exact { return Ok((false,false)); }
    Ok((attachment_proof(a.checkout,a.checkout_cwd,a.observed,a.complete,a.digest,a.length),
        a.coordinator && a.coordinator_cwd && a.remove))
}

fn attachment_proof(root:bool,cwd:bool,argv:bool,complete:bool,digest:bool,length:bool) -> (observed:bool)
    ensures observed==(root && cwd && argv && complete && digest && length),
{ root && cwd && argv && complete && digest && length }

#[verifier::prophetic]
pub open spec fn incomplete_removal<F:Fn(usize)->Result<(bool,bool),String>>(
    read:F, steps:Seq<(bool,bool)>, n:usize,
) -> bool {
    steps.len() == n &&
    (forall|j:usize| j<n ==> #[trigger] read.ensures((j,),Ok(steps[j as int]))) &&
    (forall|j:int,k:int| 0<=j<k<n ==> !(#[trigger] steps[j].0 && #[trigger] steps[k].1))
}

/// Up to the first unreadable invocation or complete ordered pair, every
/// earlier row was read successfully and no earlier pair was complete.
pub fn removal_trace<F>(count:usize,read:F) -> (out:Result<bool,String>)
    where F:Fn(usize)->Result<(bool,bool),String>,
    requires forall|i:usize| i<count ==> read.requires((i,)),
    ensures match out {
        Err(e)=>exists|i:usize,steps:Seq<(bool,bool)>| i<count &&
            #[trigger] incomplete_removal(read,steps,i) && read.ensures((i,),Err(e)),
        Ok(true)=>exists|j:usize,steps:Seq<(bool,bool)>,b:bool| j<count &&
            #[trigger] incomplete_removal(read,steps,j) && #[trigger] read.ensures((j,),Ok((b,true)))
            && exists|i:int| 0<=i<j && #[trigger] steps[i].0,
        Ok(false)=>exists|steps:Seq<(bool,bool)>| #[trigger] incomplete_removal(read,steps,count),
    },
{
    let mut i=0usize;
    let mut seen=false;
    let ghost mut steps:Seq<(bool,bool)> = Seq::empty();
    while i<count
        invariant i<=count, steps.len()==i,
            forall|j:usize| j<count ==> read.requires((j,)),
            forall|j:usize| j<i ==> #[trigger] read.ensures((j,),Ok(steps[j as int])),
            seen==(exists|j:int| 0<=j<i && #[trigger] steps[j].0),
            forall|j:int,k:int| 0<=j<k<i ==> !(#[trigger] steps[j].0 && #[trigger] steps[k].1),
        decreases count-i,
    {
        assert(incomplete_removal(read,steps,i));
        let pair=read(i)?;
        if seen && pair.1 {
            assert(read.ensures((i,),Ok((pair.0,true))));
            return Ok(true);
        }
        proof {
            let prev=steps;
            steps=steps.push(pair);
            if seen {
                let j=choose|j:int| 0<=j<i && prev[j].0;
                assert(steps[j].0);
            }
            if pair.0 {assert(steps[i as int].0);}
            assert forall|j:int,k:int| 0<=j<k<i implies !(#[trigger] steps[j].0 && #[trigger] steps[k].1) by {
                assert(!(prev[j].0 && prev[k].1));
            }

            assert forall|j:usize| j<=i implies #[trigger] read.ensures((j,),Ok(steps[j as int])) by {
                if j<i {assert(read.ensures((j,),Ok(prev[j as int])));}
            }
        }
        seen=seen || pair.0;
        i+=1;
    }
    assert(incomplete_removal(read,steps,count));
    Ok(false)
}


pub fn expiry_check<F>(expired:bool,eligible:F,reason:&str) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires expired ==> eligible.requires(()),
    ensures if !expired {out.is_ok()} else {
        (out.is_err() && eligible.ensures((),Err(out->Err_0))) ||
        (out.is_err() && out->Err_0@==reason@ && eligible.ensures((),Ok(false))) ||
        (out.is_ok() && eligible.ensures((),Ok(true)))},
{
    if expired && !eligible()? {return Err(reason.to_string());}
    Ok(())
}

fn live_generation(status:&str) -> (live:bool)
    ensures live==(status@=="active"@ || status@=="terminal"@ || status@=="retained"@),
{ status=="active" || status=="terminal" || status=="retained" }

fn idle_probe<F>(idle:bool,age:bool,absent:F) -> (probe:bool)
    where F:FnOnce()->Result<bool,String>,
    requires idle && !age ==> absent.requires(()),
    ensures if !idle || age {probe==idle} else {
        exists|r:Result<bool,String>| #[trigger] absent.ensures((),r) && probe==(r!=Ok::<bool,String>(true))},
{
    if !idle || age {return idle;}
    let r=absent();
    assert(absent.ensures((),r));
    !matches!(r,Ok(true))
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum DrainAction { Age, Cache, Terminal }

pub fn drain_action(age:bool,cache:bool) -> (action:DrainAction)
    ensures action==if age {DrainAction::Age} else if cache {DrainAction::Cache} else {DrainAction::Terminal},
{
    if age {DrainAction::Age} else if cache {DrainAction::Cache} else {DrainAction::Terminal}
}

fn matching_effect(path:bool,attachment:bool,receipt:bool) -> (found:bool)
    ensures found==(path && attachment && receipt),
{ path && attachment && receipt }

fn cache_rotation(uses:usize,attempts:usize) -> (eligible:bool)
    ensures eligible==(uses==0 && attempts>0),
{ uses==0 && attempts>0 }

pub fn exceeds_history(count:usize,max:usize,bytes:u64,limit:u64) -> (over:bool)
    ensures over==(count>max || bytes>limit),
{ count>max || bytes>limit }

fn progress_original<'a>(operation:Option<&str>,path:Option<&'a str>) -> (out:Option<&'a str>)
    ensures out==if operation.is_some() && operation->Some_0@=="cleanup"@ {path} else {None},
{
    if let Some(op)=operation { if op=="cleanup" {return path;} }
    None
}

fn permitted_lock(lock:Option<&str>,token:&str) -> (valid:bool)
    ensures valid==(lock.is_none() || lock->Some_0@==token@),
{ match lock {None=>true,Some(owner)=>owner==token} }

pub fn probe_evidence<F>(count:usize,probe:F) -> (out:Result<bool,String>)
    where F:Fn(usize)->Result<bool,String>,
    requires forall|i:usize| i<count ==> probe.requires((i,)),
    ensures if out==Ok::<bool,String>(false) {
        forall|i:usize| i<count ==> probe.ensures((i,),Ok(false))
    } else {
        exists|i:usize| i<count && #[trigger] probe.ensures((i,),out) &&
            forall|j:usize| j<i ==> probe.ensures((j,),Ok(false))
    },
{
    let mut i=0usize;
    while i<count
        invariant i<=count,
            forall|j:usize| j<count ==> probe.requires((j,)),
            forall|j:usize| j<i ==> probe.ensures((j,),Ok(false)),
        decreases count-i,
    {
        let observation=probe(i);
        if !matches!(observation,Ok(false)) {return observation;}
        i+=1;
    }
    Ok(false)
}


pub fn gate_retry(wait:bool,elapsed:bool) -> (again:bool)
    ensures again==(wait && !elapsed),
{ wait && !elapsed }

fn create_ledger<F>(initialize:bool,missing:bool,marker:F) -> (create:bool)
    where F:FnOnce()->bool,
    requires initialize && missing ==> marker.requires(()),
    ensures if initialize && missing {marker.ensures((),!create)} else {!create},
{ initialize && missing && !marker() }

fn ledger_identity(schema:bool,root:bool,common:bool,admission:bool) -> (ok:bool)
    ensures ok==(schema && root && common && admission),
{ schema && root && common && admission }

pub fn generation_valid(previous:Option<&str>,status:&str,terminal:bool,uses:usize) -> (ok:bool)
    ensures ok==((previous.is_none() || previous->Some_0@=="disposed"@) &&
        ((status@=="active"@ && !terminal) || (terminal && (status@=="retained"@ ||
            status@=="terminal"@ || (status@=="disposed"@ && uses==0))))),
{
    if let Some(prior)=previous {if prior!="disposed" {return false;}}
    if status=="active" {return !terminal;}
    terminal && (status=="terminal" || status=="retained" || (status=="disposed" && uses==0))
}

fn cache_record(cache:bool,anchor:bool,status:&str,terminal:bool) -> (ok:bool)
    ensures ok==(!cache || (anchor && status@=="active"@ && !terminal)),
{ !cache || (anchor && status=="active" && !terminal) }

pub fn open_records<S,R,P>(state:S,recover:bool,protect:bool,reconcile:R,preserve:P) -> (out:Result<S,String>)
    where R:FnOnce(S)->Result<S,String>, P:FnOnce(S)->Result<S,String>,
    requires recover ==> reconcile.requires((state,)), forall|s:S| preserve.requires((s,)),
    ensures if !recover {if protect {preserve.ensures((state,),out)} else {out==Ok::<S,String>(state)}}
        else {(out.is_err() && reconcile.ensures((state,),Err(out->Err_0))) ||
            exists|s:S| #[trigger] reconcile.ensures((state,),Ok(s)) &&
                (if protect {preserve.ensures((s,),out)} else {out==Ok::<S,String>(s)})},
{
    let ready=if recover {reconcile(state)?} else {state};
    if protect {preserve(ready)} else {Ok(ready)}
}

fn adopted_inputs(registered:bool,digest:bool) -> (ok:bool)
    ensures ok==(registered && digest),
{ registered && digest }

fn literal_checkout(cache:bool,kind:&str,branch:&str) -> (keep:bool)
    ensures keep==(cache || (kind@=="import"@ && branch@=="HEAD"@)),
{ cache || (kind=="import" && branch=="HEAD") }

pub fn main_admission(cache:bool,adopted:bool,leased:bool,anchor:bool) -> (ok:bool)
    ensures ok==(!cache || (adopted && leased && anchor)),
{ !cache || (adopted && leased && anchor) }

fn birth_inputs<C,P>(kind:&str,config:C,policy:P) -> (ok:bool)
    where C:FnOnce()->bool, P:FnOnce()->bool,
    requires kind@=="birth"@ ==> config.requires(()), policy.requires(()),
    ensures if kind@!="birth"@ {ok} else {(!ok && config.ensures((),false)) ||
        (config.ensures((),true) && policy.ensures((),ok))},
{ kind!="birth" || (config() && policy()) }


struct ReportSource<'a,P> {
    source_root:&'a P,
    policy_source_root:&'a P,
    policy_source_commit:&'a str,
    lifecycle_coordinator_root:&'a P,
    source_commit:&'a str,
}

fn report_binding<'a,P>(anchor:&'a P,source:&'a P,source_head:&'a str,anchor_head:&'a str)
    -> (out:ReportSource<'a,P>)
    ensures out.source_root==anchor, out.lifecycle_coordinator_root==anchor,
        out.policy_source_root==source, out.policy_source_commit==source_head, out.source_commit==anchor_head,
{
    ReportSource { source_root:anchor, policy_source_root:source, policy_source_commit:source_head,
        lifecycle_coordinator_root:anchor, source_commit:anchor_head }
}

fn observation_scope(all:bool,agent:bool) -> (out:(bool,&'static str))
    ensures out.0==(all || agent),
        out.1==if all {"coordinator"} else if agent {"target-and-current-agent"} else {"target"},
{
    if all {(true,"coordinator")} else if agent {(true,"target-and-current-agent")} else {(false,"target")}
}

// Display the last retired generation only when no live generation survives.
fn status_generation(current:Option<usize>,count:usize) -> (out:Option<usize>)
    ensures current.is_some() ==> out==current,
        current.is_none() && count==0 ==> out.is_none(),
        current.is_none() && count>0 ==> out.is_some() && out.unwrap()+1==count,
{
    if current.is_some() || count==0 {current} else {Some(count-1)}
}

struct GenerationCreator {
    missing:bool,
    mine:bool,
    disposed:bool,
}

struct RecordSelection {
    selected:bool,
    unknown:bool,
    empty:bool,
    unreadable:bool,
}

fn select_record<E>(all:bool,main:bool,record:Result<Option<Option<GenerationCreator>>,E>)
    -> (out:RecordSelection)
    ensures out.unreadable==record.is_err(),
        out.empty==(record==Ok::<Option<Option<GenerationCreator>>,E>(Some(None))),
        out.selected==(all || match record { Ok(Some(Some(e)))=>e.mine, _=>false }),
        out.unknown==match record {
            Ok(None)=>true, Ok(Some(Some(e)))=>!main && !e.disposed && e.missing, _=>false,
        },
{
    match record {
        Ok(Some(Some(e)))=>RecordSelection { selected:all || e.mine, unknown:!main && e.missing && !e.disposed,
            empty:false, unreadable:false },
        Ok(Some(None))=>RecordSelection { selected:all, unknown:false, empty:true, unreadable:false },
        Ok(None)=>RecordSelection { selected:all, unknown:true, empty:false, unreadable:false },
        Err(_)=>RecordSelection { selected:all, unknown:false, empty:false, unreadable:true },
    }
}

fn include_retired(mut record:RecordSelection,missing:bool,mine:bool) -> (out:RecordSelection)
    ensures out.selected==(record.selected || mine), out.unknown==(record.unknown || missing),
        out.empty==record.empty, out.unreadable==record.unreadable,
{
    record.selected=record.selected || mine;
    record.unknown=record.unknown || missing;
    record
}

fn preserve_row<'a>(main:bool,excluded:bool,enrolled:bool,error:Option<&'a str>,locked:bool,prunable:bool)
    -> (reason:Option<Result<&'static str,&'a str>>)
    ensures reason==if main {Some(Ok("coordinator worktree"))}
        else if excluded {Some(Ok("invoking source or destination"))}
        else if !enrolled {Some(Ok("Git-registered worktree has no current enrollment; explicit import required"))}
        else if error.is_some() {Some(Err(error.unwrap()))}
        else if locked || prunable {Some(Ok("Git worktree is locked or prunable; preserve its attachment"))}
        else {None},
{
    if main {Some(Ok("coordinator worktree"))}
    else if excluded {Some(Ok("invoking source or destination"))}
    else if !enrolled {Some(Ok("Git-registered worktree has no current enrollment; explicit import required"))}
    else if let Some(message)=error {Some(Err(message))}
    else if locked || prunable {Some(Ok("Git worktree is locked or prunable; preserve its attachment"))}
    else {None}
}

fn observation_error(owner_missing:Option<bool>) -> (reject:bool)
    ensures reject==(owner_missing!=Some(true)),
{ !matches!(owner_missing,Some(true)) }

fn inventory_result(error:Option<String>) -> (out:Result<(),String>)
    ensures match error {Some(e)=>out==Err::<(),String>(e),None=>out.is_ok()},
{ match error {Some(e)=>Err(e),None=>Ok(())} }

fn observe_row(all:bool,scope:bool,excluded:bool,selected:bool) -> (visit:bool)
    ensures visit==(all || scope || excluded || selected),
{ all || scope || excluded || selected }

pub fn row_status(failed:bool,main:bool,excluded:bool,preserved:bool) -> (status:&'static str)
    ensures status==if failed && !main && !excluded {"blocked"} else if preserved {"preserved"} else {"enrolled"},
{
    if failed && !main && !excluded {"blocked"} else if preserved {"preserved"} else {"enrolled"}
}

fn unknown_creator(main:bool,declared:bool,empty:bool) -> (unknown:bool)
    ensures unknown==(!main && (!declared || empty)),
{ !main && (!declared || empty) }

pub fn complete_status(agent:bool,unknown:usize,unreadable:usize,namespace:bool,issues:usize,inventory:bool) -> (complete:bool)
    ensures complete==(agent && unknown==0 && unreadable==0 && !namespace && issues==0 && !inventory),
{ agent && unknown==0 && unreadable==0 && !namespace && issues==0 && !inventory }

fn retirement_pending(main:bool,current:bool,missing:bool,registered:bool,recorded:bool) -> (pending:bool)
    ensures pending==(!main && !current && missing && !registered && recorded),
{ !main && !current && missing && !registered && recorded }

pub fn pending_action<'a>(handoff:bool,retire:bool,normal:&'a str) -> (action:&'a str)
    ensures action==if handoff {"recover-result-handoff"} else if retire {"maintain-metadata"} else {normal},
{
    if handoff {"recover-result-handoff"} else if retire {"maintain-metadata"} else {normal}
}

fn observed_paths<T,F>(paths:T,errors:usize,describe:F) -> (out:Result<T,String>)
    where F:FnOnce()->String,
    requires errors>0 ==> describe.requires(()),
    ensures if errors==0 {out==Ok::<T,String>(paths)}
        else {out.is_err() && describe.ensures((),out->Err_0)},
{ if errors==0 {Ok(paths)} else {Err(describe())} }

/// A denied address can only contribute a diagnostic, never a worktree path.
fn scoped_record<T,E,F:FnOnce(E)>(path:T, admitted:Result<(),E>, preserve:F) -> (out:Option<T>)
    requires forall|e:E| preserve.requires((e,)),
    ensures match admitted {
        Ok(()) => out == Some(path),
        Err(e) => out.is_none() && preserve.ensures((e,),()),
    },
{
    match admitted {
        Ok(()) => Some(path),
        Err(e) => { preserve(e); None },
    }
}

fn history_class(counts:Option<(usize,usize)>) -> (out:&'static str)
    ensures out@ == match counts {
        None => "unknown"@, Some((0,0)) => "empty"@, Some(_) => "pending"@,
    },
{
    match counts { None => "unknown", Some((0,0)) => "empty", Some(_) => "pending" }
}

fn observed_record<T>(item:Result<Option<T>,String>,paths:Vec<T>) -> (out:(Vec<T>,Option<String>))
    ensures match item {
        Ok(Some(t))=>out.0@==paths@.push(t) && out.1.is_none(),
        Ok(None)=>out.0@==paths@ && out.1.is_none(),
        Err(e)=>out.0@==paths@ && out.1==Some(e),
    },
{
    let mut result=paths;
    match item {
        Ok(Some(t))=>{result.push(t); (result,None)},
        Ok(None)=>(result,None),
        Err(e)=>(result,Some(e)),
    }
}

pub fn status_pass<S,B,V,A>(state:S,before:B,visit:V,after:A) -> (out:Result<(),String>)
    where B:FnOnce(S)->Result<S,String>, V:FnOnce(S)->Result<S,String>, A:FnOnce(S)->Result<(),String>,
    requires before.requires((state,)), forall|s:S| visit.requires((s,)), forall|s:S| after.requires((s,)),
    ensures (out.is_err() && before.ensures((state,),Err(out->Err_0))) ||
        exists|first:S| #[trigger] before.ensures((state,),Ok(first)) &&
            ((out.is_err() && visit.ensures((first,),Err(out->Err_0))) ||
                exists|second:S| #[trigger] visit.ensures((first,),Ok(second)) && after.ensures((second,),out)),
{ after(visit(before(state)?)?) }


fn linked_attachment(regular:bool) -> (out:Result<(),&'static str>)
    ensures if regular {out.is_ok()} else {out==Err::<(),&str>("only an existing linked worktree can enroll")},
{ if regular {Ok(())} else {Err("only an existing linked worktree can enroll")} }

fn policy_bytes_or_missing<T>(read:Result<T,(bool,String)>) -> (out:Result<Option<T>,String>)
    ensures match read {
        Ok(t)=>out==Ok::<Option<T>,String>(Some(t)),
        Err((missing,e))=>out==if missing {Ok(None)} else {Err(e)},
    },
{
    match read {Ok(t)=>Ok(Some(t)),Err((true,_))=>Ok(None),Err((false,e))=>Err(e)}
}


fn protect_coordinator(different:bool,held:bool) -> (acquire:bool)
    ensures acquire==(different && !held),
{ different && !held }

fn mapped_inputs<T,U,F>(source:Option<T>,open:F) -> (out:Result<Option<U>,String>)
    where F:FnOnce(T)->Result<U,String>,
    requires source.is_some() ==> open.requires((source->Some_0,)),
    ensures match source {
        None=>out==Ok::<Option<U>,String>(None),
        Some(t)=>match out {Err(e)=>open.ensures((t,),Err(e)),Ok(Some(u))=>open.ensures((t,),Ok(u)),Ok(None)=>false},
    },
{
    match source {None=>Ok(None),Some(t)=>Ok(Some(open(t)?))}
}

pub fn live_policy(original:bool,imported:bool) -> (actions:(bool,bool))
    ensures actions.0==(!original || imported), actions.1==original,
{ (!original || imported,original) }

fn managed_import<F>(imported:bool,maintenance:bool,adopted:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires imported && maintenance ==> adopted.requires(()),
    ensures if imported && maintenance {adopted.ensures((),out)} else {out==Ok::<bool,String>(false)},
{ Ok(imported && maintenance && adopted()?) }

fn restore_missing<F>(present:bool,restore:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires !present ==> restore.requires(()),
    ensures if present {out.is_ok()} else {restore.ensures((),out)},
{ if present {Ok(())} else {restore()} }


fn tracked_cleanup(inside:bool,state:bool) -> (ok:bool)
    ensures ok==(inside && !state),
{ inside && !state }

pub fn policy_format(schema:&str,state:bool,slash:bool,branch:bool) -> (out:Result<bool,&'static str>)
    ensures if state && slash && branch && (schema@=="chrono-worktree-automatic-cleanup/v1"@ ||
        schema@=="chrono-worktree-automatic-cleanup/v2"@) {
            out==Ok::<bool,&str>(schema@=="chrono-worktree-automatic-cleanup/v2"@)
        } else {out==Err::<bool,&str>("invalid automatic cleanup policy")},
{
    let kernel=schema=="chrono-worktree-automatic-cleanup/v2";
    if !state || !slash || !branch || (!kernel && schema!="chrono-worktree-automatic-cleanup/v1") {
        return Err("invalid automatic cleanup policy");
    }
    Ok(kernel)
}

fn policy_features(kernel:bool,cache:bool,producers:bool) -> (out:Result<(),&'static str>)
    ensures if !kernel && cache {out==Err::<(),&str>("main cache ownership requires kernel cleanup v2")}
        else if !kernel && producers {out==Err::<(),&str>("retained producer references require kernel cleanup v2")}
        else {out.is_ok()},
{
    if !kernel && cache { return Err("main cache ownership requires kernel cleanup v2"); }
    if !kernel && producers {return Err("retained producer references require kernel cleanup v2");}
    Ok(())
}

fn bounded_history(kernel:bool,entries:bool,bytes:bool) -> (ok:bool)
    ensures ok==(kernel && entries && bytes),
{ kernel && entries && bytes }

fn producer_collision(other:bool,below:bool,above:bool) -> (overlap:bool)
    ensures overlap==(other && (below || above)),
{ other && (below || above) }

fn artifact_member<F>(directory:bool,insert:F) -> (valid:bool)
    where F:FnOnce()->bool,
    requires directory ==> insert.requires(()),
    ensures if directory {insert.ensures((),valid)} else {!valid},
{ directory && insert() }

fn retained_format_hit(previous:Option<&str>, name:&str) -> (hit:Option<()>)
    ensures hit.is_some() == (previous.is_some() && previous->Some_0@ == name@),
{
    match previous {
        Some(prior) if prior == name => Some(()),
        _ => None,
    }
}

fn direct_branch(status:i32) -> (ok:bool)
    ensures ok==(status==1),
{ status==1 }

pub fn anchor_files<C,P>(head:bool,config:C,policy:P) -> (out:Result<bool,String>)
    where C:FnOnce()->Result<bool,String>, P:FnOnce()->Result<bool,String>,
    requires head ==> config.requires(()), policy.requires(()),
    ensures if !head {out==Ok::<bool,String>(false)}
        else {(out.is_err() && config.ensures((),Err(out->Err_0))) ||
            (out==Ok::<bool,String>(false) && config.ensures((),Ok(false))) ||
            (config.ensures((),Ok(true)) && policy.ensures((),out))},
{ Ok(head && config()? && policy()?) }

fn common_repository<F>(local:bool,same:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires !local ==> same.requires(()),
    ensures if local {out==Ok::<bool,String>(true)} else {same.ensures((),out)},
{ Ok(local || same()?) }


pub fn namespace_write<W,R>(present:bool,write:W,identical:R) -> (out:Result<(),String>)
    where W:FnOnce()->Result<(),String>, R:FnOnce()->bool,
    requires !present ==> write.requires(()), identical.requires(()),
    ensures if present {out.is_ok()} else {
        exists|attempt:Result<(),String>| #[trigger] write.ensures((),attempt) &&
            match attempt {
                Ok(())=>out.is_ok(),
                Err(e)=>(out.is_ok() && identical.ensures((),true)) ||
                    (out==Err::<(),String>(e) && identical.ensures((),false)),
            }
    },
{
    if present {return Ok(());}
    let attempt=write();
    assert(write.ensures((),attempt));
    match attempt {
        Ok(())=>Ok(()),
        Err(e)=>if identical() {Ok(())} else {Err(e)},
    }
}

fn namespace_available(ledger:bool,owner:bool) -> (ok:bool)
    ensures ok==(!ledger && !owner),
{ !ledger && !owner }

fn literal_path(absolute:bool,invalid:bool) -> (ok:bool)
    ensures ok==(absolute && !invalid),
{ absolute && !invalid }

fn stable_path<F>(absent:bool,same:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires !absent ==> same.requires(()),
    ensures if absent {out==Ok::<bool,String>(true)} else {same.ensures((),out)},
{ if absent {Ok(true)} else {same()} }

fn attachment_id<T,F>(link:bool,read:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires !link ==> read.requires(()),
    ensures if link {out.is_err() && out->Err_0@=="attachment must not be a symlink"@}
        else {read.ensures((),out)},
{
    if link {return Err("attachment must not be a symlink".to_string());}
    read()
}

fn main_directory<F>(directory:bool,same:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires directory ==> same.requires(()),
    ensures if directory {same.ensures((),out)} else {out==Ok::<bool,String>(false)},
{ if directory {same()} else {Ok(false)} }

pub fn persist_record<T,W,S,P>(file:T,immutable:bool,write:W,sync:S,persist:P) -> (out:Result<(),String>)
    where W:FnOnce(T)->Result<T,String>, S:FnOnce(T)->Result<T,String>, P:FnOnce(T,bool)->Result<(),String>,
    requires write.requires((file,)), forall|t:T| sync.requires((t,)), forall|t:T| persist.requires((t,immutable)),
    ensures (out.is_err() && write.ensures((file,),Err(out->Err_0))) ||
        (exists|w:T| #[trigger] write.ensures((file,),Ok(w)) &&
            ((out.is_err() && sync.ensures((w,),Err(out->Err_0))) ||
            (exists|s:T| #[trigger] sync.ensures((w,),Ok(s)) && persist.ensures((s,immutable),out)))),
{
    persist(sync(write(file)?)?,immutable)
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone,serde::Serialize,serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Receipt {
    path: String,
    sha256: String,
}

fn persist_json<W:FnOnce(&[u8],bool)->Result<(),String>>(
    encoded:Result<Vec<u8>,String>, immutable:bool, write:W) -> (out:Result<Vec<u8>,String>)
    requires forall|b:&[u8]| write.requires((b,immutable)),
    ensures match encoded {
        Err(e)=>out==Err(e),
        Ok(bytes)=>match out {
            Err(e)=>exists|b:&[u8]| b@==bytes@.push(10u8) &&
                #[trigger] write.ensures((b,immutable),Err(e)),
            Ok(saved)=>saved@==bytes@.push(10u8) && exists|b:&[u8]| b@==saved@ &&
                #[trigger] write.ensures((b,immutable),Ok(())),
        },
    },
{
    let mut bytes=encoded?;
    bytes.push(10u8);
    let slice=bytes.as_slice();
    let result=write(slice,immutable);
    assert(write.ensures((slice,immutable),result));
    result?;
    Ok(bytes)
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
struct TerminalFacts<'a,P,A,G> {
    schema: &'static str,
    path:P,
    attachment:A,
    head:&'a str,
    retained_commit:&'a str,
    dispose_evidence:bool,
    artifacts_only:bool,
    source:&'a Receipt,
    #[cfg_attr(not(verus_keep_ghost), serde(skip_serializing_if="Option::is_none"))]
    artifact_generations:Option<G>,
}

fn terminal_record<'a,P,A,G>(path:P,attachment:A,head:&'a str,retained_commit:&'a str,
    dispose_evidence:bool,artifacts_only:bool,source:&'a Receipt,artifact_generations:Option<G>)
    -> (out:TerminalFacts<'a,P,A,G>)
    ensures out.schema@=="chrono-worktree-terminal-handoff/v1"@, out.path==path,
        out.attachment==attachment, out.head==head, out.retained_commit==retained_commit,
        out.dispose_evidence==dispose_evidence, out.artifacts_only==artifacts_only,
        out.source==source, out.artifact_generations==artifact_generations,
{
    TerminalFacts {schema:"chrono-worktree-terminal-handoff/v1",path,attachment,head,
        retained_commit,dispose_evidence,artifacts_only,source,artifact_generations}
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
struct BirthOwner<'a> {
    path:&'a str,
    id:&'a str,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
struct BirthBinding<'a,P,A,V,C> {
    path:P,
    branch:&'a str,
    attachment:A,
    policy_sha256:&'a str,
    observed_head:V,
    policy_inputs:V,
    original_receipt:V,
    ownership:Option<BirthOwner<'a>>,
    #[cfg_attr(not(verus_keep_ghost), serde(skip_serializing_if="Option::is_none"))]
    creator_agent:Option<C>,
}

fn enrollment_binding<'a,P,A,V,C>(path:P,branch:&'a str,attachment:A,policy_sha256:&'a str,
    observed_head:V,policy_inputs:V,original_receipt:V,owner:Option<(&'a str,&'a str)>,
    creator_agent:Option<C>) -> (out:BirthBinding<'a,P,A,V,C>)
    ensures out.path==path, out.branch==branch, out.attachment==attachment,
        out.policy_sha256==policy_sha256, out.observed_head==observed_head,
        out.policy_inputs==policy_inputs, out.original_receipt==original_receipt,
        out.creator_agent==creator_agent,
        match owner {
            None=>out.ownership.is_none(),
            Some((path,id))=>out.ownership==Some(BirthOwner{path,id}),
        },
{
    let ownership=match owner {None=>None, Some((path,id))=>Some(BirthOwner{path,id})};
    BirthBinding {path,branch,attachment,policy_sha256,observed_head,policy_inputs,
        original_receipt,ownership,creator_agent}
}

fn enrollment_address<H:FnOnce(&str)->String>(target:Option<&str>, hash:H)
    -> (out:Result<String,String>)
    requires target.is_some() ==> hash.requires((target.unwrap(),)),
    ensures match target {
        None=>out.is_err() && out->Err_0@=="worktree address is not UTF-8"@,
        Some(t)=>out.is_ok() && exists|s:String| #[trigger] hash.ensures((t,),s)
            && out->Ok_0@=="enrollments/"@+s@,
    },
{
    let address=match target {
        Some(t)=>t,
        None=>return Err("worktree address is not UTF-8".to_string()),
    };
    let digest=hash(address);
    assert(hash.ensures((address,),digest));
    Ok(original_path("enrollments/",digest.as_str()))
}

fn original_path(directory:&str,name:&str) -> (path:String)
    ensures path@==directory@+name@,
{
    let mut path=directory.to_string();
    path.push_str(name);
    path
}

fn published_receipt<H:FnOnce(&Vec<u8>)->String>(path:String, saved:Result<Vec<u8>,String>, hash:H)
    -> (out:Result<Receipt,String>)
    requires forall|b:&Vec<u8>| hash.requires((b,)),
    ensures match saved {
        Err(e)=>out==Err(e),
        Ok(bytes)=>out.is_ok() && out->Ok_0.path==path &&
            hash.ensures((&bytes,),out->Ok_0.sha256),
    },
{
    let bytes=saved?;
    let b=&bytes;
    let sha256=hash(b);
    assert(hash.ensures((b,),sha256));
    Ok(Receipt {path,sha256})
}

fn retain_content<'a,T,P,D>(directory:&str, digest:&str, bytes:&'a [u8], publish:P, describe:D)
    -> (out:Result<T,String>)
    where P:FnOnce(&str,&'a [u8],bool)->Result<(),String>,
          D:FnOnce(&str,&'a [u8],&str)->T,
    requires forall|p:&str| publish.requires((p,bytes,true)),
        forall|p:&str| describe.requires((p,bytes,"bytes")),
    ensures match out {
        Err(e)=>exists|p:&str| p@==directory@+"input-"@+digest@+".bin"@ &&
            #[trigger] publish.ensures((p,bytes,true),Err(e)),
        Ok(t)=>exists|p:&str| p@==directory@+"input-"@+digest@+".bin"@ &&
            #[trigger] publish.ensures((p,bytes,true),Ok(())) &&
            describe.ensures((p,bytes,"bytes"),t),
    },
{
    let mut path=original_path(directory,"input-");
    path.push_str(digest);
    path.push_str(".bin");
    let p=path.as_str();
    let saved=publish(p,bytes,true);
    assert(publish.ensures((p,bytes,true),saved));
    saved?;
    let input=describe(p,bytes,"bytes");
    assert(describe.ensures((p,bytes,"bytes"),input));
    Ok(input)
}

fn verify_scoped<V:FnOnce(Option<&str>)->Result<(),String>>(role:Result<String,String>,verify:V)
    -> (out:Result<(),String>)
    requires forall|s:&str| verify.requires((Some(s),)),
    ensures match role {
        Err(e)=>out==Err(e),
        Ok(r)=>exists|s:&str| s@==r@ && #[trigger] verify.ensures((Some(s),),out),
    },
{
    let role=role?;
    let addr=role.as_str();
    let result=verify(Some(addr));
    assert(verify.ensures((Some(addr),),result));
    result
}

// An unsealed file may be readable without proving a command outcome.
#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(untagged))]
enum OriginalResult<'a,T> {
    Sealed {presence:String, sha256:String, input:T, receipt:&'a Receipt},
    Unsealed {presence:String, sha256:String, input:T, original_outcome:String},
    Absent {presence:String, original_outcome:String},
}

fn sealed_result<'a,T,H,D>(receipt:&'a Receipt, read:Result<Vec<u8>,String>, hash:H, describe:D)
    -> (out:Result<OriginalResult<'a,T>,String>)
    where H:FnOnce(&Vec<u8>)->String, D:FnOnce(&Vec<u8>,&str)->T,
    requires read.is_ok() ==> hash.requires((&read->Ok_0,)) && describe.requires((&read->Ok_0,"receipt")),
    ensures match read {
        Err(e)=>out==Err(e),
        Ok(bytes)=>match out {
            Ok(OriginalResult::Sealed{presence,sha256,input,receipt:r})=>
                presence@=="present"@ && receipt==r && hash.ensures((&bytes,),sha256) &&
                    describe.ensures((&bytes,"receipt"),input),
            _=>false,
        },
    },
{
    let bytes=read?;
    let b=&bytes;
    let sha256=hash(b);
    let input=describe(b,"receipt");
    assert(hash.ensures((b,),sha256) && describe.ensures((b,"receipt"),input));
    Ok(OriginalResult::Sealed{presence:"present".to_string(),sha256,input,receipt})
}

fn unsealed_result<'a,T,H,R>(bytes:Vec<u8>, hash:H, retain:R)
    -> (out:Result<OriginalResult<'a,T>,String>)
    where H:FnOnce(&Vec<u8>)->String, R:FnOnce(&Vec<u8>)->Result<T,String>,
    requires hash.requires((&bytes,)), retain.requires((&bytes,)),
    ensures match out {
        Err(e)=>retain.ensures((&bytes,),Err(e)),
        Ok(OriginalResult::Unsealed{presence,sha256,input,original_outcome})=>
            presence@=="present"@ && original_outcome@=="unknown"@ &&
                hash.ensures((&bytes,),sha256) && retain.ensures((&bytes,),Ok(input)),
        _=>false,
    },
{
    let b=&bytes;
    let sha256=hash(b);
    let saved=retain(b);
    assert(hash.ensures((b,),sha256) && retain.ensures((b,),saved));
    let input=saved?;
    Ok(OriginalResult::Unsealed{presence:"present".to_string(),sha256,input,
        original_outcome:"unknown".to_string()})
}

fn absent_result<'a,T>() -> (out:OriginalResult<'a,T>)
    ensures match out {
        OriginalResult::Absent{presence,original_outcome}=>
            presence@=="absent"@ && original_outcome@=="unknown"@,
        _=>false,
    },
{ OriginalResult::Absent{presence:"absent".to_string(),original_outcome:"unknown".to_string()} }

/// A newly reserved process directory remains pending until the report binds it.
pub fn bind_process<T,B:FnOnce(bool)->Result<(),String>>(reserved:Result<T,String>, bind:B)
    -> (out:Result<T,String>)
    requires reserved.is_ok() ==> bind.requires((false,)),
    ensures match reserved {
        Err(e)=>out==Err(e),
        Ok(t)=>match out {
            Err(e)=>bind.ensures((false,),Err(e)),
            Ok(saved)=>saved==t && bind.ensures((false,),Ok(())),
        },
    },
{
    let held=reserved?;
    bind(false)?;
    Ok(held)
}

/// A persisted result remains evidence even if a later observation fails.
pub fn finish_process<L,S,H>(saved:Result<(),String>, joined:bool, launch:L, stream:S, handoff:H)
    -> (out:Result<bool,String>)
    where L:FnOnce()->Result<(),String>, S:Fn(usize)->Result<(),String>,
        H:FnOnce(bool)->Result<(),String>,
    requires launch.requires(()), stream.requires((0usize,)), stream.requires((1usize,)),
        handoff.requires((joined,)),
    ensures match saved {
        Err(e)=>out==Err(e),
        Ok(())=>(out.is_err() && launch.ensures((),Err(out->Err_0))) ||
            (launch.ensures((),Ok(())) && (
                (out.is_err() && stream.ensures((0usize,),Err(out->Err_0))) ||
                (stream.ensures((0usize,),Ok(())) && (
                    (out.is_err() && stream.ensures((1usize,),Err(out->Err_0))) ||
                    (stream.ensures((1usize,),Ok(())) && match out {
                        Err(e)=>handoff.ensures((joined,),Err(e)),
                        Ok(b)=>b==joined && handoff.ensures((joined,),Ok(())),
                    }))))),
    },
{
    saved?;
    launch()?;
    stream(0)?;
    stream(1)?;
    handoff(joined)?;
    Ok(joined)
}

pub fn process_stream(actual:&str,expected:&str,length:u64,size:u64) -> (ok:bool)
    ensures ok==(actual@==expected@ && length==size),
{ actual==expected && length==size }

fn recorded_file<T,P,N,D>(publication:Option<T>,published:P,native:N,durable:D) -> (out:Result<(),String>)
    where P:FnOnce(T)->Result<(),String>, N:FnOnce()->Result<(),String>, D:FnOnce()->Result<(),String>,
    requires publication.is_some() ==> published.requires((publication->Some_0,)),
        publication.is_none() ==> native.requires(()), durable.requires(()),
    ensures match publication {
        Some(t)=>(out.is_err() && published.ensures((t,),out)) ||
            (published.ensures((t,),Ok(())) && durable.ensures((),out)),
        None=>(out.is_err() && native.ensures((),out)) ||
            (native.ensures((),Ok(())) && durable.ensures((),out)),
    },
{
    match publication {Some(t)=>published(t)?,None=>native()?}
    durable()
}


#[verifier::prophetic]
pub open spec fn admission_handoff_result<S, H, R, P>(initial: S,
    handoff: H, reload: R, protect: P, out: (S, Result<(), String>)) -> bool
    where H: FnOnce(S) -> (S, Result<(), String>),
        R: FnOnce(S, String) -> (S, Result<(), String>),
        P: FnOnce(S) -> (S, Result<(), String>),
{
    exists|attempted: S, result: Result<(), String>|
        #[trigger] handoff.ensures((initial,), (attempted, result))
        && match result {
            Ok(()) => protect.ensures((attempted,), out),
            Err(error) => exists|restored: S, recovery: Result<(), String>|
                #[trigger] reload.ensures((attempted, error), (restored, recovery))
                && match recovery {
                    Err(failure) => out == (restored, Err::<(), String>(failure)),
                    Ok(()) => protect.ensures((restored,), out),
                },
        }
}

/// 交接失败先保留原错并重读持久记录；必要保护成功才允许后续消费。
pub fn admission_handoff<S, H, R, P>(initial: S, handoff: H, reload: R, protect: P)
    -> (out: (S, Result<(), String>))
    where H: FnOnce(S) -> (S, Result<(), String>),
        R: FnOnce(S, String) -> (S, Result<(), String>),
        P: FnOnce(S) -> (S, Result<(), String>),
    requires handoff.requires((initial,)),
        forall|state: S, error: String| reload.requires((state, error)),
        forall|state: S| protect.requires((state,)),
    ensures admission_handoff_result(initial, handoff, reload, protect, out),
{
    let (state, result) = handoff(initial);
    let ghost attempted = state;
    let ghost observation = result;
    assert(handoff.ensures((initial,), (attempted, observation)));
    match result {
        Ok(()) => {
            let out = protect(state);
            assert(protect.ensures((attempted,), out));
            out
        },
        Err(error) => {
            let ghost original = error;
            let (state, recovery) = reload(state, error);
            let ghost restored = state;
            let ghost reloaded = recovery;
            assert(reload.ensures((attempted, original), (restored, reloaded)));
            match recovery {
                Err(error) => (state, Err(error)),
                Ok(()) => {
                    let out = protect(state);
                    assert(protect.ensures((restored,), out));
                    out
                },
            }
        },
    }
}

#[verifier::prophetic]
pub open spec fn enrollment_write_result<S, W, A>(initial: S,
    write: W, after: A, out: (S, Result<(), String>)) -> bool
    where W: FnOnce(S) -> (S, Result<(), String>),
        A: FnOnce(S) -> (S, Result<(), String>),
{
    exists|written: S, writing: Result<(), String>|
        #[trigger] write.ensures((initial,), (written, writing))
        && match writing {
            Err(error) => out == (written, Err::<(), String>(error)),
            Ok(()) => after.ensures((written,), out),
        }
}

#[verifier::prophetic]
pub open spec fn enrollment_record_result<S, B, W, A>(initial: S, grows: bool,
    before: B, write: W, after: A, out: (S, Result<(), String>)) -> bool
    where B: FnOnce(S) -> (S, Result<(), String>),
        W: FnOnce(S) -> (S, Result<(), String>),
        A: FnOnce(S) -> (S, Result<(), String>),
{
    if grows {
        exists|prepared: S, preparation: Result<(), String>|
            #[trigger] before.ensures((initial,), (prepared, preparation))
            && match preparation {
                Err(error) => out == (prepared, Err::<(), String>(error)),
                Ok(()) => enrollment_write_result(prepared, write, after, out),
            }
    } else {
        enrollment_write_result(initial, write, after, out)
    }
}

/// 新引用先保护；收窄沿用旧保护，写入成功后才发布当前引用。
pub fn publish_enrollment_record<S, B, W, A>(initial: S, grows: bool,
    before: B, write: W, after: A) -> (out: (S, Result<(), String>))
    where B: FnOnce(S) -> (S, Result<(), String>),
        W: FnOnce(S) -> (S, Result<(), String>),
        A: FnOnce(S) -> (S, Result<(), String>),
    requires before.requires((initial,)),
        forall|state: S| write.requires((state,)),
        forall|state: S| after.requires((state,)),
    ensures enrollment_record_result(initial, grows, before, write, after, out),
{
    let (state, preparation) = if grows { before(initial) } else { (initial, Ok(())) };
    let ghost prepared = state;
    let ghost preparation_result = preparation;
    assert(if grows { before.ensures((initial,), (prepared, preparation_result)) }
        else { prepared == initial && preparation_result == Ok::<(), String>(()) });
    match preparation {
        Err(error) => {
            let out = (state, Err(error));
            assert(enrollment_record_result(initial, grows, before, write, after, out));
            return out;
        },
        Ok(()) => (),
    }
    let (state, writing) = write(state);
    let ghost written = state;
    let ghost writing_result = writing;
    assert(write.ensures((prepared,), (written, writing_result)));
    let out = match writing {
        Err(error) => (state, Err(error)),
        Ok(()) => {
            let out = after(state);
            assert(after.ensures((written,), out));
            out
        },
    };
    assert(enrollment_write_result(prepared, write, after, out));
    assert(enrollment_record_result(initial, grows, before, write, after, out));
    out
}

/// The custodian may seal partial bytes after a producer dies. Their length
/// or storage state cannot turn them into the producer's returned report.
pub fn unfinished_cleanup_publication(sealed: bool, interrupted: bool, unknown: bool,
    returned: bool) -> (unfinished: bool)
    ensures unfinished == (!sealed || (interrupted && unknown && !returned)),
{
    !sealed || (interrupted && unknown && !returned)
}

/// Only explicit maintenance with the original exclusion probes a missing cache.
pub fn absence_probe_required(maintenance: bool, cache_pending: bool, excluded: bool)
    -> (required: bool)
    ensures required == (maintenance && cache_pending && excluded),
{
    maintenance && cache_pending && excluded
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
pub struct MissingCacheObservation {
    pub status: &'static str,
    pub checkout_presence: &'static str,
    pub metadata_presence: &'static str,
    pub task_completion: &'static str,
    pub worktree_removal: &'static str,
    pub preserved_reason: &'static str,
}

/// An absent filesystem provides no evidence of task or disposal completion.
pub fn missing_cache_observation() -> (observation: MissingCacheObservation)
    ensures observation.status@ == "preserved"@,
        observation.checkout_presence@ == "absent"@,
        observation.metadata_presence@ == "absent"@,
        observation.task_completion@ == "unknown"@,
        observation.worktree_removal@ == "not-claimed"@,
{
    MissingCacheObservation {
        status: "preserved",
        checkout_presence: "absent",
        metadata_presence: "absent",
        task_completion: "unknown",
        worktree_removal: "not-claimed",
        preserved_reason: "checkout and original metadata are absent; retain unresolved task and original records",
    }
}

/// Settled terminal cleanup history has only one current recovery owner.
/// Age retirement and unknown results keep their separate obligations.
pub fn retain_cleanup_attempt(age_retirement: bool, pending: bool, current: bool)
    -> (retain: bool)
    ensures retain == (age_retirement || pending || current),
        !age_retirement && !pending ==> retain == current,
        age_retirement || pending ==> retain,
{
    age_retirement || pending || current
}

pub(crate) enum ProcessOutcome<E> {
    Succeeded,
    Failed(E),
    NonzeroExit,
}

/// Preserve a process supervisor's original failure even when an exit code is present.
pub(crate) fn process_outcome<E>(failure: Option<E>, exit: i32) -> (out: ProcessOutcome<E>)
    ensures out == match failure {
        Some(error) => ProcessOutcome::Failed(error),
        None if exit == 0 => ProcessOutcome::Succeeded,
        None => ProcessOutcome::NonzeroExit,
    },
{
    match failure {
        Some(error) => ProcessOutcome::Failed(error),
        None if exit == 0 => ProcessOutcome::Succeeded,
        None => ProcessOutcome::NonzeroExit,
    }
}

pub(crate) enum ManagedUseOutcome<E> {
    Succeeded,
    CommandFailed,
    HandoffFailed(E),
}

/// A failed managed command has priority over an independent artifact handoff failure.
pub(crate) fn managed_use_outcome<E>(command_failed: bool, handoff: Option<E>)
    -> (out: ManagedUseOutcome<E>)
    ensures out == if command_failed { ManagedUseOutcome::CommandFailed } else {
        match handoff {
            Some(error) => ManagedUseOutcome::HandoffFailed(error),
            None => ManagedUseOutcome::Succeeded,
        }
    },
{
    if command_failed {
        return ManagedUseOutcome::CommandFailed;
    }
    match handoff {
        Some(error) => ManagedUseOutcome::HandoffFailed(error),
        None => ManagedUseOutcome::Succeeded,
    }
}

/// Finish the allocation even on command failure. A returned report still
/// needs a successful status. The adapter supplies the JSON error as printed.
pub(crate) fn complete_managed_use<E,A,F>(failure: Option<E>, exit: i32, artifact: Option<A>, finish: F)
    -> (out: ManagedUseOutcome<String>)
    where F: FnOnce(A, bool) -> Result<(String, String), String>,
    requires artifact is Some ==> finish.requires((artifact->Some_0, failure.is_some() || exit != 0)),
    ensures ({
        let failed = failure.is_some() || exit != 0;
        match artifact {
            None => out == if failed { ManagedUseOutcome::CommandFailed } else { ManagedUseOutcome::Succeeded },
            Some(a) => exists|flag:bool, reply:Result<(String,String),String>|
                #[trigger] finish.ensures((a,flag),reply) && flag == failed && (if failed {
                    out == ManagedUseOutcome::CommandFailed
                } else {
                    match reply {
                        Err(e) => out == ManagedUseOutcome::HandoffFailed(e),
                        Ok((status,error)) => if status@ == "finished"@ {
                            out == ManagedUseOutcome::Succeeded
                        } else {
                            out matches ManagedUseOutcome::HandoffFailed(e)
                                && e@ == "artifact directory handoff failed: "@ + error@
                        },
                    }
                }),
        }
    }),
{
    let failed = !matches!(process_outcome(failure,exit), ProcessOutcome::Succeeded);
    let Some(a) = artifact else { return managed_use_outcome(failed,None); };
    let reply = finish(a,failed);
    assert(finish.ensures((a,failed),reply));
    let error = match reply {
        Err(e) => Some(e),
        Ok((status,detail)) => if status.as_str() == "finished" {
            None
        } else {
            let mut message = "artifact directory handoff failed: ".to_string();
            message.push_str(detail.as_str());
            Some(message)
        },
    };
    managed_use_outcome(failed,error)
}

pub(crate) fn may_start_managed_use(status: &str) -> (allowed: bool)
    ensures allowed == (status@ == "active"@),
{
    status == "active"
}

pub(crate) fn binds_completed_use(attachment: bool, enrollment_receipt: bool, token: bool)
    -> (bound: bool)
    ensures bound == (attachment && enrollment_receipt && token),
{
    attachment && enrollment_receipt && token
}

/// A completion may only change the entry that still holds this exact use.
pub(crate) fn authorize_completion(
    attachment: bool, enrollment_receipt: bool, uses: &[String], token: &str,
) -> (result: Result<(), &'static str>)
    ensures if attachment && enrollment_receipt &&
        (exists|i:int| 0 <= i < uses.len() && #[trigger] uses@[i]@ == token@) {
        result == Ok::<(),&str>(())
    } else { result == Err::<(),&str>("managed use identity disappeared") },
{
    let mut i = 0;
    while i < uses.len() && uses[i].as_str() != token
        invariant
            i <= uses.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] uses@[j]@ != token@,
        decreases uses.len() - i,
    {
        i += 1;
    }
    if !binds_completed_use(attachment, enrollment_receipt, i < uses.len()) {
        return Err("managed use identity disappeared");
    }
    assert(uses@[i as int]@ == token@);
    Ok(())
}

/// Preserve the history and all other uses in order, without cloning their strings.
pub(crate) fn attach_completion<T>(
    history: &mut Vec<T>, receipt: T, uses: &mut Vec<String>, token: &str,
)
    ensures
        final(history)@ == old(history)@.push(receipt),
        final(uses)@ == old(uses)@.filter(|s:String| s@ != token@),
{
    history.push(receipt);
    let ghost original = uses@;
    let mut read = 0;
    let mut write = 0;
    while read < uses.len()
        invariant
            original == old(uses)@, uses.len() == original.len(),
            write <= read <= uses.len(),
            uses@.take(write as int) == original.take(read as int).filter(|s:String| s@ != token@),
            forall|j:int| read <= j < uses.len() ==> #[trigger] uses@[j] == original[j],
        decreases uses.len() - read,
    {
        let ghost before = uses@;
        assert(uses@[read as int] == original[read as int]);
        proof {
            let prefix = original.take(read as int);
            assert(original.take(read+1) =~= prefix.push(original[read as int]));
            prefix.lemma_filter_push(original[read as int], |s:String| s@ != token@);
        }
        if uses[read].as_str() != token {
            if read != write { uses.as_mut_slice().swap(write, read); }
            assert(uses@.take(write+1) =~= before.take(write as int).push(original[read as int]));
            write += 1;
        }
        read += 1;
    }
    assert(original.take(read as int) =~= original);
    uses.truncate(write);
    assert(uses@ =~= original.filter(|s:String| s@ != token@));
}

/// A reusable main-cache receipt identifies the first publisher only.
/// Unknown publishers retain the original entry-wide protection.
fn report_obligations<F:FnOnce(&str)->(bool,bool)>(
    cache_only: bool, kind: &str, name: &str, token: &str, operation: &str,
    all: (bool, bool), matching: F,
) -> (out: (bool, bool))
    requires matching.requires((token,)),
    ensures if cache_only && kind@ == "main-cache"@ && name@ == token@ + ".json"@
        && (operation@ == "check"@ || operation@ == "use"@ || operation@ == "bootstrap"@
            || operation@ == "import"@) {
        matching.ensures((token,),out)
    } else { out == all },
{
    if cache_only && kind == "main-cache"
        && (operation == "check" || operation == "use" || operation == "bootstrap" || operation == "import")
        && name == original_path(token, ".json").as_str() {
        matching(token)
    } else {
        all
    }
}

/// Main-cache finish is a release. Linked finish records a terminal handoff.
pub(crate) fn finish_error(cache_only: bool, dispose_evidence: bool, landing_pin: bool,
    status: &str, uses: usize, evidence_allowed: bool) -> (error: Option<&'static str>)
    ensures error == if cache_only && (dispose_evidence || landing_pin) {
            Some("main finish only releases caches; evidence/landing disposal is not authorized")
        } else if !cache_only && (!(status@ == "active"@ || status@ == "retained"@) || uses != 0) {
            Some("worktree is terminal or has active/unknown managed use; preserve it")
        } else if !cache_only && dispose_evidence && !evidence_allowed {
            Some("policy does not authorize terminal evidence disposal")
        } else { None },
{
    if cache_only {
        if dispose_evidence || landing_pin {
            return Some("main finish only releases caches; evidence/landing disposal is not authorized");
        }
    } else {
        if !(may_start_managed_use(status) || status == "retained") || uses != 0 {
            return Some("worktree is terminal or has active/unknown managed use; preserve it");
        }
        if dispose_evidence && !evidence_allowed {
            return Some("policy does not authorize terminal evidence disposal");
        }
    }
    None
}

}

#[cfg(verus_keep_ghost)]
#[path = "automatic/age.rs"]
pub(crate) mod age;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod age;
#[cfg(verus_keep_ghost)]
#[path = "automatic/cache_adoption.rs"]
pub(crate) mod cache_adoption;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod cache_adoption;
#[cfg(verus_keep_ghost)]
#[path = "automatic/inventory.rs"]
pub(crate) mod inventory;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod inventory;
#[cfg(verus_keep_ghost)]
#[path = "automatic/migration.rs"]
pub(crate) mod migration;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod migration;
#[cfg(not(verus_keep_ghost))]
mod owner_deployment;
#[cfg(not(verus_keep_ghost))]
pub(crate) use owner_deployment::adopted_owner;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use owner_deployment::{
    adopted_original, adoption_matches, inventory_entry, owner_binding, protect_adoption,
    replace_prepared, selected_owner, settle_adoption, validate_stage,
};
#[cfg(verus_keep_ghost)]
#[path = "automatic/producer.rs"]
#[rustfmt::skip]
pub(crate) mod producer;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod producer;
#[cfg(verus_keep_ghost)]
#[path = "automatic/scope.rs"]
pub(crate) mod scope;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod scope;
#[cfg(verus_keep_ghost)]
#[path = "automatic/service.rs"]
pub(crate) mod service;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod service;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use inventory::write_record as write_inventory_record;
#[cfg(verus_keep_ghost)]
#[path = "automatic/retirement.rs"]
#[rustfmt::skip]
pub(crate) mod retirement;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod retirement;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::{
    Disposition, EnrollmentAccess, enrollment_initialization, select_artifact,
};
// Explicit file custody uses these same admission/enrollment capabilities, without
// draining unrelated entries or migrating a historical checkout's policy.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct EvidenceExclusion {
    coordinator_root: PathBuf,
    config_path: String,
    state_directory: String,
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct EvidenceGuard {
    namespace: Lease,
    admission: Lease,
    enrollment: Lease,
    ledger_path: PathBuf,
    ledger_bytes: Vec<u8>,
}
#[cfg(not(verus_keep_ghost))]
impl EvidenceGuard {
    // verus-boundary ed0b3489b38a2bda90d8c1955a6702c0e4bed280bfc33f947b89ae1b8224af1e Supply native namespace, admission and enrollment lease calls in custody order to after_check.
    pub(crate) fn capabilities_stable(&self) -> Result<(), String> {
        use crate::verified_lifecycle::after_check;
        after_check(self.namespace.stable(), || {
            after_check(self.admission.stable(), || self.enrollment.stable())
        })
    }
    // verus-boundary 398b19e7b1bf3b917ad5805cd8c0717bd21ed6e47579eb1b641c802f65fdfec9 Read the enrolled ledger through the OS after capability checks and pass the original bytes to ledger_snapshot.
    pub(crate) fn stable(&self) -> Result<(), String> {
        crate::verified_lifecycle::after_check(self.capabilities_stable(), || {
            crate::verified_lifecycle::ledger_snapshot(
                fs::read(&self.ledger_path).map_err(|e| e.to_string()),
                &self.ledger_bytes,
                "evidence custody enrollment changed; preserve remaining objects".into(),
            )
        })
    }
}
#[cfg(not(verus_keep_ghost))]
impl EvidenceExclusion {
    // verus-boundary 9d6a0f90014b0fc3b8e65b5c6248e25597219c3fe8eb5c23d4a4433cf42621ee Bind native leases, inventory and ledger to custody policy_owner, enrollment_binding, git_ownership and available_enrollment. Visit Git locks with recover_entries before checking attachment.
    pub(crate) fn acquire(&self, r: &mut Runner, target: &Path) -> Result<EvidenceGuard, String> {
        use crate::evidence_retirement as custody;
        let coordinator = absolute(&self.coordinator_root, false)?;
        let inventory = r.inventory(target)?;
        if inventory
            .first()
            .and_then(|row| row.get("worktree"))
            .map(PathBuf::from)
            .as_ref()
            != Some(&coordinator)
        {
            return Err("evidence coordinator must be this repository's actual Git main".into());
        }
        let (config, config_bytes) = crate::configuration(&coordinator, &self.config_path)?;
        let head = r.oid(&coordinator, "HEAD")?;
        if r.blob(&coordinator, &head, &self.config_path)? != config_bytes {
            return Err("evidence coordinator configuration differs from committed bytes".into());
        }
        let policy_path = config
            .automatic_cleanup
            .ok_or("evidence exclusion requires adopted cleanup")?;
        let policy_bytes =
            fs::read(no_symlink_parents(&coordinator, &policy_path)?).map_err(|e| e.to_string())?;
        let policy: Policy = decode(&policy_bytes)?;
        if !custody::policy_owner(
            r.blob(&coordinator, &head, &policy_path)? == policy_bytes,
            &policy.schema,
            policy.state_directory == self.state_directory,
            policy.coordinator_root == coordinator,
            policy.coordinator_root == Path::new("git-main-worktree"),
        ) {
            return Err("evidence exclusion must bind the current committed kernel owner".into());
        }
        relative_path(self.state_directory.trim_end_matches('/'))?;
        if !custody::owner_directory(
            self.state_directory.starts_with(".chrono-harness/state/"),
            self.state_directory.ends_with('/'),
        ) {
            return Err("invalid evidence owner state directory".into());
        }
        let namespace =
            no_symlink_parents(&coordinator, self.state_directory.trim_end_matches('/'))?;
        let declaration =
            json(&fs::read(namespace.join("namespace.json")).map_err(|e| e.to_string())?)?;
        let deployment = Lease::acquire(
            &namespace.join("deployment.lease"),
            Some(
                declaration["deployment_id"]
                    .as_str()
                    .ok_or("missing executable deployment identity")?,
            ),
            false,
            false,
            None,
        )?
        .ok_or("executable deployment excludes evidence custody")?;
        let directory = record_directory(&namespace, target)?;
        let owner = json(&fs::read(directory.join("owner.json")).map_err(|e| e.to_string())?)?;
        let common = absolute(&r.checkout_identity(&coordinator)?.common, false)?;
        if !custody::enrollment_binding(
            owner["schema"] == "chrono-worktree-enrollment-owner/v2",
            owner["coordinator_root"] == value!(coordinator),
            owner["common"] == value!(common),
            owner["path"] == value!(target),
        ) {
            return Err("evidence coordinator ownership mismatch".into());
        }
        let admission = Lease::acquire(
            &directory.join("metadata.lease"),
            Some(
                owner["admission_id"]
                    .as_str()
                    .ok_or("missing admission identity")?,
            ),
            false,
            true,
            None,
        )?
        .ok_or("evidence admission has live consumers")?;
        let ledger_path = directory.join("ledger.json");
        let ledger_bytes = fs::read(&ledger_path).map_err(|e| e.to_string())?;
        let ledger: Ledger = decode(&ledger_bytes)?;
        if !custody::enrollment_binding(
            ledger.schema == "chrono-worktree-enrollment-state/v2",
            ledger.coordinator_root == coordinator,
            ledger.common == common,
            ledger.admission_id.as_deref() == Some(admission.id()),
        ) {
            return Err("evidence ledger ownership mismatch".into());
        }
        let entries: Vec<_> = ledger
            .entries
            .iter()
            .filter(|e| custody::current_entry(e.path == target, &e.status))
            .collect();
        if entries.len() != 1 {
            return Err("evidence custody requires one current enrollment".into());
        }
        let e = entries[0];
        let rows: Vec<_> = inventory
            .iter()
            .filter(|row| row.get("worktree").is_some_and(|p| Path::new(p) == target))
            .collect();
        let first = rows.first();
        if !custody::git_ownership(
            rows.len(),
            first.is_some_and(|row| row.contains_key("locked")),
            first.is_some_and(|row| row.contains_key("prunable")),
        ) {
            return Err("evidence checkout has foreign or unknown Git ownership".into());
        }
        if !custody::available_enrollment(&e.status, e.terminal.is_some(), e.uses.len()) {
            return Err(
                "evidence custody requires active enrollment without outstanding use tokens".into(),
            );
        }
        let observed = r.checkout_identity(target)?;
        let branch = custody::lock_reference(e.cache_only, observed.branch.clone(), || {
            maintenance::checkout_reference(e.current_branch())
        });
        let locks = [
            observed.metadata.join("index.lock"),
            observed.metadata.join("HEAD.lock"),
            common.join("packed-refs.lock"),
            common.join("config.lock"),
            common.join(format!("{branch}.lock")),
        ];
        crate::verified_lifecycle::recover_entries((), locks.len(), |(), i| {
            if custody::present(&locks[i])? {
                return Err("evidence checkout has an active or unknown Git lock".to_string());
            }
            Ok(())
        })?;
        let actual = if e.cache_only {
            main_attachment(target, &observed.metadata)?
        } else {
            attachment(r, target)?
        };
        if actual != e.attachment
            || observed.branch != branch
            || absolute(&observed.common, false)? != common
        {
            return Err("evidence enrollment attachment changed".into());
        }
        let ownership = e
            .ownership
            .as_ref()
            .ok_or("evidence enrollment lacks kernel protection")?;
        let enrollment = Lease::acquire(
            &no_symlink_parents(&coordinator, &ownership.path)?,
            Some(&ownership.id),
            false,
            true,
            None,
        )?
        .ok_or("evidence enrollment has live consumers")?;
        let guard = EvidenceGuard {
            namespace: deployment,
            admission,
            enrollment,
            ledger_path,
            ledger_bytes,
        };
        guard.stable()?;
        Ok(guard)
    }
}
#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::document::{decode, json, no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::process::CommandSpec;
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::verified_owner_publication::{PolicyNamespace, policy_namespace_matches};
#[cfg(not(verus_keep_ghost))]
use crate::{
    Start, artifact_disposal,
    maintenance::{self, Cleanup, Retention},
    ownership::Lease,
    start::{self, Runner},
};
#[cfg(not(verus_keep_ghost))]
pub use producer::{RetainedArtifact, TemporaryHost};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    path::{Component, Path, PathBuf},
    sync::Arc,
};

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Policy {
    schema: String,
    coordinator_root: PathBuf,
    state_directory: String,
    retained_ref: String,
    retention: Retention,
    remove_branch: bool,
    allow_evidence_disposal: bool,
    #[serde(default)]
    main_cache_only: bool,
    #[serde(default)]
    retained_producers: Vec<producer::ProducerPolicy>,
    #[serde(default)]
    operation_scopes: BTreeMap<String, operation_scopes::Scope>,
    #[serde(default)]
    terminal_history: Option<TerminalHistory>,
    #[serde(default)]
    cache_history: Option<TerminalHistory>,
    #[serde(default)]
    age_policy: Option<age::AgePolicy>,
    artifacts: Vec<Artifact>,
}
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct TerminalHistory {
    keep_seconds: u64,
    max_entries: usize,
    max_bytes: u64,
}
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Artifact {
    path: String,
    disposition: Disposition,
}
#[derive(Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Attachment {
    gitfile_sha256: String,
    gitfile_id: String,
    metadata: PathBuf,
    metadata_id: String,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Attempt {
    path: String,
    token: String,
    receipt: Option<Receipt>,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Terminal {
    head: String,
    retained_commit: String,
    dispose_evidence: bool,
    artifacts_only: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    artifact_generations: Option<BTreeMap<String, String>>,
    receipt: Receipt,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    established: Option<String>,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Ownership {
    path: String,
    id: String,
    cache_pending: bool,
    generation: u64,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct CacheAttempt {
    path: String,
    intent: Receipt,
    generation: u64,
    receipt: Option<Receipt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    completed_at: Option<u64>,
}
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::AdoptedBirth;
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Entry {
    path: PathBuf,
    #[serde(default)]
    creator_agent: Option<crate::AgentIdentity>,
    #[serde(default)]
    custodian_agent: Option<crate::AgentIdentity>,
    branch: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    checkout_branch: Option<String>,
    attachment: Attachment,
    policy_sha256: String,
    status: String,
    enrollment: Value,
    uses: Vec<String>,
    terminal: Option<Terminal>,
    attempts: Vec<Attempt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    ownership: Option<Ownership>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    cache_attempts: Vec<CacheAttempt>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    policy_migrations: Vec<Receipt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    adopted_policy: Option<migration::PolicyBinding>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    adopted_birth: Option<AdoptedBirth>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    main_cache_adoptions: Vec<Receipt>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    cache_only: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    cleanup: Option<CleanupProgress>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    disposed_at: Option<u64>,
}
#[cfg(not(verus_keep_ghost))]
impl Entry {
    // verus-boundary c3f0f7a7efbb58f181b553fd31ae007240549f87ca3f6f82398ffdd06caa406c Serialize enrollment_binding with the optional creator and the lease identity, excluding transient cache state.
    pub fn birth_binding(&self) -> Value {
        value!(enrollment_binding(
            &self.path,
            &self.branch,
            &self.attachment,
            &self.policy_sha256,
            &self.enrollment["observed_head"],
            &self.enrollment["policy_inputs"],
            &self.enrollment["receipt"],
            self.ownership
                .as_ref()
                .map(|o| (o.path.as_str(), o.id.as_str())),
            self.creator_agent.as_ref()
        ))
    }
    // verus-boundary 24950ca63fd0734ba38574689bd28f70566fd816f14b99f5238efcd7837c683e Serialize terminal_record with the original receipt and optional generation map for the handoff digest.
    fn terminal_facts(&self, terminal: &Terminal) -> Value {
        value!(terminal_record(
            &self.path,
            &self.attachment,
            &terminal.head,
            &terminal.retained_commit,
            terminal.dispose_evidence,
            terminal.artifacts_only,
            &terminal.receipt,
            terminal.artifact_generations.as_ref()
        ))
    }
    /// Source addresses are provenance after this durable transfer. They do
    /// not promise the temporary original remains available to a new reader.
    // verus-boundary 3994774f900e5beec508b16e6ca35d2bc909a67569d8f0e6ba932cb3e40a62ee Project optional ledger values into terminal_payload and terminal_handoff, supply the JSON digest and serialize the verified binding.
    pub fn terminal_handoff(&self) -> Result<Option<Value>, String> {
        let terminal = self.terminal.as_ref().map(|t| {
            crate::verified_lifecycle::terminal_payload(t.established.as_deref(), || {
                self.terminal_facts(t)
            })
        });
        let payload = crate::verified_lifecycle::terminal_handoff(
            terminal,
            !self.enrollment["age_retirement"].is_null(),
            crate::document::digest,
        )?;
        Ok(payload.map(|(mut facts, established)| {
            facts["established"] = value!(established);
            facts
        }))
    }
    // verus-boundary ecde7a2a3fa6c08a2ef10b72fccc231627320eed25ea0a905ae6a89a5518c9f6 Project optional deserialized binding and migration history into policy_state_present.
    fn has_adopted_policy(&self) -> bool {
        migration::policy_state_present(
            self.adopted_policy.is_some(),
            !self.policy_migrations.is_empty(),
        )
    }
    // Creation evidence keeps `branch`; only explicit migrate adopts a new checkout.
    // verus-boundary 2adb892fe3ccb227f735340177d480a53023d80f2d482d9f59f41716dbec1f2b Borrow the optional checkout and creation names from the native ledger for checkout_branch.
    fn current_branch(&self) -> &str {
        crate::verified_lifecycle::checkout_branch(self.checkout_branch.as_deref(), &self.branch)
    }
    // verus-boundary 0585c68c83d2fc8a5543f8efe155c94482fbd528a33a1dc8f7a02ae5dd2e21bf Read JSON null and array dimensions for pending_handoff, preserving malformed non-arrays.
    fn report_handoff_pending(&self) -> bool {
        let uses = &self.enrollment["completed_uses"];
        let releases = &self.enrollment["main_cache_releases"];
        crate::verified_lifecycle::pending_handoff(
            uses.is_null(),
            uses.as_array().map(Vec::len),
            releases.is_null(),
            releases.as_array().map(Vec::len),
        )
    }
    // verus-boundary 89f9a8980e0a44d9e886776f77257dc35316ac1e6e4122e23947ea2249611dd3 Borrow the ledger identities for check_enrollment_agents, then decode the selected creator receipt.
    fn check_agents(&self) -> Result<(), String> {
        use crate::verified_lifecycle::{AgentCheck, check_enrollment_agents, creator_matches};
        match check_enrollment_agents(
            self.creator_agent
                .as_ref()
                .map(|agent| (agent.id.as_str(), agent.environment.as_str())),
            self.custodian_agent
                .as_ref()
                .map(|agent| (agent.id.as_str(), agent.environment.as_str())),
            self.enrollment["kind"] == "birth",
        ) {
            AgentCheck::Invalid => Err("invalid recorded agent identity".into()),
            AgentCheck::ImportedCreator => {
                Err("imported worktree cannot claim a historical creator".into())
            }
            AgentCheck::Accept => Ok(()),
            AgentCheck::CheckReceipt => {
                let original = serde_json::from_value::<Option<crate::AgentIdentity>>(
                    self.enrollment["receipt"]["creator_agent"].clone(),
                )
                .map_err(|error| format!("invalid recorded creator identity: {error}"))?;
                if !creator_matches(
                    self.creator_agent
                        .as_ref()
                        .map(|a| (a.id.as_str(), a.environment.as_str())),
                    original
                        .as_ref()
                        .map(|a| (a.id.as_str(), a.environment.as_str())),
                ) {
                    return Err(
                        "enrollment creator differs from its original creation input".into(),
                    );
                }
                Ok(())
            }
        }
    }
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct CleanupProgress {
    stage: crate::verified_lifecycle::CleanupStage,
    detail: String,
    report_path: Option<String>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Ledger {
    schema: String,
    coordinator_root: PathBuf,
    common: PathBuf,
    entries: Vec<Entry>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    admission_id: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    retired_leases: Vec<retirement::RetiredLease>,
}
#[cfg(not(verus_keep_ghost))]
struct Gate {
    path: PathBuf,
    token: String,
    lease: Option<Lease>,
    directory: Option<crate::ownership::DirectoryLease>,
}
#[cfg(not(verus_keep_ghost))]
impl Gate {
    // verus-boundary c4818f61ba2f9a864efcd3f10c2f9687740acfc89c96a9f0df42f9ed2392ce16 Provide the native optional directory and file lease callbacks to optional_check in after_check order.
    fn stable(&self) -> Result<(), String> {
        use crate::verified_lifecycle::{after_check, optional_check};
        after_check(
            optional_check(self.directory.as_ref().map(|d| move || d.stable())),
            || optional_check(self.lease.as_ref().map(|l| move || l.stable())),
        )
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Gate {
    // verus-boundary c6e3ad560e3aa45a381383df60ae0e01e3d8a9fc612d04a223ba8418347e4e8a Provide OS owner-file read and gate removal callbacks to release_gate on native Drop.
    fn drop(&mut self) {
        crate::verified_lifecycle::release_gate(
            self.lease.is_some(),
            self.token.as_bytes(),
            || fs::read(self.path.join("owner")).ok(),
            || {
                let _ = fs::remove_file(self.path.join("owner"));
                fs::remove_dir(&self.path).is_ok()
            },
        );
    }
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone)]
pub struct PolicyInputs {
    pub policy: Policy,
    pub policy_path: String,
    pub policy_bytes: Vec<u8>,
    pub config_path: String,
    pub config_bytes: Vec<u8>,
    pub source_root: PathBuf,
    pub source_head: String,
    pub anchor_head: String,
    pub anchor_config_bytes: Vec<u8>,
    pub anchor_ignored: Vec<crate::IgnoredPath>,
    pub anchor_policy_path: String,
    pub anchor_policy_bytes: Vec<u8>,
    pub anchor_policy: Policy,
    pub anchor_filemap_digest: String,
    pub registrations: Arc<Registrations>,
    pub registry_digest: String,
    pub common: PathBuf,
}
#[cfg(not(verus_keep_ghost))]
pub struct Manager {
    inputs: PolicyInputs,
    ledger: Ledger,
    directory: PathBuf,
    scope: PathBuf,
    record_directory: PathBuf,
    // Shared by readers; exclusive only while replacing the executable used
    // by every enrollment. It never serializes independent metadata updates.
    _namespace: Lease,
    _gate: Gate,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0ca79db514dcd225b53afc6843e1d203abcd0309e9796435ced7f86a09bb6993 Use namespace_available and namespace_write on legacy files and the exclusive declaration write. Read back the native deployment identity.
fn open_namespace(
    inputs: &PolicyInputs,
    directory: &Path,
    exclusive: bool,
    wait: Option<std::time::Duration>,
) -> Result<Lease, String> {
    let anchor = &inputs.policy.coordinator_root;
    let common = &inputs.common;
    if !namespace_available(
        directory.join("ledger.json").exists(),
        directory.join("owner.json").exists(),
    ) {
        return Err("aggregate cleanup state is retired; preserve originals and partition current enrollments".into());
    }
    let namespace = Lease::acquire(
        &directory.join("deployment.lease"),
        None,
        true,
        exclusive,
        wait,
    )?
    .ok_or("owner deployment is using the enrollment namespace")?;
    let declaration = value!({"schema":"chrono-worktree-enrollments/v1",
        "coordinator_root":anchor,"common":common,"deployment_id":namespace.id()});
    let namespace_path = no_symlink_parents(directory, "namespace.json")?;
    namespace_write(
        namespace_path.exists(),
        || write_json(&namespace_path, &declaration, true).map(|_| ()),
        || {
            fs::read(&namespace_path)
                .ok()
                .and_then(|raw| json(&raw).ok())
                .as_ref()
                == Some(&declaration)
        },
    )?;
    if json(&fs::read(&namespace_path).map_err(|e| e.to_string())?)? != declaration {
        return Err("enrollment namespace deployment identity changed; preserve records".into());
    }
    Ok(namespace)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3f94b98cf61b25f33842820b895d6e53097263cf0f3011542fb0bb40b986845a Encode the UTF-8 address using the native SHA256 library and resolve the enrollment below the symlink-checked owner directory.
fn record_directory(directory: &Path, target: &Path) -> Result<PathBuf, String> {
    let path = enrollment_address(target.to_str(), |addr| sha256(addr.as_bytes()))?;
    no_symlink_parents(directory, &path)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e607bae79912ccfd244fc5b965ce1016c8359b21d5dbdbb4dc0c5565c11fcbe4 Resolve the same explicit address key under the coordinator's separate history namespace.
fn historical_directory(directory: &Path, target: &Path) -> Result<PathBuf, String> {
    let path = enrollment_address(target.to_str(), |addr| sha256(addr.as_bytes()))?;
    no_symlink_parents(directory, &format!("retired-{path}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary db5e47c6986b56baa49b21cdb342c8973c74ad509160d50f339dee9f2abe687b Supply native directory observations to enrollment_initialization and perform its requested directory creation.
pub fn prepare_enrollment_directory(
    directory: &Path,
    target: &Path,
    access: &EnrollmentAccess,
) -> Result<PathBuf, String> {
    let record = record_directory(directory, target)?;
    let initialize = enrollment_initialization(
        access,
        || record.try_exists().map_err(|e| e.to_string()),
        "worktree is not enrolled; use exact import for existing work",
    )?;
    let create = match fs::symlink_metadata(&record) {
        Ok(meta) if meta.is_dir() => false,
        Ok(_) => return Err("enrollment address is not a physical directory".into()),
        Err(e) if initialize && e.kind() == std::io::ErrorKind::NotFound => true,
        Err(e) => return Err(e.to_string()),
    };
    // Check the active address first. If a transfer moves an existing
    // directory between probes, never recreate it at the old address.
    // Its path-based consumer still holds the original failure evidence.
    if !retirement::absent(&historical_directory(directory, target)?)? {
        return Err("address reserved by a historical registration".into());
    }
    if create {
        fs::create_dir_all(&record).map_err(|e| e.to_string())?;
    }
    Ok(record)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4bedeca08fe14e3dd31fb3d2fad1ca19bc532101b500aff589d1266330b41bfb Pass native component and canonicalization observations to literal_path and stable_path.
fn absolute(path: &Path, absent: bool) -> Result<PathBuf, String> {
    if !literal_path(
        path.is_absolute(),
        path.components()
            .any(|c| !matches!(c, Component::RootDir | Component::Normal(_))),
    ) {
        return Err("automatic cleanup requires a literal absolute physical path".into());
    }
    let text = path
        .strip_prefix("/")
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("path UTF-8")?;
    let p = no_symlink_parents(Path::new("/"), text)?;
    if !stable_path(absent, || {
        Ok(fs::canonicalize(&p).map_err(|e| e.to_string())? == p)
    })? {
        return Err("physical path changed".into());
    }
    Ok(p)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ee916f0c7d96319ee8461c76e13520cd7e45a959604aea5c91632ca585b0dccc Use attachment_id before reading native device and inode identity from metadata.
pub(crate) fn directory_id(path: &Path) -> Result<String, String> {
    let m = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    attachment_id(m.file_type().is_symlink(), || {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Ok(format!("{}:{}", m.dev(), m.ino()))
        }
        #[cfg(not(unix))]
        {
            Ok(format!(
                "{:?}:{}",
                m.created().map_err(|e| e.to_string())?,
                m.len()
            ))
        }
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 59d55ace6fe9a03f726d274b4f714753e9898fe927b92a90efd233dab434a94a Pass the native Git result through attachment_from_git before trimming and binding the path in attachment_at.
pub fn attachment(r: &mut Runner, target: &Path) -> Result<Attachment, String> {
    attachment_from_git(
        r.text(target, &["rev-parse", "--absolute-git-dir"]),
        |metadata| attachment_at(target, Path::new(metadata.trim())),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ae2e259e5e119047767049573972852669aaeb2fdb555d3d54b513967a6c3404 Apply linked_attachment to the physical Git file type before binding file and metadata identities.
fn attachment_at(target: &Path, metadata: &Path) -> Result<Attachment, String> {
    absolute(target, false)?;
    let gitfile = target.join(".git");
    linked_attachment(
        fs::symlink_metadata(&gitfile)
            .map_err(|e| e.to_string())?
            .is_file(),
    )?;
    let metadata = absolute(metadata, false)?;
    Ok(Attachment {
        gitfile_sha256: sha256(&fs::read(&gitfile).map_err(|e| e.to_string())?),
        gitfile_id: directory_id(&gitfile)?,
        metadata_id: directory_id(&metadata)?,
        metadata,
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6c2b8c4da577248074a70e1fdffa5a4ccc785cd9a807c9117f2f4f87046794ae Use main_directory to require the physical Git directory and canonical metadata match before building its native attachment.
fn main_attachment(target: &Path, metadata: &Path) -> Result<Attachment, String> {
    let git = target.join(".git");
    if !main_directory(
        fs::symlink_metadata(&git)
            .map_err(|e| e.to_string())?
            .is_dir(),
        || Ok(absolute(&git, false)? == absolute(metadata, false)?),
    )? {
        return Err("main cache ownership requires the physical Git main directory".into());
    }
    Ok(Attachment {
        gitfile_sha256: "physical-main-directory".into(),
        gitfile_id: directory_id(&git)?,
        metadata_id: directory_id(metadata)?,
        metadata: metadata.into(),
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c8d00e2b5eaed5d9db40c3d21a7bc36bc06406fde530a8dc9d352071e6369bad Feed native JSON encoding and write_bytes to persist_json with the original no-clobber flag.
pub fn write_json(path: &Path, v: &impl Serialize, immutable: bool) -> Result<Vec<u8>, String> {
    persist_json(
        serde_json::to_vec_pretty(v).map_err(|e| e.to_string()),
        immutable,
        |bytes, flag| write_bytes(path, bytes, flag),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 48fe094969de7071e273df401534038ca5899089a48023575149dc7ca02b971c Forward the owner path and its parent staging directory to write_bytes_staged.
fn write_bytes(path: &Path, bytes: &[u8], immutable: bool) -> Result<(), String> {
    write_bytes_staged(
        path,
        bytes,
        immutable,
        path.parent().ok_or("publication parent")?,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d38d35046fdea34ef27bd067c09b1d384440b9d4d4950e376ee2f5e06da5f0b5 Bind temporary file write, sync and atomic persistence to persist_record with the original no-clobber flag.
fn write_bytes_staged(
    path: &Path,
    bytes: &[u8],
    immutable: bool,
    staging_directory: &Path,
) -> Result<(), String> {
    let out = tempfile::Builder::new()
        .prefix(".publish-")
        .tempfile_in(staging_directory)
        .map_err(|e| e.to_string())?;
    persist_record(
        out,
        immutable,
        |mut file| {
            file.write_all(bytes).map_err(|e| e.to_string())?;
            Ok(file)
        },
        |file| {
            file.as_file().sync_all().map_err(|e| e.to_string())?;
            Ok(file)
        },
        |file, no_replace| {
            if no_replace {
                file.persist_noclobber(path)
            } else {
                file.persist(path)
            }
            .map(|_| ())
            .map_err(|e| e.to_string())
        },
    )
}

/// The lifecycle report owns these live process originals, even when the
/// command runs in another checkout. The existing engine remains the only wait.
#[cfg(not(verus_keep_ghost))]
pub struct ManagedProcessOriginals {
    root: PathBuf,
    directory: PathBuf,
    publication: Option<crate::retention::Publication>,
}
#[cfg(not(verus_keep_ghost))]
impl ManagedProcessOriginals {
    // verus-boundary f3abcd1201cdae7873735c717638314c3c5dfc4ef5a8b2d9179f51642046712b Use bind_process to bind native report inputs only after reserving the managed process directory.
    pub fn begin(report: &mut Value) -> Result<Self, String> {
        let root = PathBuf::from(
            report["source_root"]
                .as_str()
                .ok_or("managed source root")?,
        );
        let path = format!(
            "{}.process",
            report["report_path"]
                .as_str()
                .ok_or("managed report path")?
        );
        let directory = no_symlink_parents(&root, &path)?;
        let reserved = crate::retention::create_adopted(
            &root,
            "lifecycle-original",
            &directory,
            true,
            value!({"kind":"managed-process","completion":"not-established"}),
        );
        let publication = bind_process(reserved, |joined| {
            report["managed_process_original"] = value!({"path":path,"joined":joined});
            crate::recovery::bind_report_inputs(&root, report)
        })?;
        Ok(Self {
            root,
            directory,
            publication,
        })
    }

    // verus-boundary e4dbced5288ea1691d21c368a768f1b62ce8a9fcb0b8743dc8655f3c3041fb9d Supply finish_process with the native result write, launch observation, process_stream comparisons and optional publication.
    pub fn run(
        self,
        target: &Path,
        mut command: CommandSpec,
        report: &mut Value,
    ) -> Result<crate::process::ProcessResult, String> {
        let directory = self
            .directory
            .to_str()
            .ok_or("managed process directory UTF-8")?;
        crate::process::bind_compiler_directory(&mut command.args, directory);
        let digest = crate::document::file_identity(Path::new(&command.program))?.0;
        let intent = value!({"schema":"chrono-worktree-managed-process-intent/v1",
            "cwd":target,"program":command.program,"argv":command.args,
            "environment_sha256":crate::document::digest(&command.env)?,
            "executable_sha256":digest,"stdin_sha256":sha256(&[]),
            "timeout_seconds":command.timeout_seconds,"output_limit_bytes":command.output_limit_bytes,
            "report_path":report["report_path"],"launch":"launch.json",
            "stdout":"stdout","stderr":"stderr","result":"result.json",
            "wait":"original runner native join; absent result remains unknown"});
        self.record("intent.json", &intent)?;
        let paths = ["stdout", "stderr", "launch.json"].map(|name| self.directory.join(name));
        let _custody = crate::retention::forward_scope()?;
        let mut process = crate::process::observed(
            target,
            &command,
            &[],
            Some(&digest),
            command.output_limit_bytes,
            Some(&crate::process::Evidence {
                root: &self.root,
                directory: &self.directory,
                publication: self.publication.as_ref(),
            }),
        )?;
        for value in process.environment.values_mut() {
            *value = sha256(value.as_bytes());
        }
        // Preserve the returned result before any fallible validation or handoff.
        report["managed_process"] = process.compact()?;
        report["managed_process"]["environment_representation"] = value!("sha256");
        let mut receipt = value!(&process);
        for field in ["stdout", "stderr", "stdout_bytes", "stderr_bytes"] {
            receipt.as_object_mut().unwrap().remove(field);
        }
        receipt["schema"] = value!("chrono-worktree-managed-process-result/v1");
        receipt["source_root"] = value!(&self.root);
        receipt["environment_representation"] = value!("sha256");
        receipt["stdout_original"] = value!({"path":paths[0].strip_prefix(&self.root).map_err(|e| e.to_string())?,"sha256":process.stdout_sha256,"length":process.stdout_bytes.len()});
        receipt["stderr_original"] = value!({"path":paths[1].strip_prefix(&self.root).map_err(|e| e.to_string())?,"sha256":process.stderr_sha256,"length":process.stderr_bytes.len()});
        let saved = self.record("result.json", &receipt);
        let streams = [
            (
                &paths[0],
                &process.stdout_sha256,
                process.stdout_bytes.len(),
            ),
            (
                &paths[1],
                &process.stderr_sha256,
                process.stderr_bytes.len(),
            ),
        ];
        let joined = finish_process(
            saved,
            process.owned_work_joined,
            || process.validate_launch(&paths[2]),
            |i| {
                let (path, expected, length) = streams[i];
                let (actual, actual_length) = crate::document::file_identity(path)?;
                if !process_stream(&actual, expected, actual_length, length as u64) {
                    return Err("managed process stream differs from returned original".to_string());
                }
                Ok(())
            },
            |joined| {
                if let Some(publication) = self.publication {
                    publication
                        .complete(value!({"kind":"managed-process","owned_work_joined":joined,
                    "exit_code":process.exit_code,"exit_signal":process.exit_signal}))?;
                }
                Ok(())
            },
        )?;
        report["managed_process_original"]["joined"] = value!(joined);
        Ok(process)
    }

    // verus-boundary 708301c39008408b81e4ef5bed6cdcaea24bc05f1e235d35b9083199a9e6626e Use recorded_file to choose the publication capability or exclusive native write and require directory sync on success.
    fn record(&self, name: &str, value: &Value) -> Result<(), String> {
        let path = self.directory.join(name);
        let data = serde_json::to_vec(value).map_err(|e| e.to_string())?;
        recorded_file(
            self.publication.as_ref(),
            |publication| publication.write_file(&path, &data),
            || {
                let mut output = fs::File::create_new(&path).map_err(|e| e.to_string())?;
                output
                    .write_all(&data)
                    .and_then(|()| output.sync_all())
                    .map_err(|e| e.to_string())
            },
            || {
                fs::File::open(&self.directory)
                    .and_then(|directory| directory.sync_all())
                    .map_err(|e| e.to_string())
            },
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ff3b991ae08674f15fa3e6f85b850ca632562201795584ce4ee25cb7d49a54eb Bind the selected tracked_cleanup path and both committed inputs through facts::equal_bytes before parse_policy.
fn load_policy(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    bytes: &[u8],
) -> Result<Option<(Policy, String, Vec<u8>)>, String> {
    let config: crate::Config = decode(bytes)?;
    let Some(path) = config.automatic_cleanup else {
        return Ok(None);
    };
    relative_path(&path)?;
    if !tracked_cleanup(
        path.starts_with(".chrono-harness/"),
        path.starts_with(".chrono-harness/state/"),
    ) {
        return Err("automatic cleanup policy must be a tracked .chrono-harness input".into());
    }
    let head = r.oid(root, "HEAD")?;
    if !facts::equal_bytes(&r.blob(root, &head, config_path)?, bytes) {
        return Err("worktree configuration differs from source commit".into());
    }
    let policy_bytes = fs::read(no_symlink_parents(root, &path)?).map_err(|e| e.to_string())?;
    if !facts::equal_bytes(&r.blob(root, &head, &path)?, &policy_bytes) {
        return Err("automatic cleanup policy differs from source commit".into());
    }
    let p = parse_policy(r, root, &policy_bytes)?;
    Ok(Some((p, path, policy_bytes)))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f5aaffe4e24599be286a3c5fc2097898f9d5115ea9e89a90b63e871d72f5e565 Bind decoded declarations to policy_format, policy_features, bounded_history, artifact_member and recover_entries. Use retained_format_hit and cached_input only for successful full-name syntax under the bound Git. Feed fresh symbolic-ref results to direct_branch.
pub fn parse_policy(r: &mut Runner, root: &Path, policy_bytes: &[u8]) -> Result<Policy, String> {
    let mut p: Policy = decode(policy_bytes)?;
    let kernel = policy_format(
        &p.schema,
        p.state_directory.starts_with(".chrono-harness/state/"),
        p.state_directory.ends_with('/'),
        p.retained_ref.starts_with("refs/heads/"),
    )?;
    relative_path(p.state_directory.trim_end_matches('/'))?;
    if let Some(age) = &p.age_policy {
        age.validate(kernel)?;
    }
    policy_features(kernel, p.main_cache_only, !p.retained_producers.is_empty())?;
    for history in [&p.terminal_history, &p.cache_history]
        .into_iter()
        .flatten()
    {
        if !bounded_history(kernel, history.max_entries > 0, history.max_bytes > 0) {
            return Err(
                "lifecycle history requires kernel cleanup v2 and positive record/byte limits"
                    .into(),
            );
        }
    }
    if p.coordinator_root == Path::new("git-main-worktree") {
        // Explicit host selector delegates physical identity to Git's existing owner inventory.
        p.coordinator_root = PathBuf::from(
            r.inventory(root)?
                .first()
                .and_then(|row| row.get("worktree"))
                .ok_or("Git main worktree identity is missing")?,
        );
    }
    absolute(&p.coordinator_root, false)?;
    use crate::verified_lifecycle::recover_entries;
    recover_entries(BTreeSet::new(), p.artifacts.len(), |mut seen, i| {
        let a = &p.artifacts[i];
        if !artifact_member(a.path.ends_with('/'), || seen.insert(&a.path)) {
            return Err("invalid or repeated automatic artifact path".to_string());
        }
        relative_path(a.path.trim_end_matches('/'))?;
        Ok(seen)
    })?;
    recover_entries((), p.artifacts.len(), |(), i| {
        let a = &p.artifacts[i];
        recover_entries((), p.artifacts.len(), |(), j| {
            let b = &p.artifacts[j];
            if a.path != b.path && a.path.starts_with(&b.path) {
                return Err("overlapping automatic artifact selections".to_string());
            }
            Ok(())
        })
    })?;
    // Plain check-ref-format on a full name only asks about syntax. The
    // immediately following symbolic-ref still observes the current repository.
    let hit = retained_format_hit(r.valid_retained_ref.as_deref(), &p.retained_ref);
    start::cached_input(
        &mut *r,
        hit,
        |runner| {
            runner.git(root, &["check-ref-format", &p.retained_ref])?;
            Ok((runner, ()))
        },
        |runner, _| runner.valid_retained_ref = Some(p.retained_ref.clone()),
    )?;
    if !direct_branch(
        r.command(root, &["symbolic-ref", "--quiet", &p.retained_ref])?
            .exit_code,
    ) {
        return Err("automatic retention requires a direct registered local branch".into());
    }
    Ok(p)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 53fdf6f48bea190eb1d9dff2a23b400e04d30944cbaeeabc2bbdc68c6cb91f19 Project the schema, raw coordinator address and state directory into the verified PolicyNamespace.
pub fn policy_namespace(policy: &Policy) -> PolicyNamespace {
    PolicyNamespace {
        schema: policy.schema.clone(),
        coordinator: policy
            .coordinator_root
            .as_os_str()
            .as_encoded_bytes()
            .to_vec(),
        state_directory: policy.state_directory.clone(),
    }
}
#[cfg(not(verus_keep_ghost))]
impl PolicyInputs {
    // verus-boundary cd6dbfc3b3c99472ea9349e5d79184fdbd218debe27201212248ebac510170c1 Serialize report_binding into the existing JSON report without replacing unrelated fields.
    pub fn report_source(&self, report: &mut Value) {
        let binding = report_binding(
            &self.policy.coordinator_root,
            &self.source_root,
            &self.source_head,
            &self.anchor_head,
        );
        report["source_root"] = value!(binding.source_root);
        report["policy_source_root"] = value!(binding.policy_source_root);
        report["policy_source_commit"] = value!(binding.policy_source_commit);
        report["lifecycle_coordinator_root"] = value!(binding.lifecycle_coordinator_root);
        report["source_commit"] = value!(binding.source_commit);
    }
    // verus-boundary 1398e52a4d65ae1ce378ace20661645d538e91ee0b366c39ee94ea30e81b18ec Use common_repository, coordinator_history, recover_entries and producer_collision to bind both registration sets to source and coordinator observations.
    fn load(
        r: &mut Runner,
        root: &Path,
        config_path: &str,
        bytes: &[u8],
    ) -> Result<Option<Self>, String> {
        let Some((policy, policy_path, policy_bytes)) = load_policy(r, root, config_path, bytes)?
        else {
            return Ok(None);
        };
        let anchor = &policy.coordinator_root;
        let observed = r.checkout_identity(anchor)?;
        if absolute(&observed.top, false)? != *anchor {
            return Err("coordinator is not a Git checkout root".into());
        }
        let common = absolute(&observed.common, false)?;
        // One live checkout observation supplies both roles when the caller is
        // the coordinator. Distinct checkouts still establish their shared owner.
        if !common_repository(anchor == root, || {
            let root_common = fs::canonicalize(
                root.join(r.text(root, &["rev-parse", "--git-common-dir"])?.trim()),
            )
            .map_err(|e| e.to_string())?;
            Ok(common == root_common)
        })? {
            return Err("coordinator belongs to a different repository".into());
        }
        let anchor_head = observed.head;
        let config: crate::Config = decode(bytes)?;
        let (
            anchor_config_bytes,
            anchor_policy,
            anchor_policy_path,
            anchor_policy_bytes,
            anchor_host_config,
            anchor_ignored,
        ) = if anchor == root {
            (
                bytes.to_vec(),
                policy.clone(),
                policy_path.clone(),
                policy_bytes.clone(),
                config.host_config.clone(),
                config.preserve_ignored_in_place,
            )
        } else {
            let (anchor_config, anchor_bytes) = crate::configuration(anchor, config_path)?;
            let (anchor_policy, anchor_path, anchor_policy_bytes) =
                load_policy(r, anchor, config_path, &anchor_bytes)?
                    .ok_or("coordinator cleanup ownership is not adopted")?;
            (
                anchor_bytes,
                anchor_policy,
                anchor_path,
                anchor_policy_bytes,
                anchor_config.host_config,
                anchor_config.preserve_ignored_in_place,
            )
        };
        let historical = crate::verified_owner_publication::coordinator_history(
            anchor == root,
            &policy_namespace(&policy),
            &policy_namespace(&anchor_policy),
        )
        .ok_or("coordinator policy/configuration ownership namespace mismatch")?;
        let (anchor_registrations, anchor_registry_digest) =
            start::fixed_registrations(r, anchor, &anchor_head, &anchor_host_config, historical)?;
        let anchor_registrations = Arc::new(anchor_registrations);
        if !anchor_ignored.is_empty() {
            age::validate_ignored(
                &anchor_ignored,
                &facts::artifact_directories(anchor_registrations.config())?,
            )?;
        }
        let anchor_filemap_digest =
            crate::document::digest(&value!(anchor_registrations.filemap()))?;
        let source_head = if root == anchor {
            anchor_head.clone()
        } else {
            r.oid(root, "HEAD")?
        };
        let (registrations, registry_digest) = if root == anchor {
            (Arc::clone(&anchor_registrations), anchor_registry_digest)
        } else {
            let (regs, digest) = start::registrations(r, root, &source_head, &config.host_config)?;
            (Arc::new(regs), digest)
        };
        let roles = [
            (
                &anchor_registrations,
                config_path,
                &anchor_policy.state_directory,
            ),
            (
                &anchor_registrations,
                anchor_policy_path.as_str(),
                &anchor_policy.state_directory,
            ),
            (&registrations, config_path, &policy.state_directory),
            (
                &registrations,
                policy_path.as_str(),
                &policy.state_directory,
            ),
        ];
        crate::verified_lifecycle::recover_entries((), roles.len(), |(), i| {
            let (registry, path, state) = roles[i];
            start::registered_policy(registry, path, state)
        })?;
        artifact_disposal::registered(
            &policy
                .artifacts
                .iter()
                .map(|a| a.path.clone())
                .collect::<Vec<_>>(),
            &[registrations.config()],
        )?;
        let retained = &anchor_policy.retained_producers;
        crate::verified_lifecycle::recover_entries(
            BTreeSet::new(),
            retained.len(),
            |mut producers, i| {
                let producer = &retained[i];
                producer.validate(&anchor_policy)?;
                if !producers.insert(&producer.id)
                    || retained.iter().any(|other| {
                        producer_collision(
                            other.id != producer.id,
                            other.directory.starts_with(&producer.directory),
                            producer.directory.starts_with(&other.directory),
                        )
                    })
                {
                    return Err(
                        "repeated or overlapping retained producer registrations".to_string()
                    );
                }
                Ok(producers)
            },
        )?;
        start::registered_policy(&registrations, config_path, &config.report_directory)?;
        Ok(Some(Self {
            policy,
            policy_path,
            policy_bytes,
            config_path: config_path.into(),
            config_bytes: bytes.into(),
            source_root: root.into(),
            source_head,
            anchor_head,
            anchor_config_bytes,
            anchor_ignored,
            anchor_policy_path,
            anchor_policy_bytes,
            anchor_policy,
            anchor_filemap_digest,
            registrations,
            registry_digest,
            common,
        }))
    }
    // verus-boundary ec67399fc13f8184c7dedfb0bb9950116900ea9b63884b4f743d2a42f9fff2ff Use facts::equal_bytes and policy_namespace_matches to recheck committed coordinator configuration and selected ownership namespace.
    fn stable(&self, r: &mut Runner) -> Result<(), String> {
        let anchor = &self.policy.coordinator_root;
        let head = r.oid(anchor, "HEAD")?;
        let (config, bytes) = crate::configuration(anchor, &self.config_path)?;
        if !facts::equal_bytes(&r.blob(anchor, &head, &self.config_path)?, &bytes) {
            return Err("coordinator configuration differs from committed bytes".into());
        }
        let path = config
            .automatic_cleanup
            .ok_or("coordinator cleanup ownership disappeared")?;
        let bytes = fs::read(no_symlink_parents(anchor, &path)?).map_err(|e| e.to_string())?;
        if !facts::equal_bytes(&r.blob(anchor, &head, &path)?, &bytes) {
            return Err("coordinator cleanup policy differs from committed bytes".into());
        }
        let mut observed: Policy = decode(&bytes)?;
        if observed.coordinator_root == Path::new("git-main-worktree") {
            observed.coordinator_root = anchor.clone();
        }
        if !policy_namespace_matches(
            &policy_namespace(&self.anchor_policy),
            &policy_namespace(&observed),
        ) {
            return Err("coordinator ownership namespace changed; preserve pending work".into());
        }
        Ok(())
    }
    // verus-boundary e80e83848aebb2968665365eead85be03b325d27a8c35aa7b1d211fb4743de50 Use anchor_files to order HEAD, configuration and policy checks after verifying the physical checkout and common directory.
    fn anchor_stable(&self, r: &mut Runner) -> Result<(), String> {
        let anchor = &self.policy.coordinator_root;
        let observed = r.checkout_identity(anchor)?;
        if absolute(&observed.top, false)? != *anchor
            || absolute(&observed.common, false)? != self.common
            || !anchor_files(
                observed.head == self.anchor_head,
                || {
                    Ok(fs::read(no_symlink_parents(anchor, &self.config_path)?)
                        .map_err(|e| e.to_string())?
                        == self.anchor_config_bytes)
                },
                || {
                    Ok(
                        fs::read(no_symlink_parents(anchor, &self.anchor_policy_path)?)
                            .map_err(|e| e.to_string())?
                            == self.anchor_policy_bytes,
                    )
                },
            )?
        {
            return Err(
                "coordinator HEAD/configuration/policy changed; preserve pending work".into(),
            );
        }
        Ok(())
    }
}
#[cfg(not(verus_keep_ghost))]
struct Observation<'a> {
    inputs: &'a PolicyInputs,
    directory: &'a Path,
    scope: &'a Path,
    scan: Option<&'a scope::Scan>,
    history: Option<&'a service::History>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dbb437626fd14f6e3b400bdf2eb33bafbf466ddad36cead4a98519a246d6b5d9 Use namespace_available and status_pass to bracket native inventory and report generation with stability checks.
fn observe_status(
    r: &mut Runner,
    inputs: &PolicyInputs,
    scope: &Path,
    report: &mut Value,
    all: bool,
) -> Result<(), String> {
    let anchor = &inputs.policy.coordinator_root;
    let directory =
        no_symlink_parents(anchor, inputs.policy.state_directory.trim_end_matches('/'))?;
    let namespace_path = no_symlink_parents(&directory, "namespace.json")?;
    let existing = match fs::symlink_metadata(&directory) {
        Ok(_) => true,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(e) => return Err(e.to_string()),
    };
    if !namespace_available(
        directory.join("ledger.json").exists(),
        directory.join("owner.json").exists(),
    ) {
        return Err("aggregate cleanup state is retired; preserve originals and partition the current enrollments before adoption".into());
    }
    let namespace_bytes = if existing {
        Some(
            fs::read(&namespace_path)
                .map_err(|e| format!("unreadable enrollment namespace: {e}"))?,
        )
    } else {
        None
    };
    let namespace = if let Some(bytes) = &namespace_bytes {
        let declaration = json(bytes)?;
        let lease = Lease::acquire(
            &no_symlink_parents(&directory, "deployment.lease")?,
            Some(
                declaration["deployment_id"]
                    .as_str()
                    .ok_or("missing namespace deployment identity")?,
            ),
            false,
            false,
            Some(std::time::Duration::from_secs(r.config.timeout_seconds)),
        )?
        .ok_or("owner deployment is using the enrollment namespace")?;
        if declaration
            != value!({"schema":"chrono-worktree-enrollments/v1",
            "coordinator_root":anchor,"common":inputs.common,"deployment_id":lease.id()})
        {
            return Err(
                "enrollment namespace deployment identity changed; preserve records".into(),
            );
        }
        Some(lease)
    } else {
        None
    };
    let stable = |r: &mut Runner| -> Result<(), String> {
        inputs.anchor_stable(r)?;
        if inputs.source_root != inputs.policy.coordinator_root
            && (r.oid(&inputs.source_root, "HEAD")? != inputs.source_head
                || fs::read(no_symlink_parents(
                    &inputs.source_root,
                    &inputs.config_path,
                )?)
                .map_err(|e| e.to_string())?
                    != inputs.config_bytes
                || fs::read(no_symlink_parents(
                    &inputs.source_root,
                    &inputs.policy_path,
                )?)
                .map_err(|e| e.to_string())?
                    != inputs.policy_bytes)
        {
            return Err("status policy inputs changed during observation; preserve records".into());
        }
        if let Some(lease) = &namespace {
            lease.stable()?;
            if fs::read(&namespace_path).map_err(|e| e.to_string())?
                != *namespace_bytes.as_ref().unwrap()
            {
                return Err(
                    "enrollment namespace changed during observation; preserve records".into(),
                );
            }
        } else {
            match fs::symlink_metadata(&directory) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                _ => {
                    return Err(
                        "enrollment namespace appeared during observation; retry status".into(),
                    );
                }
            }
        }
        Ok(())
    };
    status_pass(
        r,
        |r| {
            stable(r)?;
            Ok(r)
        },
        |r| {
            Observation {
                inputs,
                directory: &directory,
                scope,
                scan: None,
                history: None,
            }
            .observe_attention(r, report, all)?;
            Ok(r)
        },
        stable,
    )
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // verus-boundary c888cfe4a8de19efee601cfa512acae655347f95a7ba911d6692257b04cb1cff Borrow the manager inputs, directory and scope for the read-only observation.
    fn observation(&self) -> Observation<'_> {
        Observation {
            inputs: &self.inputs,
            directory: &self.directory,
            scope: &self.scope,
            scan: None,
            history: None,
        }
    }
    // verus-boundary a50cbcf2aa37390ce80fc30b5862fd812646ef106c0173947019513cb7ecc50a Forward the manager observation to enrollment_paths without acquiring a writer.
    pub fn enrollment_paths(&self) -> Result<Vec<PathBuf>, String> {
        self.observation().enrollment_paths()
    }
    // verus-boundary 0d87950008d441d30505d507bb766d1c5cb8e191baf9d4d1a001c4f450127f62 Forward the runner and report to the same read-only observation as status.
    pub fn observe_attention(
        &self,
        r: &mut Runner,
        report: &mut Value,
        all: bool,
    ) -> Result<(), String> {
        self.observation().observe_attention(r, report, all)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Observation<'_> {
    /// Observe Git's explicit owner inventory without enrolling or leasing rows.
    /// This is diagnostic input, never authority for a later cleanup effect.
    // verus-boundary c4f4b1067aab1d882f052676c07341275eb354d6ed72a70070594702619733f9 Bind each fresh Git row to Scan::admit before observe_row, checkout IO and inventory publication.
    fn observe_inventory(
        &self,
        r: &mut Runner,
        exclude: &[PathBuf],
        report: &mut Value,
        all: bool,
        selected: &BTreeSet<PathBuf>,
    ) -> Result<BTreeSet<PathBuf>, String> {
        report["worktree_inventory"] = value!([]);
        let inventory = r.inventory(&self.inputs.policy.coordinator_root)?;
        let (_, addresses, _) = crate::verified_lifecycle::replay_entries(
            (&mut *r, BTreeSet::new(), &mut *report),
            inventory.len(),
            |(r, mut addresses, report), i| {
                let git = &inventory[i];
                let path = PathBuf::from(&git["worktree"]);
                if let Some(scan) = self.scan {
                    scan.admit(&self.inputs.policy.coordinator_root, &path)?;
                }
                if !addresses.insert(path.clone())
                    && self.scan.is_some_and(|s| s.read_only_companions)
                {
                    return Err(format!(
                        "duplicate Git worktree address: {}",
                        path.display()
                    ));
                }
                if !observe_row(
                    all,
                    path == self.scope,
                    exclude.contains(&path),
                    selected.contains(&path),
                ) {
                    return Ok::<_, String>((r, addresses, report));
                }
                let snapshot = self.enrollment_snapshot(&path);
                let entry = snapshot
                    .as_ref()
                    .ok()
                    .and_then(Option::as_ref)
                    .and_then(|ledger| ledger.current_entry(&path).map(|i| &ledger.entries[i]));
                let mut row = value!({"path":path,"head":git.get("HEAD"),"branch":git.get("branch"),
                "locked":git.contains_key("locked"),"prunable":git.contains_key("prunable"),
                "git":git,"enrollment_match":false});
                if let Some(e) = entry {
                    row["enrollment_status"] = value!(e.status);
                }
                let observed = (|| {
                    if let Err(error) = &snapshot {
                        return Err(error.clone());
                    }
                    absolute(&path, false)?;
                    let checkout = r.checkout_identity(&path)?;
                    row["checkout_identity"] = value!({"top":checkout.top,"common":checkout.common,
                    "metadata":checkout.metadata,"head":checkout.head,"branch":checkout.branch});
                    if checkout.top != path
                        || absolute(&checkout.common, false)? != self.inputs.common
                    {
                        return Err(
                            "checkout attachment belongs to a different physical repository".into(),
                        );
                    }
                    let attached = if path == self.inputs.policy.coordinator_root {
                        main_attachment(&path, &checkout.metadata)?
                    } else {
                        attachment_at(&path, &checkout.metadata)?
                    };
                    if let Some(scan) = self.scan.filter(|s| s.read_only_companions) {
                        row["unmanaged_link"] = value!(scan.unowned(
                            &self.inputs.policy.coordinator_root,
                            &path,
                            &attached,
                            matches!(snapshot, Ok(None)),
                            git.contains_key("prunable"),
                        ));
                    }
                    row["attachment"] = value!(attached);
                    if let Some(e) = entry {
                        if attached != e.attachment {
                            return Err("current enrollment attachment changed".into());
                        }
                        // HEAD and branch are mutable checkout state, not birth identity.
                        row["enrollment_match"] = value!(true);
                    }
                    Ok::<(), String>(())
                })();
                if let Err(error) = &observed {
                    row["attachment_error"] = value!(error);
                }
                let reason = preserve_row(
                    path == self.inputs.policy.coordinator_root,
                    exclude.contains(&path),
                    entry.is_some(),
                    observed.as_ref().err().map(String::as_str),
                    git.contains_key("locked"),
                    git.contains_key("prunable"),
                );
                row["status"] = value!(row_status(
                    observed.is_err(),
                    path == self.inputs.policy.coordinator_root,
                    exclude.contains(&path),
                    reason.is_some()
                ));
                if let Some(reason) = reason {
                    row["preserved_reason"] = match reason {
                        Ok(text) => value!(text),
                        Err(error) => value!(format!("unverified checkout attachment: {error}")),
                    };
                }
                report["worktree_inventory"]
                    .as_array_mut()
                    .unwrap()
                    .push(row);
                Ok((r, addresses, report))
            },
        )?;
        Ok(addresses)
    }
    // verus-boundary cb709bfa5be5d82de67f2cfffdf00370e6b7832f9a76e1854156b4c82134d148 Filter native address diagnostics through observation_error and pass them to observed_paths before returning the sorted paths.
    fn enrollment_paths(&self) -> Result<Vec<PathBuf>, String> {
        let mut errors = Vec::new();
        let paths = self.enrollment_paths_observed(|issue| {
            // In-progress address retirement can have no owner marker. Preserve
            // the existing execution selection; diagnostics still expose it.
            if observation_error(issue["owner_missing"].as_bool()) {
                errors.push(issue.to_string());
            }
        })?;
        observed_paths(paths, errors.len(), || errors.join("; "))
    }
    // verus-boundary d458cebefe1f62bf4f35f5192a6b117133e991519f17d32862666525aad6d86d Use scoped_record, history_class and observed_record with coordinator-only owner and ledger reads. Preserve the scope error and snapshot diagnosis before physical IO.
    fn enrollment_paths_observed(
        &self,
        mut issue: impl FnMut(Value),
    ) -> Result<Vec<PathBuf>, String> {
        let namespace = no_symlink_parents(&self.directory, "enrollments")?;
        let mut paths = Vec::new();
        let items = match fs::read_dir(namespace) {
            Ok(items) => items,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(paths),
            Err(e) => return Err(e.to_string()),
        };
        for item in items {
            let item = match item {
                Ok(item) => item,
                Err(error) => {
                    issue(value!({"record_path":null,"error":error.to_string()}));
                    continue;
                }
            };
            let observed = (|| {
                if !item.file_type().map_err(|e| e.to_string())?.is_dir() {
                    return Err("enrollment namespace contains an unknown member".into());
                }
                let marker = no_symlink_parents(&item.path(), "owner.json")?;
                let raw = match fs::read(marker) {
                    Ok(raw) => raw,
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                        issue(value!({"record_path":item.path(),"owner_missing":true,
                            "error":"enrollment owner marker unavailable; address unknown"}));
                        return Ok(None);
                    }
                    Err(error) => return Err(error.to_string()),
                };
                let owner = json(&raw)?;
                let address = owner["path"]
                    .as_str()
                    .ok_or("enrollment declaration lacks its worktree address")?;
                let path = PathBuf::from(address);
                if record_directory(&self.directory, &path)? != item.path() {
                    return Err("enrollment declaration address differs from its namespace".into());
                }
                if self.history.is_some_and(|h| h.records.contains_key(&path)) {
                    return Ok(None);
                }
                let admitted = self.scan.map_or(Ok(()), |scan| {
                    scan.admit(&self.inputs.policy.coordinator_root, &path)
                });
                Ok::<_, String>(scoped_record(path, admitted, |error| {
                    // Read only the coordinator record. An empty snapshot cannot
                    // establish physical absence or authorize metadata retirement.
                    let snapshot = self.enrollment_snapshot(Path::new(address));
                    let counts = snapshot
                        .as_ref()
                        .ok()
                        .and_then(Option::as_ref)
                        .map(|l| (l.entries.len(), l.retired_leases.len()));
                    issue(value!({"record_path":item.path(),"address":address,
                        "history":history_class(counts),"snapshot_error":snapshot.err(),
                        "action":"preserved","error":error}));
                }))
            })();
            let (updated, error) = observed_record(observed, paths);
            paths = updated;
            if let Some(error) = error {
                issue(value!({"record_path":item.path(),"error":error}));
            }
        }
        paths.sort();
        Ok(paths)
    }
    // verus-boundary 70405eb1ad2ea9d8d070b423187f17001d20ea593c46d3eed94efdc0a5d859e9 Resolve the active enrollment address before the native snapshot checks.
    fn enrollment_snapshot(&self, path: &Path) -> Result<Option<Ledger>, String> {
        self.snapshot_at(path, record_directory(self.directory, path)?)
    }
    // verus-boundary 97f61bf3391742c9412bebd73711a4c2bc2aa816be838ef62d8e5125783a63ba Apply the enrollment snapshot checks to either exact, lease-bound record location.
    fn snapshot_at(&self, path: &Path, record: PathBuf) -> Result<Option<Ledger>, String> {
        use crate::verified_attention::{
            SnapshotProtocol, snapshot_owned, snapshot_protocol, snapshot_stable,
        };
        match fs::symlink_metadata(&record) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.to_string()),
            Ok(_) => (),
        }
        let identity = directory_id(&record)?;
        let marker = no_symlink_parents(&record, "owner.json")?;
        let file = no_symlink_parents(&record, "ledger.json")?;
        let owner_bytes =
            fs::read(&marker).map_err(|e| format!("unreadable enrollment owner: {e}"))?;
        let bytes = fs::read(&file).map_err(|e| format!("unreadable enrollment ledger: {e}"))?;
        let ledger: Ledger = decode(&bytes)?;
        let protocol = snapshot_protocol(&ledger.schema, ledger.admission_id.is_some());
        let (expected_owner, admission_matches) = match &protocol {
            SnapshotProtocol::Unleased => (
                value!({"schema":"chrono-worktree-enrollment-owner/v1",
                    "coordinator_root":self.inputs.policy.coordinator_root,"common":self.inputs.common,"path":path}),
                true,
            ),
            SnapshotProtocol::Kernel => {
                let admission = ledger
                    .admission_id
                    .as_deref()
                    .ok_or("missing enrollment metadata identity")?;
                let observed =
                    crate::ownership::identity(&no_symlink_parents(&record, "metadata.lease")?)?;
                (
                    value!({"schema":"chrono-worktree-enrollment-owner/v2",
                    "coordinator_root":self.inputs.policy.coordinator_root,"common":self.inputs.common,
                    "path":path,"admission_id":admission}),
                    observed == admission,
                )
            }
            SnapshotProtocol::Invalid => {
                return Err("unknown enrollment snapshot schema or admission identity".into());
            }
        };
        if !snapshot_owned(
            &protocol,
            json(&owner_bytes)? == expected_owner,
            ledger.coordinator_root == self.inputs.policy.coordinator_root,
            ledger.common == self.inputs.common,
            ledger.entries.iter().all(|entry| entry.path == path),
            admission_matches,
        ) {
            return Err("enrollment snapshot belongs to a different owner".into());
        }
        crate::verified_lifecycle::recover_entries((), ledger.entries.len(), |(), i| {
            let entry = &ledger.entries[i];
            entry.check_agents()?;
            entry.terminal_handoff()?;
            Ok::<(), String>(())
        })?;
        crate::verified_lifecycle::recover_entries((), ledger.retired_leases.len(), |(), i| {
            ledger.retired_leases[i].check_agent()
        })?;
        if !snapshot_stable(
            directory_id(&record)? == identity,
            fs::read(&marker).map_err(|e| e.to_string())? == owner_bytes,
            fs::read(&file).map_err(|e| e.to_string())? == bytes,
        ) {
            return Err("enrollment snapshot changed during observation; retry status".into());
        }
        Ok(Some(ledger))
    }
    /// Project existing local state and Git inventory; never enroll or dispose.
    // verus-boundary 0f0d6e19d1ad9fe9d6343bee21cf8d8a7374770871510b2d9ba28bb89eb18315 Apply observation_scope, status_generation, select_record and include_retired to checked snapshots. Render classify, pending_action and complete_status before returning inventory_result.
    fn observe_attention(
        &self,
        r: &mut Runner,
        report: &mut Value,
        all: bool,
    ) -> Result<(), String> {
        use crate::verified_attention::{Attention, classify, needs_attention, pending_for_agent};
        let current = crate::AgentIdentity::from_report(report)?;
        let mut selected = BTreeSet::new();
        let mut unknown_creators = BTreeSet::new();
        let mut declared = BTreeSet::new();
        let mut empty_records = BTreeSet::new();
        let mut unreadable_records = 0;
        let mut namespace_error = None;
        let mut namespace_issues = Vec::new();
        // Read only the declared enrollment metadata to select this agent's work.
        // Other agents' physical checkouts are observed only by explicit all-status.
        let (scan, scope) = observation_scope(all, current.is_some());
        if scan {
            if let Some(history) = self.history {
                namespace_issues.extend(history.issues.iter().cloned());
            }
            let mine = |creator: Option<&crate::AgentIdentity>| {
                pending_for_agent(
                    creator.map(|a| a.id.as_str()).unwrap_or(""),
                    current.as_ref().map(|a| a.id.as_str()).unwrap_or(""),
                    true,
                )
            };
            match self.enrollment_paths_observed(|issue| namespace_issues.push(issue)) {
                Ok(paths) => {
                    for path in paths {
                        declared.insert(path.clone());
                        let snapshot = self.enrollment_snapshot(&path);
                        let ledger = snapshot.as_ref().ok().and_then(Option::as_ref);
                        let generation = snapshot.as_ref().map(|row| {
                            row.as_ref().map(|l| {
                                status_generation(l.current_entry(&path), l.entries.len()).map(
                                    |i| {
                                        let e = &l.entries[i];
                                        GenerationCreator {
                                            missing: e.creator_agent.is_none(),
                                            mine: mine(e.creator_agent.as_ref()),
                                            disposed: e.status == "disposed",
                                        }
                                    },
                                )
                            })
                        });
                        let mut choice = select_record(
                            all,
                            path == self.inputs.policy.coordinator_root,
                            generation,
                        );
                        if let Some(ledger) = ledger {
                            choice = crate::verified_lifecycle::replay_entries(
                                choice,
                                ledger.retired_leases.len(),
                                |choice, i| {
                                    let creator = ledger.retired_leases[i].creator_agent.as_ref();
                                    Ok::<_, String>(include_retired(
                                        choice,
                                        creator.is_none(),
                                        mine(creator),
                                    ))
                                },
                            )?;
                        }
                        if choice.unknown {
                            unknown_creators.insert(path.clone());
                        }
                        if choice.empty {
                            empty_records.insert(path.clone());
                        }
                        if choice.unreadable {
                            unreadable_records += 1;
                        }
                        if choice.selected {
                            selected.insert(path);
                        }
                    }
                }
                Err(error) => namespace_error = Some(error),
            }
        }
        let mut inventory = value!({});
        let mut inventory_error = None;
        let git_addresses = match self.observe_inventory(r, &[], &mut inventory, all, &selected) {
            Ok(addresses) => addresses,
            Err(error) => {
                inventory_error = Some(error);
                inventory["worktree_inventory"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|row| row["path"].as_str().map(PathBuf::from))
                    .collect()
            }
        };
        for path in git_addresses {
            if unknown_creator(
                path == self.inputs.policy.coordinator_root,
                declared.contains(&path),
                empty_records.contains(&path),
            ) {
                unknown_creators.insert(path);
            }
        }
        let git_rows: BTreeMap<PathBuf, Value> = inventory["worktree_inventory"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| (PathBuf::from(row["path"].as_str().unwrap()), row.clone()))
            .collect();
        let mut paths: BTreeSet<PathBuf> = git_rows.keys().cloned().collect();
        let mut rows = Vec::new();
        paths.extend(selected);
        paths.insert(self.scope.to_path_buf());
        if let Some(error) = &namespace_error {
            rows.push(value!({"path":null,"work_state":"unknown",
                "cleanup_state":"unknown","attention_required":true,
                "agent_attention_required":false,
                "next_action":"inspect-enrollment-namespace","error":error}));
        }
        if let Some(error) = &inventory_error {
            rows.push(
                value!({"path":null,"work_state":"unknown","cleanup_state":"unknown",
                "attention_required":true,"agent_attention_required":false,
                "next_action":"inspect-git-inventory","error":error}),
            );
        }
        for issue in &namespace_issues {
            rows.push(value!({"path":null,"record_path":issue["record_path"],
                "work_state":"unknown","cleanup_state":"unknown",
                "attention_required":true,"agent_attention_required":false,
                "next_action":"inspect-enrollment-namespace","error":issue["error"]}));
        }
        for path in paths {
            let snapshot = self.enrollment_snapshot(&path);
            let entry = snapshot
                .as_ref()
                .ok()
                .and_then(Option::as_ref)
                .and_then(|ledger| {
                    status_generation(ledger.current_entry(&path), ledger.entries.len())
                        .map(|i| &ledger.entries[i])
                });
            let physical = fs::symlink_metadata(&path);
            let physical_readable = physical
                .as_ref()
                .map(|_| true)
                .unwrap_or_else(|e| e.kind() == std::io::ErrorKind::NotFound);
            let git = git_rows.get(&path);
            let error = snapshot
                .as_ref()
                .err()
                .cloned()
                .or_else(|| {
                    physical
                        .as_ref()
                        .err()
                        .filter(|e| e.kind() != std::io::ErrorKind::NotFound)
                        .map(ToString::to_string)
                })
                .or_else(|| {
                    git.and_then(|g| g["attachment_error"].as_str())
                        .map(str::to_owned)
                });
            let cleanup = entry.map(|e| e.status.as_str()).unwrap_or("unregistered");
            let view = classify(
                cleanup,
                path == self.inputs.policy.coordinator_root,
                snapshot.is_ok() && physical_readable && error.is_none(),
                entry.is_some(),
                physical.is_ok(),
                git.is_some(),
                git.is_some_and(|g| g["enrollment_match"] == true),
                entry.is_some_and(|e| e.terminal.is_some()),
            );
            // This match only encodes the proved classification for JSON/CLI.
            let (work, action) = match &view {
                Attention::Coordinator => ("coordinator", "none"),
                Attention::Active => ("active", "complete-work-and-finish"),
                Attention::TerminalPending => ("terminal", "maintain"),
                Attention::Retained => ("terminal", "resolve-retention-and-finish"),
                Attention::Disposed => ("terminal", "none"),
                Attention::Unregistered => ("unregistered", "inspect-and-import"),
                Attention::Unknown => ("unknown", "inspect-original-state"),
            };
            let creator = entry.and_then(|e| e.creator_agent.as_ref());
            let report_handoff_pending = entry.is_some_and(Entry::report_handoff_pending);
            let metadata_retirement_pending = retirement_pending(
                path == self.inputs.policy.coordinator_root,
                entry.is_some(),
                physical
                    .as_ref()
                    .err()
                    .is_some_and(|e| e.kind() == std::io::ErrorKind::NotFound),
                git.is_some(),
                snapshot.as_ref().ok().and_then(Option::as_ref).is_some(),
            );
            if metadata_retirement_pending
                && snapshot
                    .as_ref()
                    .ok()
                    .and_then(Option::as_ref)
                    .is_some_and(|ledger| ledger.retired_leases.is_empty())
            {
                unknown_creators.insert(path.clone());
            }
            let attention_required = needs_attention(&view) || report_handoff_pending;
            let action =
                pending_action(report_handoff_pending, metadata_retirement_pending, action);
            let agent_attention = pending_for_agent(
                creator.map(|a| a.id.as_str()).unwrap_or(""),
                current.as_ref().map(|a| a.id.as_str()).unwrap_or(""),
                attention_required,
            );
            rows.push(value!({"path":path,"work_state":work,"cleanup_state":cleanup,
                "branch":entry.map(Entry::current_branch),"creator_agent":creator,
                "custodian_agent":entry.and_then(|e| e.custodian_agent.as_ref()),
                "cleanup_progress":entry.and_then(|e| e.cleanup.as_ref()),
                "agent_attention_required":agent_attention,
                "attention_required":attention_required,"next_action":action,
                "report_handoff_pending":report_handoff_pending,
                "metadata_retirement_pending":metadata_retirement_pending,
                "ledger_path":record_directory(&self.directory, &path)?.join("ledger.json"),
                "physical_present":physical.is_ok(),"git_registered":git.is_some(),
                "terminal_receipt":entry.and_then(|e| e.terminal.as_ref()).filter(|t| t.established.is_none()).map(|t| &t.receipt),
                "terminal_handoff":entry.map(Entry::terminal_handoff).transpose()?.flatten(),
                "cleanup_receipt":entry.and_then(|e| e.attempts.last()).and_then(|a| a.receipt.as_ref()),
                "git_observation":git,"error":error}));
            if let (true, Some(state)) = (
                self.scan.is_some_and(|s| s.read_only_companions),
                rows.last_mut(),
            ) {
                state["enrollment_absent"] =
                    value!(!declared.contains(&path) && matches!(snapshot, Ok(None)));
            }
            if let Some(ledger) = snapshot.as_ref().ok().and_then(Option::as_ref) {
                for pending in &ledger.retired_leases {
                    let agent_attention = pending_for_agent(
                        pending
                            .creator_agent
                            .as_ref()
                            .map(|a| a.id.as_str())
                            .unwrap_or(""),
                        current.as_ref().map(|a| a.id.as_str()).unwrap_or(""),
                        true,
                    );
                    rows.push(value!({"path":path,"record_kind":"retired-lease",
                        "work_state":"terminal","cleanup_state":"capability-retirement-pending",
                        "branch":pending.branch,"creator_agent":pending.creator_agent,
                        "retired_lease_path":pending.ownership.path,"error":pending.error,
                        "attention_required":true,"agent_attention_required":agent_attention,
                        "next_action":"maintain-retired-lease"}));
                }
            }
        }
        if let Some(history) = self.history {
            for (path, held) in &history.records {
                if let Some(record) = held {
                    if record.row["creator_agent"].is_null() {
                        unknown_creators.insert(path.clone());
                    }
                    rows.push(record.row.clone());
                }
            }
        }
        report["worktree_status"] = value!({"schema":"chrono-worktree-status/v1",
            "scope":scope,
            "agent":report["agent"],"unknown_creator_records":unknown_creators.len(),
            "unreadable_records":unreadable_records,"namespace_error":namespace_error,
            "namespace_issues":namespace_issues,"inventory_error":inventory_error,
            "agent_observation_complete":complete_status(current.is_some(),unknown_creators.len(),unreadable_records,namespace_error.is_some(),namespace_issues.len(),inventory_error.is_some()),"worktrees":rows});
        inventory_result(inventory_error)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // Drop metadata leases before dispatch. Keep this operation's fixed
    // registrations so completion cannot activate the coordinator as a caller.
    // verus-boundary ec80faaf4cf01cc0a02e9b326a40d036cbd9d72e43322db614181d67c7042707 Transfer the loaded PolicyInputs out of the manager without reconstructing ownership.
    pub fn into_inputs(self) -> PolicyInputs {
        self.inputs
    }

    // verus-boundary 9329bd57f26f46281fea5a1f029ae4237259dcb2d502de42cc678bed7f6e59ba Use protect_coordinator to open a separate native read scope only for a distinct unprotected coordinator.
    fn protect_reports(&self, r: &mut Runner, invoking: &Path) -> Result<(), String> {
        let coordinator = &self.inputs.policy.coordinator_root;
        if protect_coordinator(coordinator != invoking, r.coordinator_inputs.is_some()) {
            // Maintain a distinct coordinator once and retain only this
            // invocation's explicitly read originals until publication.
            r.coordinator_inputs = Some(crate::retention::read_scope(coordinator)?);
        }
        Ok(())
    }

    // verus-boundary 2f43994ff87735d8b8ce1a2c619b35cf0cd6d4e07798056d9348c9d484cd0620 Pass the metadata result through mapped_inputs to restore_absent_policy with the original manager.
    fn open(
        r: &mut Runner,
        root: &Path,
        config_path: &str,
        bytes: &[u8],
        token: &str,
        scope: &Path,
        exclusive_namespace: bool,
        wait: bool,
    ) -> Result<Option<Self>, String> {
        mapped_inputs(
            Self::open_metadata(
                r,
                root,
                config_path,
                bytes,
                token,
                scope,
                exclusive_namespace,
                wait,
                false,
            )?,
            |mut manager| {
                manager.restore_absent_policy(r)?;
                Ok(manager)
            },
        )
    }
    // Metadata ownership and its durable consumers do not depend on whether an
    // absent checkout's adopted policy can still be interpreted.
    // verus-boundary f387d0e3c23ce326e00f0f0ca6260aa7591192bd1879b971fc089fdeb7030aa9 Use mapped_inputs to bind PolicyInputs::load to the selected shared or exclusive namespace acquisition.
    fn open_metadata(
        r: &mut Runner,
        root: &Path,
        config_path: &str,
        bytes: &[u8],
        token: &str,
        scope: &Path,
        exclusive_namespace: bool,
        wait: bool,
        recover_published_results: bool,
    ) -> Result<Option<Self>, String> {
        mapped_inputs(PolicyInputs::load(r, root, config_path, bytes)?, |inputs| {
            Self::from_inputs(
                r,
                inputs,
                token,
                scope,
                if exclusive_namespace {
                    EnrollmentAccess::Exclusive
                } else {
                    EnrollmentAccess::Shared
                },
                wait,
                true,
                recover_published_results,
            )
        })
    }
    // verus-boundary 9082fca6a37b37f9887c39bf670de3081ae1bd99de448dd3d5fa4702af7aac1e Open the ordinary native record without any historical transfer authority.
    pub fn from_inputs(
        r: &mut Runner,
        inputs: PolicyInputs,
        token: &str,
        scope: &Path,
        access: EnrollmentAccess,
        wait: bool,
        protect: bool,
        recover_published_results: bool,
    ) -> Result<Self, String> {
        Self::open_record(
            r,
            inputs,
            token,
            scope,
            access,
            wait,
            protect,
            recover_published_results,
            None,
        )
    }
    // verus-boundary ddb908ea533365fcf74e67d4d90c882016f84e1fe25940c099a39a0d9dc85c21 Open native directory and metadata leases, verify owner and ledger, and forbid initialization or mutation on historical replay.
    fn open_record(
        r: &mut Runner,
        inputs: PolicyInputs,
        token: &str,
        scope: &Path,
        access: EnrollmentAccess,
        wait: bool,
        protect: bool,
        recover_published_results: bool,
        retirement_replay: Option<bool>,
    ) -> Result<Self, String> {
        let scope = absolute(scope, true)?;
        let policy = &inputs.policy;
        let anchor = &policy.coordinator_root;
        let common = inputs.common.clone();
        let directory = no_symlink_parents(anchor, policy.state_directory.trim_end_matches('/'))?;
        fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
        if !namespace_available(
            directory.join("ledger.json").exists(),
            directory.join("owner.json").exists(),
        ) {
            return Err("aggregate cleanup state is retired; preserve originals and partition the current enrollments before adoption".into());
        }
        let namespace = open_namespace(
            &inputs,
            &directory,
            matches!(access, EnrollmentAccess::Exclusive),
            wait.then_some(std::time::Duration::from_secs(r.config.timeout_seconds)),
        )?;
        if retirement_replay.is_some() {
            crate::verified_lifecycle::require_match(
                matches!(access, EnrollmentAccess::Existing)
                    && !protect
                    && !recover_published_results,
                "historical registration is read only",
            )?;
        }
        let retired = retirement_replay == Some(true);
        let record_directory = if retired {
            historical_directory(&directory, &scope)?
        } else {
            prepare_enrollment_directory(&directory, &scope, &access)?
        };
        let kernel = policy.schema == "chrono-worktree-automatic-cleanup/v2";
        let directory_lease = if kernel {
            Some(
                crate::ownership::DirectoryLease::acquire(
                    &record_directory,
                    true,
                    wait.then_some(std::time::Duration::from_secs(r.config.timeout_seconds)),
                )?
                .ok_or("enrollment metadata is busy")?,
            )
        } else {
            None
        };
        if !retired && !retirement::absent(&historical_directory(&directory, &scope)?)? {
            return Err("address acquired a historical registration".into());
        }
        if retirement_replay.is_none()
            && !retirement::absent(&record_directory.join("handoff.json"))?
        {
            return Err(
                "historical registration transfer is pending; resume the pinned scope".into(),
            );
        }
        if retirement_replay.is_some() {
            crate::ownership::identity(&no_symlink_parents(&record_directory, "owner.json")?)?;
            crate::ownership::identity(&no_symlink_parents(&record_directory, "ledger.json")?)?;
        }
        if record_directory.join("retirement.json").exists() {
            return Err("enrollment metadata retirement is pending; resume maintain".into());
        }
        let ledger_path = no_symlink_parents(&record_directory, "ledger.json")?;
        let marker = no_symlink_parents(&record_directory, "owner.json")?;
        // Recheck under the directory lease. A partial or retired address cannot
        // authorize finish to publish a replacement owner or metadata lease.
        let initialize = enrollment_initialization(
            &access,
            || marker.try_exists().map_err(|e| e.to_string()),
            "enrollment owner missing; preserve its records",
        )?;
        let gate_path = record_directory.join("gate.lock");
        let gate = if kernel {
            if gate_path.exists() {
                return Err("unknown enrollment gate; preserve its records".into());
            }
            let owner = if marker.exists() {
                Some(json(&fs::read(&marker).map_err(|e| e.to_string())?)?)
            } else {
                None
            };
            let expected = owner
                .as_ref()
                .map(|v| {
                    v["admission_id"]
                        .as_str()
                        .ok_or("missing enrollment metadata identity")
                })
                .transpose()?;
            let path = record_directory.join("metadata.lease");
            let lease = Lease::acquire(
                &path,
                expected,
                initialize && expected.is_none(),
                true,
                wait.then_some(std::time::Duration::from_secs(r.config.timeout_seconds)),
            )?
            .ok_or("enrollment metadata is busy")?;
            Gate {
                path,
                token: token.into(),
                lease: Some(lease),
                directory: directory_lease,
            }
        } else {
            let waiting = std::time::Instant::now();
            loop {
                match fs::create_dir(&gate_path) {
                    Ok(()) => break,
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                        if !gate_retry(
                            wait,
                            waiting.elapsed()
                                >= std::time::Duration::from_secs(r.config.timeout_seconds),
                        ) {
                            return Err("enrollment metadata remains busy or interrupted; no lock was expired".into());
                        }
                        std::thread::sleep(std::time::Duration::from_millis(10));
                    }
                    Err(e) => return Err(e.to_string()),
                }
            }
            let gate = Gate {
                path: gate_path,
                token: token.into(),
                lease: None,
                directory: None,
            };
            fs::write(gate.path.join("owner"), token).map_err(|e| e.to_string())?;
            gate
        };
        let schema = if kernel {
            "chrono-worktree-enrollment-state/v2"
        } else {
            "chrono-worktree-enrollment-state/v1"
        };
        let admission_id = gate.lease.as_ref().map(|l| l.id().to_owned());
        let expected_owner = if kernel {
            value!({"schema":"chrono-worktree-enrollment-owner/v2","coordinator_root":anchor,"common":common,"path":scope,"admission_id":admission_id})
        } else {
            value!({"schema":"chrono-worktree-enrollment-owner/v1","coordinator_root":anchor,"common":common,"path":scope})
        };
        let ledger: Ledger = match fs::read(&ledger_path) {
            Ok(b) => decode(&b)?,
            Err(e)
                if create_ledger(initialize, e.kind() == std::io::ErrorKind::NotFound, || {
                    marker.exists()
                }) =>
            {
                let ledger = Ledger {
                    schema: schema.into(),
                    coordinator_root: anchor.clone(),
                    common: common.clone(),
                    entries: vec![],
                    admission_id: admission_id.clone(),
                    retired_leases: vec![],
                };
                if !kernel {
                    write_json(&marker, &expected_owner, true)?;
                }
                write_json(&ledger_path, &ledger, true)?;
                ledger
            }
            Err(e) => {
                return Err(format!(
                    "missing or unreadable cleanup ledger; preserve enrolled work: {e}"
                ));
            }
        };
        if !ledger_identity(
            ledger.schema == schema,
            ledger.coordinator_root == *anchor,
            ledger.common == common,
            ledger.admission_id == admission_id,
        ) {
            return Err(
                "cleanup ledger/ownership identity mismatch; preserve legacy records".into(),
            );
        }
        if initialize && kernel && !marker.exists() && ledger.entries.is_empty() {
            write_json(&marker, &expected_owner, true)?;
        }
        if json(&fs::read(&marker).map_err(|e| e.to_string())?)? != expected_owner {
            return Err("cleanup owner identity mismatch".into());
        }
        // Entries are successive physical attachments, with disposed generations
        // retained in order. A pathname may have only one unresolved generation.
        crate::verified_lifecycle::recover_entries((), ledger.retired_leases.len(), |(), i| {
            ledger.retired_leases[i].check_agent()?;
            if !kernel {
                return Err("retired capabilities require kernel ownership".into());
            }
            Ok::<_, String>(())
        })?;
        // Every entry is scoped to this same path. The previous generation suffices.
        crate::verified_lifecycle::recover_entries(None, ledger.entries.len(), |previous, i| {
            let e = &ledger.entries[i];
            if e.path != scope {
                return Err("enrollment record contains another worktree".into());
            }
            e.check_agents()?;
            if !cache_record(
                e.cache_only,
                e.path == *anchor,
                &e.status,
                e.terminal.is_some(),
            ) {
                return Err(
                    "main cache enrollment cannot authorize terminal worktree disposal".into(),
                );
            }
            if !generation_valid(previous, &e.status, e.terminal.is_some(), e.uses.len()) {
                return Err("invalid cleanup enrollment state".into());
            }
            absolute(&e.path, true)?;
            Ok::<_, String>(Some(e.status.as_str()))
        })?;
        let manager = Self {
            inputs,
            ledger,
            directory,
            scope,
            record_directory,
            _namespace: namespace,
            _gate: gate,
        };
        open_records(
            manager,
            recover_published_results,
            protect,
            |mut m| {
                m.reconcile_published_results()?;
                Ok(m)
            },
            |m| {
                m.originals()
                    .protect_originals(&m.ledger, |e| m.policy_binding(e).map(|_| ()))?;
                Ok(m)
            },
        )
    }
    /// The enrollment is an actual durable consumer, independently of any
    /// invocation's read scope. These are the fields owned by this schema;
    /// neither JSON traversal nor a directory scan defines dependencies.
    // verus-boundary 071a573a511db75ce45969cb0796db87be1673d02e4f299bf7a46bc14bcc83eb Borrow the coordinator, state directory, enrollment scope and live leases from this manager without reacquiring locks.
    fn originals(&self) -> LifecycleOriginals<'_> {
        LifecycleOriginals {
            root: &self.inputs.policy.coordinator_root,
            directory: &self.inputs.policy.state_directory,
            scope: &self.scope,
            namespace: &self._namespace,
            gate: self._gate.lease.as_ref(),
        }
    }
    // verus-boundary c2e386b9918bac6fa755e02204fb45dbbb2c341790bbb07d0f94517396c4f09c Read the native receipt, guarded file and JSON fields and supply the inventory and dependency APIs to result_document, result_report_matches and bind_published_result.
    fn published_result(
        &self,
        receipt: &Receipt,
        binding: &str,
        role: &str,
    ) -> Result<
        Option<(
            Option<crate::retention::Guard>,
            Option<crate::retention::Guard>,
        )>,
        String,
    > {
        use crate::verified_lifecycle as policy;
        let root = &self.inputs.policy.coordinator_root;
        let receipt_guard = crate::retention::consumer_read_guard(root, &receipt.path, role)?;
        let original = json(&self.originals().receipt(receipt)?)?;
        policy::with_pending(original["report_path"].as_str(), None, |path| {
            let physical = no_symlink_parents(root, path)?;
            let report_guard = crate::retention::consumer_read_guard(root, path, role)?;
            let read = fs::read(physical)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
            let document = policy::result_document(read, |bytes| json(bytes))?;
            policy::with_pending(document, None, |(bytes, report)| {
                let accepted = policy::bind_published_result(
                    policy::result_report_matches(
                        report["schema"].as_str(),
                        report["report_path"] == path,
                        report["status"].as_str(),
                        report[binding] == value!(receipt),
                    ),
                    || crate::retention::Inventory::adopted(root),
                    |inventory| {
                        inventory.published_original(path, &sha256(&bytes), bytes.len() as u64)
                    },
                    || crate::recovery::bind_report_inputs_for_consumer(root, &report, Some(role)),
                );
                policy::guarded_result(accepted, (report_guard, receipt_guard))
            })
        })
    }

    /// These are pending report handoffs, not an additional command history.
    /// A full original accepting this receipt ends only its interim ledger
    /// reference. The report's own consumers and dependency edges remain.
    // verus-boundary 893cdb4c3ec79a4582f0b3c6be48f44aa0c9ac5299cd0fb0c76cd079e83e51a4 Supply ledger rows, typed pending lists and native JSON updates to recover_entries, result_fields and finish_pending_result with both read guards.
    fn reconcile_published_results(&mut self) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let role = self.originals().original_role()?;
        let count = self.ledger.entries.len();
        policy::recover_entries(&mut *self, count, |manager, i| {
            policy::recover_entries(&mut *manager, policy::RESULT_KINDS, |state, kind| {
                let (field, binding) = policy::result_fields(kind);
                let receipts: Option<Vec<Receipt>> =
                    serde_json::from_value(state.ledger.entries[i].enrollment[field].clone())
                        .map_err(|e| format!("invalid pending result handoff: {e}"))?;
                let receipts = receipts.unwrap_or_default();
                policy::recover_entries(&mut *state, receipts.len(), |entry, j| {
                    let receipt = &receipts[j];
                    let transfer = entry.published_result(receipt, binding, &role)?;
                    policy::finish_pending_result(
                        entry,
                        transfer,
                        |owner| {
                            let pending = owner.ledger.entries[i].enrollment[field]
                                .as_array_mut()
                                .ok_or("pending result handoffs")?;
                            let exact = value!(receipt);
                            pending.retain(|value| policy::keep_pending_result(*value == exact));
                            let empty = pending.is_empty();
                            Ok((owner, empty))
                        },
                        |owner| {
                            owner.ledger.entries[i]
                                .enrollment
                                .as_object_mut()
                                .ok_or("enrollment object")?
                                .remove(field);
                            Ok(owner)
                        },
                        |owner| owner.save_result_handoff(),
                    )
                })?;
                Ok::<_, String>(state)
            })?;
            Ok::<_, String>(manager)
        })?;
        policy::after_check(self.reconcile_terminal_handoffs(), || {
            self.reconcile_cleanup_results()
        })
    }

    /// A sealed producer can outlive its caller's ledger update. Recover only
    /// the original result reference; cleanup effects still require their own
    /// identity, ownership and Git checks in the normal execution path.
    // verus-boundary 165dc1f2492111176af8c79e352fc8ea4e237b54caf8489e7cb45a4eb689b953 Supply typed ledger fields, producer JSON, guarded receipt I/O and native storage to pending_cleanup, defer_cleanup, read_cleanup_result, confirm_cleanup and persist_handoff.
    fn reconcile_cleanup_results(&mut self) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let root = self.inputs.policy.coordinator_root.clone();
        policy::with_pending(
            crate::retention::Inventory::adopted(&root)?,
            (),
            |inventory| {
                let role = self.originals().original_role()?;
                let config: crate::Config = decode(&self.inputs.anchor_config_bytes)?;
                let count = self.ledger.entries.len();
                policy::recover_entries(self, count, |state, i| {
                    let e = &state.ledger.entries[i];
                    let pending = policy::pending_cleanup(
                        !e.enrollment["age_retirement"].is_null(),
                        e.attempts.last().map(|a| (a, a.receipt.is_some())),
                        e.terminal.as_ref(),
                        || e.terminal_handoff(),
                        |a| a.path == format!("{}{}.json", config.report_directory, a.token),
                    )?;
                    let transfer =
                        policy::with_pending(pending, None, |(attempt, terminal, handoff)| {
                            let source =
                                inventory.producer_status("lifecycle-original", &attempt.path)?;
                            let records = &source["records"];
                            let record = &records[0];
                            let defer = policy::defer_cleanup(
                                records.as_array().map_or(0, Vec::len),
                                record["sealed"].as_bool(),
                                record["outcome"]["publication"] == "interrupted",
                                record["outcome"]["completion"] == "not-established",
                                !record["observed_return"].is_null(),
                            );
                            policy::read_cleanup_result(
                                defer,
                                || {
                                    crate::retention::consumer_read_guard(
                                        &root,
                                        &attempt.path,
                                        &role,
                                    )
                                },
                                || {
                                    crate::recovery::state_bytes_for_consumer(
                                        &root,
                                        &attempt.path,
                                        Some(&role),
                                    )
                                },
                                |bytes| json(bytes),
                                |bytes, report| {
                                    policy::confirm_cleanup(
                                        policy::published_cleanup_receipt(
                                            &attempt.cleanup_receipt_identity(
                                                report,
                                                &state.inputs.policy.coordinator_root,
                                                &state.inputs.config_path,
                                            ),
                                            report["status"].as_str().unwrap_or(""),
                                            report
                                                .get("terminal_handoff")
                                                .map(|facts| facts == &handoff),
                                            report["terminal_receipt"] == value!(terminal.receipt),
                                        ),
                                        || {
                                            inventory.published_original(
                                                &attempt.path,
                                                &sha256(bytes),
                                                bytes.len() as u64,
                                            )
                                        },
                                        || state.originals().verify_inputs(report),
                                    )
                                },
                                |bytes| sha256(bytes),
                            )
                        })?;
                    policy::persist_handoff(state, transfer, |manager, sha256| {
                        let attempt = manager.ledger.entries[i].attempts.last_mut().unwrap();
                        attempt.receipt = Some(Receipt {
                            path: attempt.path.clone(),
                            sha256,
                        });
                        // Keep the existing read capability through the atomic update.
                        manager.save_result_handoff()?;
                        Ok(manager)
                    })
                })
            },
        )
    }

    /// Older terminals can predate the retention store. An already published
    /// cleanup which read those exact bytes can identify the terminal facts
    /// for completed artifacts-only history. It cannot establish tree removal.
    // verus-boundary 2b04ada824dbfa583151e849db2e271ce028019ce74bd6769c66b06b45f8af8e Supply the last native attempt, report configuration, JSON fields and retention I/O to cleanup_candidate, guarded_receipt, consume_cleanup and preserved_cleanup_consumed_terminal.
    fn cleanup_consumed_terminal(
        &self,
        entry: &Entry,
        terminal: &Terminal,
        terminal_bytes: &[u8],
        inventory: &crate::retention::Inventory,
        role: &str,
    ) -> Result<bool, String> {
        use crate::verified_lifecycle as policy;
        let candidate = policy::cleanup_candidate(
            policy::artifacts_only_terminal(
                &entry.status,
                terminal.artifacts_only,
                terminal.dispose_evidence,
            ),
            entry.attempts.last().map(|a| (a, a.receipt.as_ref())),
            |attempt, receipt| {
                let config: crate::Config = decode(&self.inputs.anchor_config_bytes)?;
                Ok::<_, String>(policy::cleanup_path(
                    &receipt.path,
                    &attempt.path,
                    &format!("{}{}.json", config.report_directory, attempt.token),
                ))
            },
        );
        let root = &self.inputs.policy.coordinator_root;
        let original = policy::guarded_receipt(
            candidate,
            |(_, receipt)| crate::retention::consumer_read_guard(root, &receipt.path, role),
            |(_, receipt)| self.originals().receipt(receipt),
        );
        policy::consume_cleanup(
            original,
            |(_, receipt), len| {
                inventory.published_original(&receipt.path, &receipt.sha256, len as u64)
            },
            |(_, receipt)| inventory.producer_status("lifecycle-original", &receipt.path),
            |bytes| json(bytes),
            |(attempt, _), source, result| {
                let records = &source["records"];
                let released = policy::released_record(
                    records.as_array().map_or(0, Vec::len),
                    records[0]["phase"].as_str(),
                    records[0]["sealed"].as_bool(),
                );
                policy::preserved_cleanup_consumed_terminal(
                    &attempt.cleanup_receipt_identity(
                        result,
                        &self.inputs.policy.coordinator_root,
                        &self.inputs.config_path,
                    ),
                    released,
                    result["destination"] == value!(entry.path),
                    result["head"] == terminal.head,
                    result["status"].as_str().unwrap_or(""),
                    result["worktree_removal"].as_str().unwrap_or(""),
                    result["terminal_receipt"] == value!(terminal.receipt),
                    result["terminal_input"]
                        == self.originals().retained_input(
                            &terminal.receipt.path,
                            terminal_bytes,
                            "receipt",
                        ),
                )
            },
        )
    }

    // verus-boundary e138d2a7066399d0c7c66d9c72d3bdfd99b0a79007fa76236ae8e5c8b5f7cae7 Supply ledger references, JSON projections, retention I/O and native assignment to recover_entries, guarded_receipt, terminal_transfer, publication_digest and save_transfer.
    fn reconcile_terminal_handoffs(&mut self) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let role = self.originals().original_role()?;
        let count = self.ledger.entries.len();
        policy::recover_entries(self, count, |manager, i| {
            let root = &manager.inputs.policy.coordinator_root;
            let e = &manager.ledger.entries[i];
            let pending = policy::pending_terminal(
                e.terminal_handoff(),
                !e.enrollment["age_retirement"].is_null(),
                e.terminal.as_ref(),
            );
            let original = policy::guarded_receipt(
                pending,
                |terminal| {
                    crate::retention::consumer_read_guard(root, &terminal.receipt.path, &role)
                },
                |terminal| manager.originals().receipt(&terminal.receipt),
            );
            let transfer = policy::terminal_transfer(
                original,
                |bytes| json(bytes),
                |terminal, original| {
                    policy::recover_original(
                        policy::terminal_original(original["schema"].as_str()),
                        || {
                            policy::absence_original(
                                &e.status,
                                e.enrollment["absent_adoption"] == value!(terminal.receipt),
                                original["binding"] == e.birth_binding(),
                                original["head"].as_str(),
                                &terminal.head,
                                &terminal.retained_commit,
                                terminal.dispose_evidence,
                                terminal.artifacts_only,
                                original["observed_worktree"].as_str(),
                                original["original_outcomes"].as_str(),
                                original["task_completion"].as_str(),
                            )
                        },
                        || {
                            policy::completion_original(
                                original["path"] == value!(e.path),
                                original["attachment"] == value!(e.attachment),
                                original["head"].as_str(),
                                &terminal.head,
                                original["retained_commit"].as_str(),
                                &terminal.retained_commit,
                                original["dispose_evidence"].as_bool(),
                                terminal.dispose_evidence,
                                original["artifacts_only"].as_bool(),
                                terminal.artifacts_only,
                                original["handoff"].as_str(),
                            )
                        },
                    )
                },
                |terminal, bytes, guarded| {
                    policy::publication_digest(
                        crate::retention::Inventory::adopted(root),
                        guarded,
                        |owner| {
                            owner.published_original(
                                &terminal.receipt.path,
                                &terminal.receipt.sha256,
                                bytes.len() as u64,
                            )
                        },
                        |owner| manager.cleanup_consumed_terminal(e, terminal, bytes, owner, &role),
                        || crate::document::digest(&e.terminal_facts(terminal)),
                    )
                },
            );
            policy::save_transfer(
                manager,
                transfer,
                |state, binding| {
                    state.ledger.entries[i]
                        .terminal
                        .as_mut()
                        .unwrap()
                        .established = Some(binding);
                    state
                },
                |state| state.save_result_handoff(),
            )
        })
    }

    // verus-boundary f7a7ffa470d9be8ba446e38974f8e2082e755056aceaffe454bf8a35fa578bd9 Use live_policy to select current-target validation and retained input restoration for the observed enrollment.
    fn adopt_live_policy(&mut self, r: &mut Runner) -> Result<(), String> {
        let (original, imported) = if let Some(i) = self.ledger.current_entry(&self.scope) {
            let entry = &self.ledger.entries[i];
            (
                self.policy_binding(entry)?.policy_source.is_some(),
                entry.enrollment["kind"] == "import",
            )
        } else {
            (false, false)
        };
        // An import still validates its current target before restoring its retained source.
        let (target, restore) = live_policy(original, imported);
        if target {
            self.adopt_target_policy(r)?;
        }
        if restore {
            self.restore_adopted_policy(r)?;
        }
        Ok(())
    }

    // verus-boundary bb51e7ae72d0c44cfbe43ec68ced55bf30c6cfe7dd8cc2d98ec240affe54294f Apply policy_bytes_or_missing and policy_namespace_matches before replacing the loaded policy inputs.
    fn adopt_target_policy(&mut self, r: &mut Runner) -> Result<(), String> {
        if self.scope == self.inputs.source_root {
            return Ok(());
        }
        // A target without its own cleanup policy keeps the invoking policy.
        let path = no_symlink_parents(&self.scope, &self.inputs.config_path)?;
        let Some(bytes) = policy_bytes_or_missing(
            fs::read(path).map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )?
        else {
            return Ok(());
        };
        if let Some(inputs) = PolicyInputs::load(r, &self.scope, &self.inputs.config_path, &bytes)?
        {
            if !policy_namespace_matches(
                &policy_namespace(&self.inputs.policy),
                &policy_namespace(&inputs.policy),
            ) {
                return Err(
                    "selected worktree ownership namespace differs from invoking host".into(),
                );
            }
            self.inputs = inputs;
        }
        Ok(())
    }

    // verus-boundary 893cc5b602502cd207789621bba75a1e8c6979d4bf1b9ee2f93baf27b44d0490 Use managed_import and restore_present_import to select the retained original or live policy.
    fn adopt_cleanup_policy(&mut self, r: &mut Runner, maintenance: bool) -> Result<(), String> {
        let imported = self
            .ledger
            .current_entry(&self.scope)
            .is_some_and(|i| self.ledger.entries[i].enrollment["kind"] == "import");
        // An optional retention owner supplies the identity-bound original.
        // Other hosts retain their existing current-target validation path.
        let managed_originals = managed_import(imported, maintenance, || {
            Ok(
                crate::retention::Inventory::adopted(&self.inputs.policy.coordinator_root)?
                    .is_some(),
            )
        })?;
        if crate::verified_lifecycle::restore_present_import(
            imported,
            maintenance,
            managed_originals,
        ) {
            self.restore_adopted_policy(r)
        } else {
            self.adopt_live_policy(r)
        }
    }

    // verus-boundary 58b23596fd00d9266a91df8c601a889e90e3cf182a676953a7546d833ad92b80 Feed native target presence into restore_missing before restoring adopted inputs.
    fn restore_absent_policy(&mut self, r: &mut Runner) -> Result<(), String> {
        restore_missing(self.scope.exists(), || self.restore_adopted_policy(r))
    }

    /// Imports retain the caller's adopted policy until explicit migration.
    /// Interrupted removal uses the same fixed inputs after checkout removal.
    /// Only candidate code executes; target configuration stays bound raw data.
    // verus-boundary 0eb2f13c423e1144c756a86ed54bfc7b40d73f6d4449a75b308f22456ecdd3f2 Apply adopted_policy_source, imported_policy_receipt_valid, adopted_inputs and recover_entries to pinned blobs and registrations.
    fn restore_adopted_policy(&mut self, r: &mut Runner) -> Result<(), String> {
        let Some(i) = self.ledger.current_entry(&self.scope) else {
            return Ok(());
        };
        let entry = &self.ledger.entries[i];
        let original_binding = self.policy_binding(entry)?;
        let mut binding = original_binding.clone();
        let mut import_handoff = false;
        let root = self.inputs.policy.coordinator_root.clone();
        // An import adopts the caller's policy while retaining the target's raw
        // input bindings. Those are separate sources until an explicit migration.
        let mut _original_guard = None;
        if let Some(source) = binding.policy_source.take() {
            binding.head = source.head;
            binding.inputs = source.inputs;
        } else {
            match crate::verified_lifecycle::adopted_policy_source(
                entry.enrollment["kind"].as_str().unwrap_or(""),
                entry.has_adopted_policy(),
                &binding.head,
                &self.inputs.source_head,
                &binding.policy_sha256,
                &sha256(&self.inputs.policy_bytes),
            ) {
                crate::verified_lifecycle::AdoptedPolicySource::Current => return Ok(()),
                crate::verified_lifecycle::AdoptedPolicySource::RetainedTarget => (),
                crate::verified_lifecycle::AdoptedPolicySource::ImportedOriginal => {
                    let path = entry.enrollment["receipt"]["report_path"]
                        .as_str()
                        .ok_or("import enrollment lacks its original report path")?;
                    _original_guard = crate::retention::consumer_read_guard(
                        &root,
                        path,
                        &self.originals().original_role()?,
                    )?;
                    let bytes = crate::recovery::state_bytes_for_consumer(
                        &root,
                        path,
                        Some(&self.originals().original_role()?),
                    )?;
                    let inventory = crate::retention::Inventory::adopted(&root)?
                        .ok_or("import policy restoration requires its published original")?;
                    let published =
                        inventory.published_original(path, &sha256(&bytes), bytes.len() as u64)?;
                    let report = json(&bytes)?;
                    let fields = crate::verified_lifecycle::ImportedPolicyReceipt {
                        schema: report["schema"].as_str(),
                        operation: report["operation"].as_str(),
                        status: report["status"].as_str(),
                        source_root: report["source_root"].as_str(),
                        report_path: report["report_path"].as_str(),
                        config_path: report["config_path"].as_str(),
                    };
                    if !crate::verified_lifecycle::imported_policy_receipt_valid(
                        &fields,
                        published,
                        root.to_str().ok_or("non-UTF8 coordinator root")?,
                        path,
                        &self.inputs.config_path,
                    ) {
                        return Err("import policy original does not bind this adoption".into());
                    }
                    self.originals().verify_inputs(&report)?;
                    binding.head = crate::verified_lifecycle::imported_policy_source_commit(
                        report.get("policy_source_commit").is_some(),
                        report["policy_source_commit"].as_str(),
                        report["source_commit"].as_str(),
                    )
                    .ok_or("import policy original lacks a valid fixed policy source commit")?
                    .into();
                    facts::full_oid(&binding.head)?;
                    let config_sha256 = report["config_sha256"]
                        .as_str()
                        .ok_or("import policy original lacks its configuration digest")?;
                    binding.inputs = BTreeMap::from([
                        (self.inputs.config_path.clone(), Some(config_sha256.into())),
                        (
                            self.inputs.policy_path.clone(),
                            Some(binding.policy_sha256.clone()),
                        ),
                    ]);
                    import_handoff = true;
                }
            }
        }
        let config_bytes = r.blob(&root, &binding.head, &self.inputs.config_path)?;
        let policy_bytes = r.blob(&root, &binding.head, &self.inputs.policy_path)?;
        let expected = BTreeMap::from([
            (self.inputs.config_path.clone(), Some(sha256(&config_bytes))),
            (self.inputs.policy_path.clone(), Some(sha256(&policy_bytes))),
        ]);
        if !adopted_inputs(
            facts::equal_bytes(
                &serde_json::to_vec(&expected).map_err(|e| e.to_string())?,
                &serde_json::to_vec(&binding.inputs).map_err(|e| e.to_string())?,
            ),
            sha256(&policy_bytes) == binding.policy_sha256,
        ) {
            return Err("adopted worktree policy does not match its retained inputs".into());
        }
        // These bound bytes supply addresses, never an executable configuration.
        #[derive(Deserialize)]
        struct AdoptedPolicyAddresses {
            host_config: String,
            automatic_cleanup: Option<String>,
        }
        let config: AdoptedPolicyAddresses = decode(&config_bytes)?;
        if !facts::equal_bytes(
            &serde_json::to_vec(&config.automatic_cleanup).map_err(|e| e.to_string())?,
            &serde_json::to_vec(&Some(&self.inputs.policy_path)).map_err(|e| e.to_string())?,
        ) {
            return Err("adopted worktree policy input address changed".into());
        }
        // Coordinator producers execute from anchor_policy, not from this
        // checkout's retained data. Keep its original bytes bound.
        let mut cleanup_policy = json(&policy_bytes)?;
        if let Some(object) = cleanup_policy.as_object_mut() {
            object.remove("retained_producers");
        }
        let policy = parse_policy(
            r,
            &root,
            &serde_json::to_vec(&cleanup_policy).map_err(|e| e.to_string())?,
        )?;
        if !policy_namespace_matches(
            &policy_namespace(&policy),
            &policy_namespace(&self.inputs.anchor_policy),
        ) {
            return Err("adopted worktree ownership namespace changed".into());
        }
        let (registrations, registry_digest) =
            start::registrations(r, &root, &binding.head, &config.host_config)?;
        artifact_disposal::registered(
            &policy
                .artifacts
                .iter()
                .map(|a| a.path.clone())
                .collect::<Vec<_>>(),
            &[registrations.config()],
        )?;
        let paths: Vec<_> = expected.keys().collect();
        crate::verified_lifecycle::recover_entries((), paths.len(), |(), i| {
            start::registered_policy(&registrations, paths[i], &policy.state_directory)
        })?;
        if import_handoff {
            // The original target bindings remain raw observations. Transfer
            // only the fully verified caller policy source to the existing
            // durable owner before its temporary report dependency shrinks.
            let mut current = original_binding;
            current.policy_source = Some(migration::PolicySource {
                head: binding.head.clone(),
                inputs: binding.inputs.clone(),
            });
            self.validate_adopted_binding(&current)?;
            self.ledger.entries[i].adopted_policy = Some(current);
            self.save_result_handoff()?;
        }
        self.inputs.policy = policy;
        self.inputs.policy_bytes = policy_bytes;
        self.inputs.config_bytes = config_bytes;
        self.inputs.source_root = root;
        self.inputs.source_head = binding.head;
        self.inputs.registrations = Arc::new(registrations);
        self.inputs.registry_digest = registry_digest;
        Ok(())
    }
    // verus-boundary e9b9a99e9e9aabbb9fe6e802d669d871a4ead90b3167b10918ab6fae442e4575 Supply native ledger path equality, namespace and gate checks and the symlink-safe destination to ledger_update_path.
    fn update_path(&self) -> Result<PathBuf, String> {
        crate::verified_lifecycle::ledger_update_path(
            &self.inputs.policy.schema,
            self._gate.lease.is_some(),
            self.ledger.entries.len(),
            |i| self.ledger.entries[i].path == self.scope,
            || self._namespace.stable(),
            || self._gate.stable(),
            || no_symlink_parents(&self.record_directory, "ledger.json"),
        )
    }
    // verus-boundary b84934b778f7328facf004b564b0947e78bbc873de5630d1c5bf013807e21808 Read the prior ledger and supply the native path-set inclusion result and write callback to require_match and after_check.
    fn save_result_handoff(&self) -> Result<(), String> {
        let path = self.update_path()?;
        let previous: Ledger = decode(&fs::read(&path).map_err(|e| e.to_string())?)?;
        let preserved = self
            .originals()
            .original_paths(&self.ledger, |e| self.policy_binding(e).map(|_| ()))?
            .is_subset(
                &self
                    .originals()
                    .original_paths(&previous, |e| self.policy_binding(e).map(|_| ()))?,
            );
        // The existing role is deliberately unchanged on either side of this
        // write. A failed or interrupted write preserves the old recovery roots;
        // the next open prunes only what the durable ledger no longer consumes.
        crate::verified_lifecycle::after_check(
            crate::verified_lifecycle::require_match(
                preserved,
                "result handoff cannot introduce recovery inputs".to_string(),
            ),
            || write_json(&path, &self.ledger, false).map(|_| ()),
        )
    }
    // verus-boundary 1d29e060d9ded7ee6b84921336e99471a412795e933d4da90938c2de54762a42 Supply inventory acquisition, ledger decoding, native path sets and reference writes to save_enrollment and publish_enrollment_record.
    fn save(&self) -> Result<(), String> {
        let path = self.update_path()?;
        crate::verified_lifecycle::save_enrollment(
            crate::retention::Inventory::adopted(&self.inputs.policy.coordinator_root),
            || write_json(&path, &self.ledger, false).map(|_| ()),
            |inventory, write| {
                let previous: Ledger = decode(&fs::read(&path).map_err(|e| e.to_string())?)?;
                let previous = self
                    .originals()
                    .original_paths(&previous, |e| self.policy_binding(e).map(|_| ()))?;
                let next = self
                    .originals()
                    .original_paths(&self.ledger, |e| self.policy_binding(e).map(|_| ()))?;
                let grows = !next.is_subset(&previous);
                let role = self.originals().original_role()?;
                let (_, result) = publish_enrollment_record(
                    (),
                    grows,
                    |()| {
                        let mut paths = previous;
                        paths.extend(next.iter().cloned());
                        let result = inventory
                            .reference_paths(&role, &paths.into_iter().collect::<Vec<_>>());
                        ((), result)
                    },
                    |()| ((), write()),
                    |()| {
                        let result = inventory
                            .reference_paths(&role, &next.iter().cloned().collect::<Vec<_>>());
                        ((), result)
                    },
                );
                result
            },
        )
    }
    // verus-boundary 20e792b078b6f3166e58670c0a831475199e065187fbf4e86665b2163a730d4e Supply the native namespace, gate and runner input checks to after_check.
    fn stable(&self, r: &mut Runner) -> Result<(), String> {
        use crate::verified_lifecycle::after_check;
        after_check(self._namespace.stable(), || {
            after_check(self._gate.stable(), || self.inputs.stable(r))
        })
    }
    // Only this worktree's metadata is excluded. Independent report owners
    // and worktrees use their own capabilities; no global release/reload join
    // is required around physical IO or an independent owner's failure.
    // verus-boundary ec24a3083a8a2d666adb88d1fbeef06527130b7c9db74398bd86cb17055f2d30 Use after_check to run the native activity only under stable enrollment capabilities.
    fn outside_enrollment_readonly<T>(
        &mut self,
        r: &mut Runner,
        activity: impl FnOnce(&Self, &mut Runner) -> Result<T, String>,
    ) -> Result<T, String> {
        crate::verified_lifecycle::after_check(self.stable(r), || activity(self, r))
    }
    // verus-boundary 111141d22df06a2dfe026450295acb86f5f9abfd84d4389048fad742f68e019c Apply direct_branch to Git symbolic-ref status before retained_commit_reachable consumes the observed OID.
    fn pinned_retention(&self, r: &mut Runner, t: &Terminal) -> Result<(), String> {
        if !direct_branch(
            r.command(
                &self.inputs.policy.coordinator_root,
                &["symbolic-ref", "--quiet", &self.inputs.policy.retained_ref],
            )?
            .exit_code,
        ) {
            return Err(
                "retained reference changed after terminal handoff; preserve checkout".into(),
            );
        }
        let current = r.oid(
            &self.inputs.policy.coordinator_root,
            &self.inputs.policy.retained_ref,
        )?;
        maintenance::retained_commit_reachable(
            r,
            &self.inputs.policy.coordinator_root,
            &t.retained_commit,
            &current,
        )
    }
    // verus-boundary 0d53efad186fb02fb7bed1b7178cf6ae34614a9a49c9b702ab6773359170e2c1 Use replay_entries on configuration and policy paths with native Git blobs and physical file observations.
    fn target_policy_inputs(
        &self,
        r: &mut Runner,
        target: &Path,
        head: &str,
    ) -> Result<BTreeMap<String, Option<String>>, String> {
        let tree = r.tree(target, head)?;
        let paths = [&self.inputs.config_path, &self.inputs.policy_path];
        let (_, inputs) = crate::verified_lifecycle::replay_entries(
            (&mut *r, BTreeMap::new()),
            paths.len(),
            |(r, mut inputs), i| {
                let path = paths[i];
                let physical = no_symlink_parents(target, path)?;
                let digest = if tree.contains_key(path) {
                    let committed = r.blob(target, head, path)?;
                    if fs::read(&physical).map_err(|e| e.to_string())? != committed {
                        return Err(format!(
                            "enrolled target policy input differs from commit: {path}"
                        ));
                    }
                    Some(sha256(&committed))
                } else {
                    match fs::symlink_metadata(&physical) {
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                        Err(e) => return Err(e.to_string()),
                        Ok(_) => {
                            return Err(format!(
                                "uncommitted target policy input must be preserved: {path}"
                            ));
                        }
                    }
                    None
                };
                inputs.insert(path.clone(), digest);
                Ok::<_, String>((r, inputs))
            },
        )?;
        Ok(inputs)
    }
    // verus-boundary 6b67f5e2fc9cd45b57b71726158e080edf04c2328539fd4d4106b1789a8f6a40 Read the physical attachment and pass protected declarations through replay_entries and valid_main_ownership.
    fn check_entry(
        &self,
        r: &mut Runner,
        e: &Entry,
        head: &str,
        lock: Option<&str>,
    ) -> Result<(), String> {
        let binding = self.policy_binding(e)?;
        if binding.policy_sha256 != sha256(&self.inputs.policy_bytes) {
            return Err("enrolled policy changed; explicit migration is required".into());
        }
        self.check_attachment(r, e, head, lock)?;
        if self.target_policy_inputs(r, &e.path, head)? != binding.inputs {
            return Err("enrolled target policy/configuration changed; preserve work for explicit migration".into());
        }
        if e.cache_only {
            self.main_cache_owned(e)?;
            let owned: Vec<String> = serde_json::from_value(
                e.enrollment["main_cache_artifacts"].clone(),
            )
            .map_err(|_| "main cache artifact declarations missing or invalid; preserve outputs")?;
            let protected = e.enrollment["protected_historical_artifacts"]
                .as_array()
                .ok_or("main historical ownership declarations missing; preserve outputs")?;
            let declared: BTreeSet<_> = owned.iter().map(String::as_str).collect();
            let declared = crate::verified_lifecycle::replay_entries(
                declared,
                protected.len(),
                |mut declared, i| {
                    let artifact = &protected[i];
                    if !declared.insert(
                        artifact["path"]
                            .as_str()
                            .ok_or("main historical artifact path missing")?,
                    ) {
                        return Err("ambiguous main cache ownership; preserve outputs".into());
                    }
                    Ok::<_, String>(declared)
                },
            )?;
            let registered: BTreeSet<_> = self
                .inputs
                .policy
                .artifacts
                .iter()
                .filter(|a| select_artifact(&a.disposition, true, false))
                .map(|a| a.path.as_str())
                .collect();
            if !crate::verified_lifecycle::valid_main_ownership(
                owned.len(),
                owned.iter().collect::<BTreeSet<_>>().len(),
                e.has_adopted_policy(),
                declared == registered,
            ) {
                return Err(
                    "main cache ownership does not match its exact artifact registration".into(),
                );
            }
        }
        Ok(())
    }
    // verus-boundary 2d41a86922402cb5641bca5c69a0ba12b48c352a715caf63dcf84e839a7de479 Supply lease metadata to check_owner, dispatch attachment_check to native Git and OS observations, and compare fields with attachment_matches before checking locks.
    fn check_attachment(
        &self,
        r: &mut Runner,
        e: &Entry,
        head: &str,
        lock: Option<&str>,
    ) -> Result<(), String> {
        use crate::verified_lifecycle::{
            AttachmentCheck, attachment_check, attachment_matches, check_owner, require_match,
        };
        let policy = &self.inputs.policy;
        check_owner(
            &policy.schema,
            e.ownership.as_ref().map(|owner| {
                (
                    owner.path.starts_with(&policy.state_directory),
                    owner.id.as_str(),
                    move || {
                        let path = no_symlink_parents(&policy.coordinator_root, &owner.path)?;
                        crate::ownership::identity(&path)
                    },
                )
            }),
        )?;
        absolute(&e.path, false)?;
        let matches = |actual: Attachment| {
            let expected = &e.attachment;
            attachment_matches(
                actual.metadata == expected.metadata,
                &actual.gitfile_sha256,
                &actual.gitfile_id,
                &actual.metadata_id,
                &expected.gitfile_sha256,
                &expected.gitfile_id,
                &expected.metadata_id,
            )
        };
        let main_branch = match attachment_check(
            e.cache_only,
            self.inputs.policy.main_cache_only,
            e.path == self.inputs.policy.coordinator_root,
        ) {
            AttachmentCheck::Reject => {
                return Err("main cache ownership is not adopted at this coordinator".into());
            }
            AttachmentCheck::Main => {
                let observed = r.checkout_identity(&e.path)?;
                let changed = "main cache attachment changed; preserve outputs";
                require_match(
                    crate::verified_lifecycle::same_main_checkout(
                        observed.top == e.path,
                        observed.common == self.ledger.common,
                        &observed.head,
                        head,
                    ),
                    changed,
                )?;
                require_match(
                    matches(main_attachment(&e.path, &observed.metadata)?),
                    changed,
                )?;
                Some(observed.branch)
            }
            AttachmentCheck::Linked => {
                let observed = maintenance::identity(
                    r,
                    &self.inputs.policy.coordinator_root,
                    &e.path,
                    e.current_branch(),
                    head,
                    lock,
                )?;
                require_match(
                    matches(attachment_at(&e.path, &observed.metadata)?),
                    "enrolled checkout attachment changed",
                )?;
                None
            }
        };
        self.git_locks(e, main_branch.as_deref())?;
        self.stable(r)
    }
    // verus-boundary 6963be64a686fe5f3d37109da7e47d5e0d65736bf0bcd5857c283ca0325aaf8d Resolve the fixed Git lock paths and branch_lock reference on disk and supply metadata errors to inspect_locks.
    fn git_locks(&self, e: &Entry, main_branch: Option<&str>) -> Result<(), String> {
        let mut locks = vec![
            e.attachment.metadata.join("index.lock"),
            e.attachment.metadata.join("HEAD.lock"),
            self.ledger.common.join("packed-refs.lock"),
            self.ledger.common.join("config.lock"),
        ];
        let mut references = vec![self.inputs.policy.retained_ref.clone()];
        references.extend(crate::verified_lifecycle::branch_lock(
            main_branch,
            e.current_branch(),
        ));
        for reference in references {
            relative_path(&reference)?;
            locks.push(self.ledger.common.join(format!("{reference}.lock")));
        }
        crate::verified_lifecycle::inspect_locks(locks.len(), |index| {
            let lock = &locks[index];
            match fs::symlink_metadata(lock) {
                Err(x) if x.kind() == std::io::ErrorKind::NotFound => None,
                Err(x) => Some(x.to_string()),
                Ok(_) => Some(format!(
                    "Git lock remains owned or unknown: {}",
                    lock.display()
                )),
            }
        })
        .map_err(|(_, error)| error)
    }
    // verus-boundary 5f10eea70a93e51c70defb4f0dbdb175bca28241d04860edd99f6a74093f2bae Read symlink metadata and Git worktree rows for birth_admission and attached_destination after enrollment_available.
    fn preflight_birth(&self, r: &mut Runner, target: &Path) -> Result<(), String> {
        self.ledger.enrollment_available(target)?;
        let destination = match fs::symlink_metadata(target) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(e.to_string()),
            Ok(_) => Ok(true),
        };
        crate::verified_lifecycle::birth_admission(
            destination,
            || {
                let rows = r.inventory(&self.inputs.policy.coordinator_root)?;
                Ok(crate::verified_lifecycle::attached_destination(
                    rows.len(),
                    |i| {
                        rows[i]
                            .get("worktree")
                            .is_some_and(|p| Path::new(p) == target)
                    },
                ))
            },
            "birth destination must be absent before enrollment".into(),
            "birth destination still has a Git attachment; preserve it".into(),
        )
    }
    // verus-boundary fac47f1ffe01285d437d35892946ca31145067769b2c34f46f006fa90531fc54 Use literal_checkout, main_admission, accepts_enrollment_branch, birth_inputs and recover_entries before saving the native checkout binding.
    fn enroll(
        &mut self,
        r: &mut Runner,
        target: &Path,
        kind: &str,
        receipt: Value,
    ) -> Result<(), String> {
        // Explicit import observes existing work under the invoking host's
        // current policy. Its original inputs are bound below as raw committed
        // bytes; adopting the target's policy is a separate migrate operation.
        if kind != "import" {
            self.adopt_live_policy(r)?;
        }
        let target = absolute(target, false)?;
        self.ledger.enrollment_available(&target)?;
        let cache_only = kind == "main-cache";
        let observed = r.checkout_identity(&target)?;
        let branch = if literal_checkout(cache_only, kind, &observed.branch) {
            observed.branch
        } else {
            observed
                .branch
                .strip_prefix("refs/heads/")
                .ok_or("enrollment requires a local branch or explicit detached import")?
                .to_owned()
        };
        if !main_admission(
            cache_only,
            self.inputs.policy.main_cache_only,
            self._gate.lease.is_some(),
            target == self.inputs.policy.coordinator_root,
        ) {
            return Err("main cache ownership is not explicitly adopted".into());
        }
        if !cache_only
            && !crate::verified_lifecycle::accepts_enrollment_branch(
                kind,
                ["feature_prefix", "integration_prefix"].iter().any(|k| {
                    self.inputs.registrations.workflow()[k]
                        .as_str()
                        .is_some_and(|p| branch.starts_with(p))
                }),
            )
        {
            return Err("enrollment branch is not a registered work branch".into());
        }
        let head = r.oid(&target, "HEAD")?;
        let attached = if cache_only {
            let observed = r.checkout_identity(&target)?;
            main_attachment(&target, &observed.metadata)?
        } else {
            attachment(r, &target)?
        };
        let policy_inputs = self.target_policy_inputs(r, &target, &head)?;
        let adopted_policy = if kind == "import" {
            Some(migration::PolicyBinding {
                policy_sha256: sha256(&self.inputs.policy_bytes),
                head: head.clone(),
                inputs: policy_inputs.clone(),
                policy_source: Some(self.committed_policy_source(r)?),
            })
        } else {
            None
        };
        if !birth_inputs(
            kind,
            || {
                policy_inputs.get(&self.inputs.config_path)
                    == Some(&Some(sha256(&self.inputs.config_bytes)))
            },
            || {
                policy_inputs.get(&self.inputs.policy_path)
                    == Some(&Some(sha256(&self.inputs.policy_bytes)))
            },
        ) {
            return Err("new birth did not adopt the coordinator policy/configuration".into());
        }
        let mut birth_lease = None;
        let ownership = if self._gate.lease.is_some() {
            let token = receipt["report_path"]
                .as_str()
                .ok_or("enrollment receipt identity")?;
            let path = format!(
                "{}enrollment-{}.lease",
                self.inputs.policy.state_directory,
                sha256(token.as_bytes())
            );
            let physical = no_symlink_parents(&self.inputs.policy.coordinator_root, &path)?;
            if physical.exists() {
                return Err("enrollment lease identity already exists".into());
            }
            let lease = Lease::acquire(&physical, None, true, true, None)?
                .ok_or("new enrollment lease unavailable")?;
            let owner = Ownership {
                path,
                id: lease.id().into(),
                cache_pending: !cache_only,
                generation: 1,
            };
            if kind == "birth" {
                birth_lease = Some(lease);
            }
            Some(owner)
        } else {
            None
        };
        // Existing main outputs have no adopted release history. Enrollment can
        // own absent registered outputs before its managed producer starts; it
        // cannot silently migrate historical output or unknown consumers.
        let mut main_cache_artifacts = vec![];
        let mut historical_artifacts = vec![];
        if cache_only {
            for artifact in self
                .inputs
                .policy
                .artifacts
                .iter()
                .filter(|a| select_artifact(&a.disposition, true, false))
            {
                let path = no_symlink_parents(&target, artifact.path.trim_end_matches('/'))?;
                match fs::symlink_metadata(path) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => main_cache_artifacts.push(artifact.path.clone()),
                    Err(e) => return Err(e.to_string()),
                    Ok(_) => historical_artifacts.push(value!({"path":artifact.path,
                        "reason":"pre-existing output has no adopted consumer release; explicit migration required"})),
                }
            }
        }
        let mut enrollment = value!({"kind":kind,"observed_head":head,"receipt":receipt,"policy_inputs":policy_inputs});
        if cache_only {
            enrollment["main_cache_artifacts"] = value!(main_cache_artifacts);
            enrollment["protected_historical_artifacts"] = value!(historical_artifacts);
        }
        let entry = Entry {
            path: target,
            creator_agent: if kind == "birth" {
                serde_json::from_value(receipt["creator_agent"].clone())
                    .map_err(|error| format!("invalid birth creator identity: {error}"))?
            } else {
                None
            },
            custodian_agent: if kind == "import" {
                serde_json::from_value(receipt["custodian_agent"].clone())
                    .map_err(|error| format!("invalid import custodian identity: {error}"))?
            } else {
                None
            },
            branch,
            checkout_branch: None,
            attachment: attached,
            policy_sha256: sha256(&self.inputs.policy_bytes),
            status: "active".into(),
            enrollment,
            uses: vec![],
            terminal: None,
            attempts: vec![],
            ownership,
            cache_attempts: vec![],
            policy_migrations: vec![],
            adopted_policy,
            adopted_birth: None,
            main_cache_adoptions: vec![],
            cache_only,
            cleanup: None,
            disposed_at: None,
        };
        self.check_entry(r, &entry, &head, None)?;
        let host_config = decode::<crate::Config>(&self.inputs.config_bytes)?.host_config;
        let target_snapshot = if crate::verified_lifecycle::same_registry_snapshot(
            &head,
            &self.inputs.source_head,
            &host_config,
            self.inputs.registrations.entry_path(),
        ) {
            None
        } else {
            Some(start::registrations(r, &entry.path, &head, &host_config)?)
        };
        let target_registrations = target_snapshot
            .as_ref()
            .map_or(self.inputs.registrations.as_ref(), |(registrations, _)| {
                registrations
            });
        if kind != "import" {
            artifact_disposal::registered(
                &self
                    .inputs
                    .policy
                    .artifacts
                    .iter()
                    .map(|a| a.path.clone())
                    .collect::<Vec<_>>(),
                &[target_registrations.config()],
            )?;
        }
        let pairs: Vec<_> = policy_inputs.iter().collect();
        crate::verified_lifecycle::recover_entries((), pairs.len(), |(), i| {
            let (path, digest) = pairs[i];
            if digest.is_some() {
                start::registered_policy(
                    &target_registrations,
                    path,
                    &self.inputs.policy.state_directory,
                )?;
            }
            Ok::<_, String>(())
        })?;
        self.ledger.entries.push(entry);
        self.save()?;
        r.birth_lease = birth_lease;
        Ok(())
    }
    // verus-boundary c55a793dbbc43520446e1f1af30b97a75469e000925ab34a9b722719775e7b14 Acquire a retention guard at the JSON receipt address selected by birth_guard_field.
    fn birth_original_guard(&self, e: &Entry) -> Result<Option<crate::retention::Guard>, String> {
        let Some(field) = crate::verified_lifecycle::birth_guard_field(
            e.enrollment["kind"].as_str(),
            e.adopted_birth.is_some(),
            !e.enrollment["sealed_receipt"].is_null(),
        ) else {
            return Ok(None);
        };
        let receipt: Receipt = serde_json::from_value(e.enrollment[field].clone())
            .map_err(|_| "birth has no completed original receipt; preserve it")?;
        crate::retention::consumer_read_guard(
            &self.inputs.policy.coordinator_root,
            &receipt.path,
            &self.originals().original_role()?,
        )
    }
    // verus-boundary 6cd2744b942a9d93e409ff8822245876af78bd10f189151feee9009f769cf34a Read adopted birth and receipt JSON and provide both native lease checks and inventory access to release_interrupted_birth.
    fn release_birth_recovery(&self, i: usize, lease: &Lease) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let e = &self.ledger.entries[i];
        policy::release_interrupted_birth(
            e.adopted_birth,
            e.enrollment["receipt"]["source_root"].as_str(),
            e.enrollment["receipt"]["report_path"].as_str(),
            || lease.stable(),
            relative_path,
            |source, report| {
                policy::with_pending(
                    crate::retention::Inventory::adopted(Path::new(source))?,
                    (),
                    |inventory| inventory.reference_paths(&format!("recovery:{report}"), &[]),
                )
            },
            || lease.stable(),
        )
    }
    // verus-boundary cba0f01068412741dcac3e04c4190b87292825f5c5ec8519e62c0ae50834dceb Provide native Git, policy, JSON, retained bytes and ledger access to birth_recovery_needed, reconcile_file, reconciled_birth and record_recovery.
    fn reconcile_birth(&mut self, r: &mut Runner, i: usize, lease: &Lease) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let e = self.ledger.entries[i].clone();
        if !policy::birth_recovery_needed(
            e.adopted_birth.is_some(),
            e.enrollment["kind"].as_str(),
            !e.enrollment["sealed_receipt"].is_null(),
            !e.enrollment["recovered_receipt"].is_null(),
            || self.originals().birth_ready(&e),
        )? {
            return self.release_birth_recovery(i, lease);
        }
        lease.stable()?;
        let head = r.oid(&e.path, "HEAD")?;
        self.check_entry(r, &e, &head, None)?;
        let original_head = e.enrollment["observed_head"]
            .as_str()
            .ok_or("birth original HEAD")?;
        let inputs: BTreeMap<String, Option<String>> =
            serde_json::from_value(e.enrollment["policy_inputs"].clone())
                .map_err(|_| "birth original policy inputs")?;
        policy::require_match(
            self.target_policy_inputs(r, &e.path, original_head)? == inputs,
            "birth original policy bindings changed; preserve enrollment".to_owned(),
        )?;
        let report_path = e.enrollment["receipt"]["report_path"]
            .as_str()
            .ok_or("birth original report path")?;
        let name = format!("interrupted-birth-{}.json", sha256(report_path.as_bytes()));
        let physical = no_symlink_parents(
            &self.inputs.policy.coordinator_root,
            &format!("{}{name}", self.inputs.policy.state_directory),
        )?;
        let binding = e.birth_binding();
        // Reuse an already-published reconciliation on repeated interruption.
        // Its original missing/partial outcome is immutable, even if another
        // report becomes available later.
        let receipt = policy::reconcile_file(
            fs::read(&physical)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
            |bytes| {
                let original = json(&bytes)?;
                policy::reconciled_birth(
                    original["schema"].as_str(),
                    original["binding"] == binding,
                    || self.originals().verify_inputs(&original),
                )?;
                Ok(Receipt {
                    path: format!("{}{name}", self.inputs.policy.state_directory),
                    sha256: sha256(&bytes),
                })
            },
            || {
                relative_path(report_path)?;
                let source = Path::new(policy::birth_report_source(
                    report_path.starts_with(&r.config.report_directory),
                    e.enrollment["receipt"]["source_root"].as_str(),
                )?);
                let original_path = no_symlink_parents(source, report_path)?;
                let original_result = policy::reconcile_file(
                    fs::read(&original_path)
                        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
                    |bytes| {
                        Ok(
                            value!({"presence":"present","sha256":sha256(&bytes),"input":self.originals().retain_bytes(&bytes)?}),
                        )
                    },
                    || Ok(value!({"presence":"absent"})),
                )?;
                let sealed_original =
                    policy::with_pending(e.enrollment["receipt"]["token"].as_str(), None, |t| {
                        relative_path(t)?;
                        self.originals()
                            .result_input(
                                &format!("{}birth-{t}.json", self.inputs.policy.state_directory),
                                None,
                            )
                            .map(Some)
                    })?;
                self.originals().immutable(&name, &value!({"schema":"chrono-worktree-interrupted-birth/v2","binding":binding,
                    "original_report":{"source_root":source,"path":report_path,"result":original_result},
                    "unreferenced_original_receipt":sealed_original,"original_outcome":"not-established",
                    "state":"registered-consumers-quiescent","terminal_handoff":"not-claimed","task_completion":"not-claimed"}))
            },
        )?;
        // Publication and ledger attachment can themselves be interrupted.
        self.check_entry(r, &e, &head, None)?;
        lease.stable()?;
        policy::record_recovery(
            self,
            receipt,
            |manager, receipt| {
                manager.ledger.entries[i].enrollment["recovered_receipt"] = value!(receipt);
                manager.ledger.entries[i].adopted_birth =
                    Some(AdoptedBirth::InterruptedNotEstablished);
                Ok::<_, String>(manager)
            },
            |manager| {
                manager.save()?;
                Ok(manager)
            },
            |manager| {
                manager.release_birth_recovery(i, lease)?;
                Ok(manager)
            },
        )?;
        Ok(())
    }
}

// Only the live manager's namespace and optional gate may authorize publication.
#[cfg(not(verus_keep_ghost))]
pub struct LifecycleOriginals<'a> {
    pub root: &'a Path,
    pub directory: &'a str,
    pub scope: &'a Path,
    pub namespace: &'a Lease,
    pub gate: Option<&'a Lease>,
}

#[cfg(not(verus_keep_ghost))]
impl LifecycleOriginals<'_> {
    // verus-boundary 33d92d321bc37198afaafd91cd184070cb297f1eaca378d5f9046ccbd3fd2b8d Project ledger and JSON fields into report_obligations and enrollment_originals. Bind loaded_index to native use tokens and receipt paths, decode all typed receipts and collect their paths in the ordered set.
    pub fn original_paths(
        &self,
        ledger: &Ledger,
        validate: impl Fn(&Entry) -> Result<(), String>,
    ) -> Result<BTreeSet<String>, String> {
        use crate::verified_lifecycle as policy;
        let mut paths = BTreeSet::new();
        policy::recover_entries(&mut paths, ledger.entries.len(), |paths, i| {
            let e = &ledger.entries[i];
            let receipt = &e.enrollment["receipt"];
            let kind = e.enrollment["kind"].as_str().unwrap_or("");
            let report_path = receipt["report_path"].as_str();
            let name = report_path
                .and_then(|path| Path::new(path).file_name())
                .and_then(|s| s.to_str())
                .unwrap_or("");
            let (token, operation) = standalone_expiry::name_token(name).unwrap_or_default();
            let (active, pending) = report_obligations(
                e.cache_only,
                kind,
                name,
                token,
                operation,
                (!e.uses.is_empty(), e.report_handoff_pending()),
                |first| {
                    let active = producer::loaded_index(e.uses.len(), |i| e.uses[i] == first);
                    let pending = |field: &str, prefix: &str| {
                        e.enrollment[field].as_array().is_some_and(|rows| {
                            let path = format!("{}{prefix}{first}.json", self.directory);
                            producer::loaded_index(rows.len(), |i| {
                                rows[i]["path"].as_str() == Some(path.as_str())
                            })
                            .is_some()
                        })
                    };
                    (
                        active.is_some(),
                        pending("completed_uses", "use-")
                            || pending("main_cache_releases", "main-release-"),
                    )
                },
            );
            let (birth, report) = policy::enrollment_originals(
                kind,
                e.adopted_birth.is_some(),
                e.has_adopted_policy(),
                e.cache_only,
                active,
                pending,
                receipt["source_root"].is_null(),
                || receipt["source_root"] == value!(self.root),
                report_path,
                || validate(e),
            )?;
            paths.extend(report.map(str::to_owned));
            policy::recover_entries(&mut *paths, policy::ORIGINAL_RECEIPTS, |set, index| {
                policy::original_receipt_slot(
                    set,
                    index,
                    birth,
                    |set, field| {
                        let receipt: Option<Receipt> =
                            serde_json::from_value(e.enrollment[field].clone())
                                .map_err(|error| format!("invalid enrollment {field}: {error}"))?;
                        set.extend(receipt.map(|r| r.path));
                        Ok::<_, String>(set)
                    },
                    |set, field| {
                        let receipts: Option<Vec<Receipt>> =
                            serde_json::from_value(e.enrollment[field].clone())
                                .map_err(|error| format!("invalid enrollment {field}: {error}"))?;
                        set.extend(receipts.into_iter().flatten().map(|r| r.path));
                        Ok(set)
                    },
                )
            })?;
            paths.extend(
                policy::terminal_dependency(e.terminal.as_ref().map(|t| &t.receipt.path), || {
                    e.terminal_handoff()
                })?
                .cloned(),
            );
            let observed = &e.enrollment["observed_explicit_removal"];
            let explicit = policy::explicit_originals(
                !observed.is_null(),
                observed["cleanup"]["path"].as_str(),
                observed["intent"]["path"].as_str(),
                observed["terminal_receipt"]["path"].as_str(),
                e.enrollment["pending_explicit_cleanup"]["path"].as_str(),
            )?;
            paths.extend(explicit.into_iter().flatten().map(str::to_owned));
            let retired = !e.enrollment["age_retirement"].is_null();
            let last_pending = e.attempts.last().is_some_and(|a| a.receipt.is_none());
            paths.extend(e.attempts.iter().enumerate().filter_map(|(index, a)| {
                policy::attempt_dependency(
                    &a.path,
                    retired,
                    a.receipt.is_none(),
                    last_pending,
                    index,
                    e.attempts.len(),
                )
                .cloned()
            }));
            paths.extend(
                e.cache_attempts
                    .iter()
                    .flat_map(|a| [a.intent.path.clone(), a.path.clone()]),
            );
            paths.extend(
                e.policy_migrations
                    .iter()
                    .chain(&e.main_cache_adoptions)
                    .map(|r| r.path.clone()),
            );
            paths.extend(
                policy::disposed_dependency(
                    e.cleanup
                        .as_ref()
                        .map(|p| (&p.stage, p.report_path.as_deref())),
                )
                .map(str::to_owned),
            );
            policy::recover_entries(&mut *paths, e.uses.len(), |set, index| {
                let token = &e.uses[index];
                set.extend(policy::use_dependencies(relative_path(token), |prefix| {
                    format!("{}{prefix}{token}.json", self.directory)
                })?);
                Ok::<_, String>(set)
            })?;
            Ok::<_, String>(paths)
        })?;
        Ok(paths)
    }
    // verus-boundary 0e3be068e6c059169681d3fba8ed65263db36a200d4a327dd1b56eff169c3041 Bind native inventory acquisition and the ledger set, prune and reference APIs to protect_references.
    pub fn protect_originals(
        &self,
        ledger: &Ledger,
        validate: impl Fn(&Entry) -> Result<(), String>,
    ) -> Result<(), String> {
        crate::verified_lifecycle::protect_references(
            crate::retention::Inventory::adopted(self.root),
            || {
                self.original_paths(ledger, validate)
                    .map(|paths| paths.into_iter().collect::<Vec<_>>())
            },
            || self.original_role(),
            |inventory, role, paths| inventory.prune_reference_paths(role, paths),
            |inventory, role, paths| inventory.reference_paths(role, paths),
        )
    }
    // verus-boundary f6a7544002f1f2813ac3166e5c0f50ff4d33793268f72240ccd908faf77fbfef Use birth_admitted to preserve the receipt error before cleanup.
    pub fn birth_ready(&self, e: &Entry) -> Result<(), String> {
        crate::verified_lifecycle::birth_admitted(self.birth_fact(e))
    }
    // verus-boundary f07e7981698ce1a2c64a46286eb97a046d9ede6b66cfbba1e398be4dbd69f1ba Read and decode the receipt selected by resolve_birth and supply native JSON fields to recovered_birth or sealed_birth.
    pub fn birth_fact(&self, e: &Entry) -> Result<Option<AdoptedBirth>, String> {
        use crate::verified_lifecycle::{recovered_birth, resolve_birth, sealed_birth};
        resolve_birth(
            e.enrollment["kind"].as_str(),
            e.adopted_birth,
            !e.enrollment["sealed_receipt"].is_null(),
            !e.enrollment["recovered_receipt"].is_null(),
            || {
                let receipt: Receipt =
                    serde_json::from_value(e.enrollment["recovered_receipt"].clone())
                        .map_err(|_| "invalid recovered birth receipt")?;
                let recovered = json(&self.receipt(&receipt)?)?;
                recovered_birth(
                    recovered["schema"].as_str(),
                    recovered["binding"] == e.birth_binding(),
                    recovered["original_outcome"].as_str(),
                    recovered["terminal_handoff"].as_str(),
                )
                .map_err(String::from)
            },
            || {
                let receipt: Receipt =
                    serde_json::from_value(e.enrollment["sealed_receipt"].clone())
                        .map_err(|_| "birth has no completed original receipt; preserve it")?;
                let original = json(&self.receipt(&receipt)?)?;
                sealed_birth(
                    original["status"].as_str(),
                    original["destination"] == value!(e.path),
                    original["branch_ref"].as_str(),
                    &e.branch,
                )
                .map_err(String::from)
            },
        )
    }
    // verus-boundary 7ca2533ca4451e9e5831d0a076a84d90128457d505c579d6afc721c969d0b821 Supply the native checkout UTF-8 address and SHA-256 operation to enrollment_role.
    fn original_role(&self) -> Result<String, String> {
        crate::verified_lifecycle::enrollment_role(self.scope.to_str(), |addr| {
            sha256(addr.as_bytes())
        })
    }
    // verus-boundary 17123923c50e91bdbd982a16b2d3cf289df771ae959aeabc9473d988e4a6a486 Supply checked names and JSON to original_path, persist_json and published_receipt for exclusive publication.
    pub fn immutable(&self, name: &str, v: &Value) -> Result<Receipt, String> {
        relative_path(name)?;
        let path = original_path(self.directory, name);
        let saved = persist_json(
            serde_json::to_vec_pretty(v).map_err(|error| error.to_string()),
            true,
            |bytes, immutable| self.publish_original(&path, bytes, Some(v), !immutable),
        );
        published_receipt(path, saved, |bytes| sha256(bytes))
    }
    // verus-boundary 3369ad9ea8e36dee4cb7f9c51136d3d02f9c7ddac7c8f7ce00bbbd2e1d7476fa Supply namespace and gate guards, inventory operations, target and bytes to reuse_original, original_owner and publish_automatic.
    fn publish_original(
        &self,
        path: &str,
        bytes: &[u8],
        receipt: Option<&Value>,
        reuse: bool,
    ) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        self.namespace.stable()?;
        policy::with_pending(self.gate, (), |lease| lease.stable())?;
        let root = self.root;
        let target = no_symlink_parents(root, path)?;
        policy::reuse_original(
            reuse,
            || target.exists(),
            || Ok(crate::recovery::state_bytes(root, path)? == bytes),
            || {
                let owner = policy::original_owner(
                    crate::retention::Inventory::adopted(root),
                    |inventory| inventory.accepts("lifecycle-original", path),
                );
                policy::publish_automatic(
                    owner,
                    || {
                        policy::with_pending(receipt, Vec::new(), |v| {
                            crate::recovery::original_paths(root, v)
                        })
                    },
                    |inventory| {
                        inventory.create_referenced(
                            "lifecycle-original",
                            path,
                            &self.original_role()?,
                            value!({"kind":"automatic-original","completion":"not-established"}),
                        )
                    },
                    |publication| publication.replace_file(&target, bytes),
                    |dependencies| {
                        crate::retention::Inventory::adopted(root)?
                            .ok_or("automatic original retention disappeared")?
                            .dependencies_paths(path, &dependencies)
                    },
                    |publication| {
                        publication.complete(
                            value!({"kind":"automatic-original","publication":"complete"}),
                        )
                    },
                    || write_bytes(&target, bytes, true),
                )
            },
        )
    }
    // verus-boundary 3a8ae0fda54b5ccb81c8837c2bd788d1b95b5845e706695c3c8673618e93af20 Hold the native reader while reconcile_file selects validated JSON reuse and dependency binding or exclusive publication.
    pub fn immutable_reconciled(&self, name: &str, value: &Value) -> Result<Receipt, String> {
        use crate::verified_lifecycle as policy;
        let path = original_path(self.directory, name);
        let root = self.root;
        let physical = no_symlink_parents(root, &path)?;
        let _input = crate::retention::read_guard(root, &path)?;
        policy::reconcile_file(
            fs::read(&physical)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
            |bytes| {
                policy::require_match(
                    json(&bytes)? == *value,
                    "interrupted use reconciliation receipt changed".to_owned(),
                )?;
                policy::with_pending(
                    crate::retention::Inventory::adopted(root)?,
                    (),
                    |inventory| {
                        inventory.dependencies_paths(
                            &path,
                            &crate::recovery::original_paths(root, value)?,
                        )
                    },
                )?;
                published_receipt(path, Ok(bytes), |b| sha256(b))
            },
            || self.immutable(name, value),
        )
    }
    // verus-boundary 2d75f6d3a8e2d8e30199ba07d018c0a5a9343acf96b03578fc9baa43923b9179 Supply retained bytes, observed SHA-256 and the JSON input verifier to lifecycle_bytes.
    pub fn receipt(&self, receipt: &Receipt) -> Result<Vec<u8>, String> {
        let b = crate::recovery::state_bytes_for_consumer(
            self.root,
            &receipt.path,
            Some(&self.original_role()?),
        )?;
        let actual = sha256(&b);
        crate::verified_lifecycle::lifecycle_bytes(b, &actual, &receipt.sha256, |bytes| {
            self.verify_inputs(&json(bytes)?)
        })
    }
    // verus-boundary 0357b906969990eef754db0c45a7c0f2db12f50d1a44d50f5f7f5b7b845fcde8 Serialize the coordinator path and receipt bytes through recovery::retained_input for the native JSON identity comparison.
    fn retained_input(&self, path: &str, bytes: &[u8], format: &str) -> Value {
        crate::recovery::retained_input(self.root, path, bytes, format)
    }
    /// Preserve partial/unsealed bytes independently of their mutable source.
    // verus-boundary 41ddb4823e56156262183046d60c0d6880f6256bf4e811d9943d1a6a37a387d1 Supply the digest, publisher and retained input serializer to retain_content.
    pub fn retain_bytes(&self, bytes: &[u8]) -> Result<Value, String> {
        retain_content(
            self.directory,
            &sha256(bytes),
            bytes,
            |path, content, reuse| self.publish_original(path, content, None, reuse),
            |path, content, format| self.retained_input(path, content, format),
        )
    }
    // verus-boundary e0edb65a7ba0af501d00fe6b69e35ecf3cd55c3fb04581533f25bdc91d0d5108 Use verify_scoped with the enrollment role and the native nested verifier at this root.
    pub fn verify_inputs(&self, report: &Value) -> Result<(), String> {
        verify_scoped(self.original_role(), |role| {
            crate::recovery::verify_inputs_for_consumer(self.root, report, role)
        })
    }
    // verus-boundary 291e57c4d8e546af2808cbf810bb2c7edfc9440d7250a3d56de201969997fd5b Serialize sealed_result, unsealed_result or absent_result selected by lifecycle_result and reconcile_file.
    pub fn result_input(&self, path: &str, receipt: Option<&Receipt>) -> Result<Value, String> {
        use crate::verified_lifecycle as policy;
        let result = policy::lifecycle_result(
            path,
            receipt.map(|r| (r.path.as_str(), r)),
            |r| {
                sealed_result(
                    r,
                    self.receipt(r),
                    |bytes| sha256(bytes),
                    |bytes, format| self.retained_input(path, bytes, format),
                )
            },
            || {
                let physical = no_symlink_parents(self.root, path)?;
                policy::reconcile_file(
                    fs::read(physical)
                        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
                    |bytes| unsealed_result(bytes, |b| sha256(b), |b| self.retain_bytes(b)),
                    || Ok(absent_result()),
                )
            },
        )?;
        Ok(value!(result))
    }
}

#[cfg(not(verus_keep_ghost))]
impl Attempt {
    // verus-boundary 2c6f4a392c0739943c521e84696ab84ee3bf5c4ef2a78fb7809f0487da131b11 Supply cleanup_identity with native report fields, exact coordinator equality and this attempt's expected path and token.
    pub fn cleanup_receipt_identity(
        &self,
        report: &Value,
        root: &Path,
        config: &str,
    ) -> crate::verified_lifecycle::AutomaticCleanupReceipt {
        crate::verified_lifecycle::cleanup_identity(
            report["schema"].as_str(),
            report["operation"].as_str(),
            report["automatic_cleanup"].as_bool(),
            report["source_root"] == value!(root),
            report["config_path"].as_str(),
            config,
            report["report_path"].as_str(),
            &self.path,
            report["lock_reason"].as_str(),
            &self.token,
        )
    }
}
#[cfg(not(verus_keep_ghost))]
impl Ledger {
    // verus-boundary 087ba8f92497efdcfb2b3ee3920626db0c8c39f49aa0be1d9903ffae9bcabdf1 Expose native Path equality and the ledger status at the index requested by current_enrollment.
    fn current_entry(&self, target: &Path) -> Option<usize> {
        crate::verified_lifecycle::current_enrollment(self.entries.len(), |i| {
            let e = &self.entries[i];
            (e.path == target, e.status.as_str())
        })
    }
    // verus-boundary 5582a46fb7f7a4450c7204f8e257df0b11569b1f4022dbf12eb27faf8393e89e Convert the native ledger lookup into enrollment_available and own its diagnostic for the runner.
    pub fn enrollment_available(&self, target: &Path) -> Result<(), String> {
        crate::verified_lifecycle::enrollment_available(self.current_entry(target))
            .map_err(String::from)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // verus-boundary edc7a538db7144a7e48f875d96ed5b27119b720711019a77f701ee1589813e67 Supply native owner paths, kernel identity and acquisition options to managed_lease.
    fn lease(&self, e: &Entry, exclusive: bool) -> Result<Option<Lease>, String> {
        crate::verified_lifecycle::managed_lease(
            e.ownership.as_ref().map(|owner| {
                (
                    owner,
                    owner.path.starts_with(&self.inputs.policy.state_directory),
                )
            }),
            self._gate.lease.is_some(),
            |owner| {
                let path = no_symlink_parents(&self.inputs.policy.coordinator_root, &owner.path)?;
                Lease::acquire(&path, Some(&owner.id), false, exclusive, None)
            },
        )
    }
    // verus-boundary d0980eea8e5975d47b91188cfa9c2fcb7a3c9a8329a32d4560d25158ce794219 Supply native use tokens, intent fields, retained receipt, history writes and process release to recover_entries, interrupted_use_binding and record_recovery.
    fn reconcile_uses(&mut self, i: usize, lease: &Lease) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        lease.stable()?;
        let e = self.ledger.entries[i].clone();
        policy::recover_entries(self, e.uses.len(), |manager, index| {
            let token = &e.uses[index];
            relative_path(token)?;
            let intent_path = format!(
                "{}use-intent-{token}.json",
                manager.inputs.policy.state_directory
            );
            let intent_bytes = crate::recovery::state_bytes(
                &manager.inputs.policy.coordinator_root,
                &intent_path,
            )?;
            let intent = json(&intent_bytes)?;
            policy::interrupted_use_binding(
                intent["path"] == value!(e.path),
                intent["attachment"] == value!(e.attachment),
                e.ownership.as_ref().map(|o| {
                    (
                        intent["lease_path"] == value!(o.path),
                        intent["lease_id"] == value!(o.id),
                    )
                }),
            )?;
            let path = format!("{}use-{token}.json", manager.inputs.policy.state_directory);
            let original = manager.originals().result_input(&path, None)?;
            let receipt = manager.originals().immutable_reconciled(&format!("interrupted-use-{token}.json"), &value!({
                "schema":"chrono-worktree-interrupted-use/v2", "path":e.path, "token":token,
                "intent":{"path":intent_path,"sha256":sha256(&intent_bytes)}, "original_result":original,
                "state":"registered-consumers-quiescent", "command_outcome":"result-unavailable-unless-original-proves-it",
                "task_completion":"not-claimed", "terminal_handoff":"not-claimed"
            }))?;
            policy::record_recovery(
                manager,
                receipt,
                |manager, receipt| {
                    let entry = &mut manager.ledger.entries[i];
                    let history = entry
                        .enrollment
                        .as_object_mut()
                        .ok_or("enrollment object")?
                        .entry("interrupted_uses")
                        .or_insert(value!([]));
                    history
                        .as_array_mut()
                        .ok_or("interrupted use history")?
                        .push(value!(receipt));
                    entry
                        .uses
                        .retain(|s| policy::keep_pending_result(s == token));
                    Ok(manager)
                },
                |manager| {
                    manager.save()?;
                    Ok(manager)
                },
                |manager| {
                    crate::recovery::release_managed_process_original(
                        &manager.inputs.policy.coordinator_root,
                        &intent,
                    )?;
                    Ok(manager)
                },
            )
        })
    }
    // verus-boundary b791b281d8c8a6094168e4738d5af5034d2465782c98ea2864b7801d4b7aacd4 Apply reusable_release, cache_targets and expiry_check to registered paths before intent publication and during guarded disposal.
    fn execute_cache(
        &mut self,
        r: &mut Runner,
        i: usize,
        token: &str,
        report: &mut Value,
        expired_source_preserved: bool,
        held: &[String],
    ) -> Result<(), String> {
        let e = self.ledger.entries[i].clone();
        let owner = e
            .ownership
            .as_ref()
            .ok_or("cache disposal requires kernel ownership")?;
        let head = r.oid(&e.path, "HEAD")?;
        self.check_entry(r, &e, &head, None)?;
        expiry_check(
            expired_source_preserved,
            || self.age_eligible(&e, true),
            "preserved checkout no longer qualifies for expired cache disposal",
        )?;
        let release_reusable = crate::verified_lifecycle::reusable_release(
            e.terminal.is_some(),
            expired_source_preserved,
            owner.generation,
            self.cache_release_generation(&e)?,
        );
        let owned = if e.cache_only {
            Some(self.main_cache_owned(&e)?)
        } else {
            None
        };
        let names: Vec<_> = self
            .inputs
            .policy
            .artifacts
            .iter()
            .filter(|a| {
                select_artifact(&a.disposition, release_reusable, false)
                    && owned.as_ref().is_none_or(|paths| paths.contains(&a.path))
            })
            .map(|a| a.path.clone())
            .collect();
        let host_config = decode::<crate::Config>(&self.inputs.config_bytes)?.host_config;
        // check_entry just verified the live attachment and common repository.
        // Equal immutable commits use the already observed coordinator registry;
        // different commits acquire their own snapshot. No live check is reused.
        let target_snapshot = if crate::verified_lifecycle::same_registry_snapshot(
            &head,
            &self.inputs.source_head,
            &host_config,
            self.inputs.registrations.entry_path(),
        ) {
            None
        } else {
            Some(start::registrations(r, &e.path, &head, &host_config)?)
        };
        let (target_regs, target_digest) = target_snapshot.as_ref().map_or(
            (
                self.inputs.registrations.as_ref(),
                &self.inputs.registry_digest,
            ),
            |(r, d)| (r, d),
        );
        artifact_disposal::registered(
            &names,
            &[self.inputs.registrations.config(), target_regs.config()],
        )?;
        let names = if held.is_empty() {
            names
        } else {
            artifact_disposal::paths(r, &e.path, &head, held)?;
            report["held_cache_roots"] = value!(held);
            age::cache_targets(&names, held)
        };
        let paths = artifact_disposal::paths(r, &e.path, &head, &names)?;
        let initial = if expired_source_preserved && self.idle_mode(&e) {
            age::existing_outputs(&e.path, &names)?
        } else {
            Vec::new()
        };
        let binding = value!({"path":e.path,"branch":e.current_branch(),"attachment":e.attachment,"lease_path":owner.path,"lease_id":owner.id,
            "head":head,"policy_sha256":self.policy_binding(&e)?.policy_sha256,"config_sha256":sha256(&self.inputs.config_bytes),
            "anchor_registry_digest":self.inputs.anchor_filemap_digest,
            "policy_source_root":self.inputs.source_root,"policy_source_commit":self.inputs.source_head,
            "policy_registry_digest":self.inputs.registry_digest,
            "target_registry_digest":target_digest,"artifacts":names,"generation":owner.generation,
            "release_reusable":release_reusable});
        if let Some(prior) = e
            .cache_attempts
            .last()
            .filter(|a| a.generation == owner.generation)
        {
            let bytes = self.originals().receipt(&prior.intent)?;
            let intent = json(&bytes)?;
            if intent["binding"] != binding {
                return Err("interrupted cache disposal bindings changed; preserve original intent and work".into());
            }
            report["prior_cache_attempt"] = value!({"intent":prior.intent,"intent_input":self.originals().retained_input(&prior.intent.path, &bytes, "receipt"),"result":self.originals().result_input(&prior.path, prior.receipt.as_ref())?});
        }
        let intent = self.originals().immutable(&format!("cache-intent-{token}.json"), &value!({"schema":"chrono-worktree-cache-intent/v2","binding":binding,"report_path":report["report_path"],"terminal_handoff":"not-claimed"}))?;
        self.ledger.entries[i].cache_attempts.push(CacheAttempt {
            path: report["report_path"]
                .as_str()
                .ok_or("cache report path")?
                .into(),
            intent: intent.clone(),
            generation: owner.generation,
            receipt: None,
            completed_at: None,
        });
        self.save()?;
        report["cache_intent"] = value!(intent);
        report["cache_generation"] = value!(owner.generation);
        report["cache_release"] = value!({"reusable":release_reusable,
            "expired_source_preserved":expired_source_preserved});
        report["destination"] = value!(e.path);
        report["head"] = value!(head);
        report["worktree_removal"] = value!("preserved");
        report["branch_removal"] = value!("not-requested");
        report["protected_historical_artifacts"] = if e.cache_only {
            self.protected_main_history(&e)?
        } else {
            Value::Null
        };
        report["preserved_reason"] =
            value!("unfinished resumable enrollment; only registered disposable outputs selected");
        if !held.is_empty() {
            report["preserved_reason"] =
                value!("registered originals block part of cache disposal");
        }
        report["artifact_disposals"] = value!([]);
        let preserved = report["source_preservation"]["preserved_ignored"].clone();
        self.outside_enrollment_readonly(r, |manager, r| {
            let writes = (!initial.is_empty()).then(crate::removal::GuardWrites::default);
            let verify_in_place = |r: &mut Runner| {
                if !preserved.is_null() {
                    manager.inputs.anchor_stable(r)?;
                    age::verify_ignored(
                        &e.path,
                        &manager.inputs.anchor_ignored,
                        &preserved,
                        &paths,
                    )?;
                }
                Ok::<_, String>(())
            };
            artifact_disposal::dispose_recorded(
                &e.path,
                &names,
                &paths,
                report,
                None,
                writes.as_ref(),
                || {
                    manager.check_entry(r, &e, &head, None)?;
                    expiry_check(
                        expired_source_preserved,
                        || manager.age_after_disposals(&e, true, &initial, writes.as_ref()),
                        "checkout no longer qualifies for expired cache disposal",
                    )?;
                    artifact_disposal::paths(r, &e.path, &head, &names)?;
                    verify_in_place(r)
                },
            )?;
            verify_in_place(r)?;
            manager.check_entry(r, &e, &head, None)
        })
    }
    // verus-boundary 4bf480c260830f945afd2eef3b7ea14eb034fda26a74ee4740021de2e3ec7930 Supply native Git, artifact and ledger operations to finish_recovery, finish_error, finish_route, landing_pin, finish_artifact, previous_terminal and record_recovery.
    fn finish(
        &mut self,
        r: &mut Runner,
        target: &Path,
        dispose_evidence: bool,
        artifacts_only: bool,
        pin: Option<&str>,
        token: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        let target = absolute(target, false)?;
        let i = self
            .ledger
            .current_entry(&target)
            .ok_or("worktree is not enrolled; use exact import for existing work")?;
        let _lease = crate::verified_lifecycle::finish_recovery(
            self.ledger.entries[i].ownership.is_some(),
            &mut *self,
            |manager| manager.lease(&manager.ledger.entries[i], true),
            |manager, lease| {
                manager.reconcile_uses(i, lease)?;
                Ok(manager)
            },
            |manager, lease| manager.reconcile_birth(r, i, lease),
        )?;
        let e = self.ledger.entries[i].clone();
        use crate::verified_lifecycle as policy;
        let denied = finish_error(
            e.cache_only,
            dispose_evidence,
            pin.is_some(),
            &e.status,
            e.uses.len(),
            self.inputs.policy.allow_evidence_disposal,
        );
        if policy::finish_route(e.cache_only, denied)? {
            let head = r.oid(&target, "HEAD")?;
            self.check_entry(r, &e, &head, None)?;
            let owner = e.ownership.as_ref().ok_or("main cache ownership missing")?;
            let generation = cache_adoption::custody_generation(owner.generation)
                .ok_or("main cache release generation overflow")?;
            let receipt = self.originals().immutable(
                &format!("main-release-{token}.json"),
                &value!({
                    "schema":"chrono-main-cache-release/v1","path":target,"head":head,"report_path":report["report_path"],
                    "attachment":e.attachment,"ownership":e.ownership,"cache_generation":generation,
                    "worktree_removal":"not-authorized","task_completion":"not-claimed"
                }),
            )?;
            policy::record_recovery(
                (&mut *self, &mut *report),
                receipt,
                |(manager, report), receipt| {
                    report["main_cache_release"] = value!(receipt);
                    manager.ledger.entries[i]
                        .enrollment
                        .as_object_mut()
                        .ok_or("enrollment object")?
                        .entry("main_cache_releases")
                        .or_insert(value!([]))
                        .as_array_mut()
                        .ok_or("main cache release history")?
                        .push(value!(receipt));
                    manager.ledger.entries[i].enrollment["cache_release"] = value!(receipt);
                    let owner = manager.ledger.entries[i].ownership.as_mut().unwrap();
                    owner.generation = generation;
                    owner.cache_pending = true;

                    Ok::<_, String>((manager, report))
                },
                |(manager, report)| {
                    manager.save()?;
                    Ok((manager, report))
                },
                |(manager, report)| {
                    crate::recovery::bind_report_inputs(
                        &manager.inputs.policy.coordinator_root,
                        report,
                    )?;
                    report["worktree_removal"] = value!("preserved");
                    Ok((manager, report))
                },
            )?;
            return Ok(());
        }
        self.originals().birth_ready(&e)?;
        let head = r.oid(&target, "HEAD")?;
        self.check_entry(r, &e, &head, None)?;
        let retained_commit = r.oid(
            &self.inputs.policy.coordinator_root,
            &self.inputs.policy.retained_ref,
        )?;
        policy::landing_pin(pin, &retained_commit, facts::full_oid)?;
        let artifact_generations = if policy::snapshot_artifacts(
            artifacts_only,
            dispose_evidence,
            self.idle_mode(&e),
            _lease.is_some(),
        ) {
            let mut generations = BTreeMap::new();
            let config: crate::Config = decode(&self.inputs.config_bytes)?;
            let artifacts = &self.inputs.policy.artifacts;
            policy::recover_entries(
                (&mut generations, &mut *report),
                artifacts.len(),
                |(saved, result), n| {
                    let artifact = &artifacts[n];
                    let name = &artifact.path;
                    let observation = policy::finish_artifact(
                        select_artifact(&artifact.disposition, true, false),
                        config.report_directory.starts_with(name),
                        name.starts_with(&config.report_directory),
                        || {
                            let path = no_symlink_parents(&target, name.trim_end_matches('/'))?;
                            Ok((!retirement::absent(&path)?).then_some(path))
                        },
                        |path| artifact_disposal::artifact_generation(&path),
                    )?;
                    match observation {
                        Some(Ok(generation)) => {
                            saved.insert(name.clone(), generation);
                        }
                        Some(Err(error)) => result["preserved_artifacts"][name] = value!(error),
                        None => (),
                    }
                    Ok::<_, String>((saved, result))
                },
            )?;
            Some(generations)
        } else {
            None
        };
        let receipt=self.originals().immutable(&format!("terminal-{token}.json"),&value!({
            "schema":"chrono-worktree-terminal/v1","path":target,"branch":e.current_branch(),"head":head,"attachment":e.attachment,
            "policy_sha256":self.policy_binding(&e)?.policy_sha256,"retained_ref":self.inputs.policy.retained_ref,"retained_commit":retained_commit,
            "dispose_evidence":dispose_evidence,"artifacts_only":artifacts_only,
            "artifact_generations":artifact_generations,
            "handoff":"caller-joined-owned-jobs-and-established-completion","report_path":report["report_path"]
        }))?;
        self.stable(r)?;
        if let Some(old) =
            policy::previous_terminal(e.terminal.as_ref().map(|t| (t, t.established.is_some())))
        {
            let history = self.ledger.entries[i]
                .enrollment
                .as_object_mut()
                .ok_or("enrollment object")?
                .entry("terminal_history")
                .or_insert(value!([]));
            history
                .as_array_mut()
                .ok_or("terminal history")?
                .push(value!(old.receipt));
        }
        let mut terminal = Terminal {
            head,
            retained_commit,
            dispose_evidence,
            artifacts_only,
            artifact_generations,
            receipt: receipt.clone(),
            established: None,
        };
        terminal.established = Some(crate::document::digest(&e.terminal_facts(&terminal))?);
        policy::record_recovery(
            (&mut *self, &mut *report),
            terminal,
            |(manager, report), terminal| {
                manager.ledger.entries[i].terminal = Some(terminal);
                manager.ledger.entries[i].status = "terminal".into();
                manager.progress(
                    i,
                    policy::CleanupStage::Pending,
                    "terminal handoff recorded; cleanup not completed",
                    report,
                )?;
                Ok::<_, String>((manager, report))
            },
            |(manager, report)| {
                manager.save()?;
                Ok((manager, report))
            },
            |(manager, report)| {
                report["terminal_receipt"] = value!(receipt);
                Ok((manager, report))
            },
        )?;
        Ok(())
    }
    // verus-boundary ad5be4c3b28ce7e9da2c6693b231f6432caf56df0af9ac62d191c625f90da565 Replay leased entries through select_drain, after_idle, artifact_action and drain_action. Project observed_cleanup_result, record_cache_receipt and cache_subset into enrollment and drain.
    fn drain_entries(
        &mut self,
        r: &mut Runner,
        exclude: &[PathBuf],
        report: &mut Value,
        maintenance: bool,
    ) -> Result<Vec<String>, String> {
        // Selection and execution must use this checkout's committed choices;
        // the coordinator's thresholds can differ or be absent.
        // A failed admission can leave an owned metadata address without an
        // enrolled checkout. Its existing directory is not a policy consumer.
        if crate::verified_lifecycle::enrolled_policy_required(self.ledger.entries.len()) {
            self.adopt_cleanup_policy(r, maintenance)?;
        }
        self.reconcile_published_results()?;
        let mut failures = self.rotate_history(r, report)?;
        failures.extend(self.rotate_cache_history(r, report)?);
        failures.extend(self.retire_leases(r, report)?);
        let count = self.ledger.entries.len();
        let (_, _, _, failures) = crate::verified_lifecycle::replay_entries(
            (self, r, report, failures),
            count,
            |(manager, r, report, mut failures), i| {
                let e = manager.ledger.entries[i].clone();
                let cache_pending = e.ownership.as_ref().is_some_and(|o| o.cache_pending);
                let cache = crate::verified_lifecycle::active_cache(&e.status, cache_pending);
                let idle = manager.idle_mode(&e);
                let mut age = if idle {
                    e.enrollment["age_retirement"].is_null()
                } else if live_generation(&e.status) && e.enrollment["age_retirement"].is_null() {
                    match manager.age_eligible(&e, false) {
                        Ok(eligible) => eligible,
                        Err(error) => {
                            report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,
                            "status":"preserved","age_eligibility":"unknown","preserved_reason":error}));
                            false
                        }
                    }
                } else {
                    false
                };
                if !crate::verified_lifecycle::select_drain(
                    &e.status,
                    cache_pending,
                    maintenance,
                    e.terminal.as_ref().is_some_and(|t| t.artifacts_only),
                    age,
                ) {
                    return Ok::<_, String>((manager, r, report, failures));
                }
                use crate::verified_lifecycle::{DrainLease, DrainTarget};
                let target = crate::verified_lifecycle::drain_target(
                    manager._gate.lease.is_some(),
                    e.ownership.is_some(),
                    exclude.contains(&e.path),
                    cache,
                    e.cache_only,
                );
                let _lease = match target {
                    DrainTarget::UnknownOwner => {
                        report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"preserved","preserved_reason":"legacy/unknown enrollment has no kernel ownership"}));
                        return Ok::<_, String>((manager, r, report, failures));
                    }
                    DrainTarget::ExcludedPath => {
                        if idle {
                            manager.reset_idle(i)?;
                        }
                        report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"preserved","preserved_reason":"invoking source or destination"}));
                        return Ok::<_, String>((manager, r, report, failures));
                    }
                    DrainTarget::Unowned => None,
                    DrainTarget::AcquireLease => {
                        match crate::verified_lifecycle::drain_lease(manager.lease(&e, true)) {
                            DrainLease::Held(lease) => Some(lease),
                            DrainLease::Busy => {
                                if idle {
                                    manager.reset_idle(i)?;
                                }
                                manager.progress(i, crate::verified_lifecycle::CleanupStage::WaitingForConsumers,
                            "live registered consumers hold enrollment lease; retry after their release", report)?;
                                report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"preserved","preserved_reason":"live registered consumers hold enrollment lease"}));
                                return Ok::<_, String>((manager, r, report, failures));
                            }
                            DrainLease::Failed(error) => {
                                if idle {
                                    manager.reset_idle(i)?;
                                }
                                manager.progress(
                                    i,
                                    crate::verified_lifecycle::CleanupStage::Failed,
                                    &error,
                                    report,
                                )?;
                                failures.push(format!("{}: {error}", e.path.display()));
                                report["drain"]
                                    .as_array_mut()
                                    .unwrap()
                                    .push(value!({"path":e.path,"status":"failed","error":error}));
                                return Ok::<_, String>((manager, r, report, failures));
                            }
                        }
                    }
                };
                if let Some(lease) = &_lease {
                    if idle && !e.uses.is_empty() {
                        manager.reset_idle(i)?;
                    }
                    if let Err(error) = manager.reconcile_uses(i, lease) {
                        manager.progress(
                            i,
                            crate::verified_lifecycle::CleanupStage::Failed,
                            &error,
                            report,
                        )?;
                        failures.push(format!("{}: {error}", e.path.display()));
                        report["drain"]
                            .as_array_mut()
                            .unwrap()
                            .push(value!({"path":e.path,"status":"failed","error":error}));
                        return Ok::<_, String>((manager, r, report, failures));
                    }
                }
                if !crate::verified_lifecycle::drain_uses_released(
                    manager.ledger.entries[i].uses.len(),
                ) {
                    manager.progress(i, crate::verified_lifecycle::CleanupStage::WaitingForConsumers,
                    "active/unknown managed use; establish original result or reconcile under exclusive lease", report)?;
                    failures.push(format!("{}: active/unknown managed use", e.path.display()));
                    report["drain"].as_array_mut().unwrap().push(
                    value!({"path":e.path,"status":"failed","error":"active/unknown managed use"}),
                );
                    return Ok::<_, String>((manager, r, report, failures));
                }
                let observed = &e.enrollment["observed_explicit_removal"];
                if !observed.is_null() {
                    let outcome = (|| {
                        let handoff = e
                            .terminal_handoff()?
                            .ok_or("observed cleanup terminal missing")?;
                        if observed["terminal"] != handoff["established"]
                            || observed["terminal_receipt"] != handoff["source"]
                        {
                            return Err("observed cleanup terminal generation changed".into());
                        }
                        for name in ["cleanup", "terminal_receipt"] {
                            let receipt: Receipt = serde_json::from_value(observed[name].clone())
                                .map_err(|e| e.to_string())?;
                            manager.originals().receipt(&receipt)?;
                        }
                        let intent: Receipt = serde_json::from_value(observed["intent"].clone())
                            .map_err(|e| e.to_string())?;
                        manager.originals().receipt(&intent)?;
                        manager.check_absent_enrollment(
                            &e,
                            &r.inventory(&manager.inputs.policy.coordinator_root)?,
                        )?;
                        manager.pinned_retention(
                            r,
                            e.terminal
                                .as_ref()
                                .ok_or("observed cleanup terminal missing")?,
                        )?;
                        manager.stable(r)?;
                        _lease
                            .as_ref()
                            .ok_or("retained explicit cleanup requires exclusive ownership")?
                            .stable()
                    })();
                    match outcome {
                    Ok(()) => report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"preserved",
                        "worktree_removal":"observed-absent","history":"retained","explicit_cleanup_receipt":observed["cleanup"]})),
                    Err(error) => {
                        failures.push(format!("{}: {error}",e.path.display()));
                        report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"failed","error":error}));
                    }
                }
                    return Ok::<_, String>((manager, r, report, failures));
                }
                // A missing checkout has no cache filesystem to maintain. Observe
                // the original attachment under its lease without claiming that
                // the external removal finished this task or authorizes retirement.
                if absence_probe_required(maintenance, cache, _lease.is_some()) {
                    let absence = (|| {
                        if !retirement::absent(&e.path)? {
                            return Ok(false);
                        }
                        manager.check_absent_enrollment(
                            &e,
                            &r.inventory(&manager.inputs.policy.coordinator_root)?,
                        )?;
                        manager.stable(r)?;
                        _lease.as_ref().unwrap().stable()?;
                        Ok::<_, String>(true)
                    })();
                    match absence {
                        Ok(true) => {
                            let mut observation = value!(missing_cache_observation());
                            observation["path"] = value!(e.path);
                            report["drain"].as_array_mut().unwrap().push(observation);
                            return Ok::<_, String>((manager, r, report, failures));
                        }
                        Ok(false) => (),
                        Err(error) => {
                            failures.push(format!("{}: {error}", e.path.display()));
                            report["drain"]
                                .as_array_mut()
                                .unwrap()
                                .push(value!({"path":e.path,"status":"failed","error":error}));
                            return Ok::<_, String>((manager, r, report, failures));
                        }
                    }
                }
                let mut held = Vec::new();
                let mut release_only = false;
                if idle_probe(idle, age, || retirement::absent(&e.path)) {
                    let result = _lease
                        .as_ref()
                        .ok_or_else(|| "idle observation requires exclusive lease".to_string())
                        .and_then(|lease| manager.observe_idle(r, i, lease));
                    use crate::verified_lifecycle::IdleAction;
                    let prompt = e.bound_artifacts(_lease.is_some());
                    // No idle verdict was taken when a terminal lock needs reconciliation.
                    let locked = result == Ok(None);
                    let reason = match crate::verified_lifecycle::after_idle(
                        result.map(Option::unwrap_or_default),
                        prompt,
                    ) {
                        IdleAction::Continue => None,
                        IdleAction::BoundArtifacts => {
                            age = false;
                            if maintenance {
                                use crate::verified_lifecycle::ArtifactAction;
                                match e.terminal_selection(&manager.inputs.policy, locked) {
                                    Ok((roots, action)) => {
                                        if action == ArtifactAction::Defer {
                                            let mut row = value!({"path":e.path,"status":"preserved",
                                                "held_cache_roots":roots,"worktree_removal":"preserved",
                                                "preserved_reason":"registered originals block all remaining handed artifacts"});
                                            if let Some(prior) = e.attempts.last() {
                                                row["previous_attempt"] = value!(prior.receipt);
                                            }
                                            report["drain"].as_array_mut().unwrap().push(row);
                                            return Ok((manager, r, report, failures));
                                        }
                                        held = roots;
                                        release_only = action == ArtifactAction::ReleaseOnly;
                                    }
                                    Err(error) => failures.push(format!(
                                        "{}: terminal artifact observation: {error}",
                                        e.path.display()
                                    )),
                                }
                            }
                            None
                        }
                        IdleAction::Preserve => {
                            Some("continuous idle window not established".into())
                        }
                        IdleAction::Reset(error) => {
                            manager.reset_idle(i)?;
                            Some(error)
                        }
                    };
                    if let Some(reason) = reason {
                        report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,
                        "status":"preserved","idle_observation":manager.ledger.entries[i].enrollment["idle_observation"],
                        "preserved_reason":reason}));
                        return Ok::<_, String>((manager, r, report, failures));
                    }
                }
                let observation = match &_lease {
                    Some(lease) if maintenance && age => manager.observe_settled_age(r, i, lease),
                    _ => Ok(false),
                };
                if observation == Ok(true) {
                    report["drain"].as_array_mut().unwrap().push(value!({
                    "path":e.path,"status":"preserved",
                    "age_outcome":"no-disposable-output-retained-checkout",
                    "preserved_reason":"all disposable roots absent; retained file prevents checkout retirement"
                }));
                    return Ok::<_, String>((manager, r, report, failures));
                }
                if let Some(lease) = _lease
                    .as_ref()
                    .filter(|_| maintenance && idle && age && observation == Ok(false))
                {
                    match manager.held_cache_retry(r, i, lease) {
                        Ok(Some(previous)) => {
                            // Only the existing enrollment consumes this historical failure.
                            // A new drain input would try to renew it past its creation deadline.
                            report["drain"].as_array_mut().unwrap().push(value!({
                                "path":e.path,"status":"preserved","previous_failure":previous,
                                "preserved_reason":"registered originals still block all remaining cache roots"
                            }));
                            return Ok((manager, r, report, failures));
                        }
                        Ok(None) => match manager.idle_selection(r, i, lease) {
                            Ok((_, Some(row))) => {
                                report["drain"].as_array_mut().unwrap().push(row);
                                return Ok((manager, r, report, failures));
                            }
                            Ok((roots, None)) => held = roots,
                            Err(error) => failures.push(format!(
                                "{}: cache admission observation: {error}",
                                e.path.display()
                            )),
                        },
                        Err(error) => {
                            // This optional observation can only defer work. Keep its failure
                            // and run the ordinary guarded path for independent effects.
                            failures.push(format!(
                                "{}: cache retry observation: {error}",
                                e.path.display()
                            ));
                        }
                    }
                }
                let (config, bytes) = crate::configuration(
                    &manager.inputs.policy.coordinator_root,
                    &manager.inputs.config_path,
                )?;
                let root = manager.inputs.policy.coordinator_root.clone();
                let config_path = manager.inputs.config_path.clone();
                manager.progress(
                    i,
                    crate::verified_lifecycle::CleanupStage::InProgress,
                    "cleanup started; retain original attempt across interruption",
                    report,
                )?;
                let outcome = start::with_report(
                    &root,
                    &config_path,
                    config,
                    &bytes,
                    "cleanup",
                    "cleaned",
                    |r, token, attempt| {
                        manager.adopt_cleanup_policy(r, maintenance)?;
                        attempt["source_commit"] = value!(manager.inputs.anchor_head);
                        attempt["policy_source_root"] = value!(manager.inputs.source_root);
                        attempt["policy_source_commit"] = value!(manager.inputs.source_head);
                        attempt["registry_digest"] = value!(crate::document::digest(&value!(
                            manager.inputs.registrations.filemap()
                        ))?);
                        attempt["automatic_cleanup"] = value!(true);
                        observation?;
                        if let Some(lease) = &_lease {
                            manager.reconcile_birth(r, i, lease)?;
                        }
                        match drain_action(age, cache) {
                            DrainAction::Age => manager.execute_age(r, i, token, attempt, &held),
                            DrainAction::Cache => {
                                manager.execute_cache(r, i, token, attempt, false, &[])
                            }
                            DrainAction::Terminal => manager.execute_entry(
                                r,
                                i,
                                token,
                                attempt,
                                _lease.as_ref(),
                                &held,
                                release_only,
                            ),
                        }
                    },
                );
                // Reattach the exact physical enrollment. Other worktrees have
                // separate records and cannot be overwritten by this result.
                let i = manager
                    .ledger
                    .entries
                    .iter()
                    .position(|current| {
                        matching_effect(
                            current.path == e.path,
                            current.attachment == e.attachment,
                            current.enrollment["receipt"] == e.enrollment["receipt"],
                        )
                    })
                    .ok_or("cleanup enrollment changed while its physical effect ran")?;
                match outcome {
                    Ok(result) => {
                        let path = result["report_path"]
                            .as_str()
                            .ok_or("cleanup report path")?
                            .to_owned();
                        let b = crate::recovery::state_bytes_for_consumer(
                            &root,
                            &path,
                            Some(&manager.originals().original_role()?),
                        )?;
                        let crate::verified_lifecycle::CleanupOutcome {
                            cache: cache_outcome,
                            cleaned,
                            mut stage,
                        } = crate::verified_lifecycle::observed_cleanup_result(
                            cache,
                            e.status.as_str(),
                            result["age_outcome"].as_str(),
                            result["status"].as_str(),
                            result["worktree_removal"].as_str(),
                        );
                        let partial = age::cache_subset(
                            cleaned,
                            cache_outcome || (!age && !cache),
                            held.len(),
                        );
                        let entry = &mut manager.ledger.entries[i];
                        if let Some(a) = entry.cache_attempts.last_mut().filter(|a| {
                            crate::verified_lifecycle::record_cache_receipt(
                                cache_outcome,
                                cleaned,
                                a.path == path,
                                result["cache_generation"] == a.generation,
                                result["cache_intent"] == value!(a.intent),
                            )
                        }) {
                            a.receipt = Some(Receipt {
                                path: path.clone(),
                                sha256: sha256(&b),
                            });
                            if cache_outcome && cleaned {
                                a.completed_at = Some(
                                    std::time::SystemTime::now()
                                        .duration_since(std::time::UNIX_EPOCH)
                                        .map_err(|error| error.to_string())?
                                        .as_secs(),
                                );
                                if !partial {
                                    entry.ownership.as_mut().unwrap().cache_pending = false;
                                    entry
                                        .enrollment
                                        .as_object_mut()
                                        .ok_or("enrollment object")?
                                        .remove("cache_release");
                                }
                            }
                        }
                        if let Some(a) = manager.ledger.entries[i].attempts.last_mut() {
                            if a.path == path {
                                a.receipt = Some(Receipt {
                                    path: path.clone(),
                                    sha256: sha256(&b),
                                });
                            }
                        }
                        if partial {
                            stage = crate::verified_lifecycle::CleanupStage::Pending;
                        }
                        match &stage {
                            crate::verified_lifecycle::CleanupStage::Disposed => {
                                manager.ledger.entries[i].status = "disposed".into();
                                if let Some(owner) = &mut manager.ledger.entries[i].ownership {
                                    owner.cache_pending = false;
                                }
                                manager.ledger.entries[i].disposed_at = Some(
                                    std::time::SystemTime::now()
                                        .duration_since(std::time::UNIX_EPOCH)
                                        .map_err(|error| error.to_string())?
                                        .as_secs(),
                                );
                            }
                            crate::verified_lifecycle::CleanupStage::Retained => {
                                manager.ledger.entries[i].status = "retained".into()
                            }
                            _ => {}
                        }
                        if !cleaned {
                            failures.push(format!("{}: {}", e.path.display(), result["error"]));
                        }
                        manager.progress(
                            i,
                            stage,
                            result["error"]
                                .as_str()
                                .or_else(|| result["preserved_reason"].as_str())
                                .unwrap_or("original cleanup result recorded"),
                            &result,
                        )?;
                        let mut row = value!({
                            "path":e.path,"status":result["status"],"error":result["error"],
                            "receipt":{"path":path,"sha256":sha256(&b)},
                            "input":manager.originals().retained_input(&path, &b, "receipt")
                        });
                        if !held.is_empty() {
                            row["held_cache_roots"] = value!(held);
                            row["preserved_reason"] = if release_only {
                                value!("registered originals block all remaining handed artifacts")
                            } else {
                                value!("registered originals block part of cache disposal")
                            };
                            if partial {
                                row["status"] = value!("preserved");
                            }
                        }
                        report["drain"].as_array_mut().unwrap().push(row);
                    }
                    Err(error) => {
                        manager.progress(
                            i,
                            crate::verified_lifecycle::CleanupStage::Failed,
                            &error,
                            report,
                        )?;
                        failures.push(format!("{}: {error}", e.path.display()));
                        report["drain"]
                            .as_array_mut()
                            .unwrap()
                            .push(value!({"path":e.path,"status":"failed","error":error}));
                    }
                }
                Ok((manager, r, report, failures))
            },
        )?;
        Ok(failures)
    }
    // verus-boundary 5f6dd08a9276fdd4e8daf08227c24efe75da59bb7f60121b64da2dab7f627e39 Supply the two digest-verified JSON originals and native identity comparisons to cache_records_match.
    fn cache_records(
        &self,
        entry: &Entry,
        owner: &Ownership,
        attempt: &CacheAttempt,
    ) -> Result<(crate::verified_lifecycle::CacheHistoryBinding, Value, Value), String> {
        let receipt = attempt
            .receipt
            .as_ref()
            .ok_or("cache history result missing")?;
        let result = json(&self.originals().receipt(receipt)?)?;
        let intent = json(&self.originals().receipt(&attempt.intent)?)?;
        let binding = crate::verified_lifecycle::CacheHistoryBinding {
            receipt_matches: receipt.path == attempt.path,
            result_checkout_matches: result["destination"] == value!(entry.path),
            result_generation_matches: result["cache_generation"] == attempt.generation,
            result_intent_matches: result["cache_intent"] == value!(attempt.intent),
            intent_checkout_matches: intent["binding"]["path"] == value!(entry.path),
            intent_attachment_matches: intent["binding"]["attachment"] == value!(entry.attachment),
            intent_generation_matches: intent["binding"]["generation"] == attempt.generation,
            owner_matches: intent["binding"]["lease_id"] == owner.id,
        };
        Ok((binding, result, intent))
    }
    // verus-boundary dc3a82463d73f8aba8294a4fcc656eb9c7d713e7f1d9005b5f5e87e8d0d3b14b Pass the retained binding and original status to cache_history_result before rotation.
    fn verify_cache_history(
        &self,
        entry: &Entry,
        owner: &Ownership,
        attempt: &CacheAttempt,
    ) -> Result<(), String> {
        let (binding, result, _) = self.cache_records(entry, owner, attempt)?;
        if !crate::verified_lifecycle::cache_history_result(
            &binding,
            result["status"].as_str().unwrap_or(""),
        ) {
            return Err("cache history original does not establish completed generation".into());
        }
        Ok(())
    }
    // verus-boundary 0b25f2d2fb95c630ee87baac824a4c7cb3847f0c2497fe2e0ac0db1969208b8d Apply cache_rotation, replay_entries, retire_cache_history and exceeds_history to native lease, clock and byte observations.
    fn rotate_cache_history(
        &mut self,
        r: &mut Runner,
        report: &mut Value,
    ) -> Result<Vec<String>, String> {
        let Some(history) = self.inputs.policy.cache_history.clone() else {
            return Ok(vec![]);
        };
        let observed = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_secs();
        let mut failures = vec![];
        for i in 0..self.ledger.entries.len() {
            let entry = self.ledger.entries[i].clone();
            let Some(owner) = entry
                .ownership
                .as_ref()
                .filter(|_| live_generation(&entry.status))
            else {
                continue;
            };
            if !cache_rotation(entry.uses.len(), entry.cache_attempts.len()) {
                continue;
            }
            let lease = match self.lease(&entry, true) {
                Ok(Some(lease)) => lease,
                Ok(None) => continue,
                Err(error) => {
                    failures.push(format!("{}: {error}", entry.path.display()));
                    continue;
                }
            };
            let count = entry.cache_attempts.len();
            let sizes = entry
                .cache_attempts
                .iter()
                .map(|attempt| serde_json::to_vec(attempt).map(|bytes| bytes.len() as u64))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|error| error.to_string())?;
            let bytes = sizes
                .iter()
                .try_fold(0u64, |sum, size| sum.checked_add(*size))
                .ok_or("cache history byte count overflow")?;
            let (count, bytes, removed, _, _) = crate::verified_lifecycle::replay_entries(
                (count, bytes, BTreeSet::new(), &mut failures, &mut *r),
                entry.cache_attempts.len(),
                |(mut count, mut bytes, mut removed, failures, r), index| {
                    let attempt = &entry.cache_attempts[index];
                    if !crate::verified_lifecycle::retire_cache_history(
                        attempt.receipt.is_some(),
                        attempt.generation,
                        owner.generation,
                        entry.cache_only && !owner.cache_pending,
                        true,
                        attempt.completed_at,
                        observed,
                        history.keep_seconds,
                        exceeds_history(count, history.max_entries, bytes, history.max_bytes),
                    ) {
                        return Ok::<_, String>((count, bytes, removed, failures, r));
                    }
                    let verified = (|| {
                        self.verify_cache_history(&entry, owner, attempt)?;
                        self.stable(r)?;
                        lease.stable()
                    })();
                    match verified {
                        Ok(()) => {
                            removed.insert(index);
                            count -= 1;
                            bytes -= sizes[index];
                        }
                        Err(error) => failures.push(format!("{}: {error}", entry.path.display())),
                    }
                    Ok((count, bytes, removed, failures, r))
                },
            )?;
            if !removed.is_empty() {
                let mut index = 0;
                self.ledger.entries[i].cache_attempts.retain(|_| {
                    let keep = !removed.contains(&index);
                    index += 1;
                    keep
                });
                // save publishes the replacement ledger before releasing its
                // old original references. Physical disposal stays with retention.
                self.save()?;
            }
            if report["cache_history_rotation"].is_null() {
                report["cache_history_rotation"] = value!([]);
            }
            report["cache_history_rotation"]
                .as_array_mut()
                .ok_or("cache history rotation report is not an array")?
                .push(value!({"path":entry.path,"removed_records":removed.len(),
                    "remaining_records":count,"remaining_bytes":bytes,
                    "over_limit":exceeds_history(count,history.max_entries,bytes,history.max_bytes),
                    "original_files":"retention-owner","task_completion":"not-claimed"}));
        }
        Ok(failures)
    }
    // verus-boundary 91866300448a074d40dbc57e41328652d0d97636c1575bad7eb0e6ad168260c6 Replay serialized record sizes and apply exceeds_history, retire_history and terminal_history_result before durable replacement.
    fn rotate_history(
        &mut self,
        r: &mut Runner,
        report: &mut Value,
    ) -> Result<Vec<String>, String> {
        let Some(history) = self.inputs.policy.terminal_history.clone() else {
            return Ok(vec![]);
        };
        let observed = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_secs();
        let (mut count, mut bytes, sizes) = crate::verified_lifecycle::replay_entries(
            (0usize, 0u64, Vec::with_capacity(self.ledger.entries.len())),
            self.ledger.entries.len(),
            |(mut count, mut bytes, mut sizes), i| {
                let entry = &self.ledger.entries[i];
                let size = serde_json::to_vec(entry)
                    .map_err(|error| error.to_string())?
                    .len() as u64;
                if entry.status == "disposed" {
                    count = count
                        .checked_add(1)
                        .ok_or("terminal history count overflow")?;
                    bytes = bytes
                        .checked_add(size)
                        .ok_or("terminal history byte count overflow")?;
                }
                sizes.push(size);
                Ok::<_, String>((count, bytes, sizes))
            },
        )?;
        let mut removed = BTreeSet::new();
        let mut leases = Vec::new();
        let mut failures = vec![];
        for (i, entry) in self.ledger.entries.iter().enumerate() {
            let over_limit = exceeds_history(count, history.max_entries, bytes, history.max_bytes);
            if !crate::verified_lifecycle::retire_history(
                entry.status == "disposed",
                entry.uses.is_empty(),
                entry.disposed_at,
                observed,
                history.keep_seconds,
                over_limit,
            ) {
                continue;
            }
            let verified = (|| {
                let terminal = entry
                    .terminal
                    .as_ref()
                    .ok_or("disposed record lacks its terminal handoff")?;
                if !crate::verified_lifecycle::terminal_history_ready(
                    entry.uses.len(),
                    entry.report_handoff_pending(),
                    entry.cache_only,
                    terminal.artifacts_only,
                    entry.ownership.as_ref().map(|owner| owner.cache_pending),
                ) {
                    return Err("disposed history still has unresolved responsibilities".into());
                }
                let lease = self
                    .lease(entry, true)?
                    .ok_or("terminal history has live consumers")?;
                let receipt = entry
                    .attempts
                    .last()
                    .and_then(|attempt| attempt.receipt.as_ref())
                    .ok_or("disposed history lacks its original cleanup result")?;
                let original = json(&self.originals().receipt(receipt)?)?;
                let handoff = entry.terminal_handoff()?;
                let inline = handoff.map(|facts| original["terminal_handoff"] == facts);
                let original_matches = if inline.is_none() {
                    let facts = json(&self.originals().receipt(&terminal.receipt)?)?;
                    facts["path"] == value!(entry.path)
                        && facts["attachment"] == value!(entry.attachment)
                        && facts["head"] == terminal.head
                } else {
                    false
                };
                let matches_handoff = crate::verified_lifecycle::terminal_history_handoff(
                    inline,
                    entry.terminal_source_matches(&original, &terminal.receipt),
                    original_matches,
                );
                let progress = entry.cleanup.as_ref();
                if !crate::verified_lifecycle::terminal_history_result(
                    matches_handoff,
                    original["destination"] == value!(entry.path),
                    original["head"] == terminal.head,
                    progress.is_some_and(|p| {
                        p.stage == crate::verified_lifecycle::CleanupStage::Disposed
                    }),
                    progress.and_then(|p| p.report_path.as_deref()) == Some(receipt.path.as_str()),
                    original["status"].as_str().unwrap_or(""),
                    original["worktree_removal"].as_str().unwrap_or(""),
                ) {
                    return Err(
                        "disposed history original does not establish this attachment's removal"
                            .into(),
                    );
                }
                // A present/reused address remains protected. This method releases
                // history only; it never removes a checkout or Git registration.
                match fs::symlink_metadata(&entry.path) {
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                    Err(error) => return Err(error.to_string()),
                    Ok(_) => {
                        return Err(
                            "terminal history address is present; preserve its record".into()
                        );
                    }
                }
                if r.inventory(&self.inputs.policy.coordinator_root)?
                    .iter()
                    .any(|row| {
                        row.get("worktree")
                            .is_some_and(|path| Path::new(path) == entry.path)
                    })
                {
                    return Err("terminal history address remains Git-registered".into());
                }
                self.stable(r)?;
                lease.stable()?;
                Ok::<_, String>(lease)
            })();
            match verified {
                Ok(lease) => {
                    removed.insert(i);
                    self.ledger.retired_leases.push(retirement::RetiredLease {
                        ownership: entry.ownership.clone().unwrap(),
                        creator_agent: entry.creator_agent.clone(),
                        branch: entry.current_branch().into(),
                        error: None,
                    });
                    count -= 1;
                    bytes -= sizes[i];
                    // Keep exclusion through publication of the replacement ledger.
                    leases.push(lease);
                }
                Err(error) => failures.push(format!("{}: {error}", entry.path.display())),
            }
        }
        if !removed.is_empty() {
            let mut i = 0usize;
            self.ledger.entries.retain(|_| {
                let keep = !removed.contains(&i);
                i += 1;
                keep
            });
            self.save()?;
        }
        if report["history_rotation"].is_null() {
            report["history_rotation"] = value!([]);
        }
        report["history_rotation"]
            .as_array_mut()
            .ok_or("history rotation report is not an array")?
            .push(value!({"path":self.scope,"removed_records":removed.len(),
                "remaining_disposed_records":count,"remaining_disposed_bytes":bytes,
                "over_limit":exceeds_history(count,history.max_entries,bytes,history.max_bytes),
                "original_files":"not-disposed","checkout_disposal":"not-attempted"}));
        Ok(failures)
    }
    // verus-boundary ad387f78771d71c4df225acca4ee8915e3cb0958c880e2a64e87173fdb9e6017 Use progress_original to bind only child cleanup report addresses to the serialized progress record.
    fn progress(
        &mut self,
        i: usize,
        stage: crate::verified_lifecycle::CleanupStage,
        detail: &str,
        report: &Value,
    ) -> Result<(), String> {
        self.ledger.entries[i].cleanup = Some(CleanupProgress {
            stage,
            detail: detail.into(),
            // Progress consumes a child's cleanup result for history retirement.
            // finish and whole-round maintain reports only supply observations;
            // keeping their paths would root already transferred terminal facts.
            report_path: progress_original(
                report["operation"].as_str(),
                report["report_path"].as_str(),
            )
            .map(str::to_owned),
        });
        self.save()
    }
    // verus-boundary 9d1b0ac24842f2c83f5db9eae2fab3140f2346c2a34477281090b85757b97adc Apply age_candidate, binds_interrupted_cleanup and permitted_lock before disposal. Reconcile the prior lock under exclusion before omitting live holds through cache_targets.
    fn execute_entry(
        &mut self,
        r: &mut Runner,
        i: usize,
        token: &str,
        report: &mut Value,
        lease: Option<&Lease>,
        held: &[String],
        release_only: bool,
    ) -> Result<(), String> {
        if !self.ledger.entries[i].enrollment["age_retirement"].is_null() {
            return self.execute_age_retirement(r, i, token, report);
        }
        if !crate::verified_lifecycle::age_candidate(
            self.ledger.entries[i].cache_only,
            self.ledger.entries[i].path == self.inputs.policy.coordinator_root,
        ) {
            return Err("main checkout has no worktree deletion authority".into());
        }
        let e = self.ledger.entries[i].clone();
        let t = e
            .terminal
            .as_ref()
            .ok_or("missing terminal handoff")?
            .clone();
        report["terminal_handoff"] = e
            .terminal_handoff()?
            .ok_or("terminal facts have not been transferred")?;
        if self.policy_binding(&e)?.policy_sha256 != sha256(&self.inputs.policy_bytes) {
            return Err("enrolled policy changed; preserve terminal work".into());
        }
        self.stable(r)?;
        self.pinned_retention(r, &t)?;
        if let Some(prior) = e.attempts.last() {
            let root = &self.inputs.policy.coordinator_root;
            let interrupted = if prior.receipt.is_none() {
                lease
                    .ok_or("interrupted cleanup requires the enrolled worktree's exclusive lease")?
                    .stable()?;
                let intent = format!("{}.intent.json", prior.path);
                let bytes = crate::recovery::state_bytes(root, &intent)?;
                let digest = sha256(&bytes);
                let inventory = crate::retention::Inventory::adopted(root)?
                    .ok_or("interrupted cleanup intent has no enrolled producer")?;
                if !inventory.published_original(&intent, &digest, bytes.len() as u64)? {
                    return Err("interrupted cleanup intent is not sealed".into());
                }
                let expected = match crate::recovery::original_bytes(root, &prior.path)? {
                    Some(bytes) => crate::recovery::ExpectedResult::Present {
                        sha256: sha256(&bytes),
                    },
                    None => crate::recovery::ExpectedResult::Absent {},
                };
                let evidence = crate::recovery::inspect(
                    root,
                    &self.inputs.config_path,
                    &self.inputs.anchor_config_bytes,
                    &intent,
                    &digest,
                    &expected,
                    report,
                )?;
                let binding = &evidence.descriptor;
                let text = |key: &str| {
                    binding[key]
                        .as_str()
                        .ok_or("missing interrupted cleanup field")
                };
                let original = crate::verified_lifecycle::CleanupBinding {
                    token: text("lock_reason")?,
                    report_path: text("report_path")?,
                    checkout: text("destination")?,
                    branch: text("branch_ref")?,
                    head: text("base")?,
                    registry_digest: text("registry_digest")?,
                };
                let expected = crate::verified_lifecycle::CleanupBinding {
                    token: &prior.token,
                    report_path: &prior.path,
                    checkout: e.path.to_str().ok_or("cleanup path is not UTF-8")?,
                    branch: e.current_branch(),
                    head: &t.head,
                    registry_digest: report["registry_digest"]
                        .as_str()
                        .ok_or("missing current registry digest")?,
                };
                if !crate::verified_lifecycle::binds_interrupted_cleanup(
                    text("operation")?,
                    &original,
                    &expected,
                ) {
                    return Err(
                        "interrupted cleanup intent differs from its terminal enrollment".into(),
                    );
                }
                if retirement::absent(&e.path)? {
                    self.check_absent_enrollment(&e, &r.inventory(root)?)?;
                }
                evidence.stable()?;
                Some(evidence)
            } else {
                None
            };
            if e.path.exists() {
                let locked = r
                    .inventory(&self.inputs.policy.coordinator_root)?
                    .into_iter()
                    .find(|row| row.get("worktree").is_some_and(|p| Path::new(p) == e.path))
                    .and_then(|row| row.get("locked").cloned());
                if locked.as_deref() == Some(prior.token.as_str()) {
                    self.check_entry(r, &e, &t.head, Some(&prior.token))?;
                    let tree = r.oid(&e.path, &format!("{}^{{tree}}", t.head))?;
                    let source = match (&prior.receipt, &interrupted) {
                        (Some(receipt), None) => {
                            let original = json(&self.originals().receipt(receipt)?)?;
                            maintenance::release_reconciled(
                                r,
                                root,
                                report,
                                &original,
                                &t.head,
                                &tree,
                                || self.originals().receipt(receipt).map(|_| ()),
                            )?;
                            value!(receipt)
                        }
                        (None, Some(evidence)) => {
                            maintenance::release_reconciled(
                                r,
                                root,
                                report,
                                &evidence.descriptor,
                                &t.head,
                                &tree,
                                || evidence.stable(),
                            )?;
                            value!({"path":report["prior_intent"]["path"],
                                "sha256":report["prior_intent"]["sha256"]})
                        }
                        _ => return Err("prior cleanup evidence unavailable".into()),
                    };
                    // The new original receives the established recovery facts.
                    // The old address describes their source, not another
                    // runtime dependency on all prior cleanup attempts.
                    report["cleanup_lock_recovery"] = value!({
                        "schema":"chrono-worktree-cleanup-lock-handoff/v1",
                        "source_root":self.inputs.policy.coordinator_root,
                        "source":source,"lock_reason":prior.token,
                        "path":e.path,"attachment":e.attachment,
                        "head":t.head,"index_tree":tree,
                        "handoff":"prior-lock-released-under-original-exclusion"
                    });
                }
            }
        }
        self.stable(r)?;
        self.git_locks(&e, None)?;
        self.pinned_retention(r, &t)?;
        let names: Vec<_> = self
            .inputs
            .policy
            .artifacts
            .iter()
            .filter(|a| select_artifact(&a.disposition, true, t.dispose_evidence))
            .map(|a| a.path.clone())
            .collect();
        let names = if held.is_empty() {
            names
        } else {
            age::cache_targets(&names, held)
        };
        let mut preserved = None;
        if t.artifacts_only {
            preserved = Some("terminal owner requested artifacts only".to_owned());
        } else if crate::verified_lifecycle::retain_evidence(
            t.dispose_evidence,
            self.evidence_present(&e.path)?,
        ) {
            preserved =
                Some("needed evidence remains retained by policy and terminal owner".to_owned());
        }
        if let Some(path) = e.enrollment["pending_explicit_cleanup"]["path"].as_str() {
            return Err(format!(
                "explicit cleanup handoff pending: recover original {path} with reconcile-cleanup"
            ));
        }
        if e.path.exists() {
            self.check_entry(r, &e, &t.head, None)?;
            if !held.is_empty() {
                report["held_cache_roots"] = value!(held);
            }
            if release_only {
                lease
                    .ok_or("terminal recovery requires exclusive ownership")?
                    .stable()?;
                if report["cleanup_lock_recovery"].is_null() {
                    return Err("terminal cleanup lock changed before recovery".into());
                }
                report["worktree_removal"] = value!("preserved");
                report["branch_removal"] = value!("not-requested");
                report["artifact_disposals"] = value!([]);
                report["preserved_reason"] =
                    value!("registered originals block all remaining handed artifacts");
                return Ok(());
            }
            if preserved.is_none() {
                if let Err(error) = maintenance::saved_commit_with_reference(
                    |args| r.git(&self.inputs.policy.coordinator_root, args),
                    &t.head,
                    &self.inputs.policy.retained_ref,
                    &t.retained_commit,
                    &self.inputs.policy.retention,
                    true,
                ) {
                    preserved = Some(format!("commit retention unresolved: {error}"));
                }
                let host_config = decode::<crate::Config>(&self.inputs.config_bytes)?.host_config;
                let (target_regs, _) = start::registrations(r, &e.path, &t.head, &host_config)?;
                let mut disposal = target_regs.config().clone();
                disposal["artifacts"]
                    .as_array_mut()
                    .unwrap()
                    .retain(|a| names.iter().any(|p| a["path"] == *p));
                if preserved.is_none() {
                    if let Err(error) = start::cleanliness(r, &e.path, &disposal) {
                        preserved = Some(format!(
                            "checkout work or retained artifacts remain: {error}"
                        ));
                    }
                }
            }
        } else if e.attempts.is_empty() {
            return Err(
                "enrolled checkout disappeared without an original disposal attempt".into(),
            );
        }
        // The current attempt takes the recovery responsibility only after
        // the previous lock has been reconciled and all current checks pass.
        // Preserve unknown originals; their outcome has not been handed off.
        self.ledger.entries[i]
            .attempts
            .retain(|attempt| retain_cleanup_attempt(false, attempt.receipt.is_none(), false));
        self.ledger.entries[i].attempts.push(Attempt {
            path: report["report_path"].as_str().ok_or("report path")?.into(),
            token: token.into(),
            receipt: None,
        });
        self.save()?;
        self.outside_enrollment_readonly(r, |manager, r| {
            if let Some(reason) = preserved {
                report["preserved_reason"] = value!(reason);
                report["worktree_removal"] = value!("preserved");
                report["branch_removal"] = value!("not-requested");
                report["artifact_disposals"] = value!([]);
                manager.check_entry(r, &e, &t.head, None)?;
                let host_config =
                    decode::<crate::Config>(&manager.inputs.config_bytes)?.host_config;
                let (target_regs, _) = start::registrations(r, &e.path, &t.head, &host_config)?;
                artifact_disposal::registered(
                    &names,
                    &[manager.inputs.registrations.config(), target_regs.config()],
                )?;
                artifact_disposal::paths(r, &e.path, &t.head, &names)?;
                report["destination"] = value!(e.path);
                report["branch_ref"] = value!(e.current_branch());
                report["head"] = value!(t.head);
                report["base"] = value!(t.head);
                crate::recovery::publish(&manager.inputs.policy.coordinator_root, report)?;
                let path = e.path.to_str().ok_or("path UTF-8")?;
                r.git(
                    &manager.inputs.policy.coordinator_root,
                    &["worktree", "lock", "--reason", token, "--", path],
                )?;
                manager.check_entry(r, &e, &t.head, Some(token))?;
                let paths = artifact_disposal::paths(r, &e.path, &t.head, &names)?;
                artifact_disposal::dispose_generations(
                    &e.path,
                    &names,
                    &paths,
                    report,
                    t.artifact_generations.as_ref(),
                    || {
                        manager.check_entry(r, &e, &t.head, Some(token))?;
                        manager.pinned_retention(r, &t)
                    },
                )?;
                manager.check_entry(r, &e, &t.head, Some(token))?;
                manager.pinned_retention(r, &t)?;
                start::unlock(
                    r,
                    &manager.inputs.policy.coordinator_root,
                    path,
                    &maintenance::checkout_reference(e.current_branch()),
                    &t.head,
                )?;
                manager.check_entry(r, &e, &t.head, None)?;
                manager.pinned_retention(r, &t)
            } else {
                Cleanup {
                    path: e.path.clone(),
                    branch: e.current_branch().into(),
                    head: t.head.clone(),
                    retained_ref: manager.inputs.policy.retained_ref.clone(),
                    retained_commit: t.retained_commit.clone(),
                    retention: manager.inputs.policy.retention.clone(),
                    allow_retained_ref_advance: true,
                    discard_artifacts: names,
                    remove_branch: manager.inputs.policy.remove_branch,
                    allow_absent_worktree: !e.attempts.is_empty(),
                }
                .execute_checked(
                    r,
                    &manager.inputs.policy.coordinator_root,
                    &manager.inputs.registrations,
                    token,
                    report,
                    e.enrollment["kind"].as_str().unwrap_or(""),
                    |r| {
                        manager.stable(r)?;
                        manager.git_locks(&e, None)?;
                        manager.pinned_retention(r, &t)?;
                        if fs::symlink_metadata(&e.path).is_ok() {
                            let row = r
                                .inventory(&manager.inputs.policy.coordinator_root)?
                                .into_iter()
                                .find(|row| {
                                    row.get("worktree").is_some_and(|p| Path::new(p) == e.path)
                                })
                                .ok_or("enrolled checkout inventory disappeared")?;
                            let lock = row.get("locked").map(String::as_str);
                            if !permitted_lock(lock, token) {
                                return Err("another worktree lock owns pending disposal".into());
                            }
                            manager.check_entry(r, &e, &t.head, lock)?;
                        }
                        Ok(())
                    },
                )
            }
        })
    }
    // verus-boundary 770c5ec5f8a7953e97e7285c02ea369491031932d522344cae27537e75583cea Probe registered evidence metadata through probe_evidence in declaration order up to the first observation or error.
    fn evidence_present(&self, target: &Path) -> Result<bool, String> {
        probe_evidence(self.inputs.policy.artifacts.len(), |i| {
            let artifact = &self.inputs.policy.artifacts[i];
            if artifact.disposition != Disposition::EvidenceRetain {
                return Ok(false);
            }
            let path = no_symlink_parents(target, artifact.path.trim_end_matches('/'))?;
            match fs::symlink_metadata(path) {
                Ok(_) => Ok(true),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
                Err(error) => Err(format!("cannot establish evidence presence: {error}")),
            }
        })
    }
}

/// Only the named destination is excluded through creation and enrollment.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 24abaa0dc1e80c559949fdad07fae6424f70c3bb2a88126e53affdb71277f60d Use status_pass for the native preflight, caller creation and stable recheck before enrolling the observed birth.
pub(crate) fn create(
    r: &mut Runner,
    o: &Start,
    bytes: &[u8],
    token: &str,
    report: &mut Value,
    create: impl FnOnce(&mut Runner, &mut Value) -> Result<(), String>,
) -> Result<(), String> {
    let destination = absolute(
        &fs::canonicalize(o.destination.parent().ok_or("destination parent")?)
            .map_err(|e| e.to_string())?
            .join(o.destination.file_name().ok_or("destination name")?),
        true,
    )?;
    let Some(mut manager) = Manager::open(
        r,
        &o.root,
        &o.config_path,
        bytes,
        token,
        &destination,
        false,
        true,
    )?
    else {
        return create(r, report);
    };
    manager.protect_reports(r, &o.root)?;
    status_pass(
        (&mut *r, &mut *report, &mut manager),
        |(r, report, m)| {
            m.preflight_birth(r, &destination)?;
            m.stable(r)?;
            m.preflight_birth(r, &destination)?;
            Ok((r, report, m))
        },
        |(r, report, m)| {
            create(r, report)?;
            Ok((r, report, m))
        },
        |(r, _, m)| m.stable(r),
    )?;
    manager.enroll(r,Path::new(report["destination"].as_str().ok_or("birth destination")?),"birth",value!({"source_root":o.root,"report_path":report["report_path"],"operation":report["operation"],"base":report["base"],"token":report["lock_reason"],"creator_agent":crate::AgentIdentity::from_report(report)?}))?;
    report["cleanup_enrollment"] = value!({"coordinator_root":manager.inputs.policy.coordinator_root,"state_directory":manager.inputs.policy.state_directory,"kind":"birth"});
    manager.observe_attention(r, report, false)?;
    report["drain"] = value!([]);
    report["cleanup_failures"] = value!([]);
    report["maintenance_request"] = service::handoff(&manager.inputs, "birth");
    Ok(())
}

/// Complete custody at the repaired HEAD. Historical Git creation stays in the
/// original start report. The import records who took custody during recovery.
#[cfg(not(verus_keep_ghost))]
// verus-boundary bffab4b64d594a704d77d3237faf4bd84c454301718daa13f8752cb4b9f22325 Apply resumes_import to the durable source receipt before reusing an enrolled checkout and its lease.
pub(crate) fn resume_start(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    bytes: &[u8],
    target: &Path,
    head: &str,
    token: &str,
    report: &mut Value,
) -> Result<Option<Lease>, String> {
    let mut manager = Manager::open(r, root, config_path, bytes, token, target, false, true)?
        .ok_or("start recovery requires automatic cleanup enrollment")?;
    manager.protect_reports(r, root)?;
    manager.stable(r)?;
    let host_config = r.config.host_config.clone();
    let (target_regs, _) = start::registrations(r, target, head, &host_config)?;
    artifact_disposal::registered(
        &manager
            .inputs
            .policy
            .artifacts
            .iter()
            .map(|artifact| artifact.path.clone())
            .collect::<Vec<_>>(),
        &[target_regs.config()],
    )?;
    let source = &report["prior_report"]["receipt"];
    if let Some(i) = manager.ledger.current_entry(target) {
        let entry = &manager.ledger.entries[i];
        if !resumes_import(
            &entry.status,
            entry.enrollment["kind"].as_str(),
            &entry.enrollment["receipt"]["resumed_start"] == source,
        ) {
            return Err("another enrollment already owns the recovery target".into());
        }
        manager.check_entry(r, entry, head, None)?;
    } else {
        manager.enroll(
            r,
            target,
            "import",
            value!({
                "report_path":report["report_path"], "historical_birth":"not-claimed",
                "custodian_agent":crate::AgentIdentity::from_report(report)?, "resumed_start":source
            }),
        )?;
    }
    manager.stable(r)?;
    report["cleanup_enrollment"] = value!({"coordinator_root":manager.inputs.policy.coordinator_root,
        "state_directory":manager.inputs.policy.state_directory,"kind":"import"});
    let index = manager
        .ledger
        .current_entry(target)
        .ok_or("missing resumed enrollment")?;
    let entry = &manager.ledger.entries[index];
    if entry.ownership.is_some() {
        return Ok(Some(
            manager
                .lease(entry, true)?
                .ok_or("resumed enrollment is busy")?,
        ));
    }
    Ok(None)
}

/// Own the enrollment across the Git effect and publication of the explicit receipt.
#[cfg(not(verus_keep_ghost))]
pub(crate) struct ExplicitCleanup {
    manager: Manager,
    owner: Option<(usize, Lease)>,
}

#[cfg(not(verus_keep_ghost))]
impl ExplicitCleanup {
    // verus-boundary 9bc42b3bed5fae898e11c65ef550233744f876c627d0dad521cf19e3e57e2faa Use explicit_generation, explicit_admission and retain_evidence on native handoff, work and attachment observations before reserving the attempt.
    pub(crate) fn prepare(
        r: &mut Runner,
        root: &Path,
        config_path: &str,
        config: &[u8],
        cleanup: &Cleanup,
        token: &str,
        report: &mut Value,
    ) -> Result<Option<Self>, String> {
        let Some(mut manager) = Manager::open(
            r,
            root,
            config_path,
            config,
            token,
            &cleanup.path,
            false,
            true,
        )?
        else {
            return Ok(None);
        };
        let Some(index) = manager.ledger.current_entry(&cleanup.path) else {
            // Hold the address gate through explicit removal so a simultaneous import
            // cannot enroll this checkout after the empty ledger was observed.
            return Ok(Some(Self {
                manager,
                owner: None,
            }));
        };
        manager.reconcile_published_results()?;
        manager.adopt_live_policy(r)?;
        let entry = &manager.ledger.entries[index];
        let handoff = entry
            .terminal_handoff()?
            .ok_or("finish the enrolled checkout before explicit cleanup")?;
        let terminal = entry.terminal.as_ref().ok_or("missing terminal owner")?;
        if !explicit_generation(
            manager.inputs.policy.coordinator_root == root,
            entry.cache_only,
            terminal.head == cleanup.head,
            terminal.artifacts_only,
            entry.uses.len(),
            entry.report_handoff_pending(),
        ) || !explicit_admission(
            entry.attempts.len(),
            entry.cache_attempts.len(),
            !entry.enrollment["pending_explicit_cleanup"].is_null(),
            entry.current_branch() == cleanup.branch,
            manager.inputs.policy.retained_ref == cleanup.retained_ref,
        ) {
            return Err(
                "explicit cleanup conflicts with the checkout's terminal handoff or pending work"
                    .into(),
            );
        }
        let lease = manager
            .lease(entry, true)?
            .ok_or("enrolled checkout is in use")?;
        manager.check_entry(r, entry, &terminal.head, None)?;
        if crate::verified_lifecycle::retain_evidence(
            terminal.dispose_evidence,
            manager.evidence_present(&entry.path)?,
        ) {
            return Err("terminal owner retained evidence in the checkout".into());
        }
        manager.pinned_retention(r, terminal)?;
        maintenance::retained_commit_reachable(
            r,
            root,
            &terminal.retained_commit,
            &cleanup.retained_commit,
        )?;
        report["terminal_handoff"] = handoff;
        report["terminal_receipt"] = value!(terminal.receipt);
        report["explicit_cleanup"] = value!(true);
        let path = report["report_path"]
            .as_str()
            .ok_or("missing explicit cleanup address")?;
        manager.ledger.entries[index].enrollment["pending_explicit_cleanup"] = value!({"path":path,"token":token,"terminal":report["terminal_handoff"]["established"]});
        manager.save()?;
        Ok(Some(Self {
            manager,
            owner: Some((index, lease)),
        }))
    }

    // verus-boundary 7c581a5d69f2cd030112bfeb38cfab872f6681683705bc04892655d08d1c9da1 Use stable_path to recheck the physical attachment when retirement has not removed it under the lease.
    pub(crate) fn stable(&self, r: &mut Runner) -> Result<(), String> {
        self.manager.stable(r)?;
        let Some((index, lease)) = &self.owner else {
            return Ok(());
        };
        lease.stable()?;
        let entry = &self.manager.ledger.entries[*index];
        self.manager.pinned_retention(
            r,
            entry.terminal.as_ref().ok_or("missing cleanup terminal")?,
        )?;
        if !stable_path(retirement::absent(&entry.path)?, || {
            Ok(attachment_at(&entry.path, &entry.attachment.metadata)? == entry.attachment)
        })? {
            return Err("explicit cleanup attachment changed".into());
        }
        Ok(())
    }

    // verus-boundary 00ea7dcc14471b61d36bb52ed6d00d802441e64f121e4aa1b1e3ca56f7e5812c Bind published bytes and pending owner through admitted_attempt and removal_action before mark_explicit_disposed and save.
    pub(crate) fn complete(self, result: &Value) -> Result<(), String> {
        let Self { mut manager, owner } = self;
        let Some((index, lease)) = owner else {
            return Ok(());
        };
        lease.stable()?;
        let path = result["report_path"]
            .as_str()
            .ok_or("missing explicit cleanup address")?;
        let root = &manager.inputs.policy.coordinator_root;
        let role = manager.originals().original_role()?;
        let _guard = crate::retention::consumer_read_guard(root, path, &role)?;
        let bytes = crate::recovery::state_bytes_for_consumer(root, path, Some(&role))?;
        if json(&bytes)? != *result {
            return Err("published explicit cleanup differs from its returned result".into());
        }
        let sha = sha256(&bytes);
        if let Some(inventory) = crate::retention::Inventory::adopted(root)? {
            if !inventory.published_original(path, &sha, bytes.len() as u64)? {
                return Err("explicit cleanup publication is incomplete".into());
            }
        }
        let entry = &mut manager.ledger.entries[index];
        let pending = &entry.enrollment["pending_explicit_cleanup"];
        if !admitted_attempt(
            pending["path"] == path,
            pending["token"] == result["lock_reason"],
            pending["terminal"] == result["terminal_handoff"]["established"],
        ) {
            return Err("admitted explicit attempt changed".into());
        }
        match removal_action(
            result["status"] == "cleaned",
            result["worktree_removal"] == "verified-absent",
            result["worktree_removed"] == true,
            result["worktree_removal"] == "not-attempted",
        ) {
            RemovalAction::Dispose => mark_explicit_disposed(
                entry,
                path,
                result["lock_reason"].as_str().ok_or("cleanup token")?,
                sha,
                false,
            )?,
            RemovalAction::KeepPending => return Ok(()),
            RemovalAction::ClearPending => {
                entry
                    .enrollment
                    .as_object_mut()
                    .ok_or("invalid enrollment")?
                    .remove("pending_explicit_cleanup");
            }
        }
        manager.save()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1657916aca9ca68afc9fced14124ecb6177a274849e136b9a6e810b640f0e17e Supply the owner, enrollment, attempt and clock to record_disposal. On success clear the cache flag and pending JSON, then render disposed progress.
pub fn mark_explicit_disposed(
    entry: &mut Entry,
    path: &str,
    token: &str,
    sha256: String,
    existing: bool,
) -> Result<(), String> {
    let attempt = Attempt {
        path: path.into(),
        token: token.into(),
        receipt: Some(Receipt {
            path: path.into(),
            sha256,
        }),
    };
    let (owner, enrollment) = record_disposal(
        entry.ownership.as_mut(),
        entry.enrollment.as_object_mut(),
        existing,
        &mut entry.attempts,
        attempt,
        &mut entry.status,
        &mut entry.disposed_at,
        || {
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|elapsed| elapsed.as_secs())
                .map_err(|e| e.to_string())
        },
    )?;
    owner.cache_pending = false;
    enrollment.remove("pending_explicit_cleanup");
    entry.cleanup = Some(CleanupProgress {
        stage: crate::verified_lifecycle::CleanupStage::Disposed,
        detail: "confirmed explicit cleanup receipt and terminal enrollment".into(),
        report_path: Some(path.into()),
    });
    Ok(())
}

/// Recover an already published explicit removal. This path never removes a checkout or a ref.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ee276409e21497083307f0da0c6af67ef7fd8907d3fc63d6ef2993ae7b5369f7 Supply JSON text and inventory reads to cleanup_intent and cleanup_custody. Consume explicit_generation, original_removal, explicit_removal_binding, recover_entries and recover_attempt before mark_explicit_disposed and native custody transfer.
pub(crate) fn reconcile_explicit_cleanup(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    config: &[u8],
    token: &str,
    path: &Path,
    head: &str,
    expected_terminal: &str,
    receipt: &maintenance::Receipt,
    report: &mut Value,
) -> Result<(), String> {
    let mut manager = Manager::open(r, root, config_path, config, token, path, false, true)?
        .ok_or("explicit cleanup recovery requires an adopted enrollment")?;
    if manager.inputs.policy.coordinator_root != root {
        return Err("recover explicit cleanup from its original coordinator".into());
    }
    // The caller names the terminal generation. Even exact receipt replay cannot
    // authorize changing a new owner after a checkout address has been reused.
    let matches: Vec<_> = manager
        .ledger
        .entries
        .iter()
        .enumerate()
        .filter(|(_, e)| {
            e.path == path
                && e.terminal.as_ref().and_then(|t| t.established.as_deref())
                    == Some(expected_terminal)
        })
        .collect();
    let [(index, entry)] = matches.as_slice() else {
        return Err("missing or ambiguous terminal checkout generation".into());
    };
    let index = *index;
    let terminal = entry.terminal.as_ref().ok_or("missing cleanup terminal")?;
    let handoff = entry
        .terminal_handoff()?
        .ok_or("terminal facts were not established")?;
    if !explicit_generation(
        manager
            .ledger
            .current_entry(path)
            .is_none_or(|i| i == index),
        entry.cache_only,
        terminal.head == head,
        terminal.artifacts_only,
        entry.uses.len(),
        entry.report_handoff_pending(),
    ) {
        return Err(
            "explicit cleanup target has a conflicting generation, consumers or pending work"
                .into(),
        );
    }
    let lease = manager
        .lease(entry, true)?
        .ok_or("enrolled checkout is in use")?;
    let _read = crate::retention::read_guard(root, &receipt.path)?;
    let original_bytes = crate::recovery::state_bytes(root, &receipt.path)?;
    if sha256(&original_bytes) != receipt.sha256 {
        return Err("explicit cleanup receipt changed".into());
    }
    let original = json(&original_bytes)?;
    let original_token = original["lock_reason"]
        .as_str()
        .ok_or("missing explicit cleanup token")?;
    if !original_removal(
        original["schema"] == "chrono-worktree-report/v1",
        original["operation"] == "cleanup",
        original["status"] == "cleaned",
        original["worktree_removal"] == "verified-absent",
        original["worktree_removed"] == true,
        original["automatic_cleanup"].is_null(),
        original["source_root"] == value!(root),
        original["config_path"] == config_path,
        original["config_sha256"] == sha256(config),
        original["destination"] == value!(path),
        original["branch_ref"] == entry.current_branch(),
        original["head"] == head,
        original["retained_ref"] == manager.inputs.policy.retained_ref,
        original["report_path"] == receipt.path,
        original_token.starts_with("cleanup-"),
        receipt.path == format!("{}{}.json", r.config.report_directory, original_token),
    ) {
        return Err(
            "original does not establish explicit removal of this terminal checkout".into(),
        );
    }
    maintenance::explicit_plan(root, &original)?;
    let source = original["source_commit"]
        .as_str()
        .ok_or("missing original source commit")?;
    facts::full_oid(source)?;
    let host_config = r.config.host_config.clone();
    let (_, digest) = start::registrations(r, root, source, &host_config)?;
    if original["registry_digest"] != digest || r.blob(root, source, config_path)? != config {
        return Err("original cleanup policy differs from its fixed source".into());
    }
    let intent_path = format!("{}.intent.json", receipt.path);
    let _intent_read = crate::retention::read_guard(root, &intent_path)?;
    let intent_bytes = crate::recovery::state_bytes(root, &intent_path)?;
    let intent_sha = sha256(&intent_bytes);
    let intent = json(&intent_bytes)?;
    if original["recovery_intent"] != value!({"path":intent_path,"sha256":intent_sha})
        || !crate::verified_lifecycle::cleanup_intent(intent["schema"].as_str(), |key| {
            (intent[key].as_str(), original[key].as_str())
        })
    {
        return Err("explicit removal does not bind its original intent".into());
    }
    if let Some(inventory) = crate::retention::Inventory::adopted(root)? {
        crate::verified_lifecycle::cleanup_custody(
            inventory.published_original(
                &receipt.path,
                &receipt.sha256,
                original_bytes.len() as u64,
            ),
            || inventory.published_original(&intent_path, &intent_sha, intent_bytes.len() as u64),
            "original explicit cleanup or intent publication is incomplete",
        )?;
    }
    use crate::verified_lifecycle::{ExplicitRemovalBinding, explicit_removal_binding};
    let binding = explicit_removal_binding(
        original["explicit_cleanup"] == true,
        original
            .get("terminal_handoff")
            .map(|facts| facts == &handoff),
    );
    if binding == ExplicitRemovalBinding::Reject {
        return Err("explicit cleanup belongs to another terminal handoff".into());
    }
    crate::verified_lifecycle::recover_entries((), entry.cache_attempts.len(), |(), i| {
        let attempt = &entry.cache_attempts[i];
        let owner = entry.ownership.as_ref().ok_or("missing cache owner")?;
        if !crate::verified_lifecycle::historical_cache_attempt(
            binding == ExplicitRemovalBinding::Historical,
            owner.cache_pending,
            attempt.completed_at.is_some(),
            attempt.generation,
            owner.generation,
        ) {
            return Err("cache work conflicts with the explicit cleanup receipt".into());
        }
        manager.verify_cache_history(entry, owner, attempt)
    })?;
    if binding == ExplicitRemovalBinding::Historical {
        // Older producers observed the Git attachment and the successful removal.
        // Keep that evidence distinct from a pre-removal physical inode binding.
        let terminal_original = json(&manager.originals().receipt(&terminal.receipt)?)?;
        if terminal_original["attachment"] != value!(entry.attachment)
            || terminal_original["path"] != value!(path)
            || terminal_original["head"] != head
            || terminal_original["branch"] != entry.current_branch()
            || terminal_original["retained_ref"] != manager.inputs.policy.retained_ref
            || terminal_original["retained_commit"] != terminal.retained_commit
        {
            return Err("original terminal receipt differs from the enrolled attachment".into());
        }
        let terminal_path = no_symlink_parents(root, &terminal.receipt.path)?;
        let intent_file = no_symlink_parents(root, &intent_path)?;
        if fs::metadata(terminal_path)
            .and_then(|m| m.modified())
            .map_err(|e| e.to_string())?
            >= fs::metadata(intent_file)
                .and_then(|m| m.created())
                .map_err(|e| e.to_string())?
        {
            return Err(
                "explicit cleanup intent does not follow the original terminal handoff".into(),
            );
        }
        verify_explicit_git_removal(&original, root, entry, &manager.ledger.common, head)?;
    }
    let retained = original["retained_commit"]
        .as_str()
        .ok_or("missing explicit retained commit")?;
    facts::full_oid(retained)?;
    maintenance::retained_commit_reachable(r, root, &terminal.retained_commit, retained)?;
    maintenance::saved_commit_with_reference(
        |args| r.git(root, args),
        head,
        &manager.inputs.policy.retained_ref,
        retained,
        &manager.inputs.policy.retention,
        true,
    )?;
    manager.check_absent_enrollment(entry, &r.inventory(root)?)?;
    manager.stable(r)?;
    lease.stable()?;
    let pending = &entry.enrollment["pending_explicit_cleanup"];
    if !pending.is_null()
        && pending
            != &value!({"path":receipt.path,"token":original_token,"terminal":expected_terminal})
    {
        return Err("another explicit attempt owns this enrollment".into());
    }
    let original_reference = value!({"path":receipt.path,"sha256":receipt.sha256});
    report["terminal_handoff"] = handoff;
    report["explicit_cleanup_receipt"] = original_reference.clone();
    if binding == ExplicitRemovalBinding::Historical {
        let observation = value!({"terminal":expected_terminal, "cleanup":original_reference,
            "intent":original["recovery_intent"], "terminal_receipt":terminal.receipt});
        if entry.status != "terminal" || !entry.attempts.is_empty() || !pending.is_null() {
            return Err(
                "an existing attempt or ownership transition conflicts with the historical cleanup"
                    .into(),
            );
        }
        report["attachment_evidence"] = value!("terminal-and-git-originals-current-absence");
        report["history"] = value!("retained");
        let previous = &entry.enrollment["observed_explicit_removal"];
        if !previous.is_null() {
            return if previous == &observation {
                Ok(())
            } else {
                Err("conflicting historical removal observation".into())
            };
        }
        let entry = &mut manager.ledger.entries[index];
        entry.enrollment["observed_explicit_removal"] = observation;
        entry.cleanup = Some(CleanupProgress {
            stage: crate::verified_lifecycle::CleanupStage::Retained,
            detail: "original Git removal and current absence verified; physical generation history retained".into(),
            report_path: None,
        });
        return manager.save();
    }
    report["attachment_evidence"] = value!("enrolled-before-removal");
    let first = entry.attempts.first();
    let existing = recover_attempt(
        entry.attempts.len(),
        entry.status == "terminal",
        !pending.is_null(),
        first.is_some_and(|a| a.path == receipt.path),
        first.is_some_and(|a| a.token == original_token),
        first
            .and_then(|a| a.receipt.as_ref())
            .is_some_and(|s| s.path == receipt.path && s.sha256 == receipt.sha256),
    )?;
    if entry.status == "disposed" {
        return Ok(());
    }
    let entry = &mut manager.ledger.entries[index];
    mark_explicit_disposed(
        entry,
        &receipt.path,
        original_token,
        receipt.sha256.clone(),
        existing,
    )?;
    manager.save()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cb5527dd00aa9a00497aa1e9e90f73e80cf07edbc1d35c205d8b9abc46a96a8c Supply the original Git tool path, native path syntax and digest validity to recorded_tool.
pub(crate) fn git_tool_fields(tool: &Value) -> (Option<&str>, Option<&str>) {
    recorded_tool(
        tool["path"].as_str().map(|text| {
            let path = Path::new(text);
            (
                text,
                path.is_absolute(),
                path.file_name().is_some(),
                text.contains('\0'),
            )
        }),
        tool["sha256"]
            .as_str()
            .map(|d| (d, crate::document::valid_digest(d))),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f7f3b482915b86832f3a96d8ad4100c5d0fe3e5498d879f6d539ed521b8d535e Read the producer's process fields while preserving an absent failure separately from explicit null.
pub(crate) fn git_process_fields(p: &Value) -> GitProcess<'_> {
    GitProcess {
        exit: p["exit_code"].as_i64(),
        failure_is_null: p.get("failure").map(Value::is_null),
        joined: p["owned_work_joined"].as_bool(),
        executable: p["executable"].as_str(),
        digest: p["sha256"].as_str(),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 397dd1af43b44a985e88aeeead66d1fe91e333fa4d1aeea24931544e535368d6 Supply original JSON arrays, program and native value equality to git_invocation.
pub(crate) fn git_arguments(tool: &Value, action: &Value) -> Option<bool> {
    git_invocation(
        &tool["path"],
        action["argv"].as_array().map(Vec::as_slice),
        action["process"]["argv"].as_array().map(Vec::as_slice),
        |a, b| a == b,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 327aba51aaf7bfba6b295b8b41a253b8107e40331b76edf2c36c020778b28fd0 Project original rows, path and output comparisons to removal_trace and removal_step with the shared Git process fields.
pub fn verify_explicit_git_removal(
    original: &Value,
    root: &Path,
    entry: &Entry,
    common: &Path,
    head: &str,
) -> Result<(), String> {
    let branch = maintenance::checkout_reference(entry.current_branch());
    let output = format!(
        "{}\n{}\n{}\n{}\n{}\n",
        entry.path.display(),
        common.display(),
        entry.attachment.metadata.display(),
        head,
        branch
    );
    let observed = value!([
        "--no-replace-objects",
        "rev-parse",
        "--show-toplevel",
        "--git-common-dir",
        "--absolute-git-dir",
        "HEAD",
        "--symbolic-full-name",
        "HEAD"
    ]);
    let remove = value!([
        "--no-replace-objects",
        "worktree",
        "remove",
        "--force",
        "--",
        entry.path
    ]);
    let output_digest = sha256(output.as_bytes());
    let processes = original["processes"]
        .as_array()
        .ok_or("missing original Git observations")?;
    let tool = &original["tool"];
    let (path, hash) = git_tool_fields(tool);
    if removal_trace(processes.len(), |i| {
        let action = &processes[i];
        let p = &action["process"];
        let process = git_process_fields(p);
        removal_step(path, hash, &process, || {
            Some(RemovalArguments {
                exact: git_arguments(tool, action)?,
                checkout: action["root"] == value!(entry.path),
                checkout_cwd: p["cwd"] == value!(entry.path),
                observed: action["argv"] == observed,
                complete: p["stdout_complete"] == true,
                digest: p["stdout_sha256"] == output_digest,
                length: p["stdout_length"] == output.len(),
                coordinator: action["root"] == value!(root),
                coordinator_cwd: p["cwd"] == value!(root),
                remove: action["argv"] == remove,
            })
        })
    })? {
        return Ok(());
    }
    Err("original Git process evidence does not establish removal of this attachment".into())
}

/// Preserve the original producer report at the surviving anchor before admitting use/finish.
#[cfg(not(verus_keep_ghost))]
// verus-boundary b774a477846f411a6c5480ada422901b9b8ccbd413c1da6ed55dab494f159312 Supply native manager, enrollment and report fields to with_pending, seal_enrollment and sealed_birth and persist the resulting receipt.
pub(crate) fn seal_birth(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    bytes: &[u8],
    report: &Value,
) -> Result<(), String> {
    let token = report["lock_reason"].as_str().ok_or("birth token")?;
    let target = Path::new(report["destination"].as_str().ok_or("birth destination")?);
    use crate::verified_lifecycle as policy;
    policy::with_pending(
        Manager::open(r, root, config_path, bytes, token, target, false, true)?,
        (),
        |mut manager| {
            let i = manager
                .ledger
                .current_entry(target)
                .ok_or("birth enrollment missing")?;
            let entry = &manager.ledger.entries[i];
            policy::seal_enrollment(
                &entry.status,
                entry.enrollment["kind"].as_str(),
                entry.enrollment["receipt"]["report_path"] == report["report_path"],
            )?;
            let fact = policy::sealed_birth(
                report["status"].as_str(),
                report["destination"] == value!(target),
                report["branch_ref"].as_str(),
                &entry.branch,
            )?;
            let receipt = manager
                .originals()
                .immutable(&format!("birth-{token}.json"), report)?;
            manager.ledger.entries[i].enrollment["sealed_receipt"] = value!(receipt);
            manager.ledger.entries[i].adopted_birth = fact;
            manager.save()
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5f548bc8c8db13e81ee4988e4d45f54d0d08bfed22d3c7e309adbb9e3145b6f9 Supply Unicode blank status to report_caller and its accepted caller to lifecycle routes. Project CLI and ledger observations to managed_request, managed_entry and managed_command. Pass the selected operation and validated coordinator producers to operation_producer before native allocation. Supply complete_managed_use with the process result and native finish reporting. Bind result_fields to the original JSON, supply ledger identities and uses to authorize_completion and attach_completion, and persist before maintenance through record_recovery. Preserve cache_start, unsealed_birth, next_custody and sync_after around native operations.
pub(crate) fn dispatch(args: &[String]) -> Result<Value, String> {
    let operation = args.first().ok_or("missing lifecycle command")?;
    let mut values = BTreeMap::new();
    let mut flags = BTreeSet::new();
    let mut n = 1;
    while n < args.len() {
        let key = &args[n];
        if operation == "check" && key == "--collect" {
            if !flags.insert("--collect") {
                return Err("repeated check selection".into());
            }
            n += 1;
            continue;
        }
        if [
            "--dispose-evidence",
            "--artifacts-only",
            "--adopt-cleanup-policy",
        ]
        .contains(&key.as_str())
        {
            let valid = terminal_option(key == "--adopt-cleanup-policy", operation);
            if !valid || !flags.insert(key.as_str()) {
                return Err("invalid or repeated terminal flag".into());
            }
            n += 1;
            continue;
        }
        let known = [
            "--host-root",
            "--config",
            "--path",
            "--operation",
            "--retained-commit",
            "--unit",
            "--bootstrap-config",
            "--adopt-cache",
            "--adopt-fixtures",
            "--partition-producer",
            "--stage-result",
            "--stage-sha256",
            "--report-consumer",
            "--scope",
            "--scope-sha256",
        ]
        .contains(&key.as_str());
        let next = value_step(
            n,
            args.len(),
            known,
            args.get(n + 1).is_some_and(|v| !v.is_empty()),
            values.contains_key(key.as_str()),
        )?;
        values.insert(key.as_str(), args[n + 1].as_str());
        n = next;
    }
    let path = values.contains_key("--path");
    if !scope_allowed(
        operation,
        values.contains_key("--scope"),
        values.contains_key("--scope-sha256"),
        path,
    ) || !bootstrap_allowed(
        operation,
        values.contains_key("--bootstrap-config"),
        values.contains_key("--stage-result"),
        values.contains_key("--stage-sha256"),
        path,
    ) || !use_allowed(
        operation,
        path,
        values.contains_key("--unit"),
        flags.contains("--collect"),
        values.contains_key("--operation"),
        values.contains_key("--retained-commit"),
        values.contains_key("--adopt-cache"),
        values.contains_key("--adopt-fixtures"),
        values.contains_key("--partition-producer"),
    ) {
        return Err("invalid lifecycle command arguments".into());
    }
    let invoking = fs::canonicalize(values.get("--host-root").copied().unwrap_or("."))
        .map_err(|e| e.to_string())?;
    let consumer =
        crate::verified_lifecycle::report_caller(values.get("--report-consumer").copied(), |s| {
            s.trim().is_empty()
        })?;
    let config_path = values
        .get("--config")
        .copied()
        .unwrap_or(".chrono-harness/worktree.json");
    let (config, bytes) = crate::configuration(&invoking, config_path)?;
    if config.automatic_cleanup.is_none() {
        return Err("automatic cleanup is not opted in".into());
    }
    let target = values
        .get("--path")
        .map(|p| invoking.join(p))
        .unwrap_or_else(|| invoking.clone());
    let target =
        if operation == "maintain" || (operation == "status" && !values.contains_key("--path")) {
            None
        } else {
            Some(absolute(&target, operation == "status")?)
        };
    let success = match operation.as_str() {
        "finish" => "finished",
        "maintain" => "maintained",
        "status" => "observed",
        "import" => "imported",
        "migrate" => "migrated",
        "deploy-owner" => "owner-deployed",
        "use" | "check" | "bootstrap" => "used",
        _ => return Err("unknown lifecycle operation".into()),
    };
    if operation == "maintain" {
        if let Some(path) = values.get("--scope") {
            return scope::dispatch(
                &invoking,
                config_path,
                Path::new(path),
                values.get("--scope-sha256").copied(),
                consumer,
            );
        }
        return service::maintain(&invoking, config_path, "explicit", consumer);
    }
    let mut _use_guard = None;
    let result = start::with_report_for_consumer(
        &invoking,
        config_path,
        config,
        &bytes,
        operation,
        success,
        consumer,
        |r, report| {
            report["invoking_root"] = value!(invoking);
            let inputs = PolicyInputs::load(r, &invoking, config_path, &bytes)?
                .ok_or("automatic cleanup is not opted in")?;
            Ok((inputs.policy.coordinator_root.clone(), inputs))
        },
        |r, token, report, inputs| {
            if operation == "status" {
                inputs.report_source(report);
                return observe_status(
                    r,
                    &inputs,
                    target.as_deref().unwrap_or(&invoking),
                    report,
                    target.is_none(),
                );
            }
            let handoff = crate::verified_lifecycle::ordinary_admission(operation.as_str());
            let mut manager = Manager::from_inputs(
                r,
                inputs,
                token,
                target.as_deref().unwrap_or(&invoking),
                crate::verified_lifecycle::enrollment_access(operation),
                true,
                !handoff,
                false,
            )?;
            manager.restore_absent_policy(r)?;
            if operation == "migrate" {
                if !flags.contains("--adopt-cleanup-policy") {
                    manager.adopt_target_policy(r)?;
                }
            } else if !matches!(operation.as_str(), "maintain" | "import") {
                manager.adopt_live_policy(r)?;
            }
            let mut manager = if handoff {
                // Settle sealed predecessors before adding another consumer,
                // including at the previous role's membership limit. Recovery
                // failure preserves the durable ledger and its original error;
                // independent work still proceeds if its protection succeeds.
                let (manager, result) = admission_handoff(
                    manager,
                    |mut manager| {
                        let result = manager.reconcile_published_results();
                        (manager, result)
                    },
                    |mut manager, error| {
                        report["result_handoff_error"] = value!(error);
                        let result = (|| {
                            let path =
                                no_symlink_parents(&manager.record_directory, "ledger.json")?;
                            manager.ledger = decode(&fs::read(path).map_err(|e| e.to_string())?)?;
                            Ok(())
                        })();
                        (manager, result)
                    },
                    |manager| {
                        let result = manager.originals().protect_originals(&manager.ledger, |e| {
                            manager.policy_binding(e).map(|_| ())
                        });
                        (manager, result)
                    },
                );
                result?;
                manager
            } else {
                manager
            };
            manager.inputs.report_source(report);
            report["drain"] = value!([]);
            report["cleanup_failures"] = value!([]);
            report["producer_drains"] = value!([]);
            report["output_retention"] = Value::Null;
            match operation.as_str() {
                "deploy-owner" => manager.deploy_owner(
                    r,
                    &invoking,
                    values["--bootstrap-config"],
                    values["--stage-result"],
                    values["--stage-sha256"],
                    report,
                ),
                "import" => {
                    manager.enroll(
                    r,
                    target.as_ref().unwrap(),
                    if manager.inputs.policy.main_cache_only
                        && target.as_ref().unwrap() == &manager.inputs.policy.coordinator_root
                    {
                        "main-cache"
                    } else {
                        "import"
                    },
                    value!({"report_path":report["report_path"],"historical_birth":"not-claimed",
                        "custodian_agent":crate::AgentIdentity::from_report(report)?}),
                    )?;
                    manager.observe_attention(r, report, false)
                }
                "migrate" => {
                    let target = target.as_ref().unwrap();
                    manager.migrate(r, target, flags.contains("--adopt-cleanup-policy"), report)?;
                    if let Some(producer) = values.get("--partition-producer") {
                        manager.partition_producer(r, target, producer, report)?;
                    }
                    if let Some(plan) = values.get("--adopt-cache") {
                        manager.adopt_main_cache(r, target, plan, report)?;
                    }
                    if let Some(plan) = values.get("--adopt-fixtures") {
                        manager.adopt_fixture_bodies(r, target, plan, report)?;
                    }
                    manager.observe_attention(r, report, false)
                }
                "finish" => {
                    manager.finish(
                        r,
                        target.as_ref().unwrap(),
                        flags.contains("--dispose-evidence"),
                        flags.contains("--artifacts-only"),
                        values.get("--retained-commit").copied(),
                        token,
                        report,
                    )?;
                    manager.observe_attention(r, report, false)?;
                    report["maintenance_request"] = service::handoff(&manager.inputs, "finish");
                    Ok(())
                }
                "use" | "check" | "bootstrap" => {
                    let target = target.as_ref().unwrap();
                    if cache_start(
                        manager.ledger.current_entry(target).is_none(),
                        target == &manager.inputs.policy.coordinator_root,
                        manager.inputs.policy.main_cache_only,
                    ) {
                        manager.enroll(
                            r,
                            target,
                            "main-cache",
                            value!({"report_path":report["report_path"]}),
                        )?;
                    }
                    let (request, use_operation) = managed_request(
                        operation,
                        values.get("--bootstrap-config").copied(),
                        values.get("--operation").copied(),
                    )
                    .ok_or("invalid lifecycle command arguments")?;
                    let _scope = operation_scopes::enter(
                        &manager.directory,
                        &manager.inputs.anchor_policy.operation_scopes,
                        || r.checkout_identity(target),
                        use_operation,
                        token,
                    )?;
                    let collect = flags.contains("--collect");
                    let unit = values.get("--unit").copied();
                    let build = |r: &mut Runner, regs: &Registrations| {
                        managed_command(
                            &request,
                            || canonical_command(target, regs.config(), collect, unit),
                            |path| bootstrap_command(r, target, regs, path),
                            |name| registered_command(target, regs, name),
                        )
                    };
                    let i = match managed_entry(
                        &request,
                        manager.ledger.current_entry(target),
                        target == &manager.inputs.policy.coordinator_root,
                    )? {
                        Some(i) => i,
                        None => {
                            let command = build(r, &manager.inputs.registrations)?;
                            drop(manager);
                            let process = ManagedProcessOriginals::begin(report)?
                                .run(target, command, report)?;
                            // This main checkout has no cache enrollment, but
                            // its caller still consumes the agent's pending work.
                            let observer = Manager::open(
                                r,
                                &invoking,
                                config_path,
                                &bytes,
                                token,
                                target,
                                false,
                                true,
                            )?
                            .ok_or("cleanup policy disappeared during main check")?;
                            observer.observe_attention(r, report, false)?;
                            if !matches!(
                                process_outcome(process.failure.as_ref(), process.exit_code),
                                ProcessOutcome::Succeeded
                            ) {
                                report["managed_command_failed"] = value!(true);
                                return Err(format!(
                                    "check failed with exit {}",
                                    process.exit_code
                                ));
                            }
                            return Ok(());
                        }
                    };
                    let e = manager.ledger.entries[i].clone();
                    if !may_start_managed_use(&e.status) {
                        return Err("terminal worktree refuses new managed use".into());
                    }
                    if unsealed_birth(
                        e.enrollment["kind"] == "birth",
                        !e.enrollment["sealed_receipt"].is_null(),
                        !e.enrollment["recovered_receipt"].is_null(),
                    ) {
                        let lease = manager
                            .lease(&e, true)?
                            .ok_or("birth still has live registered consumers; preserve it")?;
                        manager.reconcile_birth(r, i, &lease)?;
                    }
                    let e = manager.ledger.entries[i].clone();
                    manager.originals().birth_ready(&e)?;
                    let head = r.oid(target, "HEAD")?;
                    manager.check_entry(r, &e, &head, None)?;
                    let host_config =
                        decode::<crate::Config>(&manager.inputs.config_bytes)?.host_config;
                    let target_snapshot = if crate::verified_lifecycle::same_registry_snapshot(
                        &head,
                        &manager.inputs.source_head,
                        &host_config,
                        manager.inputs.registrations.entry_path(),
                    ) {
                        None
                    } else {
                        Some(start::registrations(r, target, &head, &host_config)?)
                    };
                    let target_regs = target_snapshot.as_ref().map_or(
                        manager.inputs.registrations.as_ref(),
                        |(registrations, _)| registrations,
                    );
                    let mut command = build(r, target_regs)?;
                    let artifact_producer = producer::operation_producer(
                        &manager.inputs.anchor_policy.retained_producers,
                        use_operation,
                    )
                    .map(str::to_owned);
                    let originals = ManagedProcessOriginals::begin(report)?;
                    if e.ownership.is_some() {
                        _use_guard = Some(
                            manager
                                .lease(&e, false)?
                                .ok_or("enrollment lease is busy")?,
                        );
                        let published_attempt = manager.ledger.entries[i]
                            .cache_attempts
                            .iter()
                            .any(|a| a.generation == e.ownership.as_ref().unwrap().generation);
                        let owner = manager.ledger.entries[i].ownership.as_mut().unwrap();
                        if next_custody(owner.cache_pending, published_attempt) {
                            owner.generation = cache_adoption::custody_generation(owner.generation)
                                .ok_or("cache generation overflow")?;
                        }
                        owner.cache_pending = true;
                        let owner = owner.clone();
                        let intent = manager.originals().immutable(&format!("use-intent-{token}.json"), &value!({"schema":"chrono-worktree-managed-use-intent/v2","path":target,"attachment":e.attachment,"lease_path":owner.path,"lease_id":owner.id,"operation":use_operation,"report_path":report["report_path"],"managed_process_original":report["managed_process_original"]}))?;
                        report["managed_use_intent"] = value!(intent);
                    }
                    manager.ledger.entries[i].enrollment["idle_observation"] = Value::Null;
                    manager.ledger.entries[i].uses.push(token.into());
                    manager.save()?;
                    let coordinator = manager.inputs.policy.coordinator_root.clone();
                    let activation =
                        crate::maintenance_signal::RequestContext::new(target, &coordinator)?;
                    command.env.insert(
                        crate::maintenance_signal::CONTEXT_ENV.into(),
                        serde_json::to_string(&activation).map_err(|error| error.to_string())?,
                    );
                    manager.observe_attention(r, report, false)?;
                    let inputs = manager.into_inputs();
                    let mut artifact = artifact_producer
                        .as_deref()
                        .map(|producer| {
                            TemporaryHost::registered_allocate(
                                &coordinator,
                                config_path,
                                producer,
                                "run-",
                            )
                        })
                        .transpose()?;
                    if let Some(artifact) = &artifact {
                        let directory = artifact
                            .path()
                            .to_str()
                            .ok_or("artifact directory UTF8")?
                            .to_owned();
                        command
                            .env
                            .insert("CHRONO_ARTIFACT_DIRECTORY".into(), directory.clone());
                        command.env.insert("TMPDIR".into(), directory);
                        report["artifact_directory"] =
                            value!({"producer":artifact_producer,"path":artifact.path()});
                    }
                    let process = originals.run(target, command, report)?;
                    let outcome = complete_managed_use(
                        process.failure.as_ref(),
                        process.exit_code,
                        artifact.as_mut(),
                        |artifact, failed| match artifact.finish(failed) {
                            Ok(handoff) => {
                                report["artifact_directory"]["handoff"] = value!({"status":handoff["status"],"report_path":handoff["report_path"],"error":handoff["error"]});
                                Ok((
                                    handoff["status"].as_str().unwrap_or_default().to_owned(),
                                    handoff["error"].to_string(),
                                ))
                            }
                            Err(error) => {
                                report["artifact_directory"]["error"] = value!(error);
                                Err(error)
                            }
                        },
                    );
                    inputs.anchor_stable(r)?;
                    let mut manager = Manager::from_inputs(
                        r,
                        inputs,
                        token,
                        target,
                        EnrollmentAccess::Shared,
                        true,
                        true,
                        false,
                    )?;
                    manager.restore_absent_policy(r)?;
                    let receipt=manager.originals().immutable(&format!("use-{token}.json"),&value!({"schema":"chrono-worktree-managed-use-result/v1","path":target,"operation":use_operation,"report_path":report["report_path"],"process":report["managed_process"],"managed_process_original":report["managed_process_original"]}))?;
                    let (history, binding) = crate::verified_lifecycle::result_fields(0);
                    report[binding] = value!(receipt);
                    crate::recovery::bind_report_inputs(&coordinator, report)?;
                    let i = manager
                        .ledger
                        .current_entry(target)
                        .ok_or("managed enrollment disappeared")?;
                    let current = &manager.ledger.entries[i];
                    authorize_completion(
                        current.attachment == e.attachment,
                        current.enrollment["receipt"] == e.enrollment["receipt"],
                        &current.uses,
                        token,
                    )?;
                    crate::verified_lifecycle::record_recovery(
                        &mut manager,
                        value!(receipt),
                        |manager, receipt| {
                            let entry = &mut manager.ledger.entries[i];
                            let pending = entry
                                .enrollment
                                .as_object_mut()
                                .ok_or("enrollment object")?
                                .entry(history)
                                .or_insert(value!([]))
                                .as_array_mut()
                                .ok_or("completed use history")?;
                            attach_completion(pending, receipt, &mut entry.uses, token);
                            Ok::<_, String>(manager)
                        },
                        |manager| {
                            manager.save()?;
                            Ok(manager)
                        },
                        |manager| {
                            report["maintenance_request"] =
                                service::handoff(&manager.inputs, "use-completed");
                            Ok(manager)
                        },
                    )?;
                    match outcome {
                        ManagedUseOutcome::Succeeded => Ok(()),
                        ManagedUseOutcome::CommandFailed => {
                            report["managed_command_failed"] = value!(true);
                            Err(format!(
                                "registered managed command failed with exit {}: {:?}",
                                process.exit_code, process.failure
                            ))
                        }
                        ManagedUseOutcome::HandoffFailed(error) => Err(error),
                    }
                }
                _ => unreachable!(),
            }
        },
    );
    drop(_use_guard.take());
    // Release lifecycle leases before any network work. A failed refresh cannot
    // undo a completed handoff. The sync operation publishes its own receipt.
    let mut result = result;
    if let Some(report) = result.as_mut().ok().filter(|report| {
        sync_after(
            operation,
            flags.contains("--artifacts-only"),
            report["status"] == "finished",
        )
    }) {
        let root = report["lifecycle_coordinator_root"]
            .as_str()
            .unwrap_or_default();
        report["default_branch_sync"] =
            match crate::default_branch::run(&["--host-root".into(), root.into()]) {
                Ok(sync) if sync["default_branch_sync"].is_object() => {
                    sync["default_branch_sync"].clone()
                }
                Ok(sync) => value!({"status":"error","reason":sync["error"]}),
                Err(error) => value!({"status":"error","reason":error}),
            };
    }
    if let Ok(report) = &result {
        if matches!(
            operation.as_str(),
            "finish" | "use" | "check" | "bootstrap" | "import" | "migrate"
        ) {
            // The original result and its necessary sealing have returned before activation.
            let root = report["lifecycle_coordinator_root"].as_str().unwrap_or("");
            if !root.is_empty() {
                crate::maintenance_signal::announce_adopted(Path::new(root), "published-handoff");
            }
        }
    }
    result
}

/// Warnings are a projection of the already-persisted report, never new state.
#[cfg(not(verus_keep_ghost))]
// verus-boundary fb2a6aab7f331b250acd36ef0fd4cec2694a5f8cbd2ef77a45382da89cb11aa4 Project native JSON flags and supply the detail, summary and scope formatters to render_reminders.
pub fn attention_reminder(report: &Value) -> String {
    let status = &report["worktree_status"];
    render_reminders(
        status["worktrees"].as_array().map(Vec::as_slice),
        status["agent"]["status"] == "known",
        status["agent_observation_complete"] == true,
        String::new(),
        |row| {
            (
                row["agent_attention_required"] == true,
                row["attention_required"] == true,
            )
        },
        |mut text, row| {
            let detail: String = row["cleanup_progress"]["detail"]
                .as_str()
                .unwrap_or("")
                .chars()
                .take(512)
                .collect();
            text.push_str(&format!(
                "W_WORKTREE_ATTENTION: creator={} path={} branch={} work_state={} cleanup_state={} detail={} next_action={}; inspect chrono-worktree status and maintain unfinished work.\n",
                row["creator_agent"], row["path"], row["branch"], row["work_state"],
                row["cleanup_state"], value!(detail), row["next_action"]
            ));
            text
        },
        |mut text, total| {
            text.push_str(&format!("W_WORKTREE_ATTENTION: {total} pending objects; showing 64; inspect chrono-worktree status for all rows.\n"));
            text
        },
        |mut text| {
            text.push_str(&format!("W_WORKTREE_AGENT_SCOPE: agent={} unknown_creator_records={} unreadable_records={} namespace_error={}; observation is incomplete; unknown ownership is preserved.\n",
                status["agent"], status["unknown_creator_records"], status["unreadable_records"], status["namespace_error"]));
            text
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6d4996c33c37576231e754f83e2b38e7a67a767bdacb3d15ec23391554a37b26 Pass the exact action selected from the target registrations to action_command with the same root and config.
fn registered_command(
    root: &Path,
    registrations: &Registrations,
    operation: &str,
) -> Result<CommandSpec, String> {
    let selected = registered_action(registrations.projects(), operation)?;
    action_command(root, registrations.config(), selected)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ad24f62e338b2d064fc7d8c26e7d6e79c5f5a652a1a66996e3eb0562656e6431 Project the JSON arrays, action values and optional string names for lookup_action without filtering.
pub fn registered_action<'a>(doc: &'a Value, operation: &str) -> Result<&'a Value, &'static str> {
    lookup_action(
        doc["projects"].as_array().map(Vec::as_slice),
        doc["scripts"].as_array().map(Vec::as_slice),
        operation,
        |item| {
            Some(
                item["actions"]
                    .as_object()?
                    .values()
                    .map(|a| (a, a["operation"].as_str()))
                    .collect(),
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3505f05ece1d5b5a299325c3f8dbf819b7946424bfcbef5a6abef721ee74ed30 Project the JSON table, tool equality, program and serde argv for action_inputs. Pass its pair to program_command unchanged.
pub fn action_command(root: &Path, config: &Value, a: &Value) -> Result<CommandSpec, String> {
    let (program, argv) = action_inputs(
        config["tools"].as_array().map(Vec::as_slice),
        |tool| tool["id"] == a["tool"],
        |tool| tool["program"].as_str(),
        || serde_json::from_value(a["argv"].clone()).map_err(|e| e.to_string()),
    )?;
    program_command(root, config, program, argv)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e5f90fe6199f2b19062ac6bc40cd3b9970e1bb10be68609e66ac41b15bde19f5 Supply JSON lists, OS reads and map insertion to command_environment and command_variable. Resolve via the resulting PATH and validate the command with command_limits.
fn program_command(
    root: &Path,
    config: &Value,
    program: &str,
    argv: Vec<String>,
) -> Result<CommandSpec, String> {
    use crate::verified_lifecycle::{command_environment, command_limits, command_variable};
    let inherit = config["environment"]["inherit"].as_array();
    let values = config["environment"]["values"]
        .as_object()
        .map(|table| table.iter().collect::<Vec<_>>());
    let put = |mut env: BTreeMap<String, String>, key: &str, value| {
        env.insert(key.to_owned(), value);
        env
    };
    let environment = command_environment(
        BTreeMap::new(),
        inherit.map(Vec::len),
        values.as_ref().map(Vec::len),
        |env, i| {
            command_variable(
                env,
                inherit.unwrap()[i].as_str(),
                false,
                |key| match std::env::var(key) {
                    Ok(value) => Ok(Some(value)),
                    Err(std::env::VarError::NotPresent) => Ok(None),
                    Err(e) => Err(e.to_string()),
                },
                put,
            )
        },
        |env, i| {
            let (key, value) = values.as_ref().unwrap()[i];
            command_variable(
                env,
                Some(key.as_str()),
                true,
                |_| Ok(value.as_str().map(str::to_owned)),
                put,
            )
        },
    )?;
    let program = crate::process::resolve_program(
        root,
        program,
        environment.get("PATH").map(String::as_str),
    )?;
    let (path, timeout_seconds, output_limit_bytes) = command_limits(
        program.to_str(),
        config["protocol"]["timeout_seconds"].as_u64(),
        config["protocol"]["stdout_limit_bytes"].as_u64(),
    )?;
    let command = CommandSpec {
        program: path.into(),
        args: argv,
        env: environment,
        timeout_seconds,
        output_limit_bytes,
    };
    crate::process::validate_command(&command)?;
    Ok(command)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f952591f68aed3565a193277319f6962d4bad5fb7e17bd8030f32d287d78d128 Supply native paths, JSON fields, registrations and fixed Git reads to bootstrap_location, bootstrap_entry, bootstrap_script and bootstrap_bytes.
fn bootstrap_policy(
    r: &mut Runner,
    root: &Path,
    registrations: &Registrations,
    path: &str,
) -> Result<Value, String> {
    bootstrap_location(relative_path(path), path.as_bytes())?;
    let head = r.oid(root, "HEAD")?;
    let bytes = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
    bootstrap_bytes(
        &bytes,
        r.blob(root, &head, path),
        "bootstrap configuration differs from commit",
    )?;
    let policy = json(&bytes)?;
    let script = bootstrap_entry(
        policy["schema"].as_str(),
        !policy["participation"].is_null(),
        policy["entrypoint"]["script"].as_str(),
    )?;
    let reports = r.config.report_directory.clone();
    bootstrap_script(
        relative_path(script),
        path,
        script,
        &head,
        |file| start::registered_policy(registrations, file, &reports),
        |oid, file| {
            let source = fs::read(no_symlink_parents(root, file)?).map_err(|e| e.to_string())?;
            bootstrap_bytes(
                &source,
                r.blob(root, oid, file),
                "bootstrap entrypoint differs from commit",
            )
        },
    )?;
    Ok(policy)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3f54c8d1015354e857b6e36798d4f47c945f2fd7df2a58877b111b264f83da70 Pass bootstrap_argv to action_command and inject its UTF-8 host root.
pub fn bootstrap_command(
    r: &mut Runner,
    root: &Path,
    registrations: &Registrations,
    path: &str,
) -> Result<CommandSpec, String> {
    let policy = bootstrap_policy(r, root, registrations, path)?;
    let script = policy["entrypoint"]["script"]
        .as_str()
        .ok_or("bootstrap entrypoint script")?;
    let host = root.to_str().ok_or("bootstrap root UTF-8")?;
    let action =
        value!({"tool":policy["entrypoint"]["tool"],"argv":bootstrap_argv(script,host,path)});
    let mut command = action_command(root, registrations.config(), &action)?;
    command
        .env
        .insert("CHRONO_WORKTREE_BOOTSTRAP".into(), host.into());
    Ok(command)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary feb0dd334ce000799e96d0b5c269d2d0e229da811abada1d96bc789bc40138dd Supply the registered program and check_arguments to program_command, project the participation reply for participating_check and set the native checkout root on the accepted command.
pub fn canonical_command(
    root: &Path,
    config: &Value,
    collect: bool,
    unit: Option<&str>,
) -> Result<CommandSpec, String> {
    let program = config["runner"]["path"]
        .as_str()
        .ok_or("canonical runner path")?;
    let built = program_command(root, config, program, check_arguments(collect, unit));
    let mut command = participating_check(built, |cmd| {
        Ok(crate::prepared::participation(root, config, cmd)?
            .map(|action| (action.operation, action.argv)))
    })?;
    command.env.insert(
        "CHRONO_WORKTREE_CHECK".into(),
        root.to_str().ok_or("check root UTF-8")?.into(),
    );
    Ok(command)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod operation_scopes;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod standalone_expiry;
