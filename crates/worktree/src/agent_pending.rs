//! Advisory view over Git registrations carrying version-one attribution records.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

#[verifier::prophetic]
pub open spec fn scanned<S,E,F:Fn(S,usize)->Result<S,E>>(initial:S,visit:F,states:Seq<S>,end:usize) -> bool {
    states.len()==end && states[0]==initial &&
    forall|j:usize| 1<=j<end ==> #[trigger] visit.ensures((states[j-1],j),Ok(states[j as int]))
}

/// Inventory slot zero is the main checkout. A budget error ends the scan,
/// while a row-level problem is recorded in the state passed to the next row.
pub fn scan_linked<S,E,F:Fn(S,usize)->Result<S,E>>(initial:S,count:usize,visit:F) -> (out:Result<(),E>)
    requires forall|s:S,j:usize| 1<=j<count ==> visit.requires((s,j)),
    ensures match out {
        Ok(())=>count==0 || exists|states:Seq<S>| #[trigger] scanned(initial,visit,states,count),
        Err(e)=>exists|states:Seq<S>,j:usize| 1<=j<count &&
            #[trigger] scanned(initial,visit,states,j) && visit.ensures((states[j-1],j),Err(e)),
    },
{
    if count==0 {return Ok(());}
    let mut i=1usize;
    let mut state=initial;
    let ghost mut states=seq![initial];
    while i<count
        invariant 1<=i<=count,scanned(initial,visit,states,i),state==states[i-1],
            forall|s:S,j:usize| 1<=j<count ==> visit.requires((s,j)),
        decreases count-i,
    {
        let next=visit(state,i)?;
        proof {
            let prev=states;
            states=states.push(next);
            assert forall|j:usize| 1<=j<=i implies #[trigger] visit.ensures((states[j-1],j),Ok(states[j as int])) by {
                if j<i {assert(visit.ensures((prev[j-1],j),Ok(prev[j as int])));}
            }
        }
        state=next;
        i+=1;
    }
    Ok(())
}

fn stable_head<E,F>(expected:Option<&str>,actual:&str,branch:F) -> (ok:Result<bool,E>)
    where F:FnOnce()->Result<bool,E>,
    requires branch.requires(()),
    ensures if expected.is_some() && expected->Some_0@==actual@ {branch.ensures((),ok)}
        else {ok==Ok::<bool,E>(false)},
{ if matches!(expected,Some(head) if head==actual) {branch()} else {Ok(false)} }

fn observation_reason(released:bool,attached:bool,marker:bool) -> (reason:&'static str)
    ensures reason==if released {"matching_stale_head"} else if !attached {"detached_head"}
        else if !marker {"no_stale_marker"} else {"stale_head_mismatch"},
{
    if released {"matching_stale_head"} else if !attached {"detached_head"}
    else if !marker {"no_stale_marker"} else {"stale_head_mismatch"}
}

fn inventory<T,E,G,P>(git:G, parse:P, empty:E) -> (out:Result<Vec<T>,E>)
    where G:FnOnce([&'static str;4],bool)->Result<String,E>, P:FnOnce(String)->Result<Vec<T>,E>,
    requires git.requires((["worktree","list","--porcelain","-z"],false)),
        forall|text:String| parse.requires((text,)),
    ensures ({
        let call=(["worktree","list","--porcelain","-z"],false);
        (out.is_err() && git.ensures(call,Err(out->Err_0))) ||
            (exists|text:String| #[trigger] git.ensures(call,Ok(text)) &&
                ((out.is_err() && parse.ensures((text,),Err(out->Err_0))) ||
                 (exists|rows:Vec<T>| #[trigger] parse.ensures((text,),Ok(rows)) &&
                    out==if rows.len()==0 { Err(empty) } else { Ok(rows) })))
    }),
{
    let text=git(["worktree","list","--porcelain","-z"],false)?;
    assert(git.ensures((["worktree","list","--porcelain","-z"],false),Ok(text)));
    let rows=parse(text)?;
    assert(parse.ensures((text,),Ok(rows)));
    if rows.len()==0 { Err(empty) } else { Ok(rows) }
}

fn row_problem(known:bool,unavailable:Option<String>) -> (reason:Option<String>)
    ensures if known {reason==unavailable} else {reason.is_some() && reason->Some_0@=="creator_unknown"@},
{ if known {unavailable} else {Some("creator_unknown".to_string())} }

pub open spec fn plain_byte(c:u8) -> bool {
    48<=c<=57 || 65<=c<=90 || 97<=c<=122 || c==95 || c==64 || c==37 || c==43 ||
        c==61 || c==58 || c==44 || c==46 || c==47 || c==45
}

pub fn plain_word(bytes:&[u8]) -> (plain:bool)
    ensures plain==(bytes@.len()>0 && forall|i:int| 0<=i<bytes@.len() ==> plain_byte(bytes@[i])),
{
    if bytes.len()==0 {return false;}
    let mut i=0usize;
    while i<bytes.len()
        invariant 0<bytes.len(),i<=bytes.len(),forall|j:int| 0<=j<i ==> plain_byte(bytes@[j]),
        decreases bytes.len()-i,
    {
        let b=bytes[i];
        if !((b'0'<=b && b<=b'9') || (b'A'<=b && b<=b'Z') || (b'a'<=b && b<=b'z') ||
            b==b'_' || b==b'@' || b==b'%' || b==b'+' || b==b'=' || b==b':' ||
            b==b',' || b==b'.' || b==b'/' || b==b'-') {
            assert(!plain_byte(bytes@[i as int]));
            return false;
        }
        i+=1;
    }
    true
}

fn hint_token<'a>(path:Option<&'a str>,name:Option<&'a str>) -> (out:Option<(bool,&'a str)>)
    ensures out==match path {Some(rest)=>Some((true,rest)),None=>match name {
        Some(rest)=>Some((false,rest)),None=>None}},
{ match path {Some(rest)=>Some((true,rest)),None=>match name {Some(rest)=>Some((false,rest)),None=>None}} }

/// The native adapter only escapes embedded single quotes.
fn quote_word<F:FnOnce()->String>(value:&str, escape:F) -> (out:String)
    requires escape.requires(()),
    ensures if value.spec_bytes().len()>0 && forall|i:int| 0<=i<value.spec_bytes().len()
        ==> plain_byte(value.spec_bytes()[i]) {out@==value@} else {
        exists|s:String| #[trigger] escape.ensures((),s) && out@=="'"@+s@+"'"@
    },
{
    if plain_word(value.as_bytes()) {return value.to_string();}
    let escaped=escape();
    assert(escape.ensures((),escaped));
    let mut result="'".to_string();
    result.push_str(escaped.as_str());
    result.push_str("'");
    result
}

/// Each segment follows an original opening brace. Never scan a substitution.
fn append_segment<F:FnOnce(bool)->String>(mut text:String, token:&str,
    path:Option<&str>, name:Option<&str>, render:F) -> (out:String)
    requires forall|b:bool| render.requires((b,)),
    ensures match path {
        Some(rest)=>exists|s:String| #[trigger] render.ensures((true,),s) && out@==text@+s@+rest@,
        None=>match name {
            Some(rest)=>exists|s:String| #[trigger] render.ensures((false,),s) && out@==text@+s@+rest@,
            None=>out@==text@+"{"@+token@,
        }
    },
{
    if let Some((use_path,rest))=hint_token(path,name) {
        let replacement=render(use_path);
        assert(render.ensures((use_path,),replacement));
        text.push_str(replacement.as_str());
        text.push_str(rest);
    } else {
        text.push_str("{");
        text.push_str(token);
    }
    text
}

spec fn hint_line(hint:Option<&str>) -> Seq<char> {
    match hint {Some(h)=>"  "@+h@+"\n"@,None=>Seq::empty()}
}

fn append_hint(mut text:String,hint:Option<&str>) -> (out:String)
    ensures out@==text@+hint_line(hint),
{
    if let Some(h)=hint {
        text.push_str("  ");
        text.push_str(h);
        text.push_str("\n");
    }
    text
}

spec fn tree_lines(rows:Seq<(String,Option<String>)>) -> Seq<char>
    decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let (row,hint)=rows.last();
        tree_lines(rows.drop_last())+"WORKTREE_AGENT_TREE "@+row@+"\n"@+
            match hint {Some(h)=>"  "@+h@+"\n"@,None=>Seq::empty()}
    }
}

fn pending_output<F:Fn(usize)->(String,Option<String>)>(
    header:String,count:usize,complete:bool,incomplete:Option<&str>,general:Option<&str>,render:F,
) -> (out:String)
    requires forall|j:usize| j<count ==> render.requires((j,)),
    ensures exists|rows:Seq<(String,Option<String>)>| rows.len()==count &&
        (forall|j:usize| j<count ==> #[trigger] render.ensures((j,),rows[j as int])) &&
        out@==header@+#[trigger] tree_lines(rows)+
            (if !complete {hint_line(incomplete)} else {Seq::empty()})+
            (if !complete || count>0 {hint_line(general)} else {Seq::empty()}),
{
    let mut text=header;
    let mut i=0usize;
    let ghost mut rows=Seq::<(String,Option<String>)>::empty();
    while i<count
        invariant i<=count,rows.len()==i,text@==header@+tree_lines(rows),
            forall|j:usize| j<count ==> render.requires((j,)),
            forall|j:usize| j<i ==> #[trigger] render.ensures((j,),rows[j as int]),
        decreases count-i,
    {
        let (row,hint)=render(i);
        assert(render.ensures((i,),(row,hint)));
        text.push_str("WORKTREE_AGENT_TREE ");
        text.push_str(row.as_str());
        text.push_str("\n");
        if let Some(h)=hint {text=append_hint(text,Some(h.as_str()));}
        proof {
            let next=rows.push((row,hint));
            assert(next.drop_last() =~= rows);
            rows=next;
        }
        i+=1;
    }
    let (show,partial)=summary_hints(complete,count);
    if partial {text=append_hint(text,incomplete);}
    if show {text=append_hint(text,general);}
    text
}

fn identified_scan<T,E,F>(identity:Option<T>,scan:F) -> (out:Result<(),E>)
    where F:FnOnce(T)->Result<(),E>,
    requires identity.is_some() ==> scan.requires((identity->Some_0,)),
    ensures match identity {Some(id)=>scan.ensures((id,),out),None=>out.is_ok()},
{ match identity {Some(id)=>scan(id),None=>Ok(())} }


fn open_registration<T,E,F>(directory:bool,resolve:F,missing:E,foreign:E) -> (out:Result<T,E>)
    where F:FnOnce()->Result<(T,bool),E>,
    requires directory ==> resolve.requires(()),
    ensures if !directory {out==Err::<T,E>(missing)} else {
        (out.is_err() && resolve.ensures((),Err(out->Err_0))) ||
        (out.is_ok() && resolve.ensures((),Ok((out->Ok_0,true)))) ||
        (out==Err::<T,E>(foreign) && exists|t:T| #[trigger] resolve.ensures((),Ok((t,false))))
    },
{
    if !directory {return Err(missing);}
    let (target,local)=resolve()?;
    if !local {
        assert(resolve.ensures((),Ok((target,false))));
        return Err(foreign);
    }
    Ok(target)
}

fn pointer_target<T,P,A,E,F>(target:Option<T>,parent:Option<P>,resolve:F,invalid:E,missing:E) -> (out:Result<A,E>)
    where F:FnOnce(P,T)->Result<A,E>,
    requires forall|a:P,b:T| resolve.requires((a,b)),
    ensures match target {
        None=>out==Err::<A,E>(invalid),
        Some(path)=>match parent {None=>out==Err::<A,E>(missing),Some(root)=>resolve.ensures((root,path),out)},
    },
{
    match target {
        None=>Err(invalid),
        Some(path)=>match parent {None=>Err(missing),Some(root)=>resolve(root,path)},
    }
}

pub fn registration_stable<E,T,B>(stamp:bool,target:T,backlink:B) -> (out:Result<bool,E>)
    where T:FnOnce()->Result<bool,E>,B:FnOnce()->Result<bool,E>,
    requires stamp ==> target.requires(()),backlink.requires(()),
    ensures if !stamp {out==Ok::<bool,E>(false)} else {
        (out.is_err() && target.ensures((),Err(out->Err_0))) ||
        (out==Ok::<bool,E>(false) && target.ensures((),Ok(false))) ||
        (target.ensures((),Ok(true)) && backlink.ensures((),out))},
{ Ok(stamp && target()? && backlink()?) }

#[verifier::prophetic]
pub open spec fn step_passed<E,F:FnOnce()->Result<(),E>>(step:F) -> bool {
    exists|r:Result<(),E>| #[trigger] step.ensures((),r) && r.is_ok()
}

pub fn publish_state<E,W,V,B,R,C>(write:W,verify:V,branch:B,rename:R,cleanup:C) -> (out:Result<(),E>)
    where W:FnOnce()->Result<(),E>,V:FnOnce()->Result<(),E>,B:FnOnce()->Result<(),E>,
        R:FnOnce()->Result<(),E>,C:FnOnce(),
    requires write.requires(()),verify.requires(()),branch.requires(()),rename.requires(()),cleanup.requires(()),
    ensures match out {
        Ok(())=>step_passed(write) && step_passed(verify) &&
            step_passed(branch) && step_passed(rename),
        Err(e)=>cleanup.ensures((),()) && (write.ensures((),Err(e)) ||
            (step_passed(write) && (verify.ensures((),Err(e)) ||
             (step_passed(verify) && (branch.ensures((),Err(e)) ||
              (step_passed(branch) && rename.ensures((),Err(e)))))))),
    },
{
    let r=write();
    assert(write.ensures((),r));
    if let Err(e)=r {cleanup();return Err(e);}
    assert(step_passed(write));
    let r=verify();
    assert(verify.ensures((),r));
    if let Err(e)=r {cleanup();return Err(e);}
    assert(step_passed(verify));
    let r=branch();
    assert(branch.ensures((),r));
    if let Err(e)=r {cleanup();return Err(e);}
    assert(step_passed(branch));
    let r=rename();
    assert(rename.ensures((),r));
    if let Err(e)=r {cleanup();return Err(e);}
    assert(step_passed(rename));
    Ok(())
}

fn nullable_agent(null:bool,text:Option<&str>) -> (valid:bool)
    ensures valid==(null || (text.is_some() && exists|i:int| separated_fields(
        text->Some_0.spec_bytes(),i,58,IdentityField::Scope,IdentityField::Token))),
{ null || match text {Some(id)=>valid_id(id.as_bytes()),None=>false} }

fn agent_state(fields:usize,creator:bool,version:Option<u64>,registration:bool) -> (ok:bool)
    ensures ok==(fields==4 && creator && version==Some(1u64) && registration),
{ fields==4 && creator && version==Some(1) && registration }

fn allocation_record(null:bool,fields:Option<usize>,agent:bool,branch:bool) -> (ok:bool)
    ensures ok==(null || (fields==Some(2usize) && agent && branch)),
{ null || (fields==Some(2) && agent && branch) }

fn validate_record<F:FnOnce()->Option<bool>>(header:bool, allocation:F)
    -> (out:Result<(), &'static str>)
    requires header ==> allocation.requires(()),
    ensures if !header {out == Err::<(),&str>("malformed_agent_state")} else {
        (allocation.ensures((),None) && out == Err::<(),&str>("malformed_agent_state")) ||
        (allocation.ensures((),Some(false)) && out == Err::<(),&str>("malformed_agent_allocation")) ||
        (allocation.ensures((),Some(true)) && out.is_ok())
    },
{
    if !header {return Err("malformed_agent_state");}
    match allocation() {
        None => Err("malformed_agent_state"),
        Some(false) => Err("malformed_agent_allocation"),
        Some(true) => Ok(()),
    }
}

fn branch_matches(actual:&str,expected:&str) -> (same:bool)
    ensures same==(actual@==expected@),
{ actual==expected }


/// An invalid first identity still owns the result. A fallback cannot erase it.
fn first_identity<T,F>(selected:Option<T>,candidate:F) -> (out:Option<T>)
    where F:FnOnce()->Option<T>,
    requires selected.is_none() ==> candidate.requires(()),
    ensures if selected.is_some() {out==selected} else {candidate.ensures((),out)},
{ match selected {Some(t)=>Some(t),None=>candidate()} }

fn select_identity<T,F:FnOnce()->Option<T>>(selected:Option<T>,name:&str,candidate:F)
    -> (out:Result<Option<T>,&'static str>)
    requires selected.is_none() ==> candidate.requires(()),
    ensures if !valid_field(IdentityField::Environment,name.spec_bytes()) {
        out==Err::<Option<T>,&str>("invalid identity environment name")
    } else if selected.is_some() {out==Ok::<Option<T>,&str>(selected)}
    else {out.is_ok() && candidate.ensures((),out->Ok_0)},
{
    if !identity_field(IdentityField::Environment,name.as_bytes()) {
        return Err("invalid identity environment name");
    }
    Ok(first_identity(selected,candidate))
}

fn marker_entry<'a,F:FnOnce(&'a str)->Option<&'a str>>(
    pair:Option<(&'a str,&'a str)>,branch:F,
) -> (out:Result<(&'a str,&'a str),&'static str>)
    requires forall|n:&'a str| branch.requires((n,)),
    ensures match pair {
        None=>out==Err::<(&str,&str),&str>("invalid_stale_marker"),
        Some((n,v))=>match out {
            Ok((b,value))=>value==v && branch.ensures((n,),Some(b)),
            Err(e)=>e=="invalid_stale_marker" && branch.ensures((n,),None),
        }
    },
{
    let Some((n,v))=pair else {return Err("invalid_stale_marker");};
    let Some(b)=branch(n) else {return Err("invalid_stale_marker");};
    Ok((b,v))
}

pub enum PendingOption { Root, Key, TreeHint, Incomplete, Hint, Identity, Invalid }

pub fn pending_option(flag:&str,root:bool,key:bool,valid:bool,tree:bool,incomplete:bool,hint:bool)
    -> (out:PendingOption)
    ensures (out is Root)==(flag@=="--host-root"@ && !root),
        (out is Key)==(flag@=="--stale-key"@ && !key && valid),
        (out is TreeHint)==(flag@=="--tree-hint"@ && !tree),
        (out is Incomplete)==(flag@=="--incomplete-hint"@ && !incomplete),
        (out is Hint)==(flag@=="--hint"@ && !hint),
        (out is Identity)==(flag@=="--identity-env"@),
{
    if flag=="--host-root" && !root {PendingOption::Root}
    else if flag=="--stale-key" && !key && valid {PendingOption::Key}
    else if flag=="--tree-hint" && !tree {PendingOption::TreeHint}
    else if flag=="--incomplete-hint" && !incomplete {PendingOption::Incomplete}
    else if flag=="--hint" && !hint {PendingOption::Hint}
    else if flag=="--identity-env" {PendingOption::Identity}
    else {PendingOption::Invalid}
}

struct Options<'a> {
    root:Option<&'a str>,key:Option<&'a str>,identities:Vec<&'a str>,
    tree:Option<&'a str>,incomplete:Option<&'a str>,hint:Option<&'a str>,
}

fn set_option<'a>(mut args:Options<'a>,flag:&str,value:&'a str,valid:bool)
    -> (out:Option<Options<'a>>)
    ensures ({
        let root=flag@=="--host-root"@ && args.root.is_none();
        let key=flag@=="--stale-key"@ && args.key.is_none() && valid;
        let tree=flag@=="--tree-hint"@ && args.tree.is_none();
        let partial=flag@=="--incomplete-hint"@ && args.incomplete.is_none();
        let general=flag@=="--hint"@ && args.hint.is_none();
        let identity=flag@=="--identity-env"@;
        match out {
            None=>!(root || key || tree || partial || general || identity),
            Some(o)=>(root || key || tree || partial || general || identity) &&
                o.root==(if root {Some(value)} else {args.root}) &&
                o.key==(if key {Some(value)} else {args.key}) &&
                o.tree==(if tree {Some(value)} else {args.tree}) &&
                o.incomplete==(if partial {Some(value)} else {args.incomplete}) &&
                o.hint==(if general {Some(value)} else {args.hint}) &&
                o.identities@==(if identity {args.identities@.push(value)} else {args.identities@}),
        }
    }),
{
    match pending_option(flag,args.root.is_some(),args.key.is_some(),valid,
        args.tree.is_some(),args.incomplete.is_some(),args.hint.is_some()) {
        PendingOption::Root=>args.root=Some(value),
        PendingOption::Key=>args.key=Some(value),
        PendingOption::TreeHint=>args.tree=Some(value),
        PendingOption::Incomplete=>args.incomplete=Some(value),
        PendingOption::Hint=>args.hint=Some(value),
        PendingOption::Identity=>args.identities.push(value),
        PendingOption::Invalid=>return None,
    }
    Some(args)
}

fn scan_budget<T>(remaining:Option<T>) -> (out:Result<T,&'static str>)
    ensures match remaining {Some(d)=>out==Ok::<T,&str>(d),None=>out==Err::<T,&str>("agent_state_budget_exhausted")},
{ match remaining {Some(d)=>Ok(d),None=>Err("agent_state_budget_exhausted")} }

pub enum Observation { Failed, Missing, Stderr, Incomplete, Decode }

pub fn git_observation(failed:bool,allow_missing:bool,code:Option<i32>,joined:bool,stdout:bool,stderr:bool)
    -> (out:Observation)
    ensures out==if failed {Observation::Failed}
        else if allow_missing && code==Some(1i32) {Observation::Missing}
        else if code!=Some(0i32) {Observation::Stderr}
        else if !joined || !stdout || !stderr {Observation::Incomplete}
        else {Observation::Decode},
{
    if failed {Observation::Failed}
    else if allow_missing && code==Some(1) {Observation::Missing}
    else if code!=Some(0) {Observation::Stderr}
    else if !joined || !stdout || !stderr {Observation::Incomplete}
    else {Observation::Decode}
}

fn bounded_text<T,E,F>(regular:bool,limit:u64,read:F,wrong:E,large:E) -> (out:Result<T,E>)
    where F:FnOnce()->Result<(T,u64),E>,
    requires regular ==> read.requires(()),
    ensures if !regular {out==Err::<T,E>(wrong)} else {
        (out.is_err() && read.ensures((),Err(out->Err_0))) ||
        exists|value:T,size:u64| #[trigger] read.ensures((),Ok((value,size))) &&
            out==if size<=limit {Ok(value)} else {Err(large)}
    },
{
    if !regular {return Err(wrong);}
    let (value,size)=read()?;
    assert(read.ensures((),Ok((value,size))));
    if size>limit {Err(large)} else {Ok(value)}
}

fn optional_record<T,E>(opened:Result<T,(bool,E)>) -> (out:Result<Option<T>,E>)
    ensures out==match opened {Ok(file)=>Ok(Some(file)),Err((true,_))=>Ok(None),Err((false,e))=>Err(e)},
{ match opened {Ok(file)=>Ok(Some(file)),Err((true,_))=>Ok(None),Err((false,e))=>Err(e)} }

pub enum AgentInput<'a> { Unconfigured, InvalidName, Read(&'a str) }
pub fn agent_input(name: Option<&str>) -> (action: AgentInput<'_>)
    ensures match name {
        None => action is Unconfigured,
        Some(s) => if s.spec_bytes().len() <= 128 && valid_field(IdentityField::Environment, s.spec_bytes()) {
            action == AgentInput::Read(s)
        } else { action is InvalidName },
    },
{
    match name {
        None => AgentInput::Unconfigured,
        Some(s) if agent_environment(s.as_bytes()) => AgentInput::Read(s),
        Some(_) => AgentInput::InvalidName,
    }
}

pub(crate) enum AgentContext<'a> {
    Unconfigured,
    InvalidName,
    Unavailable(&'a str),
    Known(&'a str, String),
}

pub open spec fn admissible_id(id:Seq<u8>) -> bool {
    1 <= id.len() <= 256 && forall|i:int| 0 <= i < id.len() ==> !control_at(id,i)
}

pub(crate) fn observe_agent<'a,F:FnOnce(&'a str)->Option<String>>(name:Option<&'a str>,read:F)
    -> (out:AgentContext<'a>)
    requires forall|s:&'a str| name == Some(s) ==> read.requires((s,)),
    ensures match name {
        None => out is Unconfigured,
        Some(s) => if s.spec_bytes().len() > 128 || !valid_field(IdentityField::Environment,s.spec_bytes()) {
            out is InvalidName
        } else { match out {
            AgentContext::Known(key,id) => key == s && read.ensures((s,),Some(id))
                && exists|text:&str| text@ == id@ && admissible_id(#[trigger] text.spec_bytes()),
            AgentContext::Unavailable(key) => key == s && (read.ensures((s,),None) ||
                exists|id:String| #[trigger] read.ensures((s,),Some(id)) &&
                    exists|text:&str| text@ == id@ && !admissible_id(#[trigger] text.spec_bytes())),
            _ => false,
        }},
    },
{
    match agent_input(name) {
        AgentInput::Unconfigured => AgentContext::Unconfigured,
        AgentInput::InvalidName => AgentContext::InvalidName,
        AgentInput::Read(key) => match read(key) {
            Some(id) => {
                assert(read.ensures((key,),Some(id)));
                let text = id.as_str();
                assert(text@ == id@);
                if agent_identifier(text.as_bytes()) {AgentContext::Known(key,id)}
                else {AgentContext::Unavailable(key)}
            },
            None => AgentContext::Unavailable(key),
        },
    }
}

/// Only a known report may introduce a recorded agent, and malformed known
/// identities must fail rather than being silently demoted to unknown.
pub fn reported_agent<T, E, F: FnOnce() -> Result<(T, bool), E>>(
    status: Option<&str>, decode: F, invalid: E) -> (out: Result<Option<T>, E>)
    requires (match status { Some(s) => s@ == "known"@, None => false }) ==> decode.requires(()),
    ensures
        match status {
            Some(s) if s@ == "known"@ => match out {
                Ok(Some(agent)) => decode.ensures((), Ok((agent, true))),
                Ok(None) => false,
                Err(e) => decode.ensures((), Err(e)) || (e == invalid &&
                    exists|agent:T| #[trigger] decode.ensures((), Ok((agent, false)))),
            },
            _ => out == Ok(None),
        },
{
    match status {
        Some(s) if s == "known" => match decode() {
            Err(e) => Err(e),
            Ok((agent, true)) => Ok(Some(agent)),
            Ok((agent, false)) => {
                assert(decode.ensures((), Ok((agent, false))));
                Err(invalid)
            },
        },
        _ => Ok(None),
    }
}

pub fn agent_environment(name: &[u8]) -> (ok: bool)
    ensures ok == (name.len() <= 128 && valid_field(IdentityField::Environment, name@)),
{
    name.len() <= 128 && identity_field(IdentityField::Environment, name)
}

/// On UTF-8 strings the control code points are C0, DEL and C1 (C2 80..9F).
pub open spec fn control_at(id: Seq<u8>, i: int) -> bool {
    id[i] <= 31 || id[i] == 127 || (i > 0 && id[i-1] == 194 && 128 <= id[i] <= 159)
}

pub fn agent_identifier(id: &[u8]) -> (ok: bool)
    ensures ok == admissible_id(id@),
{
    if id.len() == 0 || id.len() > 256 { return false; }
    let mut i = 0;
    while i < id.len()
        invariant i <= id.len(), 1 <= id.len() <= 256,
            forall|j:int| 0 <= j < i ==> !control_at(id@,j),
        decreases id.len() - i,
    {
        let b = id[i];
        if b < 32 || b == 127 || (i != 0 && id[i-1] == 194 && b >= 128 && b < 160) {
            assert(control_at(id@, i as int));
            return false;
        }
        i += 1;
    }
    true
}

pub fn agent_record(id: &[u8], name: &[u8]) -> (ok: bool)
    ensures ok == (1 <= id.len() <= 256 && (forall|i:int| 0 <= i < id.len() ==> !control_at(id@,i))
        && name.len() <= 128 && valid_field(IdentityField::Environment, name@)),
{
    agent_identifier(id) && agent_environment(name)
}

pub open spec fn recorded_agent_valid(agent: Option<(&str, &str)>) -> Option<bool> {
    match agent {
        None => None,
        Some((id, environment)) => Some(admissible_id(id.spec_bytes())
            && environment.spec_bytes().len() <= 128
            && valid_field(IdentityField::Environment, environment.spec_bytes())),
    }
}

pub fn validate_recorded_agent(agent: Option<(&str, &str)>) -> (valid: Option<bool>)
    ensures valid == recorded_agent_valid(agent),
{
    match agent {
        None => None,
        Some((id, environment)) => Some(agent_record(id.as_bytes(), environment.as_bytes())),
    }
}

pub enum IdentityField { Environment, Scope, Token }

pub open spec fn allowed_byte(kind: IdentityField, first: bool, b: u8) -> bool {
    let lower = 97 <= b <= 122;
    let alphanumeric = lower || 65 <= b <= 90 || 48 <= b <= 57;
    match kind {
        IdentityField::Environment => alphanumeric || b == 95,
        IdentityField::Scope => lower || (!first && (48 <= b <= 57 || b == 45)),
        IdentityField::Token => alphanumeric || (!first && (b == 45 || b == 46 || b == 95)),
    }
}

fn accepts_byte(kind: &IdentityField, first: bool, b: u8) -> (accepted: bool)
    ensures accepted == allowed_byte(*kind, first, b),
{
    let lower = b'a' <= b && b <= b'z';
    let digit = b'0' <= b && b <= b'9';
    let alphanumeric = lower || (b'A' <= b && b <= b'Z') || digit;
    match kind {
        IdentityField::Environment => alphanumeric || b == b'_',
        IdentityField::Scope => lower || (!first && (digit || b == b'-')),
        IdentityField::Token => alphanumeric || (!first && (b == b'_' || b == b'.' || b == b'-')),
    }
}

pub open spec fn valid_field(kind: IdentityField, bytes: Seq<u8>) -> bool {
    bytes.len() > 0
        && (kind is Scope ==> bytes.len() <= 32)
        && (kind is Token ==> bytes.len() <= 160)
        && forall|i: int| 0 <= i < bytes.len() ==> allowed_byte(kind, i == 0, bytes[i])
}

pub fn identity_field(kind: IdentityField, bytes: &[u8]) -> (valid: bool)
    ensures valid == valid_field(kind, bytes@),
{
    if bytes.is_empty() || (matches!(kind, IdentityField::Scope) && bytes.len() > 32)
        || (matches!(kind, IdentityField::Token) && bytes.len() > 160) {
        return false;
    }
    let mut i = 0;
    while i < bytes.len()
        invariant
            0 <= i <= bytes.len(), bytes.len() > 0,
            kind is Scope ==> bytes.len() <= 32,
            kind is Token ==> bytes.len() <= 160,
            forall|j: int| 0 <= j < i ==> allowed_byte(kind, j == 0, bytes@[j]),
        decreases bytes.len() - i,
    {
        if !accepts_byte(&kind, i == 0, bytes[i]) { return false; }
        i += 1;
    }
    true
}

pub open spec fn separated_fields(input: Seq<u8>, at: int, separator: u8,
    first: IdentityField, second: IdentityField) -> bool {
    0 <= at < input.len() && input[at] == separator
        && (forall|j: int| 0 <= j < at ==> input[j] != separator)
        && valid_field(first, input.subrange(0, at))
        && valid_field(second, input.subrange(at + 1, input.len() as int))
}

fn parse_fields(bytes: &[u8], separator: u8, first: IdentityField,
    second: IdentityField, optional: bool) -> (valid: bool)
    ensures valid == ((optional && valid_field(first, bytes@)
        && forall|i: int| 0 <= i < bytes.len() ==> bytes@[i] != separator)
        || exists|i: int| separated_fields(bytes@, i, separator, first, second)),
{
    let mut i = 0;
    while i < bytes.len()
        invariant
            0 <= i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> bytes@[j] != separator,
        decreases bytes.len() - i,
    {
        if bytes[i] == separator {
            proof {
                assert forall|j: int| separated_fields(bytes@, j, separator, first, second)
                    implies j == i by {
                    if j > i { assert(bytes@[i as int] != separator); }
                }
            }
            let (left, tail) = bytes.split_at(i);
            let (_, right) = tail.split_at(1);
            assert(right@ =~= bytes@.subrange(i as int + 1, bytes.len() as int));
            let ok = identity_field(first, left) && identity_field(second, right);
            assert(ok == separated_fields(bytes@, i as int, separator, first, second));
            return ok;
        }
        i += 1;
    }
    optional && identity_field(first, bytes)
}

pub fn valid_id(bytes: &[u8]) -> (valid: bool)
    ensures valid == (exists|i: int|
        separated_fields(bytes@, i, 58, IdentityField::Scope, IdentityField::Token)),
{
    parse_fields(bytes, b':', IdentityField::Scope, IdentityField::Token, false)
}

pub fn valid_selector(bytes: &[u8]) -> (valid: bool)
    ensures valid == ((valid_field(IdentityField::Environment, bytes@)
        && forall|i: int| 0 <= i < bytes.len() ==> bytes@[i] != 61)
        || exists|i: int| separated_fields(bytes@, i, 61, IdentityField::Environment, IdentityField::Scope)),
{
    parse_fields(bytes, b'=', IdentityField::Environment, IdentityField::Scope, true)
}

/// Only a stable, attached HEAD can be released by its own marker.
pub fn host_released(stable: bool, branch: &str, head: &str, marker: &str) -> (released: bool)
    ensures released <==> stable && branch@ != ""@ && head@ != ""@ && head@ == marker@,
{
    stable && branch != "" && head != "" && head == marker
}

pub fn current_allocation(current: &str, claimant: &str, branch: &str, recorded: &str) -> (matches: bool)
    ensures matches <==> current@ != ""@ && current@ == claimant@
        && branch@ != ""@ && branch@ == recorded@,
{
    current != "" && current == claimant && branch != "" && branch == recorded
}

pub fn complete_pending_view(identified: bool, unknown: usize) -> (complete: bool)
    ensures complete <==> identified && unknown == 0,
{
    identified && unknown == 0
}

/// Detached HEAD has an empty branch and cannot retain a named allocation.
pub fn clear_changed_allocation(present: bool, branch: &str, recorded: &str) -> (clear: bool)
    ensures clear == (present && (branch@ == ""@ || branch@ != recorded@)),
{
    present && (branch == "" || branch != recorded)
}

/// A failed observation cannot establish release of a matching registration.
pub fn include_pending(matches: usize, observed: bool, released: bool) -> (include: bool)
    ensures
        include == (matches > 0 && !(observed && released)),
        matches > 0 && !observed ==> include,
        observed && released ==> !include,
{
    matches > 0 && !(observed && released)
}

/// Summary hints follow the completeness of the same filtered observation.
pub fn summary_hints(complete: bool, pending: usize) -> (flags: (bool, bool))
    ensures flags.0 == (!complete || pending > 0), flags.1 == !complete,
{
    (!complete || pending > 0, !complete)
}

/// Explicit selectors may supply attribution only when no policy selectors are active.
pub fn accept_identity_options(policy_present: bool) -> (accept: bool)
    ensures accept <==> !policy_present,
{
    !policy_present
}
/// Only the birth of an unrecorded registration can supply a historical creator.
pub fn assign_creator(created: bool, existing: bool, identified: bool) -> (assign: bool)
    ensures assign == (created && !existing && identified),
{
    created && !existing && identified
}

pub fn replace_allocation(identified: bool, matching_branch: bool) -> (replace: bool)
    ensures replace == (identified || !matching_branch),
{
    identified || !matching_branch
}

fn update_record<S,C:FnOnce(S)->S,A:FnOnce(S)->S>(
    prior:S, created:bool, existing:bool, identified:bool, matching:bool, creator:C, allocation:A,
) -> (out:S)
    requires created && !existing && identified ==> creator.requires((prior,)),
        forall|s:S| (identified || !matching) ==> allocation.requires((s,)),
    ensures if created && !existing && identified {
        exists|s:S| #[trigger] creator.ensures((prior,),s) && allocation.ensures((s,),out)
    } else if identified || !matching { allocation.ensures((prior,),out) } else {out == prior},
{
    let mut state = prior;
    if assign_creator(created,existing,identified) {
        state = creator(state);
        assert(creator.ensures((prior,),state));
    }
    if replace_allocation(identified,matching) {allocation(state)} else {state}
}

}

#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use native::{read_at, stamp};
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{record_allocation, run, shell_word};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{CliOutput, verified_attention as policy, verified_lifecycle::replay_entries};
    use rustix::fs::{AtFlags, Mode, OFlags, openat, renameat, unlinkat};
    use serde_json::{Value, json};
    use std::{
        collections::BTreeMap,
        fs::{self, File},
        io::{Read, Write},
        os::unix::{fs::MetadataExt, net::UnixStream, process::CommandExt},
        path::{Path, PathBuf},
        process::{Command, Stdio},
        sync::atomic::{AtomicUsize, Ordering},
        time::{Duration, Instant},
    };

    type Error = Box<dyn std::error::Error>;
    const RECORD: &str = "agent-state.json";
    const LIMIT: u64 = 16384;

    struct Request<'a> {
        root: &'a Path,
        key: &'a str,
        identity: Result<String, String>,
        hint: Option<&'a str>,
        tree_hint: Option<&'a str>,
        incomplete_hint: Option<&'a str>,
    }

    // verus-boundary b5e8f1d591de4aca80b446852ab65ccaebcb3167c7dca88c792a482a52a69072 Supply ordered native environment selectors to replay_entries and select_identity, validating observed bytes with valid_id.
    fn caller(variables: &[impl AsRef<str>]) -> Result<Result<String, String>, Error> {
        let selected = replay_entries(None, variables.len(), |selected, i| {
            let choice = variables[i].as_ref();
            let (name, scope) = choice
                .split_once('=')
                .map_or((choice, None), |(n, s)| (n, Some(s)));
            super::select_identity(selected, name, || {
                std::env::var_os(name).map(|raw| {
                    let id = raw.into_string().ok().map(|value| match scope {
                        Some(n) => format!("{n}:{value}"),
                        None => value,
                    });
                    id.filter(|id| super::valid_id(id.as_bytes()))
                        .ok_or_else(|| format!("malformed:{name}"))
                })
            })
        })?;
        Ok(selected.unwrap_or_else(|| Err("identity_absent".into())))
    }

    impl<'a> Request<'a> {
        // verus-boundary 30fa497df70d081637064c3e152f6791b9f393b87392ae2400e18ef9831b5516 Use replay_entries, valid_stale_key and set_option on the native argument pairs before resolving required paths and caller identity.
        fn parse(args: &'a [String]) -> Result<Self, Error> {
            let empty = super::Options {
                root: None,
                key: None,
                identities: Vec::new(),
                tree: None,
                incomplete: None,
                hint: None,
            };
            let options = replay_entries(empty, args.chunks(2).len(), |options, i| {
                let flag = &args[2 * i];
                let value = args
                    .get(2 * i + 1)
                    .ok_or("missing agent-pending option value")?;
                let valid =
                    flag == "--stale-key" && crate::allocation::valid_stale_key(value.as_bytes());
                super::set_option(options, flag, value, valid)
                    .ok_or_else(|| format!("invalid agent-pending option {flag}"))
            })?;
            Ok(Self {
                root: Path::new(options.root.ok_or("missing --host-root")?),
                key: options.key.ok_or("missing --stale-key")?,
                identity: caller(&options.identities)?,
                hint: options.hint,
                tree_hint: options.tree,
                incomplete_hint: options.incomplete,
            })
        }
    }

    struct Scan {
        deadline: Instant,
    }

    impl Scan {
        // verus-boundary ca8b6575373a21aafeeedd568050dfefdaf8effd3b2c9f8024797ed2a672b0a8 Use scan_budget on the monotonic deadline observation.
        fn remaining(&self) -> Result<Duration, Error> {
            Ok(super::scan_budget(
                self.deadline.checked_duration_since(Instant::now()),
            )?)
        }

        // verus-boundary e3d2d2754d71ad59ba2020af906b64d315414c86a6c87239ee56c63af2fd71ea Apply git_observation to the bounded child_io capture and decode native bytes only on a complete successful Git read.
        fn git(&self, root: &Path, args: &[&str], allow_missing: bool) -> Result<String, Error> {
            let remaining = self.remaining()?;
            let (lineage, carrier) = UnixStream::pair()?;
            let mut cmd = Command::new("git");
            cmd.arg("--no-replace-objects")
                .args(args)
                .current_dir(root)
                .env_clear()
                .env("PATH", std::env::var_os("PATH").ok_or("missing PATH")?)
                .env("GIT_OPTIONAL_LOCKS", "0")
                .env("LC_ALL", "C")
                .process_group(0)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            use std::os::fd::AsFd;
            crate::process_fds::forward_command(&mut cmd, &[carrier.as_fd()])?;
            let child = cmd.spawn()?;
            drop(cmd);
            drop(carrier);
            let out = crate::child_io::capture(
                child,
                lineage,
                &[],
                remaining,
                [8 << 20, 65536],
                [None, None],
            )?;
            self.remaining()?;
            use super::Observation;
            match super::git_observation(
                out.failure.is_some(),
                allow_missing,
                out.status.code(),
                out.joined,
                out.stdout.complete,
                out.stderr.complete,
            ) {
                Observation::Failed => Err(out.failure.unwrap().into()),
                Observation::Missing => Ok(String::new()),
                Observation::Stderr => Err(String::from_utf8_lossy(&out.stderr.bytes)
                    .trim()
                    .to_owned()
                    .into()),
                Observation::Incomplete => Err("incomplete_git_observation".into()),
                Observation::Decode => Ok(String::from_utf8(out.stdout.bytes)?),
            }
        }
    }

    // verus-boundary 5832d16c80d640b448092eaa8bef8b78b455293f2336f24bff77e765c6dd2c80 Apply bounded_text to native file type and byte count, reading at most one byte beyond the size limit.
    fn regular(file: File) -> Result<String, Error> {
        super::bounded_text(
            file.metadata()?.is_file(),
            LIMIT,
            || {
                let mut buf = String::new();
                file.take(LIMIT + 1).read_to_string(&mut buf)?;
                let size = buf.len() as u64;
                Ok((buf, size))
            },
            "expected_regular_file".into(),
            "agent_state_too_large".into(),
        )
    }

    // verus-boundary 77f13b77ffd71c76466b105995a1aa947d152efb196ca8d824ac41db81205f78 Use optional_record to distinguish missing entries from open errors on a no-follow directory descriptor.
    pub fn read_at(dir: &File, name: &str) -> Result<Option<String>, Error> {
        let flags = OFlags::RDONLY | OFlags::NONBLOCK | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let opened =
            openat(dir, name, flags, Mode::empty()).map_err(|e| (e == rustix::io::Errno::NOENT, e));
        super::optional_record(opened)?
            .map(|fd| regular(File::from(fd)))
            .transpose()
    }

    struct Registration {
        dir: File,
        admin: PathBuf,
        pointer: PathBuf,
        stamp: [u64; 2],
    }

    // verus-boundary 1bd2c40f3347e2e552acd822e36246294cb3389f6473dd9a726f7f4bb339e431 Project the device and inode of the native metadata into the registration identity.
    pub fn stamp(meta: &fs::Metadata) -> [u64; 2] {
        [meta.dev(), meta.ino()]
    }

    impl Registration {
        // verus-boundary 3f7b2d4a4aee1610830c693260e2c1743c923e0e1a05722bb1160d9a5517bec1 Use open_registration to bind the native checkout and admin path to its common directory before locking and verifying.
        fn open(path: &Path, common: &Path) -> Result<Self, Error> {
            let pointer = path.join(".git");
            let admin = super::open_registration(
                fs::symlink_metadata(path)?.is_dir(),
                || -> Result<_, Error> {
                    let admin = Self::target(&pointer)?;
                    let local = admin.parent() == Some(common.join("worktrees").as_path());
                    Ok((admin, local))
                },
                "missing_or_linked_tree".into(),
                "repository_identity".into(),
            )?;
            let dir = File::open(&admin)?;
            dir.try_lock()?;
            let stamp = stamp(&dir.metadata()?);
            let r = Self {
                dir,
                admin,
                pointer,
                stamp,
            };
            r.verify()?;
            Ok(r)
        }

        // verus-boundary f31f187c44351f482f7239248415ce652b71bd6e22e1f22dd7d4fd904db89ffb Pass the no-follow Git pointer prefix and native parent to pointer_target before canonicalization.
        fn target(pointer: &Path) -> Result<PathBuf, Error> {
            use std::os::unix::fs::OpenOptionsExt;
            let file = File::options()
                .read(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .open(pointer)?;
            let text = regular(file)?;
            super::pointer_target(
                text.trim_end_matches('\n').strip_prefix("gitdir: "),
                pointer.parent(),
                |parent, target| Ok(parent.join(target).canonicalize()?),
                "git_pointer_identity".into(),
                "invalid git pointer".into(),
            )
        }

        // verus-boundary cfd027bfed43bfc715333faa4571509d9ead3e2fd637cd205b95ea3d07cd0c2e Use registration_stable to order stamp, forward pointer and backlink verification on the locked directory.
        fn verify(&self) -> Result<(), Error> {
            let backlink = read_at(&self.dir, "gitdir")?.ok_or("git_backlink")?;
            if !super::registration_stable(
                stamp(&fs::metadata(&self.admin)?) == self.stamp,
                || Ok::<_, Error>(Self::target(&self.pointer)? == self.admin),
                || {
                    Ok(self
                        .admin
                        .join(backlink.trim_end_matches('\n'))
                        .canonicalize()?
                        == self.pointer)
                },
            )? {
                return Err("registration_changed".into());
            }
            Ok(())
        }

        // verus-boundary df51639138132320da125a2fa5503d0aa650e27ca437c8104674b12fbebc2380 Bind native write and sync, registration recheck, branch recheck, atomic rename and temporary cleanup to publish_state.
        fn publish(
            &self,
            state: &Value,
            verify_branch: impl FnOnce() -> Result<(), Error>,
        ) -> Result<(), Error> {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let name = format!(
                ".agent-state-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            );
            let mut file = File::from(openat(
                &self.dir,
                name.as_str(),
                OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC,
                Mode::RUSR | Mode::WUSR,
            )?);
            super::publish_state(
                || {
                    serde_json::to_writer(&mut file, state)?;
                    file.write_all(b"\n")?;
                    file.sync_all()?;
                    Ok(())
                },
                || self.verify(),
                verify_branch,
                || {
                    renameat(&self.dir, name.as_str(), &self.dir, RECORD)?;
                    Ok(())
                },
                || {
                    let _ = unlinkat(&self.dir, name.as_str(), AtFlags::empty());
                },
            )
        }
    }

    // verus-boundary 86276b436aadcad344c1fb964a6d695811db56c6df2ff304d4d5845506a2c61d Apply nullable_agent to the native JSON type and optional string before accepting the identity.
    fn valid_nullable_id(value: &Value) -> bool {
        super::nullable_agent(value.is_null(), value.as_str())
    }

    // verus-boundary f1d4f79d8acbffa85d8e4574de9079eded7021b1664507ea52a41c28c0743f43 Check native JSON fields and the registration stamp with validate_record, agent_state and allocation_record.
    fn record(raw: &str, stamp: [u64; 2]) -> Result<Value, Error> {
        let state: Value = serde_json::from_str(raw)?;
        let fields = state.as_object().ok_or("malformed_agent_state")?;
        let header = super::agent_state(
            fields.len(),
            fields.get("creator").is_some_and(valid_nullable_id),
            state["version"].as_u64(),
            state["registration"] == json!(stamp),
        );
        super::validate_record(header, || {
            let allocation = fields.get("allocation")?;
            Some(super::allocation_record(
                allocation.is_null(),
                allocation.as_object().map(|o| o.len()),
                allocation.get("agent").is_some_and(valid_nullable_id),
                allocation["branch"]
                    .as_str()
                    .is_some_and(|b| b.starts_with("refs/heads/")),
            ))
        })?;
        Ok(state)
    }

    // verus-boundary 2e37229a453453408cf2a803f6d44b7266e4709755973f35ec45a34f04248c36 Check the branch before reading attribution, apply update_record, and recheck the branch in publish_state.
    pub(crate) fn record_allocation(
        path: &Path,
        common: &Path,
        branch: &str,
        created: bool,
        identity_vars: &[String],
    ) -> Result<Value, Error> {
        let scan = Scan {
            deadline: Instant::now() + Duration::from_secs(4),
        };
        let registration = Registration::open(path, common)?;
        let check = || -> Result<(), Error> {
            if !super::branch_matches(
                scan.git(path, &["symbolic-ref", "--quiet", "HEAD"], true)?
                    .trim_end(),
                branch,
            ) {
                return Err("allocation_branch_changed".into());
            }
            Ok(())
        };
        check()?;
        let identity = caller(identity_vars)?;
        let id = identity.as_ref().ok();
        let prior = read_at(&registration.dir, RECORD)?;
        let state = match prior.as_deref() {
            Some(raw) => record(raw, registration.stamp)?,
            None => {
                json!({"version":1,"registration":registration.stamp,"creator":null,"allocation":null})
            }
        };
        let matches = state["allocation"]["branch"].as_str() == Some(branch);
        let state = super::update_record(
            state,
            created,
            prior.is_some(),
            id.is_some(),
            matches,
            |mut state| {
                state["creator"] = json!(id);
                state
            },
            |mut state| {
                state["allocation"] = json!({"agent":id,"branch":branch});
                state
            },
        );
        registration.publish(&state, check)?;
        Ok(json!({"recorded":true,"identity_reason":identity.err()}))
    }

    // verus-boundary c7b66a8cb64d463e72aff3103b5f2f1fb922df28fcce93aa80f994245b5ad081 Use inventory, replay_entries and marker_entry on native Git replies, then scan_linked and include_pending on observed registrations.
    fn scan(
        req: &Request<'_>,
        agent: &str,
        pending: &mut Vec<Value>,
        unknown: &mut Vec<Value>,
    ) -> Result<(), Error> {
        let scan = Scan {
            deadline: Instant::now() + Duration::from_secs(4),
        };
        let root = req.root.canonicalize()?;
        let rows = super::inventory(
            |args, missing| scan.git(&root, &args, missing),
            |text| Ok(crate::start::parse_inventory(&text)?),
            Error::from("empty_worktree_inventory"),
        )?;
        let common = PathBuf::from(
            scan.git(
                &root,
                &["rev-parse", "--path-format=absolute", "--git-common-dir"],
                false,
            )?
            .trim_end_matches('\n'),
        )
        .canonicalize()?;
        let key = req.key.to_ascii_lowercase();
        let raw = scan.git(
            &root,
            &[
                "config",
                "--local",
                "--null",
                "--get-regexp",
                &format!("^branch\\..*\\.{key}$"),
            ],
            true,
        )?;
        let suffix = format!(".{key}");
        let entries = raw.split_terminator('\0');
        let count = entries.clone().count();
        let (_, markers) = replay_entries(
            (entries, BTreeMap::new()),
            count,
            |(mut entries, mut markers), _| {
                let entry = entries.next().expect("counted marker");
                let (branch, value) = super::marker_entry(entry.split_once('\n'), |name| {
                    name.strip_prefix("branch.")?.strip_suffix(&suffix)
                })?;
                markers.insert(format!("refs/heads/{branch}"), value.trim().to_owned());
                Ok::<_, Error>((entries, markers))
            },
        )?;
        super::scan_linked((pending, unknown), rows.len(), |(pending, unknown), i| {
            let row = &rows[i];
            scan.remaining()?;
            let path = Path::new(&row["worktree"]);
            let branch = row.get("branch").map(String::as_str);
            let result = (|| -> Result<(), Error> {
                let registration = Registration::open(path, &common)?;
                let raw = read_at(&registration.dir, RECORD)?.ok_or("creator_unknown")?;
                let mut state = record(&raw, registration.stamp)?;
                let verify_branch = || -> Result<(), Error> {
                    let actual = scan.git(path, &["symbolic-ref", "--quiet", "HEAD"], true)?;
                    if !super::branch_matches(actual.trim_end(), branch.unwrap_or("")) {
                        return Err("native_state_changed".into());
                    }
                    Ok(())
                };
                verify_branch()?;
                let allocation = &state["allocation"];
                if super::clear_changed_allocation(
                    !allocation.is_null(),
                    branch.unwrap_or(""),
                    allocation["branch"].as_str().unwrap_or(""),
                ) {
                    state["allocation"] = Value::Null;
                    registration.publish(&state, verify_branch)?;
                }
                let allocation = &state["allocation"];
                let creator = state["creator"].as_str().unwrap_or("");
                let mut matched = Vec::new();
                if policy::pending_for_agent(creator, agent, true) {
                    matched.push("creator");
                }
                if super::current_allocation(
                    agent,
                    allocation["agent"].as_str().unwrap_or(""),
                    branch.unwrap_or(""),
                    allocation["branch"].as_str().unwrap_or(""),
                ) {
                    matched.push("allocation");
                }
                let mut view = json!({"path":path,"branch":branch,"creator":state["creator"],"allocation":allocation,"metadata":"known","matched_by":matched});
                let observed = (|| -> Result<bool, Error> {
                    let head =
                        scan.git(path, &["rev-parse", "--verify", "HEAD^{commit}"], false)?;
                    let head = head.trim_end();
                    if !super::stable_head(row.get("HEAD").map(String::as_str), head, || {
                        Ok::<_, Error>(super::branch_matches(
                            scan.git(path, &["symbolic-ref", "--quiet", "HEAD"], true)?
                                .trim_end(),
                            branch.unwrap_or(""),
                        ))
                    })? {
                        return Err("native_state_changed".into());
                    }
                    registration.verify()?;
                    let marker = branch
                        .and_then(|b| markers.get(b))
                        .map(String::as_str)
                        .unwrap_or("");
                    let released = super::host_released(true, branch.unwrap_or(""), head, marker);
                    view["head"] = json!(head);
                    view["status"] = json!(if released { "released" } else { "pending" });
                    view["reason"] = json!(super::observation_reason(
                        released,
                        branch.is_some(),
                        !marker.is_empty()
                    ));
                    Ok(released)
                })();
                let unavailable = observed.as_ref().err().map(ToString::to_string);
                if let Some(reason) = &unavailable {
                    view["status"] = json!("unavailable");
                    view["reason"] = json!(reason);
                }
                if super::include_pending(
                    matched.len(),
                    observed.is_ok(),
                    observed.unwrap_or(false),
                ) {
                    pending.push(view);
                }
                if let Some(reason) = super::row_problem(!creator.is_empty(), unavailable) {
                    return Err(reason.into());
                }
                Ok(())
            })();
            if let Err(e) = result {
                unknown.push(json!({"path":path,"branch":branch,"reason":e.to_string()}));
            }
            Ok::<_, Error>((pending, unknown))
        })
    }

    // verus-boundary 1ea7e081234042be625576a39b188d58e74aee75700eac9e8c762ae16a0d07db Let quote_word select plain text or wrap the result of the native POSIX single-quote replacement.
    pub(crate) fn shell_word(value: &str) -> String {
        super::quote_word(value, || value.replace('\'', "'\"'\"'"))
    }

    // verus-boundary fd7b0954917a7f49f6f263b3a1d22502ed50d97bd76248c92c8044bbd2463afa Supply split template segments and path observations to replay_entries and append_segment without expanding replacements.
    fn tree_hint(template: &str, path: &str) -> String {
        let name = Path::new(path)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        let mut parts = template.split('{');
        let prefix = parts.next().unwrap_or_default().to_owned();
        let count = parts.clone().count();
        let (_, output) = replay_entries((parts, prefix), count, |(mut parts, output), _| {
            let token = parts.next().expect("counted segment");
            let text = super::append_segment(
                output,
                token,
                token.strip_prefix("path}"),
                token.strip_prefix("name}"),
                |use_path| shell_word(if use_path { path } else { name }),
            );
            Ok::<_, std::convert::Infallible>((parts, text))
        })
        .unwrap();
        output
    }

    // verus-boundary a78015b7dc49d3de4af5c3a4dfca7d4f81514376c1fa115e57d6eec9a11d1f43 Apply identified_scan and complete_pending_view, then supply JSON rows and optional tree hints to pending_output.
    pub(crate) fn run(args: &[String]) -> CliOutput {
        let req = match Request::parse(args) {
            Ok(req) => req,
            Err(e) => {
                return CliOutput {
                    exit_code: 2,
                    stdout: String::new(),
                    stderr: format!("E_WORKTREE: {e}\n"),
                };
            }
        };
        let mut pending = Vec::new();
        let mut unknown = Vec::new();
        if let Err(e) = super::identified_scan(req.identity.as_ref().ok(), |id| {
            scan(&req, id, &mut pending, &mut unknown)
        }) {
            unknown.push(json!({"reason":e.to_string()}));
        }
        let complete = super::complete_pending_view(req.identity.is_ok(), unknown.len());
        let mut result = json!({"event":"worktree_agent_pending","agent":req.identity.as_ref().ok(),"identity_reason":req.identity.as_ref().err(),"complete":complete,"pending":pending.len(),"unknown":unknown});
        let stderr = super::pending_output(
            format!("WORKTREE_AGENT_PENDING {result}\n"),
            pending.len(),
            complete,
            req.incomplete_hint,
            req.hint,
            |i| {
                let row = &pending[i];
                let hint = req
                    .tree_hint
                    .zip(row["path"].as_str())
                    .map(|(template, path)| tree_hint(template, path));
                (row.to_string(), hint)
            },
        );
        result["pending"] = json!(pending);
        CliOutput {
            exit_code: 0,
            stdout: format!("{result}\n"),
            stderr,
        }
    }
}
