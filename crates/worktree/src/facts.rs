//! Git object and checkout observations consumed by lifecycle operations.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

#[verifier::prophetic]
spec fn covered<S,R:Fn(S,usize,usize)->Result<S,String>>(initial:S,state:S,end:usize,read:R) -> bool
    decreases end,
{
    if end==0 {state==initial} else {
        exists|previous:S,first:usize| first<end &&
            #[trigger] read.ensures((previous,first,end),Ok(state)) && covered(initial,previous,first,read)
    }
}

/// Every successful batch consumes a nonempty consecutive range. On failure
/// only the completed prefix precedes the failing range.
fn read_batches<S,F,R>(initial:S, count:usize, limit:usize, sizes:F, read:R)
    -> (out:Result<S,String>)
    where F:Fn(usize,usize)->(usize,usize), R:Fn(S,usize,usize)->Result<S,String>,
    requires forall|first:usize,i:usize| sizes.requires((first,i)),
        forall|s:S,first:usize,end:usize| first<end<=count ==> read.requires((s,first,end)),
    ensures match out {
        Ok(state)=>covered(initial,state,count,read),
        Err(e)=>exists|s:S,first:usize,end:usize| first<end<=count &&
            covered(initial,s,first,read) && #[trigger] read.ensures((s,first,end),Err(e)),
    },
{
    let mut first=0usize;
    let mut state=initial;
    while first<count
        invariant first<=count, covered(initial,state,first,read),
            forall|base:usize,i:usize| sizes.requires((base,i)),
            forall|s:S,a:usize,b:usize| a<b<=count ==> read.requires((s,a,b)),
        decreases count-first,
    {
        let n=packed_count(count-first,limit,|i:usize| sizes(first,i));
        let end=if n<2 { first+1 } else { first+n };
        let next=read(state,first,end)?;
        assert(covered(initial,next,end,read));
        state=next;
        first=end;
    }
    Ok(state)
}


pub(crate) fn complete_inventory(bytes:&[u8]) -> (complete:bool)
    ensures complete==(bytes.len()==0 || bytes@[bytes.len()-1]==0),
{
    bytes.len()==0 || bytes[bytes.len()-1]==0
}

fn inventory_text<'a,F>(raw:&'a [u8], decode:F) -> (out:Result<&'a str,String>)
    where F:FnOnce(&'a [u8])->Result<&'a str,String>,
    requires decode.requires((raw,)),
    ensures if raw.len()==0 || raw@[raw.len()-1]==0 { decode.ensures((raw,),out) }
        else { out.is_err() && out->Err_0@=="incomplete Git inventory"@ },
{
    if !complete_inventory(raw) { return Err("incomplete Git inventory".to_string()); }
    decode(raw)
}

pub(crate) open spec fn delimiter(bytes:Seq<u8>, pair:bool, at:int) -> bool {
    at < bytes.len() && bytes[at]==0 && (!pair || (at+1 < bytes.len() && bytes[at+1]==0))
}

pub(crate) open spec fn segment(bytes:Seq<u8>, pair:bool, start:usize, end:usize, next:usize) -> bool {
    start <= end <= bytes.len() &&
    (forall|k:int| start<=k<end ==> !#[trigger] delimiter(bytes,pair,k)) &&
    (if end==bytes.len() { next==end } else {
        delimiter(bytes,pair,end as int) && next==end+if pair {2int} else {1int}
    })
}

fn next_segment(bytes:&[u8], pair:bool, start:usize) -> (out:(usize,usize))
    requires start<bytes.len(),
    ensures segment(bytes@,pair,start,out.0,out.1), start<out.1<=bytes.len(),
{
    let mut i=start;
    while i<bytes.len()
        invariant start<=i<=bytes.len(),
            forall|k:int| start<=k<i ==> !#[trigger] delimiter(bytes@,pair,k),
        decreases bytes.len()-i,
    {
        if bytes[i]==0 {
            if !pair { return (i,i+1); }
            if i+1<bytes.len() && bytes[i+1]==0 { return (i,i+2); }
        }
        i+=1;
    }
    (i,i)
}

#[verifier::prophetic]
pub(crate) open spec fn consumed<S,E,F:Fn(S,usize,usize)->Result<S,E>>(bytes:Seq<u8>,pair:bool,skip:bool,
    initial:S, visit:F, trace:Seq<(usize,usize,S)>) -> bool
{
    trace.len()>0 && trace[0]==(0usize,0usize,initial) &&
    forall|i:int| 0<=i<trace.len()-1 ==> {
        let previous = trace[i];
        let row = #[trigger] trace[i+1];
        previous.0<row.0 && segment(bytes,pair,previous.0,row.1,row.0) &&
        (if skip && previous.0==row.1 { row.2==previous.2 }
         else { visit.ensures((previous.2,previous.0,row.1),Ok(row.2)) })
    }
}

/// Visit every row through the first error, without materializing a second inventory.
pub(crate) fn walk_nul<S,E,F:Fn(S,usize,usize)->Result<S,E>>(
    bytes:&[u8], pair:bool, skip:bool, initial:S, visit:F,
) -> (out:Result<S,E>)
    requires forall|s:S,a:usize,b:usize| a<=b<=bytes.len() ==> visit.requires((s,a,b)),
    ensures match out {
        Ok(s)=>exists|trace:Seq<(usize,usize,S)>|
            #[trigger] consumed(bytes@,pair,skip,initial,visit,trace) &&
            trace.last().0==bytes.len() && trace.last().2==s,
        Err(e)=>exists|trace:Seq<(usize,usize,S)>,b:usize,n:usize|
            #[trigger] consumed(bytes@,pair,skip,initial,visit,trace) &&
            #[trigger] segment(bytes@,pair,trace.last().0,b,n) &&
            (!skip || trace.last().0!=b) && visit.ensures((trace.last().2,trace.last().0,b),Err(e)),
    },
{
    let mut pos=0;
    let ghost mut trace=seq![(0usize,0usize,initial)];
    let mut state=initial;
    while pos<bytes.len()
        invariant pos<=bytes.len(), consumed(bytes@,pair,skip,initial,visit,trace),
            trace.last().0==pos, trace.last().2==state,
            forall|s:S,a:usize,b:usize| a<=b<=bytes.len() ==> visit.requires((s,a,b)),
        decreases bytes.len()-pos,
    {
        let (end,next)=next_segment(bytes,pair,pos);
        let updated=if skip && pos==end { state } else { visit(state,pos,end)? };
        proof {
            trace=trace.push((next,end,updated));
            assert(consumed(bytes@,pair,skip,initial,visit,trace));
        }
        state=updated;
        pos=next;
    }
    Ok(state)
}

fn mark_change<S,F:FnOnce(S)->S>(changes:S, changed:bool, insert:F) -> (out:S)
    requires changed ==> insert.requires((changes,)),
    ensures if changed { insert.ensures((changes,),out) } else { out==changes },
{
    if changed { insert(changes) } else { changes }
}

fn literal_component(part:&str) -> (ok:bool)
    ensures ok==(part@.len()!=0 && part@!="."@ && part@!=".."@),
{ !part.is_empty() && part!="." && part!=".." }

fn exclude_directory<'a,R:FnOnce(&'a str)->bool,C:FnOnce(&'a str)->bool>(
    directory:Option<&'a str>, relative:R, components:C) -> (ok:bool)
    requires forall|s:&'a str| relative.requires((s,)) && components.requires((s,)),
    ensures match directory {
        None=>!ok,
        Some(s)=>if ok { relative.ensures((s,),true) && components.ensures((s,),true) }
            else { relative.ensures((s,),false) ||
                (relative.ensures((s,),true) && components.ensures((s,),false)) },
    },
{
    let Some(path)=directory else {return false;};
    relative(path) && components(path)
}

#[verifier::prophetic]
spec fn excluded<'a,F:Fn(&'a str)->Option<String>>(paths:Seq<&'a str>,n:nat,
    render:F,patterns:Seq<String>) -> bool
    decreases n,
{
    if n==0 { patterns.len()==0 } else {
        let path=paths[n-1];
        (render.ensures((path,),None) && excluded(paths,(n-1) as nat,render,patterns)) ||
        (patterns.len()>0 && render.ensures((path,),Some(patterns.last())) &&
            excluded(paths,(n-1) as nat,render,patterns.drop_last()))
    }
}

fn exclusion_patterns<'a,F:Fn(&'a str)->Option<String>>(paths:&[&'a str], render:F)
    -> (patterns:Vec<String>)
    requires forall|s:&'a str| render.requires((s,)),
    ensures excluded(paths@,paths@.len(),render,patterns@),
{
    let mut patterns=Vec::new();
    let mut i=0usize;
    while i<paths.len()
        invariant i<=paths.len(), excluded(paths@,i as nat,render,patterns@),
            forall|s:&'a str| render.requires((s,)),
        decreases paths.len()-i,
    {
        let ghost prev=patterns@;
        if let Some(pattern)=render(paths[i]) {
            patterns.push(pattern);
            assert(patterns@.drop_last() =~= prev);
        }
        assert(excluded(paths@,(i+1) as nat,render,patterns@));
        i+=1;
    }
    patterns
}

fn sibling(parent:bool, root:bool, name:&[u8]) -> (keep:bool)
    ensures keep==(parent && !root && name.len()>=13 && name@.take(8)=="filemap.".spec_bytes()
        && name@.skip(name.len() as int-5)==".json".spec_bytes()),
{ parent && !root && filemap_sibling_name(name) }

pub(crate) fn unique_entry(fresh:bool, message:&'static str) -> (out:Result<(),&'static str>)
    ensures out.is_ok()==fresh, !fresh ==> out==Err::<(),&str>(message),
{
    if fresh { Ok(()) } else { Err(message) }
}

fn declaration<F>(fresh:bool, insert:F) -> (out:Result<(),&'static str>)
    where F:FnOnce()->bool,
    requires fresh ==> insert.requires(()),
    ensures out.is_ok() ==> fresh && insert.ensures((),true),
        out.is_err() ==> (!fresh || insert.ensures((),false)) &&
            out->Err_0@=="duplicate Git submodule declaration"@,
{
    unique_entry(fresh && insert(),"duplicate Git submodule declaration")
}

fn required_field<T>(value:Option<T>, missing:&'static str) -> (out:Result<T,&'static str>)
    ensures out==match value { Some(v)=>Ok::<T,&str>(v), None=>Err::<T,&str>(missing) },
{
    match value { Some(v)=>Ok(v), None=>Err(missing) }
}


pub(crate) fn regular_blob(kind:&str, mode:&str) -> (yes:bool)
    ensures yes==(kind@=="blob"@ && (mode@=="100644"@ || mode@=="100755"@)),
{ kind=="blob" && (mode=="100644" || mode=="100755") }

fn physical_directory(observed:Result<bool,(bool,String)>) -> (out:Result<bool,String>)
    ensures match observed {
        Ok(dir)=>out==Ok::<bool,String>(dir),
        Err((true,_))=>out==Ok::<bool,String>(false),
        Err((false,e))=>out==Err::<bool,String>(e),
    },
{
    match observed { Ok(dir)=>Ok(dir), Err((true,_))=>Ok(false), Err((false,e))=>Err(e) }
}

/// None as the stop reason means a clean mismatch, distinct from an I/O error.
fn checkout_parent<F:FnOnce()->Result<bool,(bool,String)>>(i:usize,count:usize,read:F)
    -> (out:Result<(),Option<String>>)
    requires i<count, read.requires(()),
    ensures if i+1==count { out==Ok(()) } else {
        exists|r:Result<bool,(bool,String)>| #[trigger] read.ensures((),r) &&
            out==match r {
                Ok(true)=>Ok(()), Err((false,e))=>Err(Some(e)), _=>Err(None),
            }
    },
{
    if i+1==count {return Ok(());}
    match physical_directory(read()) {
        Ok(true)=>Ok(()), Ok(false)=>Err(None), Err(e)=>Err(Some(e)),
    }
}

fn checkout_path<P,T>(walk:Result<(P,T),Option<String>>) -> (out:Result<Option<P>,String>)
    ensures out==match walk {
        Ok((path,_))=>Ok(Some(path)), Err(None)=>Ok(None), Err(Some(e))=>Err(e),
    },
{
    match walk { Ok((p,_))=>Ok(Some(p)), Err(None)=>Ok(None), Err(Some(e))=>Err(e) }
}

fn checkout_type(mode:&str, regular:bool, executable:bool, link:bool) -> (matches:bool)
    ensures matches==if mode@=="120000"@ {link} else {regular && executable==(mode@=="100755"@)},
{
    if mode=="120000" { link } else { regular && executable==(mode=="100755") }
}

fn opened_identity(before:(u64,u64,u64,u32), after:(u64,u64,u64,u32), regular:bool)
    -> (same:bool)
    ensures same==(regular && before.0==after.0 && before.1==after.1 &&
        before.2==after.2 && before.3==after.3),
{
    regular && before.0==after.0 && before.1==after.1 && before.2==after.2 && before.3==after.3
}

fn checkout_target<P,F,V>(kind:&str, mode:&str, locate:F, visit:V) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<Option<P>,String>, V:FnOnce(P)->Result<bool,String>,
    requires locate.requires(()), forall|p:P| visit.requires((p,)),
    ensures if kind@!="blob"@ || !(mode@=="100644"@ || mode@=="100755"@ || mode@=="120000"@) {
        out==Ok::<bool,String>(false)
    } else {
        (out.is_err() && locate.ensures((),Err(out->Err_0))) ||
        (locate.ensures((),Ok(None)) && out==Ok::<bool,String>(false)) ||
        exists|p:P| #[trigger] locate.ensures((),Ok(Some(p))) && visit.ensures((p,),out)
    },
{
    if !regular_blob(kind,mode) && !(kind=="blob" && mode=="120000") {return Ok(false);}
    match locate()? {None=>Ok(false),Some(path)=>visit(path)}
}

type CheckoutId = (u64,u64,u64,u32);

#[doc(hidden)]
pub fn checkout_leaf<F,L,O,H,C>(mode:&str, before:Result<(CheckoutId,bool,bool,bool),(bool,String)>,
    link:L, open:O, hash:H, changed:C) -> (out:Result<bool,String>)
    where L:FnOnce()->Result<bool,String>, O:FnOnce()->Result<(F,CheckoutId,bool),String>,
        H:FnOnce(F,u64)->Result<bool,String>, C:FnOnce()->String,
    requires link.requires(()), open.requires(()), changed.requires(()),
        forall|f:F,n:u64| hash.requires((f,n)),
    ensures match before {
        Err((missing,e))=>out==if missing {Ok(false)} else {Err(e)},
        Ok((id,file,exec,symlink))=>if mode@=="120000"@ {
            if symlink {link.ensures((),out)} else {out==Ok::<bool,String>(false)}
        } else if !file || exec!=(mode@=="100755"@) {out==Ok::<bool,String>(false)}
        else {
            (out.is_err() && open.ensures((),Err(out->Err_0))) ||
            exists|f:F,new:CheckoutId,regular:bool| #[trigger] open.ensures((),Ok((f,new,regular))) &&
                if regular && id==new {hash.ensures((f,new.2),out)}
                else {out.is_err() && changed.ensures((),out->Err_0)}
        },
    },
{
    let (id,file,exec,symlink)=match before {
        Err((true,_))=>return Ok(false), Err((false,e))=>return Err(e), Ok(v)=>v,
    };
    if !checkout_type(mode,file,exec,symlink) {return Ok(false);}
    if mode=="120000" {return link();}
    let (f,new,regular)=open()?;
    if !opened_identity(id,new,regular) {return Err(changed());}
    hash(f,new.2)
}

fn match_stage<G,F>(stage_zero:bool, mode:&str, kind:&str, differs:bool, gitlink:G, file:F)
    -> (out:Result<bool,String>)
    where G:FnOnce()->Result<bool,String>, F:FnOnce()->Result<bool,String>,
    requires stage_zero && mode@=="160000"@ && kind@=="commit"@ && !differs ==> gitlink.requires(()),
        stage_zero && !(mode@=="160000"@ && kind@=="commit"@) ==> file.requires(()),
    ensures if !stage_zero { out==Ok::<bool,String>(false) }
        else if mode@=="160000"@ && kind@=="commit"@ {
            if differs { out==Ok::<bool,String>(false) } else { gitlink.ensures((),out) }
        } else { file.ensures((),out) },
{
    if !stage_zero { return Ok(false); }
    if mode=="160000" && kind=="commit" {
        if differs { Ok(false) } else { gitlink() }
    } else { file() }
}

enum GitlinkState { EmptyDirectory, Observe, Reject }
fn gitlink_state(metadata:Result<(bool,bool),(bool,String)>) -> (out:Result<GitlinkState,String>)
    ensures match metadata {
        Ok((file,dir))=>if file || dir { out matches Ok(GitlinkState::Observe) }
            else { out matches Ok(GitlinkState::Reject) },
        Err((true,_))=>out matches Ok(GitlinkState::EmptyDirectory),
        Err((false,e))=>out==Err::<GitlinkState,String>(e),
    },
{
    match metadata {
        Ok((file,dir))=>if file || dir { Ok(GitlinkState::Observe) } else { Ok(GitlinkState::Reject) },
        Err((true,_))=>Ok(GitlinkState::EmptyDirectory),
        Err((false,e))=>Err(e),
    }
}

fn gitlink_identity(top:bool, head:&str, expected:&str) -> (valid:bool)
    ensures valid==(top && head@==expected@),
{ top && head==expected }

fn gitlink_stage(mode:&str, stage:&str) -> (valid:bool)
    ensures valid==(mode@!="160000"@ && stage@=="0"@),
{ mode!="160000" && stage=="0" }


fn module_path<P,V:FnOnce(P)->Result<bool,String>>(path:Option<P>, visit:V)
    -> (out:Result<bool,String>)
    requires forall|p:P| visit.requires((p,)),
    ensures match path {None=>out==Ok::<bool,String>(false),Some(p)=>visit.ensures((p,),out)},
{
    match path {None=>Ok(false),Some(p)=>visit(p)}
}

fn module_checkout<M,D,G>(dir:Result<bool,(bool,String)>, marker:M, empty:D, observe:G)
    -> (out:Result<bool,String>)
    where M:FnOnce()->Result<(bool,bool),(bool,String)>, D:FnOnce()->Result<bool,String>,
        G:FnOnce()->Result<bool,String>,
    requires marker.requires(()), empty.requires(()), observe.requires(()),
    ensures match dir {
        Err((false,e))=>out==Err::<bool,String>(e),
        Ok(true)=>exists|m:Result<(bool,bool),(bool,String)>| #[trigger] marker.ensures((),m) &&
            match m {
                Err((true,_))=>empty.ensures((),out),
                Err((false,e))=>out==Err::<bool,String>(e),
                Ok((file,directory))=>if file || directory {observe.ensures((),out)}
                    else {out==Ok::<bool,String>(false)},
            },
        _=>out==Ok::<bool,String>(false),
    },
{
    if !physical_directory(dir)? {return Ok(false);}
    match gitlink_state(marker())? {
        GitlinkState::Reject=>Ok(false),
        GitlinkState::EmptyDirectory=>empty(),
        GitlinkState::Observe=>observe(),
    }
}

fn module_tip<F:FnOnce()->Result<bool,String>>(identity:Option<(bool,&str)>, oid:&str, next:F)
    -> (out:Result<bool,String>)
    requires next.requires(()),
    ensures match identity {
        None=>out.is_err() && out->Err_0@=="incomplete Git submodule identity"@,
        Some((top,head))=>if !git_oid(head.spec_bytes()) {
            out.is_err() && out->Err_0@=="expected full nonzero lowercase commit OID"@
        } else if !top || head@!=oid@ {out==Ok::<bool,String>(false)}
        else {next.ensures((),out)},
    },
{
    let Some((top,head))=identity else {return Err("incomplete Git submodule identity".to_string());};
    full_oid(head)?;
    if !gitlink_identity(top,head,oid) {return Ok(false);}
    next()
}

/// A dirty row stops the walk just like a malformed row, but is not an I/O error.
fn module_row<'a,F:FnOnce(&'a str)->Result<(&'a str,&'a str),String>>(visible:Option<&'a str>, parse:F)
    -> (out:Result<(),Option<String>>)
    requires forall|row:&'a str| parse.requires((row,)),
    ensures match visible {
        None=>out==Err::<(),Option<String>>(None),
        Some(row)=>exists|r:Result<(&str,&str),String>| #[trigger] parse.ensures((row,),r) &&
            match r {
                Err(e)=>out==Err::<(),Option<String>>(Some(e)),
                Ok((mode,stage))=>if mode@!="160000"@ && stage@=="0"@ {out==Ok(())}
                    else {out==Err::<(),Option<String>>(None)},
            },
    },
{
    let Some(row)=visible else {return Err(None);};
    match parse(row) {
        Err(e)=>Err(Some(e)),
        Ok((mode,stage))=>if gitlink_stage(mode,stage) {Ok(())} else {Err(None)},
    }
}

fn module_status<F:FnOnce()->Result<Vec<u8>,String>>(rows:Result<(),Option<String>>, status:F)
    -> (out:Result<bool,String>)
    requires status.requires(()),
    ensures match rows {
        Err(None)=>out==Ok::<bool,String>(false), Err(Some(e))=>out==Err::<bool,String>(e),
        Ok(())=>exists|r:Result<Vec<u8>,String>| #[trigger] status.ensures((),r) &&
            match r {Ok(v)=>out==Ok::<bool,String>(v.len()==0), Err(e)=>out==Err::<bool,String>(e)},
    },
{
    match rows {Err(None)=>Ok(false), Err(Some(e))=>Err(e), Ok(())=>Ok(status()?.len()==0)}
}

fn batch_count(expected:usize, actual:usize) -> (out:Result<(),&'static str>)
    ensures if actual==expected { out.is_ok() } else {
        out==Err::<(),&str>("Git batch metadata count differs from requested paths") },
{
    unique_entry(actual==expected,"Git batch metadata count differs from requested paths")
}

fn finish_batch<T>(tail:&[u8], result:T) -> (out:Result<T,String>)
    ensures if tail.len()==0 { out==Ok::<T,String>(result) }
        else { out.is_err() && out->Err_0@=="trailing Git batch bytes"@ },
{
    if tail.len()==0 { Ok(result) } else { Err("trailing Git batch bytes".to_string()) }
}

fn batch_range<S,T,A,B>(state:S, first:usize, end:usize, single:A, multiple:B)
    -> (out:Result<T,String>)
    where A:FnOnce(S,usize)->Result<T,String>, B:FnOnce(S,usize,usize)->Result<T,String>,
    requires single.requires((state,first,)), multiple.requires((state,first,end)),
    ensures if end<=first { out.is_err() && out->Err_0@=="empty Git batch range"@ }
        else if end==first+1 { single.ensures((state,first,),out) }
        else { multiple.ensures((state,first,end),out) },
{
    if end<=first { return Err("empty Git batch range".to_string()); }
    if end-first==1 { single(state,first) } else { multiple(state,first,end) }
}

fn frame<'a>(data:&'a [u8], header:&[u8], size:usize)
    -> (out:Result<(&'a [u8],&'a [u8]),&'static str>)
    ensures match out {
        Ok((body,tail))=>data@==header@+body@+seq![10u8]+tail@ && body.len()==size,
        Err(e)=>if data.len()<header.len() || data@.take(header.len() as int)!=header@ {
            e@=="Git batch header differs"@
        } else if data.len()<header.len()+size { e@=="truncated Git batch body"@ }
        else { e@=="missing Git batch terminator"@ &&
            (data.len()==header.len()+size || data@[header.len()+size]!=10) },
    },
{
    if data.len()<header.len() { return Err("Git batch header differs"); }
    let (prefix,rest)=data.split_at(header.len());
    if !equal_bytes(prefix,header) { return Err("Git batch header differs"); }
    if rest.len()<size { return Err("truncated Git batch body"); }
    let (body,after)=rest.split_at(size);
    if after.len()==0 || after[0]!=10 { return Err("missing Git batch terminator"); }
    let (_,tail)=after.split_at(1);
    assert(data@ =~= header@+body@+seq![10u8]+tail@);
    Ok((body,tail))
}

#[verifier::prophetic]
spec fn hashed_prefix<S,R,H>(initial:S,state:S,total:u64,read:R,hash:H) -> bool
    where R:Fn(S)->Result<(S,usize),String>, H:Fn(S,usize)->S,
    decreases total,
{
    if total==0 { initial==state }
    else {
        exists|prior:S,block:S,n:usize| 0<n<=total &&
            #[trigger] read.ensures((prior,),Ok((block,n))) &&
            #[trigger] hash.ensures((block,n),state) &&
            hashed_prefix(initial,prior,(total-n) as u64,read,hash)
    }
}

/// Digest only admitted chunks. Require EOF at the advertised size before
/// comparing the digest, even when that size was reached on an earlier read.
fn hash_blob<S,R,H,F>(initial:S,len:u64,read:R,hash:H,finish:F) -> (out:Result<bool,String>)
    where R:Fn(S)->Result<(S,usize),String>, H:Fn(S,usize)->S, F:FnOnce(S)->bool,
    requires forall|s:S| read.requires((s,)) && finish.requires((s,)),
        forall|s:S,n:usize| n>0 ==> hash.requires((s,n)),
    ensures exists|s:S,total:u64| #[trigger] hashed_prefix(initial,s,total,read,hash) &&
        match out {
            Ok(ok)=>total==len && exists|end:S| #[trigger] read.ensures((s,),Ok((end,0usize))) &&
                finish.ensures((end,),ok),
            Err(e)=>read.ensures((s,),Err(e)) ||
                (total!=len && e@=="checkout file changed while hashing"@ &&
                    exists|end:S| #[trigger] read.ensures((s,),Ok((end,0usize)))) ||
                (e@=="Git blob length overflow"@ && exists|block:S,n:usize|
                    #[trigger] read.ensures((s,),Ok((block,n))) && total+n>u64::MAX),
        },
{
    let mut state=initial;
    let mut size=0u64;
    loop
        invariant hashed_prefix(initial,state,size,read,hash),
            forall|s:S| read.requires((s,)) && finish.requires((s,)),
            forall|s:S,n:usize| n>0 ==> hash.requires((s,n)),
        decreases u64::MAX-size,
    {
        let ghost prior=state;
        let (block,n)=read(state)?;
        if n==0 {
            if size!=len { return Err("checkout file changed while hashing".to_string()); }
            return Ok(finish(block));
        }
        if n as u64>u64::MAX-size { return Err("Git blob length overflow".to_string()); }
        let ghost chunk=block;
        state=hash(block,n);
        assert(hashed_prefix(initial,state,(size+n) as u64,read,hash));
        size+=n as u64;
    }
}

fn blob_digest<T,S,L>(width:usize, input:T, short:S, long:L) -> (out:Result<bool,String>)
    where S:FnOnce(T)->Result<bool,String>, L:FnOnce(T)->Result<bool,String>,
    requires width==40 ==> short.requires((input,)), width==64 ==> long.requires((input,)),
    ensures if width==40 { short.ensures((input,),out) } else if width==64 { long.ensures((input,),out) }
        else { out.is_err() && out->Err_0@=="invalid Git blob OID"@ },
{
    match width { 40=>short(input),64=>long(input),_=>Err("invalid Git blob OID".to_string()) }
}


pub(crate) fn valid_input_limit(limit:usize) -> (ok:bool)
    ensures ok == (1 <= limit <= 67108864),
{ limit>0 && limit<=67108864 }

pub(crate) fn object_transport(length:usize, limit:usize) -> (bound:Option<usize>)
    ensures bound == if length>limit { None } else { Some(if length==0 {1usize} else {length}) },
{
    if length>limit { None } else if length==0 { Some(1) } else { Some(length) }
}

fn git_metadata(width:usize, expected:usize, size:&str, canonical:&str) -> (ok:bool)
    ensures ok == (width==expected && size@==canonical@),
{ width==expected && size==canonical }

fn verify_object<F>(observed:usize, declared:usize, digest:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires observed==declared ==> digest.requires(()),
    ensures match out {
        Ok(())=>observed==declared && digest.ensures((),Ok(true)),
        Err(e)=>(observed==declared && digest.ensures((),Err(e))) ||
            ((observed!=declared || digest.ensures((),Ok(false))) && e@=="Git blob content differs from metadata"@),
    },
{
    if observed==declared && digest()? { Ok(()) }
    else { Err("Git blob content differs from metadata".to_string()) }
}

/// Preserve the saturated path estimate, including the usize::MAX limit.
fn use_batch(count:usize, limit:usize) -> (batch:bool)
    ensures batch == (count>=3 && (count*91<=limit || limit==usize::MAX)),
{
    count>=3 && (limit==usize::MAX || count<=limit/91)
}

fn frame_budget(budget:usize, header:usize, size:usize) -> (left:Option<usize>)
    ensures match left {
        Some(n)=>n+header+size+1==budget,
        None=>budget<header+size+1,
    },
{
    if header>=budget { return None; }
    let payload=budget-header-1;
    if size>payload { None } else { Some(payload-size) }
}

/// Select the longest complete prefix. A singleton uses the original show path.
#[verifier::prophetic]
spec fn packed_step<F:Fn(usize)->(usize,usize)>(sizes:F,i:usize,budgets:Seq<usize>) -> bool {
    exists|pair:(usize,usize)| #[trigger] sizes.ensures((i,),pair) &&
        budgets[i as int]==budgets[i as int + 1]+pair.0+pair.1+1
}

#[verifier::prophetic]
spec fn packed<F:Fn(usize)->(usize,usize)>(sizes:F,budgets:Seq<usize>,limit:usize,n:usize) -> bool {
    budgets.len()==n+1 && budgets[0]==limit &&
    forall|i:usize| i<n ==> #[trigger] packed_step(sizes,i,budgets)
}

fn packed_count<F:Fn(usize)->(usize,usize)>(count:usize, limit:usize, sizes:F) -> (n:usize)
    requires forall|i:usize| i<count ==> sizes.requires((i,)),
    ensures n<=count, exists|budgets:Seq<usize>| #[trigger] packed(sizes,budgets,limit,n) &&
        (n==count || exists|p:(usize,usize)| sizes.ensures((n,),p) && budgets[n as int]<p.0+p.1+1),
{
    let mut i=0usize;
    let mut budget=limit;
    let ghost mut budgets=seq![limit];
    while i<count
        invariant i<=count, packed(sizes,budgets,limit,i), budget==budgets[i as int],
            forall|j:usize| j<count ==> sizes.requires((j,)),
        decreases count-i,
    {
        let pair=sizes(i);
        let Some(left)=frame_budget(budget,pair.0,pair.1) else { return i; };
        proof {
            let next=budgets.push(left);
            assert forall|j:usize| j<i+1 implies #[trigger] packed_step(sizes,j,next) by {
                if j<i { assert(packed_step(sizes,j,budgets)); }
            }
            budgets=next;
        }
        budget=left;
        i+=1;
    }
    i
}

pub(crate) fn equal_bytes(left: &[u8], right: &[u8]) -> (equal: bool)
    ensures equal == (left@ == right@),
{
    if left.len() != right.len() { return false; }
    let mut i = 0;
    while i < left.len()
        invariant i <= left.len() == right.len(),
            forall|j: int| 0 <= j < i ==> left@[j] == right@[j],
        decreases left.len() - i,
    {
        if left[i] != right[i] { return false; }
        i += 1;
    }
    assert(left@ =~= right@);
    true
}

/// The case-sensitive FILEMAP sibling glob allows an empty wildcard.
fn filemap_sibling_name(name: &[u8]) -> (matched: bool)
    ensures matched == (name.len() >= 13 && name@.take(8) == "filemap.".spec_bytes()
        && name@.skip(name.len() as int - 5) == ".json".spec_bytes()),
{
    proof { reveal_strlit("filemap."); reveal_strlit(".json"); }
    if name.len() < 13 { return false; }
    let (prefix, _) = name.split_at(8);
    let (_, suffix) = name.split_at(name.len() - 5);
    equal_bytes(prefix, "filemap.".as_bytes()) && equal_bytes(suffix, ".json".as_bytes())
}

/// Exit status for two successfully observed physical Git common directories.
pub fn common_dir_exit(actual: &[u8], expected: &[u8]) -> (status: u8)
    ensures status == if actual@ == expected@ { 0u8 } else { 1u8 },
{
    if equal_bytes(actual, expected) { 0 } else { 1 }
}

pub(crate) open spec fn names(value: Option<&str>, wanted: Seq<char>) -> bool {
    match value { Some(value) => value@ == wanted, None => false }
}

pub(crate) fn identity_text(value: Option<&str>, wanted: &str) -> (same: bool)
    ensures same == names(value, wanted@),
{
    match value { Some(value) => value == wanted, None => false }
}

pub open spec fn lowercase_hex(b: u8) -> bool {
    (48 <= b <= 57) || (97 <= b <= 102)
}

/// The byte alphabet is common to Git object IDs and publication digests.
pub(crate) fn is_lowercase_hex(b: u8) -> (valid: bool)
    ensures valid == lowercase_hex(b),
{ (48 <= b && b <= 57) || (97 <= b && b <= 102) }

pub open spec fn git_oid(bytes: Seq<u8>) -> bool {
    (bytes.len() == 40 || bytes.len() == 64)
        && (forall|i: int| 0 <= i < bytes.len() ==> lowercase_hex(#[trigger] bytes[i]))
        && (exists|i: int| 0 <= i < bytes.len() && #[trigger] bytes[i] != 48)
}

pub(crate) fn valid_git_oid(bytes: &[u8]) -> (valid: bool)
    ensures valid == git_oid(bytes@),
{
    if bytes.len() != 40 && bytes.len() != 64 { return false; }
    let mut nonzero = false;
    let mut i = 0;
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> lowercase_hex(#[trigger] bytes@[j]),
            nonzero == (exists|j: int| 0 <= j < i && #[trigger] bytes@[j] != 48),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !is_lowercase_hex(b) { return false; }
        nonzero = nonzero || b != 48;
        i += 1;
    }
    nonzero
}

pub(crate) fn full_oid(oid: &str) -> (out: Result<(), String>)
    ensures if git_oid(oid.spec_bytes()) { out.is_ok() }
        else { out.is_err() && out->Err_0@ == "expected full nonzero lowercase commit OID"@ },
{
    if valid_git_oid(oid.as_bytes()) { Ok(()) }
    else { Err("expected full nonzero lowercase commit OID".to_string()) }
}

pub(crate) enum ParentLine<'a> { End, Other, Parent(&'a [u8]) }

pub(crate) open spec fn has_parent_prefix(line: Seq<u8>) -> bool {
    line.len() >= 7 && line.subrange(0, 7) == seq![112u8, 97, 114, 101, 110, 116, 32]
}

pub(crate) fn parent_header(line: &[u8]) -> (result: ParentLine<'_>)
    ensures
        (result is End) == (line.len() == 0),
        (result is Parent) == has_parent_prefix(line@),
        result is Parent ==> result->Parent_0@ == line@.subrange(7, line.len() as int),
        (result is Other) == (line.len() > 0 && !has_parent_prefix(line@)),
{
    if line.is_empty() { return ParentLine::End; }
    let keyword = ['p' as u8, 'a' as u8, 'r' as u8, 'e' as u8, 'n' as u8, 't' as u8, ' ' as u8];
    let prefix = keyword.as_slice();
    if line.len() >= prefix.len() {
        let (head, rest) = line.split_at(prefix.len());
        proof {
            assert(head.deep_view() =~= head@);
            assert(prefix.deep_view() =~= prefix@);
        }
        if equal_bytes(head, prefix) { return ParentLine::Parent(rest); }
    }
    ParentLine::Other
}
}

#[cfg(not(verus_keep_ghost))]
use crate::document::relative_path;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{ErrorKind, Read},
    os::unix::{
        ffi::OsStrExt,
        fs::{MetadataExt, OpenOptionsExt},
    },
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary c21cb664117ad54a44eb76e818a680ee7fd223420f62e20ee432e35aebc75e5e Classify each raw commit header with parent_header and validate its decoded parent through full_oid until the header terminator.
pub(crate) fn commit_parents(bytes: &[u8]) -> Result<Vec<String>, String> {
    let mut parents = Vec::new();
    for line in bytes.split(|b| *b == b'\n') {
        match parent_header(line) {
            ParentLine::End => break,
            ParentLine::Other => continue,
            ParentLine::Parent(raw) => {
                let oid = std::str::from_utf8(raw).map_err(|_| "invalid parent OID")?;
                full_oid(oid)?;
                parents.push(oid.to_owned());
            }
        }
    }
    Ok(parents)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary cedcf9264d36b20fbc3008433b651a1184279a6606ce409f83c61e0b322accf1 Bind JSON array and path extraction to required_field and preserve declaration order.
pub(crate) fn artifact_directories(config: &Value) -> Result<Vec<&str>, String> {
    required_field(
        config["artifacts"].as_array(),
        "missing artifact declarations",
    )?
    .iter()
    .map(|item| {
        required_field(item["path"].as_str(), "missing artifact path").map_err(str::to_owned)
    })
    .collect()
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7aca7ece05f4f090c498af8bb3ef08d1b7138b209814ecb79d204567b0c2173b Bind exclusion_patterns and exclude_directory to native suffix splitting, relative_path, component iteration and literal Git formatting.
pub(crate) fn artifact_exclusions(artifacts: &[&str]) -> Vec<String> {
    exclusion_patterns(artifacts, |prefix| {
        exclude_directory(
            prefix.strip_suffix('/'),
            |s| relative_path(s).is_ok(),
            |s| s.split('/').all(literal_component),
        )
        .then(|| format!(":(top,exclude,literal){prefix}"))
    })
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, PartialEq, Eq)]
pub struct Entry {
    pub(crate) mode: String,
    pub(crate) kind: String,
    pub(crate) oid: String,
}
#[cfg(not(verus_keep_ghost))]
pub type Tree = BTreeMap<String, Entry>;

/// Use the selected registry's exact Git directory and bytewise path order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 650c664576bcf5eaa3ede9146d0259c9807c27f1232c9300e4add0c9d2012fbd Feed byte-ordered tree entries to sibling and regular_blob using native parent path comparisons.
pub fn filemap_siblings(root: &str, tree: &Tree) -> Result<Vec<String>, String> {
    let directory = root.rsplit_once('/').map(|(dir, _)| dir);
    let mut paths = Vec::new();
    for (path, entry) in tree {
        let (parent, name) = path
            .rsplit_once('/')
            .map_or((None, path.as_str()), |(dir, name)| (Some(dir), name));
        if sibling(parent == directory, path == root, name.as_bytes()) {
            if !regular_blob(&entry.kind, &entry.mode) {
                return Err(format!("FILEMAP sibling is not a regular file: {path}"));
            }
            paths.push(path.clone());
        }
    }
    Ok(paths)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 03a1a68963c783008b95ddf13e6710510be1bfd389c74d98ca4701cbc534d3ba Bind inventory_text to strict UTF-8 decoding and split complete NUL-delimited records.
pub(crate) fn records(raw: &[u8]) -> Result<impl Iterator<Item = &str>, String> {
    let text = inventory_text(raw, |bytes| {
        std::str::from_utf8(bytes).map_err(|_| "non-UTF8 Git inventory".into())
    })?;
    Ok(text.split_terminator('\0'))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1177beef4c05afaff1b41a2c2781cf8efe503a32d0f8534d33fb6406505a8ed5 Bind required_field to the Git tab separator and convert the split metadata to three tokens before relative_path.
pub(crate) fn fields<'a>(line: &'a str, what: &str) -> Result<([&'a str; 3], &'a str), String> {
    let (meta, path) = required_field(line.split_once('\t'), "row")
        .map_err(|what_failed| format!("invalid Git {what} {what_failed}"))?;
    let tokens: Vec<_> = meta.split(' ').filter(|field| !field.is_empty()).collect();
    let tokens = tokens
        .try_into()
        .map_err(|_| format!("invalid Git {what} metadata"))?;
    relative_path(path)?;
    Ok((tokens, path))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6cec28ad2ae4a96c7737a9d1edfeac5820f6b301ac50ca933a85bb70b191e1ac Use fields and full_oid for native Git rows and unique_entry for ordered tree insertion.
pub fn parse_tree(raw: &[u8]) -> Result<Tree, String> {
    let mut tree = Tree::new();
    for line in records(raw)? {
        let ([mode, kind, oid], path) = fields(line, "tree")?;
        full_oid(oid)?;
        let previous = tree.insert(
            path.to_owned(),
            Entry {
                mode: mode.into(),
                kind: kind.into(),
                oid: oid.into(),
            },
        );
        unique_entry(previous.is_none(), "duplicate Git tree path")?;
    }
    Ok(tree)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a2cbceaa5ba6cc1092ed4638409ed358dbd5c92fbe0cfafb50781efcf7636437 Bind read_block and the native Git header, digest update and comparison to hash_blob.
fn blob_matches<D: Digest>(oid: &str, len: u64, mut source: impl Read) -> Result<bool, String> {
    let mut hash = D::new();
    hash.update(format!("blob {len}\0").as_bytes());
    let mut buffer = [0u8; 64 * 1024];
    hash_blob(
        (&mut source, &mut buffer, hash),
        len,
        |(reader, buf, digest)| {
            let n = crate::document::read_block(reader, buf)?;
            Ok(((reader, buf, digest), n))
        },
        |(reader, buf, mut digest), n| {
            digest.update(&buf[..n]);
            (reader, buf, digest)
        },
        |(_, _, digest)| {
            let actual: String = digest
                .finalize()
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect();
            actual == oid
        },
    )
}
#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
// verus-boundary 4783a112ced262533adab41f1ff4c1bd1093e08bd06382f3b11b7d446ffbe874 Use blob_digest to route the input to the Git hash provider selected by OID width.
pub fn matches_blob(oid: &str, len: u64, source: impl Read) -> Result<bool, String> {
    blob_digest(
        oid.len(),
        source,
        |input| blob_matches::<sha1::Sha1>(oid, len, input),
        |input| blob_matches::<Sha256>(oid, len, input),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 786aa66c170a172bcd1330fe58ad4c795224460063b46e204ed28228bc7df3c0 Bind the literal components to replay_entries and checkout_parent, leaving the leaf to the caller.
fn physical(root: &Path, name: &str) -> Result<Option<PathBuf>, String> {
    let parts = Path::new(name).components();
    let count = parts.clone().count();
    checkout_path(crate::verified_lifecycle::replay_entries(
        (root.to_owned(), parts),
        count,
        |(mut path, mut parts), i| {
            path.push(
                parts
                    .next()
                    .ok_or_else(|| Some("missing path component".to_string()))?,
            );
            checkout_parent(i, count, || {
                fs::symlink_metadata(&path)
                    .map(|m| m.is_dir())
                    .map_err(|e| (e.kind() == ErrorKind::NotFound, e.to_string()))
            })?;
            Ok((path, parts))
        },
    ))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 795b9a10f17b7351059033b93fabfedeacf1598f607c4e3b3917eb98c22251d1 Bind checkout_target and checkout_leaf to literal link bytes, no-follow opens and Git blob verification.
pub(crate) fn matches(root: &Path, name: &str, entry: &Entry) -> Result<bool, String> {
    let identity = |m: &fs::Metadata| (m.dev(), m.ino(), m.len(), m.mode());
    checkout_target(
        &entry.kind,
        &entry.mode,
        || physical(root, name),
        |path| {
            let before = fs::symlink_metadata(&path)
                .map(|m| {
                    (
                        identity(&m),
                        m.is_file(),
                        m.mode() & 0o100 != 0,
                        m.is_symlink(),
                    )
                })
                .map_err(|e| (e.kind() == ErrorKind::NotFound, e.to_string()));
            checkout_leaf(
                &entry.mode,
                before,
                || {
                    let target = fs::read_link(&path).map_err(|e| e.to_string())?;
                    let bytes = target.as_os_str().as_bytes();
                    matches_blob(&entry.oid, bytes.len() as u64, bytes)
                },
                || {
                    let file = fs::OpenOptions::new()
                        .read(true)
                        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                        .open(&path)
                        .map_err(|e| e.to_string())?;
                    let opened = file.metadata().map_err(|e| e.to_string())?;
                    Ok((file, identity(&opened), opened.is_file()))
                },
                |file, len| matches_blob(&entry.oid, len, file),
                || format!("checkout file identity changed while opening: {name}"),
            )
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9f635a58a1936b9667a33233126028edcdf5bc84c626c18f18409797d3aeabb7 Run checkout_changes_with_gitlinks without authority to admit separate Git repositories.
pub fn checkout_changes(root: &Path, expected: &Tree, index: &[u8]) -> Result<Vec<String>, String> {
    checkout_changes_with_gitlinks(root, expected, index, |_, _| Ok(false))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fa3e4f5f39bb92a36200ff6043bba125122ccf1162c32b892304c6ef6ca6e9fe Use walk_nul for the index and replay_entries for the ordered tree. Bind stage identity, match_stage and mark_change to native sets and observers.
pub fn checkout_changes_with_gitlinks(
    root: &Path,
    expected: &Tree,
    index: &[u8],
    mut gitlink_matches: impl FnMut(&str, &str) -> Result<bool, String>,
) -> Result<Vec<String>, String> {
    let text = inventory_text(index, |bytes| {
        std::str::from_utf8(bytes).map_err(|_| "non-UTF8 Git inventory".into())
    })?;
    let (stages, changed) = walk_nul(
        index,
        false,
        false,
        (BTreeSet::new(), BTreeSet::new()),
        |(mut stages, changed), start, end| {
            let row = &text[start..end];
            let ([mode, oid, stage], path) = fields(row, "index")?;
            full_oid(oid)?;
            let tree = expected
                .get(path)
                .map(|entry| (entry.mode.as_str(), entry.oid.as_str()));
            let differs = crate::verified_lifecycle::index_entry_changed(stage, mode, oid, tree)?;
            unique_entry(stages.insert((path, stage)), "duplicate Git index stage")?;
            Ok::<_, String>((
                stages,
                mark_change(changed, differs, |mut changed| {
                    changed.insert(path.to_owned());
                    changed
                }),
            ))
        },
    )?;
    let (_, _, changed) = crate::verified_lifecycle::replay_entries(
        (expected.iter(), &mut gitlink_matches, changed),
        expected.len(),
        |(mut entries, observe, changed), _| {
            let (path, entry) = entries.next().ok_or("incomplete checkout tree")?;
            let matched = match_stage(
                stages.contains(&(path.as_str(), "0")),
                &entry.mode,
                &entry.kind,
                changed.contains(path),
                || observe(path, &entry.oid),
                || matches(root, path, entry),
            )?;
            Ok::<_, String>((
                entries,
                observe,
                mark_change(changed, !matched, |mut changed| {
                    changed.insert(path.clone());
                    changed
                }),
            ))
        },
    )?;
    Ok(changed.into_iter().collect())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 78031800242eac5dc8276d77c11c4a05a1e29f3353b6fcab89137cccb2fb2b08 Supply validated declarations and native key and path set insertions to declaration.
pub(crate) fn gitmodule_paths(config: &[u8]) -> Result<BTreeSet<&str>, String> {
    let mut paths = BTreeSet::new();
    let mut keys = BTreeSet::new();
    for row in records(config)? {
        let (key, path) = row
            .split_once('\n')
            .ok_or("invalid Git submodule declaration")?;
        relative_path(path)?;
        declaration(keys.insert(key), || paths.insert(path))?;
    }
    Ok(paths)
}

/// Observe a declared gitlink as a separate checkout at the pinned commit.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 06e44a698fa9b7fec52097712b7036f93f0161f5f6c4d68b2dfd7b99948463cf Bind module_path, module_checkout and module_tip to native metadata and Git. Feed the complete index to walk_nul and module_row before module_status.
pub fn gitlink_checkout_matches(
    root: &Path,
    name: &str,
    oid: &str,
    mut git: impl FnMut(&Path, &[&str]) -> Result<Vec<u8>, String>,
) -> Result<bool, String> {
    relative_path(name)?;
    module_path(physical(root, name)?, |path| {
        let classify = |e: std::io::Error| (e.kind() == ErrorKind::NotFound, e.to_string());
        module_checkout(
            fs::symlink_metadata(&path)
                .map(|m| m.is_dir())
                .map_err(classify),
            || {
                fs::symlink_metadata(path.join(".git"))
                    .map(|m| (m.is_file(), m.is_dir()))
                    .map_err(classify)
            },
            || {
                Ok(fs::read_dir(&path)
                    .map_err(|e| e.to_string())?
                    .next()
                    .transpose()
                    .map_err(|e| e.to_string())?
                    .is_none())
            },
            || {
                let identity = git(&path, &["rev-parse", "--show-toplevel", "HEAD^{commit}"])?;
                let identity =
                    std::str::from_utf8(&identity).map_err(|_| "invalid Git submodule identity")?;
                let tip = identity
                    .strip_suffix('\n')
                    .and_then(|s| s.split_once('\n'))
                    .map(|(top, head)| (path == Path::new(top), head));
                module_tip(tip, oid, || {
                    // Hidden or nested entries can suppress dirt in status.
                    let index = git(&path, &["ls-files", "-v", "--stage", "-z"])?;
                    let text = inventory_text(&index, |bytes| {
                        std::str::from_utf8(bytes).map_err(|_| "non-UTF8 Git inventory".into())
                    })?;
                    let rows = walk_nul(&index, false, false, (), |(), start, end| {
                        module_row(text[start..end].strip_prefix("H "), |entry| {
                            let ([mode, _, stage], _) = fields(entry, "submodule index")?;
                            Ok((mode, stage))
                        })
                    });
                    module_status(rows, || {
                        git(
                            &path,
                            &[
                                "--no-optional-locks",
                                "-c",
                                "core.fsmonitor=false",
                                "status",
                                "--porcelain=v1",
                                "-z",
                                "--untracked-files=normal",
                                "--ignored=matching",
                                "--ignore-submodules=none",
                            ],
                        )
                    })
                })
            },
        )
    })
}

/// The ls-tree, cat-file and index transports use the host's bound Git executable.
/// Verify immutable bytes against the Git object named in the original metadata.
#[cfg(not(verus_keep_ghost))]
struct Blob {
    oid: String,
    length: usize,
}
#[cfg(not(verus_keep_ghost))]
impl Blob {
    // verus-boundary 40ed2fbf2451086476ccc51b78beb8231282b2f5300ea4193295fa9e5eb990c2 Bind the native three-field parser and canonical decimal format to full_oid and git_metadata.
    fn metadata(line: &str, hash_width: usize) -> Result<Self, String> {
        let fields = line.split(' ').collect::<Vec<_>>();
        let [oid, "blob", size] = fields.as_slice() else {
            return Err("expected Git blob metadata".into());
        };
        full_oid(oid)?;
        let length = size
            .parse::<usize>()
            .map_err(|_| "invalid blob byte count")?;
        if !git_metadata(oid.len(), hash_width, size, &length.to_string()) {
            return Err("invalid Git object metadata width or byte count".into());
        }
        Ok(Self {
            oid: (*oid).into(),
            length,
        })
    }
    // verus-boundary d30da2b271b3fc5654c705e465cd9f71d049d0b6aee3d044d6ca19cafe16429b Render the exact Git batch prefix from the validated OID and declared length.
    fn header(&self) -> String {
        format!("{} blob {}\n", self.oid, self.length)
    }
    // verus-boundary 88542aa43288624f0f57e2f74cfa1577510e2c692dfcbc234937cc198345cc14 Bind actual slice length and native Git digest comparison to verify_object.
    fn verify(&self, bytes: &[u8]) -> Result<(), String> {
        verify_object(bytes.len(), self.length, || {
            matches_blob(&self.oid, self.length as u64, bytes)
        })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 567c72217a2350b6918328af8f8b5786292fb55f6633c02ba5672ecdbd637230 Use valid_input_limit, object_transport and verify_object to bound and check the original Git payload.
pub fn acquire_immutable_input(
    oid: &str,
    path: &str,
    limit: usize,
    mut git: impl FnMut(&[&str], &[u8], Option<usize>) -> Result<Vec<u8>, String>,
) -> Result<Vec<u8>, String> {
    full_oid(oid)?;
    relative_path(path)?;
    if !valid_input_limit(limit) {
        return Err("invalid immutable input limit".into());
    }
    let input = format!("{oid}:{path}\0");
    let bytes = git(&["cat-file", "--batch-check", "-z"], input.as_bytes(), None)?;
    let meta = std::str::from_utf8(&bytes).map_err(|_| "invalid Git blob metadata")?;
    let blob = Blob::metadata(
        meta.strip_suffix('\n')
            .ok_or("incomplete Git blob metadata")?,
        oid.len(),
    )?;
    let Some(bound) = object_transport(blob.length, limit) else {
        return Err(format!(
            "immutable input {path} has {} bytes; declared limit is {limit}",
            blob.length
        ));
    };
    let bytes = git(&["cat-file", "blob", &blob.oid], &[], Some(bound))?;
    blob.verify(&bytes)?;
    Ok(bytes)
}

/// Use independent show calls for very small sets. Otherwise partition complete
/// cat-file frames under the same stdout bound as the caller's original Git observations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a521f50bf8ae216b76f12187867b45f652a48a294f4313bd921a470771975598 Bind ordered path and frame replay, batch_count, read_batches, batch_range and finish_batch to Git and original object verification.
pub fn acquire_registry_blobs(
    oid: &str,
    paths: &[String],
    limit: usize,
    mut git: impl FnMut(&[&str], &[u8]) -> Result<Vec<u8>, String>,
) -> Result<Vec<(String, Vec<u8>)>, String> {
    full_oid(oid)?;
    use crate::verified_lifecycle::{recover_entries, replay_entries};
    recover_entries(BTreeSet::new(), paths.len(), |mut seen, i| {
        let path = &paths[i];
        relative_path(path)?;
        unique_entry(seen.insert(path), "duplicate registered blob path")?;
        Ok::<_, String>(seen)
    })?;
    if !use_batch(paths.len(), limit) {
        let (_, result) = replay_entries(
            (&mut git, Vec::with_capacity(paths.len())),
            paths.len(),
            |(git, mut result), i| {
                let path = &paths[i];
                let bytes = git(&["show", &format!("{oid}:{path}")], &[])?;
                result.push((path.clone(), bytes));
                Ok::<_, String>((git, result))
            },
        )?;
        return Ok(result);
    }
    let input = paths
        .iter()
        .map(|path| format!("{oid}:{path}\n"))
        .collect::<String>();
    let bytes = git(&["cat-file", "--batch-check"], input.as_bytes())?;
    let metadata = std::str::from_utf8(&bytes).map_err(|_| "invalid Git batch metadata")?;
    let blobs = metadata
        .strip_suffix('\n')
        .ok_or("incomplete Git batch metadata")?
        .split('\n')
        .map(|line| Blob::metadata(line, oid.len()))
        .collect::<Result<Vec<_>, _>>()?;
    batch_count(paths.len(), blobs.len())?;
    let (_, result) = read_batches(
        (&mut git, Vec::with_capacity(paths.len())),
        paths.len(),
        limit,
        |first, i| {
            let blob = &blobs[first + i];
            (blob.header().len(), blob.length)
        },
        |state, first, end| {
            batch_range(
                state,
                first,
                end,
                |(git, mut result), first| {
                    let path = &paths[first];
                    let bytes = git(&["show", &format!("{oid}:{path}")], &[])?;
                    blobs[first].verify(&bytes)?;
                    result.push((path.clone(), bytes));
                    Ok((git, result))
                },
                |(git, result), first, end| {
                    let input = blobs[first..end]
                        .iter()
                        .map(|blob| format!("{}\n", blob.oid))
                        .collect::<String>();
                    let original = git(&["cat-file", "--batch"], input.as_bytes())?;
                    let (tail, result) = replay_entries(
                        (original.as_slice(), result),
                        end - first,
                        |(cursor, mut result), offset| {
                            let i = first + offset;
                            let blob = &blobs[i];
                            let (bytes, tail) =
                                frame(cursor, blob.header().as_bytes(), blob.length)?;
                            blob.verify(bytes)?;
                            result.push((paths[i].clone(), bytes.to_vec()));
                            Ok::<_, String>((tail, result))
                        },
                    )?;
                    finish_batch(tail, (git, result))
                },
            )
        },
    )?;
    Ok(result)
}
