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

fn select_sibling<F:FnOnce()->String>(parent:bool, root:bool, name:&[u8],
    kind:&str, mode:&str, invalid:F) -> (out:Result<bool,String>)
    requires invalid.requires(()),
    ensures if parent && !root && name.len()>=13 && name@.take(8)=="filemap.".spec_bytes()
        && name@.skip(name.len() as int-5)==".json".spec_bytes() {
        if kind@=="blob"@ && (mode@=="100644"@ || mode@=="100755"@) {
            out==Ok::<bool,String>(true)
        } else {out.is_err() && invalid.ensures((),out->Err_0)}
    } else {out==Ok::<bool,String>(false)},
{
    if !sibling(parent,root,name) {return Ok(false);}
    if !regular_blob(kind,mode) {return Err(invalid());}
    Ok(true)
}

fn append_sibling(mut paths:Vec<String>, path:&str, selected:Result<bool,String>)
    -> (out:Result<Vec<String>,String>)
    ensures match selected {
        Err(e)=>out==Err::<Vec<String>,String>(e),
        Ok(false)=>out==Ok::<Vec<String>,String>(paths),
        Ok(true)=>out.is_ok() && out->Ok_0@.len()==paths@.len()+1 &&
            out->Ok_0@.drop_last()==paths@ && out->Ok_0@.last()@==path@,
    },
{
    if selected? {paths.push(path.to_string());}
    Ok(paths)
}

pub(crate) fn unique_entry(fresh:bool, message:&'static str) -> (out:Result<(),&'static str>)
    ensures out.is_ok()==fresh, !fresh ==> out==Err::<(),&str>(message),
{
    if fresh { Ok(()) } else { Err(message) }
}

fn declaration<'a,V,K,P>(row:Option<(&'a str,&'a str)>, validate:V, key:K, path:P)
    -> (out:Result<(),String>)
    where V:FnOnce(&'a str)->Result<(),String>, K:FnOnce(&'a str)->bool, P:FnOnce(&'a str)->bool,
    requires forall|v:&'a str| validate.requires((v,)) && key.requires((v,)) && path.requires((v,)),
    ensures match row {
        None=>out.is_err() && out->Err_0@=="invalid Git submodule declaration"@,
        Some((k,p))=>(out.is_err() && validate.ensures((p,),Err(out->Err_0))) ||
            (validate.ensures((p,),Ok(())) &&
                if out.is_ok() { key.ensures((k,),true) && path.ensures((p,),true) }
                else { out->Err_0@=="duplicate Git submodule declaration"@ &&
                    (key.ensures((k,),false) || (key.ensures((k,),true) && path.ensures((p,),false))) }),
    },
{
    let Some((k,p))=row else {return Err("invalid Git submodule declaration".to_string());};
    validate(p)?;
    if !key(k) || !path(p) {return Err("duplicate Git submodule declaration".to_string());}
    Ok(())
}

fn tree_entry<F:FnOnce()->bool>(oid:&str, insert:F) -> (out:Result<(),String>)
    requires insert.requires(()),
    ensures if !git_oid(oid.spec_bytes()) {
        out.is_err() && out->Err_0@=="expected full nonzero lowercase commit OID"@
    } else if out.is_ok() {insert.ensures((),true)}
    else {insert.ensures((),false) && out->Err_0@=="duplicate Git tree path"@},
{
    full_oid(oid)?;
    match unique_entry(insert(),"duplicate Git tree path") {Ok(())=>Ok(()),Err(e)=>Err(e.to_string())}
}

fn delta_kind(mode:&str) -> (kind:Option<&'static str>)
    ensures kind == if mode@=="160000"@ {Some("commit")}
        else if mode@=="100644"@ || mode@=="100755"@ || mode@=="120000"@ {Some("blob")}
        else {None::<&str>},
{
    if mode=="160000" {Some("commit")}
    else if mode=="100644" || mode=="100755" || mode=="120000" {Some("blob")}
    else {None}
}

fn delta_status(status:&str, old:bool, new:bool, type_change:bool, changed:bool) -> (valid:bool)
    ensures valid == ((!old && new && status@=="A"@) || (old && !new && status@=="D"@)
        || (old && new && changed && (if type_change {status@=="T"@} else {status@=="M"@}))),
{
    if !old {new && status=="A"} else if !new {status=="D"}
    else {changed && (if type_change {status=="T"} else {status=="M"})}
}

fn inventory_digest<F:FnOnce()->Result<String,String>>(leaves:String, expected:&str,
    directories:F) -> (out:Result<String,String>)
    requires leaves@!=expected@ ==> directories.requires(()),
    ensures if leaves@==expected@ {out==Ok::<String,String>(leaves)}
        else {directories.ensures((),out)},
{
    if leaves.as_str()==expected {Ok(leaves)} else {directories()}
}

fn directory_matches(row:Option<(&str,&str,&str)>, digest:&str, leaf:bool) -> (valid:bool)
    ensures valid == match row {
        Some((mode,kind,oid))=> !leaf && mode@=="040000"@ && kind@=="tree"@ && oid@==digest@,
        None=>false,
    },
{
    let Some((mode,kind,oid))=row else {return false;};
    !leaf && mode=="040000" && kind=="tree" && oid==digest
}

fn verified_inventory<T,F:FnOnce(&T)->Result<String,String>>(tree:T, size:usize, limit:usize,
    expected:&str, hash:F) -> (out:Result<T,String>)
    requires hash.requires((&tree,)),
    ensures if size>limit { out.is_err() && out->Err_0@=="reconstructed Git tree exceeds output limit"@ }
        else {
            (out.is_err() && hash.ensures((&tree,),Err(out->Err_0))) ||
            exists|actual:String| #[trigger] hash.ensures((&tree,),Ok(actual)) &&
                if actual@==expected@ { out==Ok::<T,String>(tree) }
                else { out.is_err() && out->Err_0@=="reconstructed Git tree identity mismatch"@ }
        },
{
    if size>limit {return Err("reconstructed Git tree exceeds output limit".to_string());}
    let actual=hash(&tree)?;
    assert(hash.ensures((&tree,),Ok(actual)));
    if actual.as_str()!=expected {return Err("reconstructed Git tree identity mismatch".to_string());}
    Ok(tree)
}

pub(crate) fn required_field<T>(value:Option<T>, missing:&'static str) -> (out:Result<T,&'static str>)
    ensures out==match value { Some(v)=>Ok::<T,&str>(v), None=>Err::<T,&str>(missing) },
{
    match value { Some(v)=>Ok(v), None=>Err(missing) }
}


fn metadata_fields<'a,F:FnOnce()->String>(a:Option<&'a str>, b:Option<&'a str>,
    c:Option<&'a str>, extra:Option<&'a str>, invalid:F)
    -> (out:Result<[&'a str;3],String>)
    requires invalid.requires(()),
    ensures match (a,b,c,extra) {
        (Some(x),Some(y),Some(z),None)=>out.is_ok() && out->Ok_0@==seq![x,y,z],
        _=>out.is_err() && invalid.ensures((),out->Err_0),
    },
{
    match (a,b,c,extra) {
        (Some(x),Some(y),Some(z),None)=>Ok([x,y,z]),
        _=>Err(invalid()),
    }
}

fn artifact_paths<'a,F:Fn(usize)->Option<&'a str>>(count:usize, read:F)
    -> (out:Result<Vec<&'a str>,String>)
    requires forall|i:usize| i<count ==> read.requires((i,)),
    ensures match out {
        Ok(paths)=>paths.len()==count &&
            forall|i:usize| i<count ==> read.ensures((i,),Some(#[trigger] paths@[i as int])),
        Err(e)=>e@=="missing artifact path"@ && exists|paths:Seq<&'a str>| paths.len()<count &&
            #[trigger] read.ensures((paths.len() as usize,),None) &&
            forall|j:usize| j<paths.len() ==> read.ensures((j,),Some(#[trigger] paths[j as int])),
    },
{
    let mut paths=Vec::new();
    let mut i=0usize;
    while i<count
        invariant i<=count, paths.len()==i,
            forall|j:usize| j<count ==> read.requires((j,)),
            forall|j:usize| j<i ==> read.ensures((j,),Some(#[trigger] paths@[j as int])),
        decreases count-i,
    {
        let Some(path)=read(i) else {
            assert(read.ensures((paths@.len() as usize,),None));
            return Err("missing artifact path".to_string());
        };
        paths.push(path);
        i+=1;
    }
    Ok(paths)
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

fn blob_length<F:FnOnce()->Option<(usize,String)>>(oid:&str, kind:&str, size:&str,
    width:usize, expected:usize, parse:F) -> (out:Result<usize,String>)
    requires parse.requires(()),
    ensures if kind@!="blob"@ {out.is_err() && out->Err_0@=="expected Git blob metadata"@}
        else if !git_oid(oid.spec_bytes()) {
            out.is_err() && out->Err_0@=="expected full nonzero lowercase commit OID"@
        } else {
            (parse.ensures((),None) && out.is_err() && out->Err_0@=="invalid blob byte count"@) ||
            exists|n:usize,canonical:String| #[trigger] parse.ensures((),Some((n,canonical))) &&
                if width==expected && size@==canonical@ {out==Ok::<usize,String>(n)}
                else {out.is_err() && out->Err_0@=="invalid Git object metadata width or byte count"@}
        },
{
    if kind!="blob" {return Err("expected Git blob metadata".to_string());}
    full_oid(oid)?;
    let Some((length,canonical))=parse() else {return Err("invalid blob byte count".to_string());};
    if !git_metadata(width,expected,size,&canonical) {
        return Err("invalid Git object metadata width or byte count".to_string());
    }
    Ok(length)
}

fn metadata_text<'a,F:FnOnce(&'a str)->&'a str>(text:Option<&'a str>,batch:bool,strip:F)
    -> (out:Result<&'a str,String>)
    requires forall|s:&'a str| s.spec_bytes().len()>0 && s.spec_bytes().last()==10 ==> strip.requires((s,)),
    ensures match text {
        None=>out.is_err() && out->Err_0@==if batch {"invalid Git batch metadata"@} else {"invalid Git blob metadata"@},
        Some(s)=>if s.spec_bytes().len()>0 && s.spec_bytes().last()==10 {
            out.is_ok() && strip.ensures((s,),out->Ok_0)
        } else {
            out.is_err() && out->Err_0@==if batch {"incomplete Git batch metadata"@} else {"incomplete Git blob metadata"@}
        },
    },
{
    let Some(s)=text else {
        return Err(if batch {"invalid Git batch metadata".to_string()} else {"invalid Git blob metadata".to_string()});
    };
    let bytes=s.as_bytes();
    if bytes.len()==0 || bytes[bytes.len()-1]!=10 {
        return Err(if batch {"incomplete Git batch metadata".to_string()} else {"incomplete Git blob metadata".to_string()});
    }
    Ok(strip(s))
}

fn input_budget(limit:usize) -> (out:Result<(),String>)
    ensures if 1<=limit<=67108864 {out.is_ok()}
        else {out.is_err() && out->Err_0@=="invalid immutable input limit"@},
{
    if valid_input_limit(limit) {Ok(())} else {Err("invalid immutable input limit".to_string())}
}

/// Only the checked bytes may escape. Even an empty object needs a positive
/// transport bound. Its declared length is still checked by the verifier.
fn checked_payload<B,R,V,E>(length:usize,limit:usize,read:R,verify:V,excess:E)
    -> (out:Result<B,String>)
    where R:FnOnce(usize)->Result<B,String>, V:FnOnce(&B)->Result<(),String>, E:FnOnce()->String,
    requires forall|n:usize| n>0 ==> read.requires((n,)),
        forall|b:&B| verify.requires((b,)), excess.requires(()),
    ensures if length>limit {out.is_err() && excess.ensures((),out->Err_0)}
        else {
            let n=if length==0 {1usize} else {length};
            match out {
                Ok(b)=>read.ensures((n,),Ok(b)) && verify.ensures((&b,),Ok(())),
                Err(e)=>read.ensures((n,),Err(e)) || exists|b:B| read.ensures((n,),Ok(b)) &&
                    #[trigger] verify.ensures((&b,),Err(e)),
            }
        },
{
    let Some(bound)=object_transport(length,limit) else {return Err(excess());};
    let bytes=read(bound)?;
    verify(&bytes)?;
    Ok(bytes)
}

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

fn registry_transport<S,T,A,B>(source:S,count:usize,limit:usize,show:A,batch:B)
    -> (out:Result<T,String>)
    where A:FnOnce(S)->Result<T,String>, B:FnOnce(S)->Result<T,String>,
    requires show.requires((source,)), batch.requires((source,)),
    ensures if count>=3 && (count*91<=limit || limit==usize::MAX) {
        batch.ensures((source,),out)
    } else {show.ensures((source,),out)},
{
    if use_batch(count,limit) {batch(source)} else {show(source)}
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

spec fn header_span(bytes:Seq<u8>, start:usize, end:usize, next:usize) -> bool {
    start<end<=bytes.len() &&
    (if end==bytes.len() {next==end} else {bytes[end as int]==10 && next==end+1}) &&
    forall|j:int| start<=j<end ==> #[trigger] bytes[j]!=10
}

fn header_bounds(bytes:&[u8],start:usize) -> (out:(usize,usize))
    requires start<bytes.len(), bytes@[start as int]!=10,
    ensures header_span(bytes@,start,out.0,out.1), start<out.0<=out.1<=bytes.len(),
{
    let mut end=start+1;
    while end<bytes.len()
        invariant start<end<=bytes.len(),
            forall|j:int| start<=j<end ==> #[trigger] bytes@[j]!=10,
        decreases bytes.len()-end,
    {
        if bytes[end]==10 {return (end,end+1);}
        end+=1;
    }
    (end,end)
}

#[verifier::prophetic]
spec fn header_prefix<'a,S,F:Fn(S,&'a [u8])->Result<S,String>>(bytes:Seq<u8>, initial:S,
    at:usize, state:S, visit:F) -> bool
    decreases at,
{
    if at==0 {initial==state} else {
        exists|start:usize,end:usize,s:S,line:&'a [u8]| start<at &&
            #[trigger] header_span(bytes,start,end,at) &&
            line@==bytes.subrange(start as int,end as int) &&
            #[trigger] visit.ensures((s,line),Ok(state)) &&
            header_prefix(bytes,initial,start,s,visit)
    }
}

#[verifier::prophetic]
spec fn headers_complete<'a,S,F:Fn(S,&'a [u8])->Result<S,String>>(bytes:Seq<u8>, initial:S,
    at:usize, state:S, visit:F) -> bool
{
    at<=bytes.len() && header_prefix(bytes,initial,at,state,visit)
        && (at==bytes.len() || bytes[at as int]==10)
}

/// Only commit headers are records. A blank line ends the walk even if the
/// message contains further parent lines or non-UTF-8 bytes.
fn walk_headers<'a,S,F:Fn(S,&'a [u8])->Result<S,String>>(bytes:&'a [u8], initial:S, visit:F)
    -> (out:Result<(usize,S),String>)
    requires forall|s:S,line:&'a [u8]| visit.requires((s,line)),
    ensures match out {
        Ok((at,state))=>headers_complete(bytes@,initial,at,state,visit),
        Err(e)=>exists|at:usize,end:usize,next:usize,s:S,line:&'a [u8]|
            #[trigger] header_prefix(bytes@,initial,at,s,visit) &&
            #[trigger] header_span(bytes@,at,end,next) &&
            line@==bytes@.subrange(at as int,end as int) &&
            #[trigger] visit.ensures((s,line),Err(e)),
    },
{
    let mut at=0usize;
    let mut state=initial;
    while at<bytes.len()
        invariant at<=bytes.len(), header_prefix(bytes@,initial,at,state,visit),
            forall|s:S,line:&'a [u8]| visit.requires((s,line)),
        decreases bytes.len()-at,
    {
        if bytes[at]==10 {
            assert(headers_complete(bytes@,initial,at,state,visit));
            return Ok((at,state));
        }
        let (end,next)=header_bounds(bytes,at);
        let (prefix,_)=bytes.split_at(end);
        let (_,line)=prefix.split_at(at);
        assert(line@ =~= bytes@.subrange(at as int,end as int));
        state=visit(state,line)?;
        assert(header_prefix(bytes@,initial,next,state,visit));
        at=next;
    }
    assert(headers_complete(bytes@,initial,at,state,visit));
    Ok((at,state))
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

fn append_parent<'a,F:FnOnce(&'a [u8])->Result<&'a str,String>>(mut parents:Vec<String>,
    line:&'a [u8], decode:F) -> (out:Result<Vec<String>,String>)
    requires forall|raw:&'a [u8]| decode.requires((raw,)),
    ensures if !has_parent_prefix(line@) {out==Ok::<Vec<String>,String>(parents)} else {
        exists|raw:&'a [u8],r:Result<&'a str,String>|
            raw@==line@.subrange(7,line.len() as int) && #[trigger] decode.ensures((raw,),r) &&
            match r {
                Err(e)=>out==Err::<Vec<String>,String>(e),
                Ok(oid)=>if git_oid(oid.spec_bytes()) {
                    out.is_ok() && out->Ok_0@.len()==parents.len()+1 &&
                    out->Ok_0@.drop_last()==parents@ && out->Ok_0@.last()@==oid@
                } else {out.is_err() && out->Err_0@=="expected full nonzero lowercase commit OID"@},
            }
    },
{
    if let ParentLine::Parent(raw)=parent_header(line) {
        let oid=decode(raw)?;
        full_oid(oid)?;
        parents.push(oid.to_string());
    }
    Ok(parents)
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
#[doc(hidden)]
// verus-boundary 7cd548d5da54c5d34a3ceaf670c3bf6987ff7e7d14cb84489f20c55890e78105 Bind UTF-8 decoding of parent payloads to walk_headers and append_parent.
pub fn commit_parents(bytes: &[u8]) -> Result<Vec<String>, String> {
    let (_, parents) = walk_headers(bytes, Vec::new(), |parents, line| {
        append_parent(parents, line, |raw| {
            std::str::from_utf8(raw).map_err(|_| "invalid parent OID".to_string())
        })
    })?;
    Ok(parents)
}
#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
// verus-boundary 8ed980ad9121ab2c6d0f52648949f9672d2adcbcd9eecb6a34aba8fc62073e32 Bind required_field and artifact_paths to the original JSON array and its path fields.
pub fn artifact_directories(config: &Value) -> Result<Vec<&str>, String> {
    let items = required_field(
        config["artifacts"].as_array(),
        "missing artifact declarations",
    )?;
    artifact_paths(items.len(), |i| items[i]["path"].as_str())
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub(crate) mode: String,
    pub(crate) kind: String,
    pub(crate) oid: String,
}
#[cfg(not(verus_keep_ghost))]
pub type Tree = BTreeMap<String, Entry>;

/// Use the selected registry's exact Git directory and bytewise path order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 32e25931915bb6d48e358e3f8475a7e2e636115f9d89bdbfb3cff6e300490cb6 Bind byte-ordered Git paths to replay_entries, select_sibling and append_sibling.
pub fn filemap_siblings(root: &str, tree: &Tree) -> Result<Vec<String>, String> {
    let directory = root.rsplit_once('/').map(|(dir, _)| dir);
    let (_, paths) = crate::verified_lifecycle::replay_entries(
        (tree.iter(), Vec::new()),
        tree.len(),
        |(mut entries, paths), _| {
            let (path, entry) = entries.next().ok_or("incomplete checkout tree")?;
            let (parent, name) = path
                .rsplit_once('/')
                .map_or((None, path.as_str()), |(dir, name)| (Some(dir), name));
            let selected = select_sibling(
                parent == directory,
                path == root,
                name.as_bytes(),
                &entry.kind,
                &entry.mode,
                || format!("FILEMAP sibling is not a regular file: {path}"),
            );
            Ok::<_, String>((entries, append_sibling(paths, path, selected)?))
        },
    )?;
    Ok(paths)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d36d5f19faf9d1102dfd5152f102c4b48de4d93796569adc7243c2e9b66c125b Bind inventory_text to strict UTF-8 decoding of the entire NUL-terminated input.
pub(crate) fn records(raw: &[u8]) -> Result<&str, String> {
    inventory_text(raw, |bytes| {
        std::str::from_utf8(bytes).map_err(|_| "non-UTF8 Git inventory".into())
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5319c325f3a0aa350a83ae1d575948ef5ad4d116185b1c2615ceccf9dd777b1b Bind required_field and metadata_fields to tab and nonempty space-separated tokens before relative_path.
pub(crate) fn fields<'a>(line: &'a str, what: &str) -> Result<([&'a str; 3], &'a str), String> {
    let (meta, path) = required_field(line.split_once('\t'), "row")
        .map_err(|what_failed| format!("invalid Git {what} {what_failed}"))?;
    let mut tokens = meta.split(' ').filter(|field| !field.is_empty());
    let tokens = metadata_fields(
        tokens.next(),
        tokens.next(),
        tokens.next(),
        tokens.next(),
        || format!("invalid Git {what} metadata"),
    )?;
    relative_path(path)?;
    Ok((tokens, path))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7da261d2d901c5a6bbabb038c08e86b17eb149d51c97012270724807c68f4b38 Bind walk_nul and tree_entry to validated fields and ordered Git tree insertion.
pub fn parse_tree(raw: &[u8]) -> Result<Tree, String> {
    let text = records(raw)?;
    walk_nul(raw, false, false, Tree::new(), |mut tree, start, end| {
        let ([mode, kind, oid], path) = fields(&text[start..end], "tree")?;
        tree_entry(oid, || {
            tree.insert(
                path.to_owned(),
                Entry {
                    mode: mode.into(),
                    kind: kind.into(),
                    oid: oid.into(),
                },
            )
            .is_none()
        })?;
        Ok(tree)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6580cb88a62f98d75053bc9c4f4875d9e957e8411c05ef1c59af78dea4f97d42 Count native ls-tree -rz bytes, including two spaces, tab and NUL per entry, for tree_basis and verified_inventory.
pub(crate) fn listing_size(tree: &Tree) -> usize {
    tree.iter()
        .map(|(path, e)| path.len() + e.mode.len() + e.kind.len() + e.oid.len() + 4)
        .sum()
}

/// Hash children before their parents. Git sorts directory names as if
/// suffixed with '/', but writes the entry without that final slash.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 468358b20324c0f77c5fb79a942405a3ee1c19915b3c386f9fa6ad163b438d7c Serialize Git entries in byte order. Bind directory_matches to every non-root subtree and its computed SHA-1 or SHA-256 object name.
fn tree_digest(tree: &Tree, width: usize, directories: Option<&Tree>) -> Result<String, String> {
    // Recursive leaf listings omit explicit empty subtrees and their ancestors.
    let prefixes: Vec<_> = directories
        .into_iter()
        .flat_map(Tree::keys)
        .map(|path| format!("{path}/"))
        .collect();
    let mut dirs = BTreeMap::from([("", BTreeMap::new())]);
    for prefix in &prefixes {
        dirs.entry(prefix.as_str()).or_default();
    }
    for (path, entry) in tree {
        crate::verified_lifecycle::require_match(
            entry.oid.len() == width && delta_kind(&entry.mode) == Some(entry.kind.as_str()),
            "inconsistent Git tree entry",
        )?;
        let (prefix, name) = path.split_at(path.rfind('/').map_or(0, |i| i + 1));
        let raw = hex::decode(&entry.oid).map_err(|e| e.to_string())?;
        dirs.entry(prefix)
            .or_default()
            .insert(name, (entry.mode.as_str(), raw));
    }
    while let Some((prefix, entries)) = dirs.pop_last() {
        let mut raw = Vec::new();
        for (name, (mode, oid)) in entries {
            raw.extend_from_slice(format!("{mode} {}\0", name.trim_end_matches('/')).as_bytes());
            raw.extend_from_slice(&oid);
        }
        let header = format!("tree {}\0", raw.len());
        let digest = if width == 40 {
            sha1::Sha1::new()
                .chain_update(header)
                .chain_update(raw)
                .finalize()
                .to_vec()
        } else {
            Sha256::new()
                .chain_update(header)
                .chain_update(raw)
                .finalize()
                .to_vec()
        };
        let Some(parent) = prefix.strip_suffix('/') else {
            return Ok(hex::encode(digest));
        };
        if let Some(declared) = directories {
            let row = declared
                .get(parent)
                .map(|e| (e.mode.as_str(), e.kind.as_str(), e.oid.as_str()));
            crate::verified_lifecycle::require_match(
                directory_matches(row, &hex::encode(&digest), tree.contains_key(parent)),
                "inconsistent Git directory evidence",
            )?;
        }
        let (dir, name) = prefix.split_at(parent.rfind('/').map_or(0, |i| i + 1));
        dirs.entry(dir).or_default().insert(name, ("40000", digest));
    }
    Err("missing Git tree root".into())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a0250eaf895bbe7ff0ac9c61c3ab06dd66f56f56281186e44edbb78ded46a046 Bind diff-tree's native NUL pairs, full OIDs and old entries to replay_entries, delta_kind and delta_status.
pub(crate) fn apply_tree_delta(base: &Tree, raw: &[u8], expected: &str) -> Result<Tree, String> {
    full_oid(expected)?;
    let fields = records(raw)?.split_terminator('\0');
    let count = fields.clone().count().div_ceil(2);
    let zero = "0".repeat(expected.len());
    let (tree, _, _) = crate::verified_lifecycle::replay_entries(
        (base.clone(), BTreeSet::new(), fields),
        count,
        |(mut tree, mut seen, mut fields), _| {
            let invalid = "invalid Git tree delta";
            let header = fields
                .next()
                .and_then(|s| s.strip_prefix(':'))
                .ok_or(invalid)?;
            let path = fields.next().ok_or(invalid)?;
            relative_path(path)?;
            unique_entry(seen.insert(path), "duplicate Git tree delta path")?;
            let mut tokens = header.split(' ');
            let side = |mode: &str, oid: &str| -> Result<Option<Entry>, String> {
                if mode == "000000" && oid == zero {
                    return Ok(None);
                }
                let kind = delta_kind(mode).ok_or(invalid)?;
                full_oid(oid)?;
                crate::verified_lifecycle::require_match(oid.len() == expected.len(), invalid)?;
                Ok(Some(Entry {
                    mode: mode.into(),
                    kind: kind.into(),
                    oid: oid.into(),
                }))
            };
            let [
                Some(old_mode),
                Some(new_mode),
                Some(old_oid),
                Some(new_oid),
                Some(status),
                None,
            ] = std::array::from_fn(|_| tokens.next())
            else {
                return Err(invalid.to_string());
            };
            let old = side(old_mode, old_oid)?;
            let new = side(new_mode, new_oid)?;
            crate::verified_lifecycle::require_match(
                delta_status(
                    status,
                    old.is_some(),
                    new.is_some(),
                    old_mode.get(..2) != new_mode.get(..2),
                    old != new,
                ),
                invalid,
            )?;
            crate::verified_lifecycle::require_match(
                tree.remove(path) == old,
                "Git tree delta source mismatch",
            )?;
            if let Some(entry) = new {
                tree.insert(path.into(), entry);
            }
            Ok::<_, String>((tree, seen, fields))
        },
    )?;
    Ok(tree)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 205aacdccafd3d6bf81c735642b7cee215cca3a826f0a7c7e3d1b54beac324a4 Bind verified_inventory and inventory_digest to the expanded listing and the optional bounded Git directory observation.
pub(crate) fn verify_tree(
    tree: Tree,
    expected: &str,
    limit: usize,
    directories: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<Tree, String> {
    let size = listing_size(&tree);
    verified_inventory(tree, size, limit, expected, |entries| {
        let leaves = tree_digest(entries, expected.len(), None)?;
        inventory_digest(leaves, expected, || {
            let declared = parse_tree(&directories()?)?;
            tree_digest(entries, expected.len(), Some(&declared))
        })
    })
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
// verus-boundary 8f97d313e7cc56af028075ddbe37ab5fe70129006dfccbb474ee7edf719ced23 Use walk_nul for the index and replay_entries for the ordered tree. Bind stage identity, match_stage and mark_change to native sets and observers.
pub fn checkout_changes_with_gitlinks(
    root: &Path,
    expected: &Tree,
    index: &[u8],
    mut gitlink_matches: impl FnMut(&str, &str) -> Result<bool, String>,
) -> Result<Vec<String>, String> {
    let text = records(index)?;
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
#[doc(hidden)]
// verus-boundary 3a3a0b802e7c31dda9b6f47e67cf9117c029bead2ab6ee56e2bd9cf14fcbde1e Bind walk_nul and declaration to the original row separator, relative path check and distinct native sets.
pub fn gitmodule_paths(config: &[u8]) -> Result<BTreeSet<&str>, String> {
    let text = records(config)?;
    let (_, paths) = walk_nul(
        config,
        false,
        false,
        (BTreeSet::new(), BTreeSet::new()),
        |(mut keys, mut paths), start, end| {
            declaration(
                text[start..end].split_once('\n'),
                relative_path,
                |key| keys.insert(key),
                |path| paths.insert(path),
            )?;
            Ok::<_, String>((keys, paths))
        },
    )?;
    Ok(paths)
}

/// Observe a declared gitlink as a separate checkout at the pinned commit.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 98256a9ba6d76d41d33c60582d537acebfd0d22fff8f159f84392eb33af7efd5 Bind module_path, module_checkout and module_tip to native metadata and Git. Feed the complete index to walk_nul and module_row before module_status.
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
                    let text = records(&index)?;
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
    // verus-boundary 8900702483e847e4550fd0058e0eebc073eaf4fb4cfe1a610640c36f92ff0097 Supply literal space fields to metadata_fields and bind checked decimal parsing and rendering to blob_length.
    fn metadata(line: &str, hash_width: usize) -> Result<Self, String> {
        let mut fields = line.split(' ');
        let [oid, kind, size] = metadata_fields(
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            || "expected Git blob metadata".to_string(),
        )?;
        let length = blob_length(oid, kind, size, oid.len(), hash_width, || {
            size.parse::<usize>().ok().map(|n| (n, n.to_string()))
        })?;
        Ok(Self {
            oid: oid.into(),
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
// verus-boundary c4c431e11e4f173c0ab69ba1964e9d56ea942f94c4106822c8e734e025aecfd6 Bind input_budget, metadata_text and checked_payload to Git metadata, the bounded original read and digest comparison.
pub fn acquire_immutable_input(
    oid: &str,
    path: &str,
    limit: usize,
    mut git: impl FnMut(&[&str], &[u8], Option<usize>) -> Result<Vec<u8>, String>,
) -> Result<Vec<u8>, String> {
    full_oid(oid)?;
    relative_path(path)?;
    input_budget(limit)?;
    let input = format!("{oid}:{path}\0");
    let bytes = git(&["cat-file", "--batch-check", "-z"], input.as_bytes(), None)?;
    let line = metadata_text(std::str::from_utf8(&bytes).ok(), false, |text| {
        &text[..text.len() - 1]
    })?;
    let blob = Blob::metadata(line, oid.len())?;
    checked_payload(
        blob.length,
        limit,
        |bound| git(&["cat-file", "blob", &blob.oid], &[], Some(bound)),
        |bytes| blob.verify(bytes),
        || {
            format!(
                "immutable input {path} has {} bytes; declared limit is {limit}",
                blob.length
            )
        },
    )
}

/// Use independent show calls for very small sets. Otherwise partition complete
/// cat-file frames under the same stdout bound as the caller's original Git observations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary eb4d84af0cae0e7143ecbf098feb3979c7d98948322cf5fd1a82219c345e173e Bind registry_transport, metadata_text, ordered replay, batch_count and read_batches to Git and original frame verification.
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
    registry_transport(
        &mut git,
        paths.len(),
        limit,
        |git| {
            let (_, result) = replay_entries(
                (git, Vec::with_capacity(paths.len())),
                paths.len(),
                |(git, mut result), i| {
                    let path = &paths[i];
                    let bytes = git(&["show", &format!("{oid}:{path}")], &[])?;
                    result.push((path.clone(), bytes));
                    Ok::<_, String>((git, result))
                },
            )?;
            Ok(result)
        },
        |git| {
            let input = replay_entries(String::new(), paths.len(), |mut input, i| {
                input.push_str(oid);
                input.push(':');
                input.push_str(&paths[i]);
                input.push('\n');
                Ok::<_, String>(input)
            })?;
            let bytes = git(&["cat-file", "--batch-check"], input.as_bytes())?;
            let text = metadata_text(std::str::from_utf8(&bytes).ok(), true, |text| {
                &text[..text.len() - 1]
            })?;
            let lines = text.split('\n');
            let count = lines.clone().count();
            let (_, blobs) =
                replay_entries((lines, Vec::new()), count, |(mut lines, mut blobs), _| {
                    let line = lines.next().ok_or("incomplete Git batch metadata")?;
                    blobs.push(Blob::metadata(line, oid.len())?);
                    Ok::<_, String>((lines, blobs))
                })?;
            batch_count(paths.len(), blobs.len())?;
            let (_, result) = read_batches(
                (git, Vec::with_capacity(paths.len())),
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
                            let input =
                                replay_entries(String::new(), end - first, |mut input, i| {
                                    input.push_str(&blobs[first + i].oid);
                                    input.push('\n');
                                    Ok::<_, String>(input)
                                })?;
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
        },
    )
}
