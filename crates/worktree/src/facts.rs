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

fn literal_component(part:&str) -> (ok:bool)
    ensures ok==(part@.len()!=0 && part@!="."@ && part@!=".."@),
{ !part.is_empty() && part!="." && part!=".." }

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

fn read_size(total:u64, read:Result<usize,(bool,String)>)
    -> (out:Result<Option<(usize,u64)>,String>)
    ensures match read {
        Ok(0)=>out==Ok::<Option<(usize,u64)>,String>(None),
        Ok(n)=>if total+n>u64::MAX {
            out.is_err() && out->Err_0@=="Git blob length overflow"@
        } else { out==Ok::<Option<(usize,u64)>,String>(Some((n,(total+n) as u64))) },
        Err((true,_))=>out==Ok::<Option<(usize,u64)>,String>(Some((0usize,total))),
        Err((false,e))=>out==Err::<Option<(usize,u64)>,String>(e),
    },
{
    match read {
        Ok(0)=>Ok(None),
        Ok(n)=>if n as u64>u64::MAX-total { Err("Git blob length overflow".to_string()) }
            else { Ok(Some((n,total+n as u64))) },
        Err((true,_))=>Ok(Some((0,total))),
        Err((false,e))=>Err(e),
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

pub(crate) fn valid_git_oid(bytes: &[u8]) -> (valid: bool)
    ensures valid == ((bytes.len() == 40 || bytes.len() == 64)
        && (forall|i: int| 0 <= i < bytes.len() ==> lowercase_hex(#[trigger] bytes@[i]))
        && (exists|i: int| 0 <= i < bytes.len() && #[trigger] bytes@[i] != 48)),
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
pub(crate) const LITERAL_PATHSPEC_CONTROLS: [&str; 4] = [
    "GIT_LITERAL_PATHSPECS",
    "GIT_GLOB_PATHSPECS",
    "GIT_NOGLOB_PATHSPECS",
    "GIT_ICASE_PATHSPECS",
];

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2d0b1f4d8474e7741641f99b389cb97e9ac73f83bd7f504dd70eb925f40674d1 Pass the original UTF-8 bytes to valid_git_oid with the existing Git diagnostic.
pub(crate) fn full_oid(oid: &str) -> Result<(), String> {
    if valid_git_oid(oid.as_bytes()) {
        Ok(())
    } else {
        Err("expected full nonzero lowercase commit OID".into())
    }
}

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
// verus-boundary 75b9da0dbef484d0463888b883cc7b5fc7689a558d7e279366ea9d8be74a1098 Use native suffix splitting, relative_path and literal_component before formatting literal Git exclusions.
pub(crate) fn artifact_exclusions(artifacts: &[&str]) -> Vec<String> {
    artifacts
        .iter()
        .filter_map(|prefix| {
            let path = prefix.strip_suffix('/')?;
            (relative_path(path).is_ok() && path.split('/').all(literal_component))
                .then(|| format!(":(top,exclude,literal){prefix}"))
        })
        .collect()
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
// verus-boundary 75f206b51b705df029681082a158596b315fc90197cf42ff77d68ebdbe9171fd Verify complete_inventory before UTF-8 conversion and native NUL splitting.
pub(crate) fn records(raw: &[u8]) -> Result<impl Iterator<Item = &str>, String> {
    if !complete_inventory(raw) {
        return Err("incomplete Git inventory".into());
    }
    let text = std::str::from_utf8(raw).map_err(|_| "non-UTF8 Git inventory")?;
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
// verus-boundary 5febea54c4cf8f70713f5b6488a43bc280f68c646d08cea47558db8787db2f08 Bind OS reads to read_size and hash the Git length header and admitted slices through the native digest provider.
fn blob_matches<D: Digest>(oid: &str, len: u64, mut source: impl Read) -> Result<bool, String> {
    let mut hash = D::new();
    hash.update(format!("blob {len}\0").as_bytes());
    let mut buffer = [0u8; 64 * 1024];
    let mut size = 0u64;
    while let Some((n, next)) = read_size(
        size,
        source
            .read(&mut buffer)
            .map_err(|error| (error.kind() == ErrorKind::Interrupted, error.to_string())),
    )? {
        if n == 0 {
            continue;
        }
        size = next;
        hash.update(&buffer[..n]);
    }
    if len != size {
        return Err("checkout file changed while hashing".into());
    }
    let actual: String = hash
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    Ok(actual == oid)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6153008f4a5af47a249b0af29523dac1dcbd50821a519b9f2baaaf8856cf07e6 Use blob_digest to route the input to the Git hash provider selected by OID width.
fn matches_blob(oid: &str, len: u64, source: impl Read) -> Result<bool, String> {
    blob_digest(
        oid.len(),
        source,
        |input| blob_matches::<sha1::Sha1>(oid, len, input),
        |input| blob_matches::<Sha256>(oid, len, input),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8cd2d09e669d03f4c6230c95d45d957c536520dcac4d4e0800cb68c626defb63 Supply literal parent metadata and NotFound observations to physical_directory.
fn physical(root: &Path, name: &str) -> Result<Option<PathBuf>, String> {
    let mut path = root.to_owned();
    let mut parts = Path::new(name).components().peekable();
    while let Some(component) = parts.next() {
        path.push(component);
        if parts.peek().is_some() {
            if !physical_directory(
                fs::symlink_metadata(&path)
                    .map(|m| m.is_dir())
                    .map_err(|e| (e.kind() == ErrorKind::NotFound, e.to_string())),
            )? {
                return Ok(None);
            }
        }
    }
    Ok(Some(path))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 33cf5878803c54e5438ddf6c45b3aa756e5e2196e5c3f31cc62f4359550c570e Bind regular_blob, checkout_type and opened_identity to no-follow native file opens and raw link targets.
pub(crate) fn matches(root: &Path, name: &str, entry: &Entry) -> Result<bool, String> {
    if !regular_blob(&entry.kind, &entry.mode) && !(entry.kind == "blob" && entry.mode == "120000")
    {
        return Ok(false);
    }
    let Some(path) = physical(root, name)? else {
        return Ok(false);
    };
    let before = match fs::symlink_metadata(&path) {
        Ok(m) => m,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e.to_string()),
    };
    if !checkout_type(
        &entry.mode,
        before.is_file(),
        before.mode() & 0o100 != 0,
        before.is_symlink(),
    ) {
        return Ok(false);
    }
    if entry.mode == "120000" {
        let target = fs::read_link(path).map_err(|e| e.to_string())?;
        let bytes = target.as_os_str().as_bytes();
        return matches_blob(&entry.oid, bytes.len() as u64, bytes);
    }
    let file = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|e| e.to_string())?;
    let opened = file.metadata().map_err(|e| e.to_string())?;
    if !opened_identity(
        (before.dev(), before.ino(), before.len(), before.mode()),
        (opened.dev(), opened.ino(), opened.len(), opened.mode()),
        opened.is_file(),
    ) {
        return Err(format!(
            "checkout file identity changed while opening: {name}"
        ));
    }
    matches_blob(&entry.oid, opened.len(), file)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9f635a58a1936b9667a33233126028edcdf5bc84c626c18f18409797d3aeabb7 Run checkout_changes_with_gitlinks without authority to admit separate Git repositories.
pub fn checkout_changes(root: &Path, expected: &Tree, index: &[u8]) -> Result<Vec<String>, String> {
    checkout_changes_with_gitlinks(root, expected, index, |_, _| Ok(false))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b8b8eefcb8be0eecb74b4267b4bda182704b568a9cf29fbe5df8c27fa82f69f5 Bind native ordered sets to index_entry_changed, unique_entry and match_stage using the supplied gitlink observer.
pub fn checkout_changes_with_gitlinks(
    root: &Path,
    expected: &Tree,
    index: &[u8],
    mut gitlink_matches: impl FnMut(&str, &str) -> Result<bool, String>,
) -> Result<Vec<String>, String> {
    let mut stages = BTreeSet::new();
    let mut changed = BTreeSet::new();
    for row in records(index)? {
        let ([mode, oid, stage], path) = fields(row, "index")?;
        full_oid(oid)?;
        let tree = expected
            .get(path)
            .map(|entry| (entry.mode.as_str(), entry.oid.as_str()));
        let differs = crate::verified_lifecycle::index_entry_changed(stage, mode, oid, tree)?;
        unique_entry(stages.insert((path, stage)), "duplicate Git index stage")?;
        if differs {
            changed.insert(path.to_owned());
        }
    }
    for (path, entry) in expected {
        let matched = match_stage(
            stages.contains(&(path.as_str(), "0")),
            &entry.mode,
            &entry.kind,
            changed.contains(path),
            || gitlink_matches(path, &entry.oid),
            || matches(root, path, entry),
        )?;
        if !matched {
            changed.insert(path.clone());
        }
    }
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
// verus-boundary 4e27b6e6ccdc7dcb75e2007f1e850b6aa0f186f329d8b918b67a656739036c9f Bind physical_directory, gitlink_state, gitlink_identity and gitlink_stage to raw Git and filesystem observations.
pub fn gitlink_checkout_matches(
    root: &Path,
    name: &str,
    oid: &str,
    mut git: impl FnMut(&Path, &[&str]) -> Result<Vec<u8>, String>,
) -> Result<bool, String> {
    relative_path(name)?;
    let Some(path) = physical(root, name)? else {
        return Ok(false);
    };
    if !physical_directory(
        fs::symlink_metadata(&path)
            .map(|m| m.is_dir())
            .map_err(|e| (e.kind() == ErrorKind::NotFound, e.to_string())),
    )? {
        return Ok(false);
    }
    match gitlink_state(
        fs::symlink_metadata(path.join(".git"))
            .map(|m| (m.is_file(), m.is_dir()))
            .map_err(|e| (e.kind() == ErrorKind::NotFound, e.to_string())),
    )? {
        GitlinkState::Observe => (),
        GitlinkState::Reject => return Ok(false),
        GitlinkState::EmptyDirectory => {
            return Ok(fs::read_dir(&path)
                .map_err(|e| e.to_string())?
                .next()
                .transpose()
                .map_err(|e| e.to_string())?
                .is_none());
        }
    }
    let identity = git(&path, &["rev-parse", "--show-toplevel", "HEAD^{commit}"])?;
    let identity = std::str::from_utf8(&identity).map_err(|_| "invalid Git submodule identity")?;
    let Some((top, head)) = identity.strip_suffix('\n').and_then(|s| s.split_once('\n')) else {
        return Err("incomplete Git submodule identity".into());
    };
    full_oid(head)?;
    if !gitlink_identity(path == Path::new(top), head, oid) {
        return Ok(false);
    }
    // Hidden index entries can suppress dirt in status. Nested gitlinks have
    // their own checkout boundary and are outside this observation.
    let index = git(&path, &["ls-files", "-v", "--stage", "-z"])?;
    for row in records(&index)? {
        let Some(entry) = row.strip_prefix("H ") else {
            return Ok(false);
        };
        let ([mode, _, stage], _) = fields(entry, "submodule index")?;
        if !gitlink_stage(mode, stage) {
            return Ok(false);
        }
    }
    let status = git(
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
    )?;
    Ok(status.is_empty())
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
// verus-boundary 512a875bf5ff5ac7983650429d261d0bb88a151233fa9b57882da70d8f75ab8c Bind unique_entry, use_batch, packed_count, read_batches and frame to Git transport and verify each framed object.
pub fn acquire_registry_blobs(
    oid: &str,
    paths: &[String],
    limit: usize,
    mut git: impl FnMut(&[&str], &[u8]) -> Result<Vec<u8>, String>,
) -> Result<Vec<(String, Vec<u8>)>, String> {
    full_oid(oid)?;
    let mut seen = BTreeSet::new();
    for path in paths {
        relative_path(path)?;
        unique_entry(seen.insert(path), "duplicate registered blob path")?;
    }
    if !use_batch(paths.len(), limit) {
        return paths
            .iter()
            .map(|path| Ok((path.clone(), git(&["show", &format!("{oid}:{path}")], &[])?)))
            .collect();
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
    if blobs.len() != paths.len() {
        return Err("Git batch metadata count differs from requested paths".into());
    }
    let (_, result) = read_batches(
        (&mut git, Vec::with_capacity(paths.len())),
        paths.len(),
        limit,
        |first, i| {
            let blob = &blobs[first + i];
            (blob.header().len(), blob.length)
        },
        |(git, mut result), first, end| {
            if end - first == 1 {
                let path = &paths[first];
                let bytes = git(&["show", &format!("{oid}:{path}")], &[])?;
                blobs[first].verify(&bytes)?;
                result.push((path.clone(), bytes));
                return Ok((git, result));
            }
            let input = blobs[first..end]
                .iter()
                .map(|blob| format!("{}\n", blob.oid))
                .collect::<String>();
            let original = git(&["cat-file", "--batch"], input.as_bytes())?;
            let mut cursor = original.as_slice();
            for (blob, path) in blobs[first..end].iter().zip(&paths[first..end]) {
                let (bytes, tail) = frame(cursor, blob.header().as_bytes(), blob.length)?;
                cursor = tail;
                blob.verify(bytes)?;
                result.push((path.clone(), bytes.to_vec()));
            }
            if !cursor.is_empty() {
                return Err("trailing Git batch bytes".into());
            }
            Ok((git, result))
        },
    )?;
    Ok(result)
}
