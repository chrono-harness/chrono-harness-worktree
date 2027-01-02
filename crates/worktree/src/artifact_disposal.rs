//! Explicit directory disposal shared by legacy checkout cleanup and lifecycle cleanup.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{has_prefix, prefix};
#[cfg(not(verus_keep_ghost))]
use crate::verified_owner_publication::has_prefix;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Registered directory names can have multiple trailing slashes.
pub fn disposal_directory(name: &[u8]) -> (directory: &[u8])
    ensures
        directory@ == name@.subrange(0, directory@.len() as int),
        directory@.len() <= name@.len(),
        directory@.len() == 0 || directory@.last() != 47u8,
        forall|i: int| directory@.len() <= i < name@.len() ==> name@[i] == 47u8,
{
    let mut end = name.len();
    while end > 0 && name[end - 1] == 47u8
        invariant
            end <= name.len(),
            forall|i: int| end <= i < name.len() ==> name@[i] == 47u8,
        decreases end,
    { end -= 1; }
    name.split_at(end).0
}

pub fn contains_source(directory: &[u8], path: &[u8]) -> (retained: bool)
    ensures retained <==> (prefix(path@, directory@)
        && (path@.len() == directory@.len() || path@[directory@.len() as int] == 47u8)),
{
    has_prefix(path, directory)
        && (path.len() == directory.len() || path[directory.len()] == 47u8)
}

/// Git errors carry their original type and value through either query.
pub fn inventory_contains_source<E, F>(index: Result<Vec<u8>, E>, deletions: F)
    -> (out: Result<bool, E>)
    where F: FnOnce() -> Result<Vec<u8>, E>,
    requires (index is Ok && index->Ok_0@.len() == 0) ==> deletions.requires(()),
    ensures match index {
        Err(error) => out == Err::<bool, E>(error),
        Ok(bytes) => if bytes@.len() != 0 { out == Ok::<bool, E>(true) }
            else { exists|observed: Result<Vec<u8>, E>| #[trigger] deletions.ensures((), observed)
                && out == match observed {
                    Err(error) => Err::<bool, E>(error),
                    Ok(data) => Ok::<bool, E>(data@.len() != 0),
                } },
    },
{
    match index {
        Err(error) => Err(error),
        Ok(bytes) => {
            if !bytes.is_empty() { return Ok(true); }
            match deletions() {
                Err(error) => Err(error),
                Ok(data) => Ok(!data.is_empty()),
            }
        },
    }
}
pub fn source_repository<E>(observed:Result<(),(bool,E)>) -> (out:Result<bool,E>)
    ensures out == match observed {
        Ok(()) => Ok(true), Err((true,_)) => Ok(false), Err((false,e)) => Err(e),
    },
{
    match observed { Ok(())=>Ok(true), Err((true,_))=>Ok(false), Err((false,e))=>Err(e) }
}

/// Only a confirmed absence of repository metadata can skip the Git inventory.
pub fn protect_source<E, Q, R>(repository: Result<bool, E>, query: Q, reject: R)
    -> (out: Result<(), E>)
    where Q: FnOnce() -> Result<bool, E>, R: FnOnce() -> E,
    requires repository == Ok::<bool, E>(true) ==> query.requires(()),
        reject.requires(()),
    ensures match repository {
        Err(e) => out == Err::<(), E>(e),
        Ok(false) => out == Ok::<(), E>(()),
        Ok(true) => exists|fact: Result<bool, E>| #[trigger] query.ensures((), fact)
            && match fact {
                Err(e) => out == Err::<(), E>(e),
                Ok(false) => out == Ok::<(), E>(()),
                Ok(true) => out.is_err() && reject.ensures((), out->Err_0),
            },
    },
{
    if repository? && query()? { Err(reject()) } else { Ok(()) }
}

pub fn physical_kind(dir:bool,file:bool,link:bool) -> (label:&'static str)
    ensures label == if dir { "directory" } else if file { "file" } else if link { "link" } else { "special" },
{
    if dir { "directory" } else if file { "file" } else if link { "link" } else { "special" }
}

pub fn remove_bound<B:FnOnce()->Result<(),String>,I:FnOnce()->Result<bool,String>,
    R:FnOnce(bool)->Result<(),String>>(dir:bool,file:bool,link:bool,before:B,identity:I,remove:R)
    -> (out:Result<(),String>)
    requires before.requires(()),identity.requires(()),remove.requires((dir,)),
    ensures if !dir && !file && !link {out.is_err() && out->Err_0@ == "artifact contains a special file; preserve it"@}
        else {(out.is_err() && before.ensures((),out)) ||
            (before.ensures((),Ok(())) && ((out.is_err() && identity.ensures((),Err(out->Err_0))) ||
                (identity.ensures((),Ok(false)) && out.is_err() && out->Err_0@ == "artifact identity changed before effect"@) ||
                (identity.ensures((),Ok(true)) && remove.ensures((dir,),out))))},
{
    if !dir && !file && !link { return Err("artifact contains a special file; preserve it".to_string()); }
    before()?;
    if !identity()? { return Err("artifact identity changed before effect".to_string()); }
    remove(dir)
}
pub fn artifact_registered<F:Fn(usize)->bool>(count:usize,matches:F) -> (found:bool)
    requires forall|i:usize| i<count ==> matches.requires((i,)),
    ensures if found { exists|i:usize| i<count && #[trigger] matches.ensures((i,),true) }
        else { forall|i:usize| i<count ==> #[trigger] matches.ensures((i,),false) },
{
    let mut i=0usize;
    while i<count
        invariant i<=count,forall|j:usize| j<count ==> matches.requires((j,)),
            forall|j:usize| j<i ==> matches.ensures((j,),false),
        decreases count-i,
    {
        if matches(i) { return true; }
        i+=1;
    }
    false
}

pub fn physical_directory<F:FnOnce()->String>(kind:Result<Option<bool>,String>,invalid:F) -> (out:Result<bool,String>)
    requires invalid.requires(()),
    ensures match kind {
        Err(e)=>out==Err(e), Ok(None)=>out==Ok(false), Ok(Some(true))=>out==Ok(true),
        Ok(Some(false))=>out.is_err() && invalid.ensures((),out->Err_0),
    },
{
    match kind? { None=>Ok(false), Some(true)=>Ok(true), Some(false)=>Err(invalid()) }
}

pub fn add_measure(total:u64,amount:u64,error:&'static str) -> (out:Result<u64,&'static str>)
    ensures if total as int + amount as int > u64::MAX as int { out == Err(error) }
        else { out.is_ok() && out->Ok_0 as int == total as int + amount as int },
{
    if amount > u64::MAX-total { return Err(error); }
    Ok(total+amount)
}

pub fn allocation_bytes(blocks:u64) -> (out:Result<u64,&'static str>)
    ensures if blocks as int * 512 > u64::MAX as int { out == Err("artifact allocation overflow") }
        else { out.is_ok() && out->Ok_0 as int == blocks as int * 512 },
{
    if blocks > u64::MAX/512 { return Err("artifact allocation overflow"); }
    Ok(blocks*512)
}

pub open spec fn leaf_result(allow_sockets:bool,socket:bool,file:bool,link:bool,
    sockets:u64,entries:u64,bytes:u64,length:u64) -> Result<(u64,u64,u64),&'static str> {
    if allow_sockets && socket && sockets==u64::MAX { Err("artifact socket count overflow") }
    else if !(allow_sockets && socket) && !file && !link { Err("artifact contains a special file; preserve it") }
    else if entries==u64::MAX { Err("artifact count overflow") }
    else if bytes as int + length as int > u64::MAX as int { Err("artifact byte count overflow") }
    else { Ok(((sockets + if allow_sockets && socket {1int} else {0int}) as u64,
        (entries+1) as u64,(bytes+length) as u64)) }
}

pub fn measure_leaf(allow_sockets:bool,socket:bool,file:bool,link:bool,
    sockets:u64,entries:u64,bytes:u64,length:u64) -> (out:Result<(u64,u64,u64),&'static str>)
    ensures out==leaf_result(allow_sockets,socket,file,link,sockets,entries,bytes,length),
{
    let count=if allow_sockets && socket {
        add_measure(sockets,1,"artifact socket count overflow")?
    } else {
        if !file && !link { return Err("artifact contains a special file; preserve it"); }
        sockets
    };
    Ok((count,add_measure(entries,1,"artifact count overflow")?,
        add_measure(bytes,length,"artifact byte count overflow")?))
}

pub fn observed_metadata<T,E>(metadata:Result<T,(bool,E)>) -> (out:Result<Option<T>,E>)
    ensures out==match metadata {
        Ok(m)=>Ok(Some(m)), Err((true,_))=>Ok(None), Err((false,e))=>Err(e),
    },
{
    match metadata {
        Ok(m)=>Ok(Some(m)), Err((true,_))=>Ok(None), Err((false,e))=>Err(e),
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug,Default,PartialEq,Eq))]
pub struct Usage {
    pub entries:u64, pub bytes:u64, pub blocks:u64, pub sockets:u64,
}

pub struct ObservedFile {
    pub blocks:u64, pub length:u64, pub directory:bool, pub socket:bool, pub fifo:bool, pub file:bool, pub link:bool,
}

/// Account for the node before descending. Only observation admits FIFOs and sockets.
pub fn measure_node<D,F:FnOnce()->Result<D,String>>(start:Usage, observation:bool,
    observed:Result<Option<ObservedFile>,String>, children:F)
    -> (out:Result<(Usage,Option<D>),String>)
    requires children.requires(()),
    ensures match observed {
        Err(e)=>out==Err(e),
        Ok(None)=>out==Ok((start,None)),
        Ok(Some(m))=>{
            let blocks=start.blocks as int+m.blocks as int;
            if blocks>u64::MAX as int { out.is_err() && out->Err_0@=="artifact allocation overflow"@ }
            else if m.directory {
                match out {
                    Err(e)=>children.ensures((),Err(e)),
                    Ok((u,Some(d)))=>children.ensures((),Ok(d)) && u.blocks==blocks &&
                        u.entries==start.entries && u.bytes==start.bytes && u.sockets==start.sockets,
                    _=>false,
                }
            } else {
                match leaf_result(observation,m.socket,m.file || (observation && m.fifo),m.link,start.sockets,start.entries,start.bytes,m.length) {
                    Err(e)=>out.is_err() && out->Err_0@==e@,
                    Ok((s,n,b))=>out==Ok((Usage{entries:n,bytes:b,blocks:blocks as u64,sockets:s},None)),
                }
            }
        },
    },
{
    let Some(m)=observed? else {return Ok((start,None));};
    let blocks=match add_measure(start.blocks,m.blocks,"artifact allocation overflow") {
        Ok(b)=>b, Err(e)=>return Err(e.to_string()),
    };
    if m.directory {
        return Ok((Usage{blocks,..start},Some(children()?)));
    }
    match measure_leaf(observation,m.socket,m.file || (observation && m.fifo),m.link,start.sockets,start.entries,start.bytes,m.length) {
        Err(e)=>Err(e.to_string()),
        Ok((sockets,entries,bytes))=>Ok((Usage{entries,bytes,blocks,sockets},None)),
    }
}

/// Native enumeration supplies each batch. Only the last sibling in the
/// innermost batch may be consumed, including for sorted generation inputs.
pub(crate) struct Batches<T>(pub(crate) Vec<Vec<T>>);

impl<T> Batches<T> {
    fn active(&self) -> (yes:bool)
        ensures yes == (self.0@.len()>0),
    { !self.0.is_empty() }

    fn sibling(&mut self) -> (out:Option<T>)
        requires old(self).0@.len()>0,
        ensures final(self).0@.len()==old(self).0@.len(),
            final(self).0@.drop_last()==old(self).0@.drop_last(),
            if old(self).0@.last()@.len()==0 { out==None && final(self).0@.last()@.len()==0 }
            else { out==Some(old(self).0@.last()@.last()) &&
                final(self).0@.last()@==old(self).0@.last()@.drop_last() },
    {
        let n=self.0.len();
        self.0[n-1].pop()
    }

    fn push_batch(&mut self, children:Vec<T>)
        ensures final(self).0@==old(self).0@.push(children),
    { self.0.push(children); }

    fn close_batch(&mut self)
        requires old(self).0@.len()>0, old(self).0@.last()@.len()==0,
        ensures final(self).0@==old(self).0@.drop_last(),
    { self.0.pop(); }
}

pub fn generation_member(same_device:bool,directory:bool,file:bool,git:bool) -> (valid:bool)
    ensures valid == (same_device && (directory || file) && !git),
{
    same_device && (directory || file) && !git
}

pub fn recheck_effect<B:FnOnce()->Result<(),String>,R:FnOnce()->Result<bool,String>>(
    observed:Result<bool,String>,before:B,read:R) -> (out:Result<bool,String>)
    requires before.requires(()), read.requires(()),
    ensures if observed==Ok(true) {
        (out.is_err() && before.ensures((),Err(out->Err_0))) ||
        (before.ensures((),Ok(())) && read.ensures((),out))
    } else { out==observed },
{
    if !observed? { return Ok(false); }
    before()?;
    read()
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug,PartialEq,Eq))]
pub enum DisposalAdmission<G> {
    Absent,
    Unbound,
    Preserve(String),
    Proceed(Option<G>),
}

/// A refusal is recorded per directory. Losing an acquired guard or the
/// handed path aborts the pass before attempting to remove this directory.
/// A path omitted from a handoff still needs its parent check, never a removal lease.
pub fn admit_disposal<G,A,S,P>(present:bool, binding:Option<Option<&str>>, acquire:A, stable:S, parents:P)
    -> (out:Result<DisposalAdmission<G>,String>)
    where A:FnOnce()->Result<Option<G>,String>, S:FnOnce(&G)->Result<(),String>,
        P:FnOnce()->Result<(),String>,
    requires
        present && binding != Some(None) ==> acquire.requires(()),
        forall|g:&G| stable.requires((g,)), parents.requires(()),
    ensures if !present { out==Ok(DisposalAdmission::Absent) }
    else if binding == Some(None) {
        match out {
            Ok(DisposalAdmission::Unbound)=>parents.ensures((),Ok(())),
            Err(e)=>parents.ensures((),Err(e)),
            _=>false,
        }
    } else {
        match out {
            Ok(DisposalAdmission::Absent) | Ok(DisposalAdmission::Unbound)=>false,
            Ok(DisposalAdmission::Preserve(e))=>acquire.ensures((),Err(e)),
            Ok(DisposalAdmission::Proceed(held))=>acquire.ensures((),Ok(held)) &&
                (held.is_none() || stable.ensures((&held->Some_0,),Ok(()))) &&
                (binding.is_none() || parents.ensures((),Ok(()))),
            Err(e)=>exists|held:Option<G>| #[trigger] acquire.ensures((),Ok(held)) && (
                (held.is_some() && stable.ensures((&held->Some_0,),Err(e))) ||
                ((held.is_none() || stable.ensures((&held->Some_0,),Ok(()))) &&
                    binding.is_some() && parents.ensures((),Err(e)))),
        }
    },
{
    if !present { return Ok(DisposalAdmission::Absent); }
    if let Some(None) = binding {
        parents()?;
        return Ok(DisposalAdmission::Unbound);
    }
    let held=match acquire() {
        Err(e)=>return Ok(DisposalAdmission::Preserve(e)),
        Ok(held)=>held,
    };
    assert(acquire.ensures((),Ok(held)));
    if let Some(guard)=&held { stable(guard)?; }
    if binding.is_some() { parents()?; }
    Ok(DisposalAdmission::Proceed(held))
}

/// None means no handoff was requested. Some(None) means the handed inventory
/// did not contain this path and must not authorize removal.
pub fn remove_generation<F: FnOnce() -> Result<String, String>, R: FnOnce() -> Result<(), String>>(
    handed: Option<Option<&str>>, read: F, remove: R,
) -> (out: Result<Option<String>, String>)
    requires
        handed.is_some() && handed->Some_0.is_some() ==> read.requires(()),
        handed != Some(None) ==> remove.requires(()),
    ensures
        match out {
            Ok(Some(reason)) =>
                (reason@ == "artifact absent at handoff or generation changed"@ &&
                    (handed == Some(None) || (handed.is_some() && handed->Some_0.is_some() &&
                        exists|actual: String| #[trigger] read.ensures((), Ok(actual))
                            && actual@ != (handed->Some_0->Some_0)@))) ||
                (handed.is_some() && handed->Some_0.is_some() && read.ensures((), Err(reason))),
            _ => (handed.is_none() || (handed.is_some() && handed->Some_0.is_some() &&
                exists|actual: String| #[trigger] read.ensures((), Ok(actual))
                    && actual@ == (handed->Some_0->Some_0)@)) &&
                remove.ensures((), match out { Err(e) => Err(e), _ => Ok(()) }),
        },
{
    if let Some(binding) = handed {
        let changed = "artifact absent at handoff or generation changed";
        let Some(expected) = binding else { return Ok(Some(changed.to_string())); };
        let actual = match read() {
            Ok(value) => value,
            Err(e) => return Ok(Some(e)),
        };
        if actual.as_str() != expected { return Ok(Some(changed.to_string())); }
    }
    remove()?;
    Ok(None)
}

pub fn verified_removal<E,F:FnOnce()->Result<bool,E>,R:FnOnce()->E>(effect:Result<(),E>,present:F,remaining:R)
    -> (out:Result<(),E>)
    requires present.requires(()), remaining.requires(()),
    ensures match effect {
        Err(e)=>out==Err(e),
        Ok(())=>match out {
            Ok(())=>present.ensures((),Ok(false)),
            Err(e)=>present.ensures((),Err(e)) || (remaining.ensures((),e) && present.ensures((),Ok(true))),
        },
    },
{
    effect?;
    if present()? { return Err(remaining()); }
    Ok(())
}
pub trait SourcePaths<'a> {
    spec fn pending(&self) -> Seq<&'a [u8]>;
    fn next_path(&mut self) -> (out:Option<&'a [u8]>)
        ensures match out {
            None=>old(self).pending().len()==0,
            Some(s)=>old(self).pending().len()>0 && s==old(self).pending()[0] &&
                final(self).pending()==old(self).pending().drop_first(),
        };
}

pub open spec fn member_path(directory:&[u8],path:&[u8]) -> bool {
    prefix(path@,directory@) && (path.len()==directory.len() || path@[directory.len() as int]==47u8)
}

pub fn contains_any<'a,I:SourcePaths<'a>>(directory:&[u8],paths:I) -> (found:bool)
    ensures found == exists|i:int| 0<=i<paths.pending().len() &&
        #[trigger] member_path(directory,paths.pending()[i]),
{
    let mut it=paths;
    let ghost fields=paths.pending();
    let ghost mut i=0int;
    assert(fields.skip(0) =~= fields);
    loop
        invariant 0<=i<=fields.len(), fields==paths.pending(),it.pending()==fields.skip(i),
            forall|j:int|0<=j<i ==> !#[trigger] member_path(directory,fields[j]),
        decreases it.pending().len(),
    {
        let Some(path)=it.next_path() else {return false;};
        assert(fields[i]==path);
        if contains_source(directory,path){
            assert(member_path(directory,fields[i]));
            return true;
        }
        assert(!member_path(directory,fields[i]));
        proof {
            assert(it.pending() =~= fields.skip(i+1));
            i=i+1;
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::automatic::producer::rolling::{DirectoryStack, scan_tree};
#[cfg(not(verus_keep_ghost))]
use crate::document::{no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
use crate::start::Runner;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::replay_entries;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::os::unix::fs::{FileTypeExt, MetadataExt};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 385ee107602c30a0afe475c5007ef6b44a03a0d115d01864358a3919f875033b Apply replay_entries and artifact_registered to each name and each native endpoint declaration.
pub fn registered(names: &[String], endpoints: &[&Value]) -> Result<(), String> {
    replay_entries((), names.len(), |(), i| {
        replay_entries((), endpoints.len(), |(), j| {
            let artifacts = endpoints[j]["artifacts"]
                .as_array()
                .ok_or("missing artifact registrations")?;
            if !artifact_registered(artifacts.len(), |k| {
                artifacts[k]["path"] == names[i] && artifacts[k]["tracked"] == false
            }) {
                return Err(
                    "disposal directory is not an artifact in both endpoint registries".to_string(),
                );
            }
            Ok(())
        })
    })
}

#[cfg(not(verus_keep_ghost))]
struct Sources<I>(I);
#[cfg(not(verus_keep_ghost))]
impl<'a, I: Iterator<Item = &'a String>> SourcePaths<'a> for Sources<I> {
    // verus-boundary 68aa09bb8e385af4d57985b46d22a66fc16485800abf200bd5a32782e0d95c06 Read one tree or index path as native UTF-8 bytes for contains_any.
    fn next_path(&mut self) -> Option<&'a [u8]> {
        self.0.next().map(String::as_bytes)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bfacd7a6b875a586d6b820a92cb1c9588a6211db4f6dc67342e6866e497449ee Apply replay_entries, disposal_directory, contains_any and physical_directory to tree, index and symlink-safe path observations.
pub fn paths(
    r: &mut Runner,
    target: &Path,
    head: &str,
    names: &[String],
) -> Result<Vec<PathBuf>, String> {
    if names.is_empty() {
        return Ok(vec![]);
    }
    let tree = r.tree(target, head)?;
    // Staged files are also source, including additions within an artifact prefix.
    let index = crate::start::paths(r.git(target, &["ls-files", "-z"])?)?;
    replay_entries(
        Vec::with_capacity(names.len()),
        names.len(),
        |mut paths, i| {
            let name = &names[i];
            let directory = disposal_directory(name.as_bytes());
            if contains_any(directory, Sources(tree.keys().chain(index.iter()))) {
                return Err(format!("disposal directory contains tracked paths: {name}"));
            }
            let path = no_symlink_parents(target, &name[..directory.len()])?;
            physical_directory(directory_state(&path), || {
                format!("disposal requires a physical directory: {name}")
            })?;
            paths.push(path);
            Ok(paths)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4f99f4828d5ae9b0cbf081c86b958ddf6490e82612da8fd00015897c2c5de9f7 Supply physical directory kind, NotFound or the original metadata error to physical_directory.
fn directory_state(path: &Path) -> Result<Option<bool>, String> {
    observed_metadata(
        fs::symlink_metadata(path)
            .map(|m| m.is_dir())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e)),
    )
    .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
impl<T> DirectoryStack<T, Vec<T>> for Batches<T> {
    // verus-boundary 86e519832585c2696a5d5a962b8b8365fa601d52dc7389348c5994fb6a0a2787 Report whether a native sibling batch is still open for scan_tree.
    fn open(&self) -> bool {
        self.active()
    }
    // verus-boundary 81744d5813866362590d8c1c463bbf6fe789cee6ff2e4b78014f410bb3866111 Pop one sibling from the end of the current batch in scan_tree.
    fn read(&mut self) -> Option<T> {
        self.sibling()
    }
    // verus-boundary 820ed2c1826e96ee8ed754f4b8532d6dd86af3a263ea4784adf3556969856f83 Push the child batch selected by scan_tree.
    fn descend(&mut self, children: Vec<T>) {
        self.push_batch(children);
    }
    // verus-boundary b46aa6ae5d8a9ad9ef790f91a8694ea664c6e23017625fc4795f69986553b10b Release only the exhausted sibling batch in scan_tree.
    fn ascend(&mut self) {
        self.close_batch();
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d6581bf751a826e4bb1697ca3e8ddc01feb1835ea6eb98c8570d53cfb3eb8e3e Supply child_batch with native ReadDir paths and errors in observation order.
fn children(path: &Path) -> Result<Vec<PathBuf>, String> {
    use crate::automatic::retirement::{Entries, child_batch};
    let rows = fs::read_dir(path)
        .map_err(|e| e.to_string())?
        .map(|entry| entry.map(|e| e.path()).map_err(|e| e.to_string()));
    child_batch(Entries(rows))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default, serde::Serialize)]
pub struct ArtifactFootprint {
    pub file_entries: u64,
    pub logical_bytes: u64,
    pub allocated_bytes: Option<u64>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 93236908dbd2301dcf3b12886e49a0b30e50d823bec3155d84156f64c5252a46 Drive scan_tree with observed_metadata, measure_node and allocation_bytes on native lstat fields.
fn measure(root: &Path, observation: bool) -> Result<(ArtifactFootprint, u64), String> {
    let usage = scan_tree(
        Batches(vec![vec![root.to_owned()]]),
        Usage::default(),
        |usage, path| {
            let observed = observed_metadata(
                fs::symlink_metadata(&path)
                    .map(|m| {
                        let kind = m.file_type();
                        ObservedFile {
                            blocks: m.blocks(),
                            length: m.len(),
                            directory: kind.is_dir(),
                            socket: kind.is_socket(),
                            fifo: kind.is_fifo(),
                            file: kind.is_file(),
                            link: kind.is_symlink(),
                        }
                    })
                    .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e)),
            )
            .map_err(|e| e.to_string());
            measure_node(usage, observation, observed, || children(&path)).map(Some)
        },
    )?
    .ok_or("artifact measurement interrupted")?;
    Ok((
        ArtifactFootprint {
            file_entries: usage.entries,
            logical_bytes: usage.bytes,
            allocated_bytes: Some(allocation_bytes(usage.blocks)?),
        },
        usage.sockets,
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f0020bc5d260ffc3ee30c5460442d73d544dfb2895bf9a887c32a2a5ee6789b Project the strict measure result without socket or FIFO admission.
pub fn artifact_footprint(path: &Path) -> Result<ArtifactFootprint, String> {
    measure(path, false).map(|(footprint, _)| footprint)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6ccda7c480151bda70eb4dafbfc4a268d603dab75406145c14d7b420fb3c23a6 Return the observation-only measure result including sockets and FIFOs.
pub fn observed_artifact_footprint(path: &Path) -> Result<(ArtifactFootprint, u64), String> {
    measure(path, true)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9bbdf9e8bac62282922ddcee10361fb20ff5979d132d4b116476fe97b7f9bcc7 Project native device and inode with the physical_kind label.
pub fn identity(path: &Path) -> Result<String, String> {
    let metadata = fs::symlink_metadata(path).map_err(|error| error.to_string())?;
    let kind = metadata.file_type();
    let label = physical_kind(kind.is_dir(), kind.is_file(), kind.is_symlink());
    Ok(format!("{}:{}:{label}", metadata.dev(), metadata.ino()))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d1bdf8da37082de0a5a5b24bc13f27159ccc6704372dd74d84db099522f36180 Use remove_bound to run the custody callback then recheck the physical identity before the selected native removal.
pub fn dispose_entry(
    root: &Path,
    relative: &str,
    expected: &str,
    before_effect: impl FnMut() -> Result<(), String>,
) -> Result<(), String> {
    relative_path(relative)?;
    let relative = Path::new(relative);
    let parent = relative.parent().ok_or("artifact parent")?;
    let resolve = || -> Result<PathBuf, String> {
        let directory = if parent.as_os_str().is_empty() {
            root.to_owned()
        } else {
            no_symlink_parents(root, parent.to_str().ok_or("artifact parent UTF8")?)?
        };
        Ok(directory.join(relative.file_name().ok_or("artifact name")?))
    };
    let path = resolve()?;
    let kind = fs::symlink_metadata(&path)
        .map_err(|error| error.to_string())?
        .file_type();
    remove_bound(
        kind.is_dir(),
        kind.is_file(),
        kind.is_symlink(),
        before_effect,
        || Ok(identity(&resolve()?)? == expected),
        |directory| {
            if directory {
                fs::remove_dir(path)
            } else {
                fs::remove_file(path)
            }
            .map_err(|error| error.to_string())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8376ca8c1370d687dcd8dbc3bdaf24c48c8cf18b894bfd3ac2c1b54f36c9390a Invoke the native atomic rename with NOREPLACE and retain its error.
pub fn publish_entry(source: &Path, destination: &Path) -> Result<(), String> {
    use rustix::fs::{CWD, RenameFlags, renameat_with};
    renameat_with(CWD, source, CWD, destination, RenameFlags::NOREPLACE)
        .map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cf944f4905b42197536427625fa40fcfacbe97d7581d1e7976f4f3a88ff7b760 Supply repository metadata and literal Git inventory to source_repository, inventory_contains_source and protect_source.
pub fn source_safe(r: &mut Runner, root: &Path, relative: &str) -> Result<(), String> {
    relative_path(relative)?;
    let repository = source_repository(
        fs::symlink_metadata(root.join(".git"))
            .map(drop)
            .map_err(|error| (error.kind() == std::io::ErrorKind::NotFound, error)),
    )
    .map_err(|error| error.to_string());
    protect_source(
        repository,
        || {
            // Staged deletions and rename sources no longer appear in ls-files.
            let tracked = r.literal_inventory(
                root,
                &["--literal-pathspecs", "ls-files", "-z", "--", relative],
            );
            inventory_contains_source(tracked, || {
                r.literal_inventory(
                    root,
                    &[
                        "--literal-pathspecs",
                        "diff",
                        "--cached",
                        "--name-only",
                        "-z",
                        "--no-renames",
                        "--ignore-submodules=none",
                        "--diff-filter=D",
                        "--",
                        relative,
                    ],
                )
            })
        },
        || format!("retained output contains committed/index source: {relative}"),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c21fd46160fad5911bf6a3c55e8377cedfc0190682814119ea4ab5b8bda30b6d Bind scan_tree and generation_member to native sorted paths, inventory_pass over metadata fields and the SHA-256 stream.
pub fn artifact_generation(root: &Path) -> Result<String, String> {
    use sha2::{Digest, Sha256};
    use std::os::unix::ffi::OsStrExt;
    let top = fs::symlink_metadata(root).map_err(|e| e.to_string())?;
    if !top.is_dir() {
        return Err("artifact root must be a physical directory".into());
    }
    let digest = scan_tree(
        Batches(vec![vec![root.to_owned()]]),
        Sha256::new(),
        |mut digest, path| {
            let m = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
            if !generation_member(
                m.dev() == top.dev(),
                m.is_dir(),
                m.is_file(),
                path.ends_with(".git"),
            ) {
                return Err(format!("unverified artifact member {}", path.display()));
            }
            let name = path.as_os_str().as_bytes();
            digest.update((name.len() as u64).to_le_bytes());
            digest.update(name);
            let fields = [
                m.dev(),
                m.ino(),
                m.mode() as u64,
                m.len(),
                m.mtime() as u64,
                m.mtime_nsec() as u64,
                m.ctime() as u64,
                m.ctime_nsec() as u64,
            ];
            let digest = crate::automatic::inventory::inventory_pass(
                digest,
                fields.len(),
                |mut digest, i| {
                    digest.update(fields[i].to_le_bytes());
                    digest
                },
            );
            let batch = if m.is_dir() {
                let mut entries = children(&path)?;
                entries.sort_unstable();
                Some(entries)
            } else {
                None
            };
            Ok::<_, String>(Some((digest, batch)))
        },
    )?
    .ok_or("artifact generation interrupted")?;
    Ok(hex::encode(digest.finalize()))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c6a30fb157113b88feba6378abe3a808fa69a686de9cacd5cb212ca29ac0b201 Forward the native disposal request without a handed generation.
pub fn dispose(
    target: &Path,
    names: &[String],
    paths: &[PathBuf],
    report: &mut Value,
    before_effect: impl FnMut() -> Result<(), String>,
) -> Result<(), String> {
    dispose_generations(target, names, paths, report, None, before_effect)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b7be18ea399bd2da2fea03a9190df4aeef08d0c048aa78803473f92a01aebeb Invoke dispose_recorded without collecting idle-window observations.
pub fn dispose_generations(
    target: &Path,
    names: &[String],
    paths: &[PathBuf],
    report: &mut Value,
    handed: Option<&std::collections::BTreeMap<String, String>>,
    before_effect: impl FnMut() -> Result<(), String>,
) -> Result<(), String> {
    dispose_recorded(target, names, paths, report, handed, None, before_effect)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3f672a704c412b5013fe830634956a059e980fbc83424ac5a48ad520af480059 Supply the inventory binding to admit_disposal and remove_generation. Bind replay_entries, recheck_effect, remove_bound and drain_result to leases and reports. Check the recorded parent before removal, then filter with contains_source and renew only that parent after verified_removal.
pub fn dispose_recorded(
    target: &Path,
    names: &[String],
    paths: &[PathBuf],
    report: &mut Value,
    handed: Option<&std::collections::BTreeMap<String, String>>,
    writes: Option<&crate::removal::GuardWrites>,
    mut before_effect: impl FnMut() -> Result<(), String>,
) -> Result<(), String> {
    let (retained, _, _) = replay_entries(
        (Vec::new(), report, &mut before_effect),
        names.len().min(paths.len()),
        |(mut retained, report, before_effect), i| {
            let name = &names[i];
            let path = &paths[i];
            let state = || {
                no_symlink_parents(target, name.trim_end_matches('/'))?;
                physical_directory(directory_state(path), || {
                    format!("disposal requires a physical directory: {name}")
                })
            };
            let present = recheck_effect(state(), &mut *before_effect, state)?;
            let idle_identity = if present && writes.is_some() {
                Some(identity(path)?)
            } else {
                None
            };
            let observed = if present {
                "attempted-unverified"
            } else {
                "already-absent"
            };
            let measured = report["automatic_cleanup"] == true;
            let mut effect = json!({"path":name,"status":observed});
            if measured {
                effect["byte_measure"] = json!("literal-entry-lengths");
                let footprint = artifact_footprint(path)?;
                effect["bytes_before"] = json!(footprint.logical_bytes);
                effect["footprint_before"] = json!(footprint);
                effect["allocated_measure"] = json!("lstat-blocks-times-512-including-directories");
                effect["physical_release_bytes"] = Value::Null;
                effect["bytes_after"] = json!(if !present { Some(0) } else { None::<u64> });
            }
            report["artifact_disposals"]
                .as_array_mut()
                .ok_or("missing artifact disposal report")?
                .push(effect);
            let relative = name.trim_end_matches('/');
            let binding = handed.map(|inventory| inventory.get(name).map(String::as_str));
            let _retention = match admit_disposal(
                present,
                binding,
                || crate::removal::Guard::one(target, relative),
                |guard| match writes {
                    Some(observed) => guard.stable_with_writes(target, observed),
                    None => guard.stable(),
                },
                || no_symlink_parents(target, relative).map(drop),
            )? {
                DisposalAdmission::Absent => {
                    return Ok::<_, String>((retained, report, before_effect));
                }
                // The same binding makes remove_generation return the preservation
                // reason without reading a generation or invoking the remover.
                DisposalAdmission::Unbound => None,
                DisposalAdmission::Proceed(guard) => guard,
                DisposalAdmission::Preserve(error) => {
                    let effect = report["artifact_disposals"]
                        .as_array_mut()
                        .unwrap()
                        .last_mut()
                        .unwrap();
                    effect["status"] = json!("preserved");
                    effect["error"] = json!(error);
                    retained.push(format!("{name}: {error}"));
                    return Ok::<_, String>((retained, report, before_effect));
                }
            };
            let mut remove = || {
                // Git and source checks may have run since the last activity scan.
                if let (Some(observed), Some(parent)) = (writes, path.parent()) {
                    if let Some(entry) = observed.0.borrow().get(parent) {
                        entry.verify(&fs::symlink_metadata(parent).map_err(|e| e.to_string())?)?;
                    }
                }
                // Internal links are unlinked; their external targets are never traversed.
                let effect_result = fs::remove_dir_all(path).map_err(|error| {
                    let effect = report["artifact_disposals"]
                        .as_array_mut()
                        .unwrap()
                        .last_mut()
                        .unwrap();
                    effect["status"] = json!("failed-partial-effects-possible");
                    effect["error"] = json!(error.to_string());
                    if measured {
                        match artifact_footprint(path) {
                            Ok(remaining) => {
                                effect["bytes_after"] = json!(remaining.logical_bytes);
                                effect["footprint_after"] = json!(remaining);
                            }
                            Err(observation_error) => {
                                effect["remaining_measure_error"] = json!(observation_error)
                            }
                        }
                    }
                    format!("artifact disposal {name}: {error}")
                });
                verified_removal(
                    effect_result,
                    || directory_state(path).map(|state| state.is_some()),
                    || format!("disposed artifact still exists: {name}"),
                )?;
                if let Some(observed) = writes {
                    // Only this generation was removed. A replacement needs fresh observations.
                    let directory = path.as_os_str().as_encoded_bytes();
                    observed.0.borrow_mut().retain(|entry, _| {
                        !contains_source(directory, entry.as_os_str().as_encoded_bytes())
                    });
                }
                Ok(())
            };
            // Measuring a tree and acquiring custody can take time. Keep
            // the lease while rechecking idle eligibility and the directory.
            let reason = remove_generation(
                binding,
                || artifact_generation(path),
                || match idle_identity {
                    Some(expected) => remove_bound(
                        true,
                        false,
                        false,
                        &mut *before_effect,
                        || Ok(state()? && identity(path)? == expected),
                        |_| remove(),
                    ),
                    None => remove(),
                },
            )?;
            if let Some(reason) = reason {
                let effect = report["artifact_disposals"]
                    .as_array_mut()
                    .unwrap()
                    .last_mut()
                    .unwrap();
                effect["status"] = json!("preserved");
                effect["reason"] = json!(reason);
                return Ok::<_, String>((retained, report, before_effect));
            }
            let effect = report["artifact_disposals"]
                .as_array_mut()
                .unwrap()
                .last_mut()
                .unwrap();
            effect["status"] = json!("verified-absent");
            // Keep the observed parent's identity and every surviving child's own checks.
            if let (Some(observed), Some(parent)) = (writes, path.parent()) {
                if let Some(entry) = observed.0.borrow_mut().get_mut(parent) {
                    entry.removed_child(parent)?;
                }
            }
            if measured {
                effect["bytes_after"] = json!(0);
                effect["footprint_after"] = json!(artifact_footprint(path)?);
            }
            Ok((retained, report, before_effect))
        },
    )?;
    crate::automatic::producer::drain_result(retained.len(), || retained.join("; "))
}
