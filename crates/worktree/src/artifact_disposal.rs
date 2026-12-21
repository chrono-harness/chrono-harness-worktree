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

pub fn measure_leaf(allow_sockets:bool,socket:bool,file:bool,link:bool,
    sockets:u64,entries:u64,bytes:u64,length:u64) -> (out:Result<(u64,u64,u64),&'static str>)
    ensures if allow_sockets && socket && sockets==u64::MAX { out==Err("artifact socket count overflow") }
        else if !(allow_sockets && socket) && !file && !link {out==Err("artifact contains a special file; preserve it")}
        else if entries==u64::MAX {out==Err("artifact count overflow")}
        else if bytes as int + length as int > u64::MAX as int {out==Err("artifact byte count overflow")}
        else {out.is_ok() && out->Ok_0.0 as int == sockets as int + if allow_sockets && socket {1int} else {0int}
            && out->Ok_0.1 as int == entries as int + 1 && out->Ok_0.2 as int == bytes as int + length as int},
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

/// None means no handoff was requested. Some(None) means the handed inventory
/// did not contain this path and must not authorize removal.
pub fn remove_generation<F: FnOnce() -> Result<String, String>, R: FnOnce() -> Result<(), String>>(
    handed: Option<Option<&str>>, read: F, remove: R,
) -> (out: Result<Option<String>, String>)
    requires read.requires(()), remove.requires(()),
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
// verus-boundary a88ebecc9eec0e2576c1b6a20059641cf32dc863a1f277592f7d515612d7ba6e Apply replay_entries, disposal_directory, contains_any and physical_directory to tree, index and symlink-safe path observations.
pub(crate) fn paths(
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
// verus-boundary 3ce80f01f0928046b37ead007048d55961170a6b79b27ddeee5987a81522e6f1 Supply physical directory kind, NotFound or the original metadata error to physical_directory.
fn directory_state(path: &Path) -> Result<Option<bool>, String> {
    match fs::symlink_metadata(path) {
        Ok(m) => Ok(Some(m.is_dir())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e.to_string()),
    }
}

// Each level consumes siblings from the end, including sorted generation batches.
#[cfg(not(verus_keep_ghost))]
pub(crate) struct Batches<T>(pub(crate) Vec<Vec<T>>);

#[cfg(not(verus_keep_ghost))]
impl<T> DirectoryStack<T, Vec<T>> for Batches<T> {
    // verus-boundary 97dfeb0a79ec8f422df3d5806a520b9f84d44f8227dcdcbdd4733c332bc7e91d Report whether a native sibling batch is still open for scan_tree.
    fn open(&self) -> bool {
        !self.0.is_empty()
    }
    // verus-boundary 2262a43cbb060a96d7a924535ec2d69a32eb707b8f5a3a58b78835e3f3ac459f Pop one sibling from the end of the current batch in scan_tree.
    fn read(&mut self) -> Option<T> {
        self.0.last_mut().unwrap().pop()
    }
    // verus-boundary 619d35f498035d39d5231f095878cb03d33409632df2ee4137f2247339ee2c9e Push the child batch selected by scan_tree.
    fn descend(&mut self, children: Vec<T>) {
        self.0.push(children);
    }
    // verus-boundary b7201c1defc02b68a0446ca453fb9fc03990b2416224f914548f4c752e72307d Release only the exhausted sibling batch in scan_tree.
    fn ascend(&mut self) {
        self.0.pop();
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6922d820625d6c2a46ccbac65339c48f982ed8691a750e12d0bd6938ec4cc4af Collect native ReadDir entries in observation order, propagating the first directory or entry error.
fn children(path: &Path) -> Result<Vec<PathBuf>, String> {
    fs::read_dir(path)
        .map_err(|e| e.to_string())?
        .map(|entry| entry.map(|e| e.path()))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default, serde::Serialize)]
pub struct ArtifactFootprint {
    pub file_entries: u64,
    pub logical_bytes: u64,
    pub allocated_bytes: Option<u64>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 25158ad5b482fb11b9aaea369bd644cc6e5b994212af000b7d337b87f544c096 Drive scan_tree with lstat observations, add_measure, measure_leaf and allocation_bytes.
fn measure(root: &Path, allow_sockets: bool) -> Result<(ArtifactFootprint, u64), String> {
    let initial = (ArtifactFootprint::default(), 0u64, 0u64);
    let (mut footprint, blocks, sockets) = scan_tree(
        Batches(vec![vec![root.to_owned()]]),
        initial,
        |(mut footprint, blocks, sockets), path| {
            let m = match fs::symlink_metadata(&path) {
                Ok(m) => m,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    return Ok(Some(((footprint, blocks, sockets), None)));
                }
                Err(e) => return Err(e.to_string()),
            };
            let blocks = add_measure(blocks, m.blocks(), "artifact allocation overflow")?;
            let kind = m.file_type();
            if kind.is_dir() {
                return Ok(Some(((footprint, blocks, sockets), Some(children(&path)?))));
            }
            let (sockets, count, bytes) = measure_leaf(
                allow_sockets,
                kind.is_socket(),
                kind.is_file(),
                kind.is_symlink(),
                sockets,
                footprint.file_entries,
                footprint.logical_bytes,
                m.len(),
            )?;
            footprint.file_entries = count;
            footprint.logical_bytes = bytes;
            Ok(Some(((footprint, blocks, sockets), None)))
        },
    )?
    .ok_or("artifact measurement interrupted")?;
    footprint.allocated_bytes = Some(allocation_bytes(blocks)?);
    Ok((footprint, sockets))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f0020bc5d260ffc3ee30c5460442d73d544dfb2895bf9a887c32a2a5ee6789b Project the strict measure result without socket admission.
pub fn artifact_footprint(path: &Path) -> Result<ArtifactFootprint, String> {
    measure(path, false).map(|(footprint, _)| footprint)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6ccda7c480151bda70eb4dafbfc4a268d603dab75406145c14d7b420fb3c23a6 Return the observation-only measure result including sockets.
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
// verus-boundary 65a42af2a8c79b593b000425f109a73661a5df9a0aa82d3e7c3e7778207daf88 Invoke the native atomic rename with NOREPLACE and retain its error.
pub(crate) fn publish_entry(source: &Path, destination: &Path) -> Result<(), String> {
    use rustix::fs::{CWD, RenameFlags, renameat_with};
    renameat_with(CWD, source, CWD, destination, RenameFlags::NOREPLACE)
        .map_err(|error| error.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ac3e446af0df5de5bb942ead0eea76ebddae008a6bfb34458da49515b0648dde Use source_repository and inventory_contains_source with the native Git index and staged deletion queries.
pub(crate) fn source_safe(r: &mut Runner, root: &Path, relative: &str) -> Result<(), String> {
    relative_path(relative)?;
    if !source_repository(
        fs::symlink_metadata(root.join(".git"))
            .map(drop)
            .map_err(|error| (error.kind() == std::io::ErrorKind::NotFound, error)),
    )
    .map_err(|error| error.to_string())?
    {
        return Ok(());
    }
    // Staged deletions and rename sources no longer appear in ls-files.
    let tracked = r.literal_inventory(
        root,
        &["--literal-pathspecs", "ls-files", "-z", "--", relative],
    );
    if inventory_contains_source(tracked, || {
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
    })? {
        return Err(format!(
            "retained output contains committed/index source: {relative}"
        ));
    }
    Ok(())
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
// verus-boundary a24da4436aad49810d13d8310140bb1179c275ef74a460ceb927687e79e05482 Forward the native disposal request without a handed generation.
pub(crate) fn dispose(
    target: &Path,
    names: &[String],
    paths: &[PathBuf],
    report: &mut Value,
    before_effect: impl FnMut() -> Result<(), String>,
) -> Result<(), String> {
    dispose_generations(target, names, paths, report, None, before_effect)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fc8d12414c3552d7c3d9f9dbdd35573d3a0f43ceadc1778d2930a3aff39e95cd Bind replay_entries, recheck_effect, remove_generation, verified_removal and drain_result to callbacks, held guards, physical removal and measured reports.
pub fn dispose_generations(
    target: &Path,
    names: &[String],
    paths: &[PathBuf],
    report: &mut Value,
    handed: Option<&std::collections::BTreeMap<String, String>>,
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
            if observed == "already-absent" {
                return Ok::<_, String>((retained, report, before_effect));
            }
            let _retention = match crate::removal::Guard::one(target, name.trim_end_matches('/')) {
                Ok(guard) => guard,
                Err(error) => {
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
            if let Some(retention) = &_retention {
                retention.stable()?;
            }
            if handed.is_some() {
                no_symlink_parents(target, name.trim_end_matches('/'))?;
            }
            let reason = remove_generation(
                handed.map(|inventory| inventory.get(name).map(String::as_str)),
                || artifact_generation(path),
                || {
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
                    )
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
            if measured {
                effect["bytes_after"] = json!(0);
                effect["footprint_after"] = json!(artifact_footprint(path)?);
            }
            Ok((retained, report, before_effect))
        },
    )?;
    crate::automatic::producer::drain_result(retained.len(), || retained.join("; "))
}
