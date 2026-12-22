//! Observed filesystem identities for an explicitly selected recovery scope.
#[cfg(verus_keep_ghost)]
use super::maintenance_verification::unchanged_report;
#[cfg(not(verus_keep_ghost))]
use crate::maintenance::unchanged_report;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Normal components extend the pointer. A parent may only cancel a name.
pub(crate) fn pointer_step<T>(parts:&mut Vec<T>, name:Option<T>) -> (out:Result<(), &'static str>)
    ensures match name {
        Some(item)=>out.is_ok() && final(parts)@ == old(parts)@.push(item),
        None=>if old(parts)@.len()==0 {
            out==Err::<(), &str>("Git pointer escapes filesystem root") && final(parts)@ == old(parts)@
        } else { out.is_ok() && final(parts)@ == old(parts)@.drop_last() },
    },
{
    match name {
        Some(item)=>{ parts.push(item); Ok(()) },
        None=>pop_pointer_parent(parts),
    }
}


pub(crate) fn optional_input<T,R,E>(input:PhysicalInput, read:R, reject:E)
    -> (out:Result<Option<T>,String>)
    where R:FnOnce()->Result<T,String>, E:FnOnce()->String,
    requires input is Use ==> read.requires(()), input is Reject ==> reject.requires(()),
    ensures match input {
        PhysicalInput::Missing=>out==Ok::<Option<T>,String>(None),
        PhysicalInput::Reject=>out.is_err() && reject.ensures((),out->Err_0),
        PhysicalInput::Use=>match out {
            Ok(Some(value))=>read.ensures((),Ok(value)), Ok(None)=>false,
            Err(e)=>read.ensures((),Err(e)),
        },
    },
{
    match input {
        PhysicalInput::Missing=>Ok(None),
        PhysicalInput::Reject=>Err(reject()),
        PhysicalInput::Use=>Ok(Some(read()?)),
    }
}

pub(crate) fn snapshot_row<T,L,F,D>(kind:&RebindEntry, link:L, file:F, directory:D)
    -> (out:Result<T,String>)
    where L:FnOnce()->Result<T,String>, F:FnOnce()->Result<T,String>, D:FnOnce()->T,
    requires kind is Symlink ==> link.requires(()), kind is File ==> file.requires(()),
        kind is Directory ==> directory.requires(()),
    ensures match kind {
        RebindEntry::Symlink=>link.ensures((),out),
        RebindEntry::File=>file.ensures((),out),
        RebindEntry::Directory=>out.is_ok() && directory.ensures((),out->Ok_0),
        RebindEntry::Unsupported=>out.is_err() &&
            out->Err_0@=="rebind scope contains an unsupported special file"@,
    },
{
    match kind {
        RebindEntry::Symlink=>link(),
        RebindEntry::File=>file(),
        RebindEntry::Directory=>Ok(directory()),
        RebindEntry::Unsupported=>Err("rebind scope contains an unsupported special file".to_string()),
    }
}

pub(crate) fn append_entry<S,T,A,D>(rows:S, row:Result<T,String>, kind:RebindEntry, append:A, descend:D)
    -> (out:Result<(),String>)
    where A:FnOnce(S,T)->S, D:FnOnce(S)->Result<(),String>,
    requires row.is_ok() ==> append.requires((rows,row->Ok_0)),
        forall|s:S| kind is Directory ==> descend.requires((s,)),
    ensures match row {
        Err(e)=>out==Err::<(),String>(e),
        Ok(value)=>exists|s:S| #[trigger] append.ensures((rows,value),s) &&
            if kind is Directory { descend.ensures((s,),out) } else { out==Ok::<(),String>(()) },
    },
{
    let next=append(rows,row?);
    if matches!(kind,RebindEntry::Directory) { descend(next) } else { Ok(()) }
}

pub(crate) fn input_identity(hash:String, size:u64, mode:u32) -> (id:FileIdentity)
    ensures id.sha256==hash, id.size==size, id.mode==mode & 0o7777u32,
{
    FileIdentity {sha256:hash, size, mode:mode & 0o7777}
}


#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct FileIdentity {
    pub(crate) sha256: String,
    pub(crate) size: u64,
    pub(crate) mode: u32,
}
pub(crate) open spec fn file_input_spec(a: &Option<FileIdentity>, b: &Option<FileIdentity>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x.sha256@ == y.sha256@ && x.size == y.size && x.mode == y.mode,
        (None, None) => true, _ => false,
    }
}
pub(crate) fn same_file_input(a: &Option<FileIdentity>, b: &Option<FileIdentity>) -> (same: bool)
    ensures same == match (a, b) {
        (Some(x), Some(y)) => x.sha256@ == y.sha256@ && x.size == y.size && x.mode == y.mode,
        (None, None) => true,
        _ => false,
    },
{
    match (a, b) {
        (Some(x), Some(y)) => x.sha256.as_str() == y.sha256.as_str() && x.size == y.size && x.mode == y.mode,
        (None, None) => true,
        _ => false,
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub(crate) struct Expected {
    pub(crate) gitfile: Option<FileIdentity>,
    pub(crate) metadata: Option<String>,
    pub(crate) visible: String,
}

pub(crate) fn same_digest(a: &Option<String>, b: &Option<String>) -> (same: bool)
    ensures same == match (a, b) {
        (Some(x), Some(y)) => x@ == y@, (None, None) => true, _ => false,
    },
{
    match (a,b) { (Some(x),Some(y)) => x.as_str() == y.as_str(), (None,None) => true, _ => false }
}

pub(crate) fn same_expected(a: &Expected, b: &Expected) -> (same: bool)
    ensures same == (file_input_spec(&a.gitfile,&b.gitfile) && (match (&a.metadata,&b.metadata) {
        (Some(x),Some(y)) => x@ == y@, (None,None) => true, _ => false
    }) && a.visible@ == b.visible@),
{
    rebind_observation_matches(same_file_input(&a.gitfile,&b.gitfile), same_digest(&a.metadata,&b.metadata),
        a.visible.as_str() == b.visible.as_str())
}

pub fn physical_observation<T, E>(observation: Result<T,E>, missing: bool) -> (out: Result<Option<T>,E>)
    ensures match observation {
        Ok(value) => out == Ok::<Option<T>,E>(Some(value)),
        Err(e) => if missing { out == Ok::<Option<T>,E>(None) } else { out == Err::<Option<T>,E>(e) },
    },
{
    match observation { Ok(value) => Ok(Some(value)), Err(e) => if missing { Ok(None) } else { Err(e) } }
}

pub fn exclude_git_entry(exclude: bool, relative: &[u8]) -> (skip: bool)
    ensures skip == (exclude && relative@ == seq![46u8,103u8,105u8,116u8]),
{
    let literal = [46u8,103u8,105u8,116u8];
    proof { assert(literal@ =~= seq![46u8,103u8,105u8,116u8]); }
    exclude && unchanged_report(relative, literal.as_slice())
}

pub enum RebindEntry { Symlink, File, Directory, Unsupported }

/// The filesystem root is outside this stack. A parent component can consume
/// exactly one normal component and never consumes the root.
pub fn pop_pointer_parent<T>(parts: &mut Vec<T>) -> (out: Result<(), &'static str>)
    ensures if old(parts)@.len() == 0 {
        out == Err::<(), &str>("Git pointer escapes filesystem root") && final(parts)@ == old(parts)@
    } else {
        out == Ok::<(), &str>(()) && final(parts)@ == old(parts)@.drop_last()
    },
{
    match parts.pop() {
        Some(_) => Ok(()), None => Err("Git pointer escapes filesystem root"),
    }
}

pub enum PhysicalRole { Target, Metadata, Gitfile }
pub enum PhysicalInput { Missing, Use, Reject }
/// The target must already exist. Only the declared metadata and pointer may be absent.
pub fn admit_physical(role: PhysicalRole, observed: Option<RebindEntry>) -> (input: PhysicalInput)
    ensures (input is Missing) == (observed.is_none() && !(role is Target)),
        (input is Use) == match observed {
            Some(RebindEntry::File) => role is Gitfile,
            Some(RebindEntry::Directory) => !(role is Gitfile), _ => false,
        },
        (input is Reject) == (observed.is_none() && role is Target ||
            match observed { Some(RebindEntry::File) => !(role is Gitfile),
                Some(RebindEntry::Directory) => role is Gitfile,
                Some(_) => true, None => false }),
{
    match observed {
        None => if matches!(role,PhysicalRole::Target) { PhysicalInput::Reject } else { PhysicalInput::Missing },
        Some(RebindEntry::File) if matches!(role,PhysicalRole::Gitfile) => PhysicalInput::Use,
        Some(RebindEntry::Directory) if !matches!(role,PhysicalRole::Gitfile) => PhysicalInput::Use,
        _ => PhysicalInput::Reject,
    }
}

pub fn rebind_entry(is_symlink: bool, is_file: bool, is_dir: bool) -> (kind: RebindEntry)
    ensures
        (kind is Symlink) == is_symlink,
        (kind is File) == (!is_symlink && is_file),
        (kind is Directory) == (!is_symlink && !is_file && is_dir),
        (kind is Unsupported) == (!is_symlink && !is_file && !is_dir),
{
    if is_symlink { RebindEntry::Symlink }
    else if is_file { RebindEntry::File }
    else if is_dir { RebindEntry::Directory }
    else { RebindEntry::Unsupported }
}

pub fn rebind_observation_matches(pointer: bool, metadata: bool, visible: bool) -> (same: bool)
    ensures same == (pointer && metadata && visible),
{
    pointer && metadata && visible
}

}

#[cfg(not(verus_keep_ghost))]
use crate::document as wire;
#[cfg(not(verus_keep_ghost))]
use crate::document::file_identity;
#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    os::unix::{ffi::OsStrExt, fs::PermissionsExt},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Observation {
    pub(crate) expected: Expected,
    pub(crate) gitfile_bytes: Option<Vec<u8>>,
    pub(crate) visible: Value,
    pub(crate) metadata: Option<Value>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f46a0ec99c13fa3eb73494dc16f08bdc1f1b14899349348c95f8848bea431fd8 Supply symlink_metadata and the OS NotFound classification to physical_observation.
pub(crate) fn physical_metadata(path: &Path) -> Result<Option<fs::Metadata>, String> {
    let observed = fs::symlink_metadata(path);
    let missing = matches!(&observed, Err(e) if e.kind() == std::io::ErrorKind::NotFound);
    physical_observation(observed, missing).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 073a5413aa70759ace7cce43654a2a79da80a336f47ef1bd057e6f1c8f0761e8 Feed literal filesystem types to rebind_entry and admit_physical.
pub(crate) fn physical_input(role: PhysicalRole, meta: Option<&fs::Metadata>) -> PhysicalInput {
    admit_physical(
        role,
        meta.map(|m| rebind_entry(m.is_symlink(), m.is_file(), m.is_dir())),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 05be0d173ec156842e871a3839ae80d48f2d58d4429e92c9801e678deb07641e Bind native Git pointer components to replay_entries and component_step. Apply pointer_step to each name and parent before extending the platform root.
pub(crate) fn pointer(base: &Path, value: &str) -> Result<PathBuf, String> {
    let joined = base.join(value);
    let items = joined.components();
    let count = items.clone().count();
    let ((mut path, parts), _) = crate::verified_lifecycle::replay_entries(
        ((PathBuf::new(), Vec::new()), items),
        count,
        |(state, mut items), _| {
            let item = items.next().expect("fixed component count");
            let root = |(mut path, parts): (PathBuf, _)| {
                path.push(item.as_os_str());
                Ok::<_, String>((path, parts))
            };
            let next = wire::component_step(
                state,
                wire::path_part(item),
                root,
                |(path, mut parts)| {
                    pointer_step(&mut parts, None)?;
                    Ok((path, parts))
                },
                |(path, mut parts)| {
                    pointer_step(&mut parts, Some(item.as_os_str()))?;
                    Ok((path, parts))
                },
                root,
            )?;
            Ok::<_, String>((next, items))
        },
    )?;
    path.extend(parts);
    Ok(path)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d32149636a196d9035bc8a3cf156d275978f4846c1db54f57f6c7ec624281587 Serialize the visited rows and their canonical document digest using the native JSON representation.
pub fn snapshot(root: &Path, exclude_gitfile: bool) -> Result<Value, String> {
    // verus-boundary 7cbffd890e4253a181e60cecb300ba9bfe00fd5fc8731b3e20f6c595dc3ae325 Bind exclude_git_entry, snapshot_row and append_entry to Unix observations and JSON, visiting byte-sorted children through recover_entries.
    fn visit(root: &Path, path: &Path, exclude: bool, rows: &mut Vec<Value>) -> Result<(), String> {
        let relative = path.strip_prefix(root).map_err(|e| e.to_string())?;
        if exclude_git_entry(exclude, relative.as_os_str().as_bytes()) {
            return Ok(());
        }
        let metadata = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
        let row = |kind| value!({"path_bytes":relative.as_os_str().as_bytes(),"mode":metadata.permissions().mode() & 0o7777, "kind":kind});
        let kind = rebind_entry(metadata.is_symlink(), metadata.is_file(), metadata.is_dir());
        let entry = snapshot_row(
            &kind,
            || {
                let mut link = row("symlink");
                link["target_bytes"] = value!(
                    fs::read_link(path)
                        .map_err(|e| e.to_string())?
                        .as_os_str()
                        .as_bytes()
                );
                Ok(link)
            },
            || {
                let (hash, size) = file_identity(path)?;
                let mut file = row("file");
                file["sha256"] = value!(hash);
                file["size"] = value!(size);
                Ok(file)
            },
            || row("directory"),
        );
        append_entry(
            rows,
            entry,
            kind,
            |rows, entry| {
                rows.push(entry);
                rows
            },
            |rows| {
                let mut children = fs::read_dir(path)
                    .map_err(|e| e.to_string())?
                    .map(|e| e.map(|e| e.path()))
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(|e| e.to_string())?;
                children.sort_by(|a, b| a.as_os_str().as_bytes().cmp(b.as_os_str().as_bytes()));
                crate::verified_lifecycle::recover_entries(rows, children.len(), |rows, i| {
                    visit(root, &children[i], exclude, rows)?;
                    Ok(rows)
                })
            },
        )
    }
    let mut rows = Vec::new();
    visit(root, root, exclude_gitfile, &mut rows)?;
    let entries = value!(rows);
    Ok(value!({"sha256":wire::digest(&entries)?,"entries":entries}))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d941ba0ce602892693601a8b94be785f12e7cc11d8704ed95c7b1658fd47451f Use optional_input for the pointer and metadata, binding input_identity and visible snapshot digests to native JSON.
pub(crate) fn observe(target: &Path, metadata: &Path) -> Result<Observation, String> {
    let gitfile = target.join(".git");
    let observed = physical_metadata(&gitfile)?;
    let pointer = optional_input(
        physical_input(PhysicalRole::Gitfile, observed.as_ref()),
        || {
            let m = observed.unwrap();
            let bytes = fs::read(&gitfile).map_err(|e| e.to_string())?;
            let identity =
                input_identity(sha256(&bytes), bytes.len() as u64, m.permissions().mode());
            Ok((identity, bytes))
        },
        || "rebind requires an absent or regular .git file, never a directory or symlink".into(),
    )?;
    let (identity, bytes) = pointer.unzip();
    let metadata = optional_input(
        physical_input(
            PhysicalRole::Metadata,
            physical_metadata(metadata)?.as_ref(),
        ),
        || snapshot(metadata, false),
        || "selected worktree metadata is not a real directory".into(),
    )?;
    let visible = snapshot(target, true)?;
    Ok(Observation {
        expected: Expected {
            gitfile: identity,
            metadata: metadata
                .as_ref()
                .map(|v| v["sha256"].as_str().unwrap().to_string()),
            visible: visible["sha256"].as_str().unwrap().to_string(),
        },
        gitfile_bytes: bytes,
        visible,
        metadata,
    })
}

/// Literal optional regular-file identity; absence never includes a dangling link.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 81576e84c4221f937c174eda72ff2114d3d699830d37b57cac45e1cba75695ee Use optional_input and input_identity for the observed mode and streamed regular-file identity.
pub(crate) fn identity(path: &Path) -> Result<Option<FileIdentity>, String> {
    let observed = physical_metadata(path)?;
    optional_input(
        physical_input(PhysicalRole::Gitfile, observed.as_ref()),
        || {
            let m = observed.unwrap();
            let (sha256, size) = file_identity(path)?;
            Ok(input_identity(sha256, size, m.permissions().mode()))
        },
        || format!("expected an absent or regular file: {}", path.display()),
    )
}
