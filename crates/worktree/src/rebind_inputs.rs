//! Observed filesystem identities for an explicitly selected recovery scope.
#[cfg(verus_keep_ghost)]
use super::maintenance_verification::unchanged_report;
#[cfg(not(verus_keep_ghost))]
use crate::maintenance::unchanged_report;
use vstd::contrib::exec_spec::ExecSpecEq;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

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
        (Some(x), Some(y)) => <&str>::exec_eq(x.sha256.as_str(), y.sha256.as_str()) && x.size == y.size && x.mode == y.mode,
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
    match (a,b) { (Some(x),Some(y)) => <&str>::exec_eq(x.as_str(),y.as_str()), (None,None) => true, _ => false }
}

pub(crate) fn same_expected(a: &Expected, b: &Expected) -> (same: bool)
    ensures same == (file_input_spec(&a.gitfile,&b.gitfile) && (match (&a.metadata,&b.metadata) {
        (Some(x),Some(y)) => x@ == y@, (None,None) => true, _ => false
    }) && a.visible@ == b.visible@),
{
    rebind_observation_matches(same_file_input(&a.gitfile,&b.gitfile), same_digest(&a.metadata,&b.metadata),
        <&str>::exec_eq(a.visible.as_str(),b.visible.as_str()))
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
        out == Err::<(), &str>("Git pointer escapes filesystem root") && parts@ == old(parts)@
    } else {
        out == Ok::<(), &str>(()) && parts@ == old(parts)@.drop_last()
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
    path::{Component, Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Observation {
    pub(crate) expected: Expected,
    pub(crate) gitfile_bytes: Option<Vec<u8>>,
    pub(crate) visible: Value,
    pub(crate) metadata: Option<Value>,
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn physical_metadata(path: &Path) -> Result<Option<fs::Metadata>, String> {
    let observed = fs::symlink_metadata(path);
    let missing = matches!(&observed, Err(e) if e.kind() == std::io::ErrorKind::NotFound);
    physical_observation(observed, missing).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn physical_input(role: PhysicalRole, meta: Option<&fs::Metadata>) -> PhysicalInput {
    admit_physical(
        role,
        meta.map(|m| rebind_entry(m.is_symlink(), m.is_file(), m.is_dir())),
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn pointer(base: &Path, value: &str) -> Result<PathBuf, String> {
    let joined = base.join(value);
    let mut path = PathBuf::new();
    let mut parts = Vec::new();
    for part in joined.components() {
        match part {
            Component::CurDir => (),
            Component::ParentDir => pop_pointer_parent(&mut parts)?,
            Component::Normal(name) => parts.push(name),
            Component::Prefix(_) | Component::RootDir => path.push(part.as_os_str()),
        }
    }
    path.extend(parts);
    Ok(path)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn snapshot(root: &Path, exclude_gitfile: bool) -> Result<Value, String> {
    fn visit(root: &Path, path: &Path, exclude: bool, rows: &mut Vec<Value>) -> Result<(), String> {
        let relative = path.strip_prefix(root).map_err(|e| e.to_string())?;
        if exclude_git_entry(exclude, relative.as_os_str().as_bytes()) {
            return Ok(());
        }
        let metadata = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
        let mut row = value!({"path_bytes":relative.as_os_str().as_bytes(),"mode":metadata.permissions().mode() & 0o7777});
        let kind = rebind_entry(metadata.is_symlink(), metadata.is_file(), metadata.is_dir());
        match kind {
            RebindEntry::Symlink => {
                row["kind"] = value!("symlink");
                row["target_bytes"] = value!(
                    fs::read_link(path)
                        .map_err(|e| e.to_string())?
                        .as_os_str()
                        .as_bytes()
                );
            }
            RebindEntry::File => {
                let (hash, size) = file_identity(path)?;
                row["kind"] = value!("file");
                row["sha256"] = value!(hash);
                row["size"] = value!(size);
            }
            RebindEntry::Directory => row["kind"] = value!("directory"),
            RebindEntry::Unsupported => {
                return Err("rebind scope contains an unsupported special file".into());
            }
        }
        rows.push(row);
        if matches!(kind, RebindEntry::Directory) {
            let mut children = fs::read_dir(path)
                .map_err(|e| e.to_string())?
                .map(|e| e.map(|e| e.path()))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| e.to_string())?;
            children.sort_by(|a, b| a.as_os_str().as_bytes().cmp(b.as_os_str().as_bytes()));
            for child in children {
                visit(root, &child, exclude, rows)?;
            }
        }
        Ok(())
    }
    let mut rows = Vec::new();
    visit(root, root, exclude_gitfile, &mut rows)?;
    let entries = value!(rows);
    Ok(value!({"sha256":wire::digest(&entries)?,"entries":entries}))
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn observe(target: &Path, metadata: &Path) -> Result<Observation, String> {
    let gitfile = target.join(".git");
    let observed = physical_metadata(&gitfile)?;
    let (identity, bytes) = match physical_input(PhysicalRole::Gitfile, observed.as_ref()) {
        PhysicalInput::Missing => (None, None),
        PhysicalInput::Use => {
            let m = observed.unwrap();
            let bytes = fs::read(&gitfile).map_err(|e| e.to_string())?;
            let mode = m.permissions().mode() & 0o7777;
            (
                Some(FileIdentity {
                    sha256: sha256(&bytes),
                    size: bytes.len() as u64,
                    mode,
                }),
                Some(bytes),
            )
        }
        PhysicalInput::Reject => {
            return Err(
                "rebind requires an absent or regular .git file, never a directory or symlink"
                    .into(),
            );
        }
    };
    let metadata = match physical_input(
        PhysicalRole::Metadata,
        physical_metadata(metadata)?.as_ref(),
    ) {
        PhysicalInput::Missing => None,
        PhysicalInput::Use => Some(snapshot(metadata, false)?),
        PhysicalInput::Reject => {
            return Err("selected worktree metadata is not a real directory".into());
        }
    };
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
pub(crate) fn identity(path: &Path) -> Result<Option<FileIdentity>, String> {
    let observed = physical_metadata(path)?;
    match physical_input(PhysicalRole::Gitfile, observed.as_ref()) {
        PhysicalInput::Missing => Ok(None),
        PhysicalInput::Use => {
            let m = observed.unwrap();
            let (sha256, size) = file_identity(path)?;
            Ok(Some(FileIdentity {
                sha256,
                size,
                mode: m.permissions().mode() & 0o7777,
            }))
        }
        PhysicalInput::Reject => Err(format!(
            "expected an absent or regular file: {}",
            path.display()
        )),
    }
}
