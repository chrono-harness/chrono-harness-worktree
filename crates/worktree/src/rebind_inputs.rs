//! Observed filesystem identities for an explicitly selected recovery scope.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub enum RebindEntry { Symlink, File, Directory, Unsupported }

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
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub(crate) struct FileIdentity {
    pub(crate) sha256: String,
    pub(crate) size: u64,
    pub(crate) mode: u32,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Expected {
    pub(crate) gitfile: Option<FileIdentity>,
    pub(crate) metadata: Option<String>,
    pub(crate) visible: String,
}
#[cfg(not(verus_keep_ghost))]
impl PartialEq for Expected {
    fn eq(&self, other: &Self) -> bool {
        rebind_observation_matches(
            self.gitfile == other.gitfile,
            self.metadata == other.metadata,
            self.visible == other.visible,
        )
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct Observation {
    pub(crate) expected: Expected,
    pub(crate) gitfile_bytes: Option<Vec<u8>>,
    pub(crate) visible: Value,
    pub(crate) metadata: Option<Value>,
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn pointer(base: &Path, value: &str) -> Result<PathBuf, String> {
    let mut path = PathBuf::new();
    for part in base.join(value).components() {
        match part {
            Component::CurDir => (),
            Component::ParentDir => {
                if !path.pop() {
                    return Err("Git pointer escapes filesystem root".into());
                }
            }
            _ => path.push(part.as_os_str()),
        }
    }
    Ok(path)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn snapshot(root: &Path, exclude_gitfile: bool) -> Result<Value, String> {
    fn visit(root: &Path, path: &Path, exclude: bool, rows: &mut Vec<Value>) -> Result<(), String> {
        let relative = path.strip_prefix(root).map_err(|e| e.to_string())?;
        if exclude && relative == Path::new(".git") {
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
    let (identity, bytes) = match fs::symlink_metadata(&gitfile) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (None, None),
        Err(e) => return Err(e.to_string()),
        Ok(m) if m.is_file() => {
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
        Ok(_) => {
            return Err(
                "rebind requires an absent or regular .git file, never a directory or symlink"
                    .into(),
            );
        }
    };
    let metadata = match fs::symlink_metadata(metadata) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e.to_string()),
        Ok(m) if m.is_dir() => Some(snapshot(metadata, false)?),
        Ok(_) => return Err("selected worktree metadata is not a real directory".into()),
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
    match fs::symlink_metadata(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e.to_string()),
        Ok(m) if m.is_file() => {
            let (sha256, size) = file_identity(path)?;
            Ok(Some(FileIdentity {
                sha256,
                size,
                mode: m.permissions().mode() & 0o7777,
            }))
        }
        Ok(_) => Err(format!(
            "expected an absent or regular file: {}",
            path.display()
        )),
    }
}
