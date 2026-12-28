//! Exclude overlapping final-original publications while removing outputs.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
/// An opened removal scope must come with an actual lease.
pub(crate) fn require_descriptors(count: usize) -> (result: Result<(), &'static str>)
    ensures
        result.is_ok() == (count > 0),
        count == 0 ==> result == Err::<(), &str>("missing removal descriptors"),
{
    if count == 0 { Err("missing removal descriptors") } else { Ok(()) }
}

/// A custody observation must match the actual generation exactly. Only
/// another reported write to the same directory can advance its timestamp.
pub(crate) fn written_entry(physical: bool, renewed_parent: bool, identity: &str, stamp: &str,
    recorded_identity: &str, recorded_stamp: &str) -> (out: Result<(),String>)
    ensures out.is_ok() == (physical && identity@ == recorded_identity@ &&
        (renewed_parent || stamp@ == recorded_stamp@)),
        out.is_err() ==> out->Err_0@ == "removal metadata changed; preserve checkout"@,
{
    if physical && identity == recorded_identity && (renewed_parent || stamp == recorded_stamp) { Ok(()) }
    else { Err("removal metadata changed; preserve checkout".to_string()) }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{retention_session::Session, verified_lifecycle as policy};
#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    collections::BTreeMap,
    fs,
    os::fd::AsFd,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
pub(crate) struct WrittenEntry {
    path: String,
    identity: String,
    stamp: String,
}

#[cfg(not(verus_keep_ghost))]
impl WrittenEntry {
    // verus-boundary 0646d246e57f05cc9c902d3a06085eaf8f2c23b40124cbf466f8ff104fbb7e08 Serialize the same lstat fields as the custodian's sealed member and supply them to written_entry.
    pub(crate) fn verify(&self, m: &fs::Metadata) -> Result<(), String> {
        use std::os::unix::fs::MetadataExt;
        let kind = crate::artifact_disposal::physical_kind(m.is_dir(), m.is_file(), m.is_symlink());
        written_entry(
            m.is_dir() || m.is_file(),
            false,
            &format!("{}:{}:{kind}", m.dev(), m.ino()),
            &format!(
                "{}:{}:{}:{}:{}",
                m.len(),
                m.mtime(),
                m.mtime_nsec(),
                m.ctime(),
                m.ctime_nsec()
            ),
            &self.identity,
            &self.stamp,
        )
    }
}

/// These observations live only for the current guarded disposal.
#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub struct GuardWrites(pub(crate) RefCell<BTreeMap<PathBuf, WrittenEntry>>);

#[cfg(not(verus_keep_ghost))]
pub struct Guard {
    session: RefCell<Session>,
    // The subprocess and any deliberately handed-off child share the original open descriptions.
    _capabilities: crate::process_fds::Scope,
}

#[cfg(not(verus_keep_ghost))]
impl Guard {
    // verus-boundary e6709a82d1593ec65a155ddd799c9364c1990efb4144ad824b495ed4f33694a0 Bind the current check-removal response to checked relative paths, native lstat and recover_entries before admitting the effect.
    pub(crate) fn stable_with_writes(
        &self,
        root: &Path,
        writes: &GuardWrites,
    ) -> Result<(), String> {
        // A successful null check grants no write observations. In that
        // case the scanner keeps measuring every custody entry as before.
        let entries = self
            .session
            .borrow_mut()
            .call::<Option<Vec<WrittenEntry>>>(
                json!({"operation":"check-removal","observe_writes":true}),
            )?
            .unwrap_or_default();
        let count = entries.len();
        policy::recover_entries(
            (entries.into_iter(), writes.0.borrow_mut()),
            count,
            |(mut rows, mut known), _| {
                let row = rows.next().ok_or("missing removal write observation")?;
                let path = crate::document::no_symlink_parents(root, &row.path)?;
                let metadata = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
                row.verify(&metadata)?;
                if let Some(previous) = known.get(&path) {
                    written_entry(
                        metadata.is_dir() || metadata.is_file(),
                        metadata.is_dir(),
                        &row.identity,
                        &row.stamp,
                        &previous.identity,
                        &previous.stamp,
                    )?;
                }
                known.insert(path, row);
                Ok::<_, String>((rows, known))
            },
        )
    }

    // verus-boundary ee7aa95b87e2ff7a50d36eb910a9a9dea7ae599fd597549efbff85b29d326d26 Borrow a singleton path list for the native removal guard.
    pub fn one(root: &Path, path: &str) -> Result<Option<Self>, String> {
        Self::open(root, &[path.to_owned()])
    }

    // verus-boundary 06eea1e9cd9e77b0220939f2d5844d64d89682dc8188ed61de86757d5c5945bf Supply native path validation to recover_entries, metadata to removal_policy and socket, descriptor and capability operations to removal_scope.
    pub(crate) fn open(root: &Path, paths: &[String]) -> Result<Option<Self>, String> {
        policy::recover_entries((), paths.len(), |(), i| {
            crate::document::relative_path(&paths[i])?;
            Ok::<(), String>(())
        })?;
        let metadata = fs::symlink_metadata(root.join(".chrono-harness/retention.json"))
            .map(|_| ())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
        policy::removal_scope(
            policy::removal_policy(metadata),
            || {
                let mut session = Session::open(root)?;
                let granted =
                    session.call::<bool>(json!({"operation":"open-removal","paths":paths}))?;
                Ok((session, granted))
            },
            |mut session| {
                let fds = session.descriptors()?;
                Ok((session, fds))
            },
            |session, fds| {
                let borrowed = fds.iter().map(AsFd::as_fd).collect::<Vec<_>>();
                let capabilities = crate::process_fds::Scope::new(&borrowed)?;
                Ok(Self {
                    session: RefCell::new(session),
                    _capabilities: capabilities,
                })
            },
        )
    }

    // verus-boundary 9bbe2d588e0f0c1958755e253f3377ebf5058dfce7522b05af13f11498a08e24 Borrow the retained native session to issue the check-removal request.
    pub fn stable(&self) -> Result<(), String> {
        self.session
            .borrow_mut()
            .call(json!({"operation":"check-removal"}))
    }
}
