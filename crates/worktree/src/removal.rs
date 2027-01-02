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
/// another reported write or a verified child removal can renew a directory stamp.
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
    // verus-boundary c5e3bbd60184ca81ef51ef6083751daa2570722d98c60ae8e1ce9cb8eae39535 Require an exact native identity and stamp with checked_stamp.
    pub(crate) fn verify(&self, m: &fs::Metadata) -> Result<(), String> {
        self.checked_stamp(m, false).map(drop)
    }

    // verus-boundary 1a4ce05f26979ae8ede0db7dc885eabab362e6509d59d060b58201bbe3fbab51 Bind a verified child removal to a fresh lstat of its recorded parent, keeping the original identity.
    pub(crate) fn removed_child(&mut self, parent: &Path) -> Result<(), String> {
        let metadata = fs::symlink_metadata(parent).map_err(|e| e.to_string())?;
        self.stamp = self.checked_stamp(&metadata, true)?;
        Ok(())
    }

    // verus-boundary 8e887e41ec51b12225e6acb3ec770bbfafa0a6dafacc1600aec19f7d18905d2e Serialize the same lstat fields as the custodian and return the stamp accepted by written_entry.
    fn checked_stamp(&self, m: &fs::Metadata, parent: bool) -> Result<String, String> {
        use std::os::unix::fs::MetadataExt;
        let kind = crate::artifact_disposal::physical_kind(m.is_dir(), m.is_file(), m.is_symlink());
        let stamp = format!(
            "{}:{}:{}:{}:{}",
            m.len(),
            m.mtime(),
            m.mtime_nsec(),
            m.ctime(),
            m.ctime_nsec()
        );
        written_entry(
            m.is_dir() || (!parent && m.is_file()),
            parent,
            &format!("{}:{}:{kind}", m.dev(), m.ino()),
            &stamp,
            &self.identity,
            &self.stamp,
        )?;
        Ok(stamp)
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

    // verus-boundary 5cc304f1ebb5bcccdc89cd7061dc37b4e1ea59fcd4d8347ccda684ef7bd0c800 Supply the native policy lstat and NotFound classification to removal_policy.
    pub(crate) fn required(root: &Path) -> Result<bool, String> {
        policy::removal_policy(
            fs::symlink_metadata(root.join(crate::retention::POLICY_PATH))
                .map(|_| ())
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )
    }

    // verus-boundary 1081bd846f1b99aad17933482b46573931fe6f9e21da85e491476de66c8c9d15 Supply native path validation to recover_entries, metadata to removal_policy and socket, descriptor and capability operations to removal_scope.
    pub(crate) fn open(root: &Path, paths: &[String]) -> Result<Option<Self>, String> {
        policy::recover_entries((), paths.len(), |(), i| {
            crate::document::relative_path(&paths[i])?;
            Ok::<(), String>(())
        })?;
        policy::removal_scope(
            Self::required(root),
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
