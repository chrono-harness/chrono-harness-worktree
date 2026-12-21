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
}

#[cfg(not(verus_keep_ghost))]
use crate::{retention_session::Session, verified_lifecycle as policy};
#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(not(verus_keep_ghost))]
use std::{cell::RefCell, fs, os::fd::AsFd, path::Path};

#[cfg(not(verus_keep_ghost))]
pub struct Guard {
    session: RefCell<Session>,
    // The subprocess and any deliberately handed-off child share the original open descriptions.
    _capabilities: crate::process_fds::Scope,
}

#[cfg(not(verus_keep_ghost))]
impl Guard {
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
