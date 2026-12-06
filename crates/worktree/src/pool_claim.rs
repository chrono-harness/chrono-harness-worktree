//! A retry may resume a claim only on the original physical checkout and Git registration.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Attachment {
    Source,
    Target,
}

/// Resolve a physical observation to at most one end of the recorded branch transition.
pub(super) fn attachment_phase(registered: bool, source: bool, target: bool) -> (phase: Option<Attachment>)
    ensures
        (phase == Some(Attachment::Source)) == (registered && source && !target),
        (phase == Some(Attachment::Target)) == (registered && target && !source),
        phase.is_none() == (!registered || source == target),
{
    match (registered, source, target) {
        (true, true, false) => Some(Attachment::Source),
        (true, false, true) => Some(Attachment::Target),
        _ => None,
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{Claim, Reservation, create, read};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::Attachment;
    use rustix::fs::{Mode, OFlags, open};
    use serde::{Deserialize, Deserializer, Serialize};
    use serde_json::Value;
    use std::fs::{self, File};
    use std::io::{ErrorKind, Read, Write};
    use std::os::unix::fs::MetadataExt;
    use std::path::{Path, PathBuf};

    #[derive(Clone, Debug, Eq, PartialEq)]
    pub(crate) enum Reservation {
        Fresh,
        Claimed(Claim),
    }

    #[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
    enum Schema {
        #[serde(rename = "chrono-worktree-pool-claim/v1")]
        V1,
    }

    #[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
    #[serde(deny_unknown_fields)]
    struct DirectoryId {
        dev: u64,
        ino: u64,
    }

    #[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
    #[serde(deny_unknown_fields)]
    struct Refusal {
        path: PathBuf,
        #[serde(
            default,
            deserialize_with = "read_refusal_branch",
            skip_serializing_if = "Option::is_none"
        )]
        branch: Option<String>,
        reason: String,
    }

    fn read_refusal_branch<'de, D: Deserializer<'de>>(
        input: D,
    ) -> Result<Option<String>, D::Error> {
        let branch = String::deserialize(input)?;
        if branch == "HEAD" || head_ref(&branch) {
            Ok(Some(branch))
        } else {
            Err(serde::de::Error::custom("invalid pool refusal branch"))
        }
    }

    fn read_refusals<'de, D: Deserializer<'de>>(input: D) -> Result<Vec<Value>, D::Error> {
        Vec::<Refusal>::deserialize(input)?
            .into_iter()
            .map(|r| {
                if !r.path.is_absolute() || r.reason.is_empty() {
                    return Err(serde::de::Error::custom("invalid pool refusal"));
                }
                serde_json::to_value(r).map_err(serde::de::Error::custom)
            })
            .collect()
    }

    #[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Claim {
        schema: Schema,
        pub(crate) requested_branch: String,
        pub(crate) base: String,
        pub(crate) path: PathBuf,
        checkout_id: DirectoryId,
        pub(crate) admin: PathBuf,
        admin_id: DirectoryId,
        pub(crate) previous_branch: String,
        pub(crate) previous_head: String,
        pub(crate) reuse_reason: String,
        #[serde(deserialize_with = "read_refusals")]
        pub(crate) refusals: Vec<Value>,
    }

    fn observe(path: &Path) -> Result<(PathBuf, DirectoryId), String> {
        let fd = open(
            path,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .map_err(|e| format!("open {}: {e}", path.display()))?;
        let metadata = File::from(fd).metadata().map_err(|e| e.to_string())?;
        let canonical = path.canonicalize().map_err(|e| e.to_string())?;
        let current = fs::symlink_metadata(&canonical).map_err(|e| e.to_string())?;
        if !current.is_dir() || (current.dev(), current.ino()) != (metadata.dev(), metadata.ino()) {
            return Err(format!(
                "pool directory changed identity: {}",
                path.display()
            ));
        }
        Ok((
            canonical,
            DirectoryId {
                dev: metadata.dev(),
                ino: metadata.ino(),
            },
        ))
    }

    fn oid(s: &str) -> bool {
        matches!(s.len(), 40 | 64)
            && s.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    }

    fn head_ref(name: &str) -> bool {
        name.strip_prefix("refs/heads/").is_some_and(|part| {
            !part.ends_with('.')
                && !part.contains("..")
                && !part.contains("@{")
                && part.split('/').all(|component| {
                    !component.is_empty()
                        && !component.starts_with('.')
                        && !component.ends_with(".lock")
                })
                && !part.bytes().any(|b| {
                    b.is_ascii_control()
                        || matches!(b, b' ' | b'~' | b'^' | b':' | b'?' | b'*' | b'[' | b'\\')
                })
        })
    }

    impl Claim {
        #[allow(clippy::too_many_arguments)]
        pub(crate) fn capture(
            requested_branch: &str,
            base: &str,
            path: &Path,
            admin: &Path,
            previous_branch: &str,
            previous_head: &str,
            reuse_reason: &str,
            refusals: &[Value],
        ) -> Result<Self, String> {
            let (path, checkout_id) = observe(path)?;
            let (admin, admin_id) = observe(admin)?;
            let refusals =
                read_refusals(Value::Array(refusals.to_vec())).map_err(|e| e.to_string())?;
            let claim = Self {
                schema: Schema::V1,
                requested_branch: requested_branch.into(),
                base: base.into(),
                path,
                checkout_id,
                admin,
                admin_id,
                previous_branch: previous_branch.into(),
                previous_head: previous_head.into(),
                reuse_reason: reuse_reason.into(),
                refusals,
            };
            claim.validate()?;
            Ok(claim)
        }

        fn validate(&self) -> Result<(), String> {
            if !head_ref(&self.requested_branch)
                || !head_ref(&self.previous_branch)
                || self.previous_branch == self.requested_branch
                || !oid(&self.previous_head)
                || !oid(&self.base)
                || self.previous_head.len() != self.base.len()
                || self.reuse_reason.is_empty()
                || !self.path.is_absolute()
                || !self.admin.is_absolute()
                || self.path == self.admin
                || self.checkout_id == self.admin_id
            {
                Err("invalid contributor pool claim identity".into())
            } else {
                Ok(())
            }
        }

        /// Supply the same Git identity snapshot that was acquired inside the allocator leases.
        pub(crate) fn attachment(
            &self,
            path: &Path,
            admin: &Path,
            actual_branch: &str,
            actual_head: &str,
        ) -> Result<Attachment, String> {
            let (top, top_id) = observe(path)?;
            let (gitdir, gitdir_id) = observe(admin)?;
            super::attachment_phase(
                top == self.path
                    && gitdir == self.admin
                    && top_id == self.checkout_id
                    && gitdir_id == self.admin_id,
                actual_branch == self.previous_branch && actual_head == self.previous_head,
                actual_branch == self.requested_branch && actual_head == self.base,
            )
            .ok_or_else(|| "reserved checkout, registration or branch identity changed".to_owned())
        }
    }

    pub(crate) fn read(
        marker: &Path,
        requested_branch: &str,
        base: &str,
    ) -> Result<Option<Reservation>, String> {
        let fd = match open(
            marker,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        ) {
            Ok(fd) => fd,
            Err(rustix::io::Errno::NOENT) => return Ok(None),
            Err(e) => return Err(format!("read {}: {e}", marker.display())),
        };
        let mut file = File::from(fd);
        if !file.metadata().map_err(|e| e.to_string())?.is_file() {
            return Err("invalid pool reservation file".into());
        }
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(|e| e.to_string())?;
        if bytes == format!("{requested_branch}\n{base}\n").as_bytes() {
            return Ok(Some(Reservation::Fresh));
        }
        let claim: Claim = serde_json::from_slice(&bytes)
            .map_err(|e| format!("invalid pool claim record: {e}"))?;
        claim.validate()?;
        if claim.requested_branch != requested_branch || claim.base != base {
            return Err("pool reservation belongs to another branch or base".into());
        }
        Ok(Some(Reservation::Claimed(claim)))
    }

    /// Publish an already-synced file without replacing a reservation created by another worker.
    pub(crate) fn create(marker: &Path, claim: &Claim) -> Result<(), String> {
        claim.validate()?;
        claim.attachment(
            &claim.path,
            &claim.admin,
            &claim.previous_branch,
            &claim.previous_head,
        )?;
        let dir = marker
            .parent()
            .ok_or("missing pool reservation directory")?;
        let mut temp = tempfile::NamedTempFile::new_in(dir).map_err(|e| e.to_string())?;
        serde_json::to_writer(&mut temp, claim).map_err(|e| e.to_string())?;
        temp.write_all(b"\n")
            .and_then(|_| temp.as_file().sync_all())
            .map_err(|e| e.to_string())?;
        temp.persist_noclobber(marker).map_err(|e| {
            if e.error.kind() == ErrorKind::AlreadyExists {
                "a pool reservation already exists".to_owned()
            } else {
                e.error.to_string()
            }
        })?;
        File::open(dir)
            .and_then(|f| f.sync_all())
            .map_err(|e| e.to_string())
    }
}
