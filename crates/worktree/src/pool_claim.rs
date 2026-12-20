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

/// Claims record either Git object format. A retry must not mix widths.
pub(super) fn pool_oid(bytes: &[u8]) -> (ok: bool)
    ensures ok == ((bytes.len() == 40 || bytes.len() == 64) &&
        forall|i:int| 0 <= i < bytes.len() ==>
            (48 <= #[trigger] bytes@[i] <= 57 || 97 <= bytes@[i] <= 102)),
{
    if bytes.len() != 40 && bytes.len() != 64 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(),
            forall|k:int| 0 <= k < i ==> (48 <= #[trigger] bytes@[k] <= 57 || 97 <= bytes@[k] <= 102),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !(b'0' <= b && b <= b'9' || b'a' <= b && b <= b'f') { return false; }
        i += 1;
    }
    true
}

/// The native string split supplies each slash-delimited component.
pub(super) fn ref_component(empty: bool, dot: bool, lock: bool) -> (ok: bool)
    ensures ok == (!empty && !dot && !lock),
{ !empty && !dot && !lock }

pub(super) open spec fn legal_byte(b: u8) -> bool {
    b > 32 && b != 127 && b != 126 && b != 94 && b != 58 && b != 63 &&
        b != 42 && b != 91 && b != 92
}

pub(super) fn ref_bytes(bytes: &[u8]) -> (ok: bool)
    ensures ok == (forall|i:int| 0 <= i < bytes.len() ==> legal_byte(#[trigger] bytes@[i])),
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(),
            forall|k:int| 0 <= k < i ==> legal_byte(#[trigger] bytes@[k]),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if b <= 32 || b == 127 || matches!(b, b'~' | b'^' | b':' | b'?' | b'*' | b'[' | b'\\') {
            return false;
        }
        i += 1;
    }
    true
}

pub(super) fn branch_body<F>(trailing_dot: bool, double_dot: bool, reflog: bool,
    components: F, bytes: &[u8]) -> (ok: bool)
    where F: FnOnce() -> bool,
    requires components.requires(()),
    ensures if trailing_dot || double_dot || reflog { !ok }
        else { exists|valid:bool| #[trigger] components.ensures((),valid) &&
            ok == (valid && forall|i:int| 0 <= i < bytes.len() ==> legal_byte(#[trigger] bytes@[i])) },
{
    !trailing_dot && !double_dot && !reflog && components() && ref_bytes(bytes)
}

pub(super) fn refusal_branch(name: &str, branch: bool) -> (valid: bool)
    ensures valid == (name@ == "HEAD"@ || branch),
{ name == "HEAD" || branch }

pub(super) fn refusal_row(absolute: bool, reason: &str) -> (ok: bool)
    ensures ok == (absolute && reason@ != ""@),
{ absolute && reason != "" }

pub(super) fn directory_matches(directory: bool, opened: (u64,u64), current: (u64,u64)) -> (same: bool)
    ensures same == (directory && opened == current),
{ directory && opened.0 == current.0 && opened.1 == current.1 }

pub(super) fn claim_valid(requested: &str, previous: &str, requested_ref: bool, previous_ref: bool,
    previous_id: bool, base_id: bool, previous_width: usize, base_width: usize,
    reason: &str, absolute: bool, admin_absolute: bool, same_path: bool, same_id: bool)
    -> (out: Result<(),String>)
    ensures out.is_ok() == (requested_ref && previous_ref && requested@ != previous@ &&
        previous_id && base_id && previous_width == base_width && reason@ != ""@ &&
        absolute && admin_absolute && !same_path && !same_id),
        out.is_err() ==> (out->Err_0)@ == "invalid contributor pool claim identity"@,
{
    if !requested_ref || !previous_ref || requested == previous || !previous_id || !base_id ||
        previous_width != base_width || reason == "" || !absolute || !admin_absolute || same_path || same_id {
        Err("invalid contributor pool claim identity".to_string())
    } else { Ok(()) }
}

pub(super) fn registered_attachment(top: bool, admin: bool, checkout_id: bool, admin_id: bool,
    branch: &str, head: &str, old_branch: &str, old_head: &str, new_branch: &str, base: &str)
    -> (out: Result<Attachment,String>)
    ensures
        (out == Ok::<Attachment,String>(Attachment::Source)) == (top && admin && checkout_id && admin_id &&
            branch@ == old_branch@ && head@ == old_head@ && !(branch@ == new_branch@ && head@ == base@)),
        (out == Ok::<Attachment,String>(Attachment::Target)) == (top && admin && checkout_id && admin_id &&
            branch@ == new_branch@ && head@ == base@ && !(branch@ == old_branch@ && head@ == old_head@)),
        out.is_err() ==> (out->Err_0)@ == "reserved checkout, registration or branch identity changed"@,
{
    match attachment_phase(top && admin && checkout_id && admin_id,
        branch == old_branch && head == old_head, branch == new_branch && head == base) {
        Some(phase) => Ok(phase),
        None => Err("reserved checkout, registration or branch identity changed".to_string()),
    }
}

pub(super) fn reservation_owner(valid: Result<(),String>, branch: &str, base: &str,
    requested: &str, expected: &str) -> (out: Result<(),String>)
    ensures match valid {
        Err(e) => out == Err(e),
        Ok(()) => if branch@ == requested@ && base@ == expected@ { out == Ok(()) }
            else { out.is_err() && (out->Err_0)@ == "pool reservation belongs to another branch or base"@ },
    },
{
    valid?;
    if branch != requested || base != expected {
        return Err("pool reservation belongs to another branch or base".to_string());
    }
    Ok(())
}

pub(super) fn reservation_bytes<T,F>(bytes: &[u8], fresh: &[u8], empty: T, decode: F)
    -> (out: Result<T,String>)
    where F: FnOnce() -> Result<T,String>,
    requires bytes@ != fresh@ ==> decode.requires(()),
    ensures if bytes@ == fresh@ { out == Ok(empty) } else { decode.ensures((),out) },
{
    if bytes.len() != fresh.len() { return decode(); }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes.len() == fresh.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] bytes@[j] == fresh@[j],
            bytes@ != fresh@ ==> decode.requires(()),
        decreases bytes.len() - i,
    {
        if bytes[i] != fresh[i] { return decode(); }
        i += 1;
    }
    assert(bytes@ =~= fresh@);
    Ok(empty)
}

pub(super) fn open_marker<T>(opened: Result<T,(bool,String)>) -> (out: Result<Option<T>,String>)
    ensures out == match opened {
        Ok(file) => Ok(Some(file)),
        Err((missing,e)) => if missing { Ok(None) } else { Err(e) },
    },
{
    match opened {
        Ok(file) => Ok(Some(file)),
        Err((true,_)) => Ok(None),
        Err((false,e)) => Err(e),
    }
}

pub(super) fn read_regular<F>(regular: bool, read: F) -> (out: Result<Vec<u8>,String>)
    where F: FnOnce() -> Result<Vec<u8>,String>,
    requires regular ==> read.requires(()),
    ensures if regular { read.ensures((),out) }
        else { out.is_err() && (out->Err_0)@ == "invalid pool reservation file"@ },
{
    if !regular { return Err("invalid pool reservation file".to_string()); }
    read()
}

pub(super) fn source_claim<F>(valid: Result<(),String>, observe: F) -> (out: Result<(),String>)
    where F: FnOnce() -> Result<Attachment,String>,
    requires valid.is_ok() ==> observe.requires(()),
    ensures match valid {
        Err(e) => out == Err(e),
        Ok(()) => match out {
            Ok(()) => exists|phase:Attachment| #[trigger] observe.ensures((),Ok(phase)),
            Err(e) => observe.ensures((),Err(e)),
        },
    },
{
    valid?;
    observe()?;
    Ok(())
}

/// Persistence consumes only a synced temporary file. A directory-sync
/// failure is returned even though the marker is already visible.
pub(super) fn publish_claim<T,S,P,D>(written: Result<T,String>, sync: S, publish: P, directory: D)
    -> (out: Result<(),String>)
    where S: FnOnce(T) -> Result<T,String>, P: FnOnce(T) -> Result<(),(bool,String)>,
        D: FnOnce() -> Result<(),String>,
    requires written.is_ok() ==> sync.requires((written.unwrap(),)),
        forall|t:T| publish.requires((t,)), directory.requires(()),
    ensures match written {
        Err(e) => out == Err(e),
        Ok(t) => (out.is_err() && sync.ensures((t,),Err(out->Err_0))) ||
            (exists|f:T| #[trigger] sync.ensures((t,),Ok(f)) &&
                (exists|p:Result<(),(bool,String)>| #[trigger] publish.ensures((f,),p) && match p {
                    Ok(()) => directory.ensures((),out),
                    Err((true,_)) => out.is_err() && (out->Err_0)@ == "a pool reservation already exists"@,
                    Err((false,e)) => out == Err(e),
                })),
    },
{
    let file = sync(written?)?;
    match publish(file) {
        Ok(()) => directory(),
        Err((true,_)) => Err("a pool reservation already exists".to_string()),
        Err((false,e)) => Err(e),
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

    // verus-boundary a477836c0d2ec9a49a3e9ee0d68e99336619530d19cc0631e2bc354334e47166 Deserialize the native string and supply the observed head ref to refusal_branch.
    fn read_refusal_branch<'de, D: Deserializer<'de>>(
        input: D,
    ) -> Result<Option<String>, D::Error> {
        let branch = String::deserialize(input)?;
        if super::refusal_branch(&branch, head_ref(&branch)) {
            Ok(Some(branch))
        } else {
            Err(serde::de::Error::custom("invalid pool refusal branch"))
        }
    }

    // verus-boundary 4c16e3917da96d6535c7ba54f5f077a81a46756f7a1172ab18780569d2845cfe Deserialize ordered refusal records and serialize each row admitted by refusal_row.
    fn read_refusals<'de, D: Deserializer<'de>>(input: D) -> Result<Vec<Value>, D::Error> {
        Vec::<Refusal>::deserialize(input)?
            .into_iter()
            .map(|r| {
                if !super::refusal_row(r.path.is_absolute(), &r.reason) {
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

    // verus-boundary ebec6add30e8f77276558be308510c87297952e77d5b3a6d78c5416f8aa1f004 Read the opened directory and canonical no-follow metadata for directory_matches.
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
        if !super::directory_matches(
            current.is_dir(),
            (metadata.dev(), metadata.ino()),
            (current.dev(), current.ino()),
        ) {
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

    // verus-boundary a48eb79fd428704d5cbc3e0086be81f286b5797e606aec1a11654fffa6446e81 Supply native prefix, delimiter and component string observations to branch_body, ref_component and ref_bytes.
    fn head_ref(name: &str) -> bool {
        name.strip_prefix("refs/heads/").is_some_and(|part| {
            super::branch_body(
                part.ends_with('.'),
                part.contains(".."),
                part.contains("@{"),
                || {
                    part.split('/').all(|component| {
                        super::ref_component(
                            component.is_empty(),
                            component.starts_with('.'),
                            component.ends_with(".lock"),
                        )
                    })
                },
                part.as_bytes(),
            )
        })
    }

    impl Claim {
        #[allow(clippy::too_many_arguments)]
        // verus-boundary a01634fec2b88f2913ebcaa763db30938022ac1b9a16b466b18c6aaa887b6cbc Collect native directory identities and validated refusal records, construct the claim and invoke validate.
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

        // verus-boundary 73e8ac94c996d450003cf7bbd4a5677dc76cc6c9714786a35fa1f2cfa41ff7a6 Supply native path and directory observations, branch predicates and pool_oid results to claim_valid.
        fn validate(&self) -> Result<(), String> {
            super::claim_valid(
                &self.requested_branch,
                &self.previous_branch,
                head_ref(&self.requested_branch),
                head_ref(&self.previous_branch),
                super::pool_oid(self.previous_head.as_bytes()),
                super::pool_oid(self.base.as_bytes()),
                self.previous_head.len(),
                self.base.len(),
                &self.reuse_reason,
                self.path.is_absolute(),
                self.admin.is_absolute(),
                self.path == self.admin,
                self.checkout_id == self.admin_id,
            )
        }

        /// Supply the same Git identity snapshot that was acquired inside the allocator leases.
        // verus-boundary bb97ea795a80045cc87df0b64b1526a00003bb0f4d4aa502d273406cf67dce86 Supply two native observations and the caller's Git identity to registered_attachment.
        pub(crate) fn attachment(
            &self,
            path: &Path,
            admin: &Path,
            actual_branch: &str,
            actual_head: &str,
        ) -> Result<Attachment, String> {
            let (top, top_id) = observe(path)?;
            let (gitdir, gitdir_id) = observe(admin)?;
            super::registered_attachment(
                top == self.path,
                gitdir == self.admin,
                top_id == self.checkout_id,
                gitdir_id == self.admin_id,
                actual_branch,
                actual_head,
                &self.previous_branch,
                &self.previous_head,
                &self.requested_branch,
                &self.base,
            )
        }
    }

    // verus-boundary 7c8b3dd09feda44f97661a02dc2955d0697879fb4da461e7763ae683c2f7af8f Supply no-follow open, file type, original bytes and decoded claim to open_marker, read_regular, reservation_bytes and reservation_owner.
    pub(crate) fn read(
        marker: &Path,
        requested_branch: &str,
        base: &str,
    ) -> Result<Option<Reservation>, String> {
        let opened = open(
            marker,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .map_err(|e| {
            (
                e == rustix::io::Errno::NOENT,
                format!("read {}: {e}", marker.display()),
            )
        });
        let Some(fd) = super::open_marker(opened)? else {
            return Ok(None);
        };
        let mut file = File::from(fd);
        let regular = file.metadata().map_err(|e| e.to_string())?.is_file();
        let bytes = super::read_regular(regular, || {
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes).map_err(|e| e.to_string())?;
            Ok(bytes)
        })?;
        super::reservation_bytes(
            &bytes,
            format!("{requested_branch}\n{base}\n").as_bytes(),
            Some(Reservation::Fresh),
            || {
                let claim: Claim = serde_json::from_slice(&bytes)
                    .map_err(|e| format!("invalid pool claim record: {e}"))?;
                super::reservation_owner(
                    claim.validate(),
                    &claim.requested_branch,
                    &claim.base,
                    requested_branch,
                    base,
                )?;
                Ok(Some(Reservation::Claimed(claim)))
            },
        )
    }

    /// Publish an already-synced file without replacing a reservation created by another worker.
    // verus-boundary ae6143e767ca05b3b5a930758121adf3ed792896f6369515e92eea0a40174ccd Bind source_claim and publish_claim to native attachment, JSON temporary file, sync and persist_noclobber operations.
    pub(crate) fn create(marker: &Path, claim: &Claim) -> Result<(), String> {
        super::source_claim(claim.validate(), || {
            claim.attachment(
                &claim.path,
                &claim.admin,
                &claim.previous_branch,
                &claim.previous_head,
            )
        })?;
        let dir = marker
            .parent()
            .ok_or("missing pool reservation directory")?;
        let mut temp = tempfile::NamedTempFile::new_in(dir).map_err(|e| e.to_string())?;
        serde_json::to_writer(&mut temp, claim).map_err(|e| e.to_string())?;
        let written = temp
            .write_all(b"\n")
            .map(|()| temp)
            .map_err(|e| e.to_string());
        super::publish_claim(
            written,
            |file| {
                file.as_file().sync_all().map_err(|e| e.to_string())?;
                Ok(file)
            },
            |file| {
                file.persist_noclobber(marker).map(|_| ()).map_err(|e| {
                    (
                        e.error.kind() == ErrorKind::AlreadyExists,
                        e.error.to_string(),
                    )
                })
            },
            || {
                File::open(dir)
                    .and_then(|f| f.sync_all())
                    .map_err(|e| e.to_string())
            },
        )
    }
}
