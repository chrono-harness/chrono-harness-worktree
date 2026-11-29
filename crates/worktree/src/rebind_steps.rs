//! One preservation and attachment path, shared by initial and resumed rebind.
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

/// Only a donor pointing to this exact allocation can supply its Git index.
pub fn allocated_checkout<T>(pointer: Option<&[u8]>, metadata: &[u8], donor: T, target: T) -> (checkout: T)
    ensures checkout == if pointer matches Some(path) && path@ == metadata@ { donor } else { target },
{
    match pointer { Some(path) if unchanged_report(path,metadata) => donor, _ => target }
}

pub enum PointerState { Original, Attached, Missing, Disagreement }
pub fn allocation_pointers(old: bool, donor: bool, target: bool, agree: bool) -> (state: PointerState)
    ensures (state is Missing) == (!old && !target),
        (state is Disagreement) == (!old && target && donor && !agree),
        (state is Original) == old,
        (state is Attached) == (!old && target && (!donor || agree)),
{
    if old { PointerState::Original }
    else if !target { PointerState::Missing }
    else if donor && !agree { PointerState::Disagreement }
    else { PointerState::Attached }
}
pub fn distinct_member<F: FnOnce() -> Result<bool, String>>(same_parent: bool, original: bool, directory: F) -> (out: Result<bool, String>)
    requires same_parent && !original ==> directory.requires(()),
    ensures if same_parent && !original { directory.ensures((),out) } else { out == Ok::<bool,String>(false) },
{ if same_parent && !original { directory() } else { Ok(false) } }

pub fn allowed_backlink(donor: bool, target: bool) -> (ok: bool) ensures ok == (donor || target) { donor || target }

pub fn head_state(detached: bool, branch: bool) -> (valid: bool) ensures valid == (detached || branch) { detached || branch }

pub enum Update { Keep, Write, Reject }
/// An unlocked association is observation-only. Only the actual transaction
/// owner can fill a missing index or set the branch in its allocated metadata.
pub fn metadata_update(locked: bool, matches: bool) -> (next: Update)
    ensures (next is Keep) == matches, (next is Write) == (locked && !matches),
        (next is Reject) == (!locked && !matches),
{ if matches { Update::Keep } else if locked { Update::Write } else { Update::Reject } }

pub fn save_original(already_saved: bool, expected: bool) -> (save: bool)
    ensures save == (!already_saved && expected), { !already_saved && expected }

pub fn incomplete_allocation<F: FnOnce() -> Result<bool, String>>(allocated: bool, inventory: F) -> (out: Result<bool,String>)
    requires !allocated ==> inventory.requires(()),
    ensures if allocated { out == Ok::<bool,String>(false) } else { inventory.ensures((),out) },
{ if allocated { Ok(false) } else { inventory() } }

pub fn pointer_publication(original: bool, attached: bool) -> (next: Update)
    ensures (next is Write) == original, (next is Keep) == (!original && attached),
        (next is Reject) == (!original && !attached),
{ if original { Update::Write } else if attached { Update::Keep } else { Update::Reject } }

pub enum RetainedDirectory { Backup, Donor }
pub fn retained_name(directory: &RetainedDirectory, name: Option<&str>) -> (allowed: bool)
    ensures allowed == match name {
        Some(s) => match directory { RetainedDirectory::Backup => s@ == "gitfile"@ || s@ == "metadata"@,
            RetainedDirectory::Donor => s@ == ".git"@ }, None => false,
    },
{
    match name { Some(s) => match directory {
        RetainedDirectory::Backup => <&str>::exec_eq(s,"gitfile") || <&str>::exec_eq(s,"metadata"),
        RetainedDirectory::Donor => <&str>::exec_eq(s,".git"),
    }, None => false }
}

pub enum BackupPointer { Preserved, CheckOriginal, Reject }

pub fn rebind_backup_pointer(matches: bool, complete: bool, saved: bool) -> (next: BackupPointer)
    ensures (next is Preserved) == matches,
        (next is CheckOriginal) == (!matches && !complete && !saved),
        (next is Reject) == (!matches && (complete || saved)),
{
    if matches { BackupPointer::Preserved } else if complete || saved { BackupPointer::Reject }
    else { BackupPointer::CheckOriginal }
}

pub enum RebindLockCheck { VerifyOwner, VerifyCompleted, Reject }

pub fn rebind_lock_check(locked: bool, target_points_to_donor: bool) -> (next: RebindLockCheck)
    ensures (next is VerifyOwner) == locked,
        (next is VerifyCompleted) == (!locked && target_points_to_donor),
        (next is Reject) == (!locked && !target_points_to_donor),
{
    if locked { RebindLockCheck::VerifyOwner }
    else if target_points_to_donor { RebindLockCheck::VerifyCompleted }
    else { RebindLockCheck::Reject }
}

pub fn rebind_unlocked_attachment(donor_exists: bool, backlink_matches_target: bool) -> (ok: bool)
    ensures ok == (!donor_exists && backlink_matches_target),
{ !donor_exists && backlink_matches_target }

pub fn rebind_can_verify_index(same_metadata: bool, locked: bool) -> (ok: bool)
    ensures ok == (same_metadata && !locked),
{ same_metadata && !locked }

pub fn rebind_index(observed: Option<&str>, expected: &str) -> (out: Result<bool, &'static str>)
    ensures match observed {
        None => out == Ok::<bool, &str>(false),
        Some(tree) => if tree@ == expected@ { out == Ok::<bool, &str>(true) } else {
            out.is_err() && out->Err_0@ == "rebound index differs from explicit tree; preserve it"@
        }
    },
{
    match observed {
        None => Ok(false),
        Some(tree) if <&str>::exec_eq(tree, expected) => Ok(true),
        Some(_) => Err("rebound index differs from explicit tree; preserve it"),
    }
}


pub fn rebind_metadata_preserved(
    complete: bool, saved_matches: bool, original_absent: bool,
    saved_absent: bool, original_matches: bool,
) -> (admitted: bool)
    ensures admitted == ((saved_matches && original_absent)
        || (!complete && saved_absent && original_matches)),
{
    (saved_matches && original_absent) || (!complete && saved_absent && original_matches)
}

pub fn rebind_attachment_matches(
    target: bool, head: bool, branch: bool, locked: bool, prunable: bool,
) -> (verified: bool)
    ensures verified == (target && head && branch && !locked && !prunable),
{
    target && head && branch && !locked && !prunable
}

}

#[cfg(not(verus_keep_ghost))]
use crate::{
    rebind_inputs::{self as inputs, Expected},
    start::{self, Runner},
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::Write,
    os::unix::{ffi::OsStrExt, fs::PermissionsExt},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Scope<'a> {
    pub root: &'a Path,
    pub target: &'a Path,
    pub metadata: &'a Path,
    pub backup: &'a Path,
    pub donor: &'a Path,
    pub branch: &'a str,
    pub head: &'a str,
    pub tree: &'a str,
    pub token: &'a str,
    pub expected: &'a Expected,
}
#[cfg(not(verus_keep_ghost))]
fn text(path: &Path) -> Result<&str, String> {
    path.to_str()
        .ok_or_else(|| "rebind path is not UTF-8".into())
}
#[cfg(not(verus_keep_ghost))]
fn directory(path: &Path) -> Result<bool, String> {
    match inputs::physical_input(
        inputs::PhysicalRole::Metadata,
        inputs::physical_metadata(path)?.as_ref(),
    ) {
        inputs::PhysicalInput::Missing => Ok(false),
        inputs::PhysicalInput::Use => Ok(true),
        inputs::PhysicalInput::Reject => Err(format!(
            "rebind directory is not physical: {}",
            path.display()
        )),
    }
}
#[cfg(not(verus_keep_ghost))]
fn entries(path: &Path, scope: &RetainedDirectory) -> Result<(), String> {
    if directory(path)? {
        for entry in fs::read_dir(path).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            if !retained_name(scope, entry.file_name().to_str()) {
                return Err(format!(
                    "preserve unexpected recovery entry: {}",
                    entry.path().display()
                ));
            }
        }
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
fn bytes(path: &Path) -> Result<Vec<u8>, String> {
    inputs::identity(path)?.ok_or("required rebind file is absent")?;
    fs::read(path).map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
fn pointer(checkout: &Path) -> Result<Option<PathBuf>, String> {
    if inputs::identity(&checkout.join(".git"))?.is_none() {
        return Ok(None);
    }
    let raw = bytes(&checkout.join(".git"))?;
    let raw = std::str::from_utf8(&raw).map_err(|_| "new Git pointer is not UTF-8")?;
    let path = raw
        .strip_prefix("gitdir: ")
        .ok_or("new Git pointer is malformed")?;
    Ok(Some(inputs::pointer(
        checkout,
        path.trim_end_matches('\n'),
    )?))
}
#[cfg(not(verus_keep_ghost))]
fn digest(path: &Path) -> Result<Option<String>, String> {
    if directory(path)? {
        Ok(Some(
            inputs::snapshot(path, false)?["sha256"]
                .as_str()
                .unwrap()
                .into(),
        ))
    } else {
        Ok(None)
    }
}
#[cfg(not(verus_keep_ghost))]
impl Scope<'_> {
    fn preserved(&self, complete: bool) -> Result<(), String> {
        entries(self.backup, &RetainedDirectory::Backup)?;
        let saved_pointer = inputs::identity(&self.backup.join("gitfile"))?;
        match rebind_backup_pointer(
            inputs::same_file_input(&saved_pointer, &self.expected.gitfile),
            complete,
            saved_pointer.is_some(),
        ) {
            BackupPointer::Preserved => (),
            BackupPointer::CheckOriginal => {
                if !inputs::same_file_input(
                    &inputs::identity(&self.target.join(".git"))?,
                    &self.expected.gitfile,
                ) {
                    return Err("preserved Git pointer identity changed or is missing".into());
                }
            }
            BackupPointer::Reject => {
                return Err("preserved Git pointer identity changed or is missing".into());
            }
        }
        let saved = digest(&self.backup.join("metadata"))?;
        let original = digest(self.metadata)?;
        if rebind_metadata_preserved(
            complete,
            inputs::same_digest(&saved, &self.expected.metadata),
            original.is_none(),
            saved.is_none(),
            inputs::same_digest(&original, &self.expected.metadata),
        ) {
            return Ok(());
        }
        Err("preserved metadata identity changed, duplicated or is missing".into())
    }
    fn visible(&self) -> Result<(), String> {
        if !super::facts::identity_text(
            inputs::snapshot(self.target, true)?["sha256"].as_str(),
            &self.expected.visible,
        ) {
            return Err("visible work changed during metadata rebind".into());
        }
        Ok(())
    }
    fn allocation(&self) -> Result<Option<(PathBuf, bool)>, String> {
        entries(self.donor, &RetainedDirectory::Donor)?;
        let old_pointer = inputs::same_file_input(
            &inputs::identity(&self.target.join(".git"))?,
            &self.expected.gitfile,
        );
        let from_donor = pointer(self.donor)?;
        let from_target = if old_pointer {
            None
        } else {
            pointer(self.target)?
        };
        match allocation_pointers(
            old_pointer,
            from_donor.is_some(),
            from_target.is_some(),
            from_donor == from_target,
        ) {
            PointerState::Missing => return Err("target Git pointer changed".into()),
            PointerState::Disagreement => {
                return Err("donor and target point to different metadata".into());
            }
            PointerState::Original | PointerState::Attached => (),
        }
        let Some(metadata) = from_donor.or(from_target.clone()) else {
            return Ok(None);
        };
        if !distinct_member(
            metadata.parent() == self.metadata.parent(),
            metadata == self.metadata,
            || directory(&metadata),
        )? {
            return Err("new metadata is not a distinct physical common-repository member".into());
        }
        let common = self.metadata.parent().unwrap().parent().unwrap();
        let raw = bytes(&metadata.join("commondir"))?;
        let raw = std::str::from_utf8(&raw).map_err(|_| "common pointer is not UTF-8")?;
        if inputs::pointer(&metadata, raw.trim_end_matches('\n'))? != common {
            return Err("donor belongs to another repository".into());
        }
        let raw = bytes(&metadata.join("gitdir"))?;
        let raw = std::str::from_utf8(&raw).map_err(|_| "metadata backlink is not UTF-8")?;
        let backlink = inputs::pointer(&metadata, raw.trim_end_matches('\n'))?;
        if !allowed_backlink(
            backlink == self.donor.join(".git"),
            backlink == self.target.join(".git"),
        ) {
            return Err("new metadata belongs to another checkout".into());
        }
        let lock = inputs::identity(&metadata.join("locked"))?;
        let locked = lock.is_some();
        match rebind_lock_check(locked, from_target.as_ref() == Some(&metadata)) {
            RebindLockCheck::VerifyOwner => {
                let owner = bytes(&metadata.join("locked"))?;
                if !crate::maintenance::unchanged_report(
                    &owner,
                    format!("{}\n", self.token).as_bytes(),
                ) {
                    return Err("rebind ownership lock mismatch".into());
                }
            }
            RebindLockCheck::VerifyCompleted => {
                if !rebind_unlocked_attachment(
                    directory(self.donor)?,
                    backlink == self.target.join(".git"),
                ) {
                    return Err("unlocked rebind is not a completed attachment".into());
                }
            }
            RebindLockCheck::Reject => {
                return Err("unlocked rebind is not a completed attachment".into());
            }
        }
        let head = bytes(&metadata.join("HEAD"))?;
        if !head_state(
            crate::maintenance::unchanged_report(&head, format!("{}\n", self.head).as_bytes()),
            crate::maintenance::unchanged_report(
                &head,
                format!("ref: {}\n", self.branch).as_bytes(),
            ),
        ) {
            return Err("donor HEAD or branch changed".into());
        }
        for name in ["index.lock", "HEAD.lock"] {
            if inputs::physical_metadata(&metadata.join(name))?.is_some() {
                return Err("preserve interrupted Git lock; reconcile it before resuming".into());
            }
        }
        Ok(Some((metadata, locked)))
    }
    fn location(&self, metadata: &Path) -> Result<&Path, String> {
        let donor_pointer = pointer(self.donor)?;
        Ok(allocated_checkout(
            donor_pointer
                .as_ref()
                .map(|path| path.as_os_str().as_bytes()),
            metadata.as_os_str().as_bytes(),
            self.donor,
            self.target,
        ))
    }
    fn index(&self, r: &mut Runner, metadata: &Path) -> Result<bool, String> {
        let observed = if inputs::identity(&metadata.join("index"))?.is_some() {
            Some(r.text(self.location(metadata)?, &["write-tree"])?)
        } else {
            None
        };
        rebind_index(observed.as_deref().map(str::trim), self.tree).map_err(str::to_owned)
    }
    pub(crate) fn finish(
        &self,
        r: &mut Runner,
        report: &mut Value,
        stable: impl Fn(&mut Runner, &Value) -> Result<(), String>,
    ) -> Result<(), String> {
        // Reject conflicts before any preservation or attachment effect.
        self.visible()?;
        self.preserved(false)?;
        let allocation = self.allocation()?;
        if let Some((metadata, _)) = &allocation {
            self.index(r, metadata)?;
        }
        if incomplete_allocation(allocation.is_some(), || {
            Ok(r.inventory(self.root)?.iter().any(|row| {
                row.get("worktree")
                    .is_some_and(|p| Path::new(p) == self.donor)
            }))
        })? {
            return Err("donor metadata is incomplete; reconcile the retained allocation".into());
        }
        stable(r, report)?;
        if !directory(self.backup)? {
            fs::create_dir(self.backup).map_err(|e| format!("rebind backup: {e}"))?;
        }
        report["phase"] = value!("backup-created");
        if save_original(
            inputs::identity(&self.backup.join("gitfile"))?.is_some(),
            self.expected.gitfile.is_some(),
        ) {
            let original = bytes(&self.target.join(".git"))?;
            // Publish complete bytes atomically; incomplete temporary data never replaces the saved pointer.
            let mut f = tempfile::Builder::new()
                .prefix("gitfile-")
                .tempfile_in(self.backup)
                .map_err(|e| e.to_string())?;
            f.write_all(&original).map_err(|e| e.to_string())?;
            f.as_file()
                .set_permissions(fs::Permissions::from_mode(
                    self.expected.gitfile.as_ref().unwrap().mode,
                ))
                .map_err(|e| e.to_string())?;
            f.as_file().sync_all().map_err(|e| e.to_string())?;
            f.persist_noclobber(self.backup.join("gitfile"))
                .map_err(|e| e.to_string())?;
        }
        if directory(self.metadata)? {
            self.preserved(false)?;
            fs::rename(self.metadata, self.backup.join("metadata"))
                .map_err(|e| format!("preserve original metadata: {e}"))?;
        }
        self.preserved(true)?;
        report["phase"] = value!("original-metadata-preserved");
        self.visible()?;
        stable(r, report)?;
        if allocation.is_none() {
            r.git(
                self.root,
                &[
                    "worktree",
                    "add",
                    "--detach",
                    "--no-checkout",
                    "--lock",
                    "--reason",
                    self.token,
                    "--",
                    text(self.donor)?,
                    self.head,
                ],
            )?;
        }
        report["phase"] = value!("donor-created");
        let (metadata, locked) = self
            .allocation()?
            .ok_or("donor pointer missing after creation")?;
        report["new_metadata_path"] = value!(metadata);
        let location = self.location(&metadata)?;
        self.visible()?;
        self.preserved(true)?;
        stable(r, report)?;
        let head_matches = crate::maintenance::unchanged_report(
            &bytes(&metadata.join("HEAD"))?,
            format!("ref: {}\n", self.branch).as_bytes(),
        );
        match metadata_update(locked, head_matches) {
            Update::Reject => return Err("unlocked attachment has wrong branch or index".into()),
            Update::Write => {
                r.git(location, &["symbolic-ref", "HEAD", self.branch])?;
            }
            Update::Keep => (),
        }
        match metadata_update(locked, self.index(r, &metadata)?) {
            Update::Reject => return Err("unlocked attachment has wrong branch or index".into()),
            Update::Write => {
                r.git(location, &["read-tree", self.tree])?;
            }
            Update::Keep => (),
        }
        if locked {
            let original = inputs::same_file_input(
                &inputs::identity(&self.target.join(".git"))?,
                &self.expected.gitfile,
            );
            let attached = if original {
                false
            } else {
                pointer(self.target)?.as_ref() == Some(&metadata)
            };
            match pointer_publication(original, attached) {
                Update::Reject => return Err("original work changed before attachment".into()),
                Update::Keep => (),
                Update::Write => {
                    self.visible()?;
                    self.preserved(true)?;
                    stable(r, report)?;
                    let new_gitfile = bytes(&self.donor.join(".git"))?;
                    let pointer_mode = inputs::identity(&self.donor.join(".git"))?
                        .ok_or("donor pointer disappeared")?
                        .mode;
                    let mut replacement = tempfile::Builder::new()
                        .prefix(".chrono-rebind-")
                        .tempfile_in(self.target)
                        .map_err(|e| e.to_string())?;
                    replacement
                        .write_all(&new_gitfile)
                        .map_err(|e| e.to_string())?;
                    replacement
                        .as_file()
                        .set_permissions(fs::Permissions::from_mode(pointer_mode))
                        .map_err(|e| e.to_string())?;
                    replacement
                        .as_file()
                        .sync_all()
                        .map_err(|e| e.to_string())?;
                    replacement
                        .persist(self.target.join(".git"))
                        .map_err(|e| format!("new Git pointer publication: {e}"))?;
                }
            }
            report["phase"] = value!("pointer-published");
            self.visible()?;
            self.preserved(true)?;
            stable(r, report)?;
            r.git(self.root, &["worktree", "repair", "--", text(self.target)?])?;
            start::ensure_identity(
                r,
                self.root,
                self.target,
                self.branch.strip_prefix("refs/heads/").unwrap(),
                self.head,
                self.token,
            )?;
            if !self.index(r, &metadata)? {
                return Err("rebound index is absent".into());
            }
            self.allocation()?;
            if directory(self.donor)? {
                if let Some(path) = pointer(self.donor)? {
                    if path != metadata {
                        return Err("donor pointer changed; preserve it".into());
                    }
                    fs::remove_file(self.donor.join(".git")).map_err(|e| e.to_string())?;
                }
                fs::remove_dir(self.donor).map_err(|e| format!("preserve nonempty donor: {e}"))?;
            }
            report["phase"] = value!("attached");
            self.visible()?;
            self.preserved(true)?;
            stable(r, report)?;
            start::unlock(r, self.root, text(self.target)?, self.branch, self.head)?;
        }
        self.visible()?;
        self.preserved(true)?;
        stable(r, report)?;
        let (after, lock) = self
            .allocation()?
            .ok_or("completed attachment is missing")?;
        if !rebind_can_verify_index(after == metadata, lock) || !self.index(r, &after)? {
            return Err("attachment changed after unlock".into());
        }
        if !r.inventory(self.root)?.iter().any(|row| {
            rebind_attachment_matches(
                row.get("worktree")
                    .is_some_and(|p| Path::new(p) == self.target),
                row.get("HEAD").map(String::as_str) == Some(self.head),
                row.get("branch").map(String::as_str) == Some(self.branch),
                row.contains_key("locked"),
                row.contains_key("prunable"),
            )
        }) {
            return Err("completed attachment identity changed".into());
        }
        report["visible_after"] = value!(self.expected.visible);
        report["phase"] = value!("verified");
        report["backup_preserved"] = value!(true);
        report["donor_removed"] = value!(true);
        Ok(())
    }
}
