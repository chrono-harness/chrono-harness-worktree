//! One preservation and attachment path, shared by initial and resumed rebind.
#[cfg(verus_keep_ghost)]
use super::maintenance_verification::unchanged_report;
#[cfg(not(verus_keep_ghost))]
use crate::maintenance::unchanged_report;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub(crate) fn publish_pointer<T,M,S,P>(written:Result<T,String>, mode:M, sync:S, publish:P)
    -> (out:Result<(),String>)
    where M:FnOnce(T)->Result<T,String>, S:FnOnce(T)->Result<T,String>, P:FnOnce(T)->Result<(),String>,
    requires written.is_ok() ==> mode.requires((written->Ok_0,)),
        forall|f:T| sync.requires((f,)), forall|f:T| publish.requires((f,)),
    ensures match written {
        Err(e)=>out==Err::<(),String>(e),
        Ok(f)=>(out.is_err() && mode.ensures((f,),Err(out->Err_0))) ||
            (exists|m:T| #[trigger] mode.ensures((f,),Ok(m)) &&
                ((out.is_err() && sync.ensures((m,),Err(out->Err_0))) ||
                    (exists|s:T| #[trigger] sync.ensures((m,),Ok(s)) && publish.ensures((s,),out)))),
    },
{
    let file=mode(written?)?;
    publish(sync(file)?)
}

pub(crate) fn initial_allocation<F>(allocated:bool, create:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires !allocated ==> create.requires(()),
    ensures if allocated { out.is_ok() } else { create.ensures((),out) },
{
    if allocated { Ok(()) } else { create() }
}


pub fn attachment_check<P,F>(visible:Result<(),String>, preserved:P, stable:F)
    -> (out:Result<(),String>)
    where P:FnOnce()->Result<(),String>, F:FnOnce()->Result<(),String>,
    requires visible.is_ok() ==> preserved.requires(()),
        visible.is_ok() && preserved.ensures((),Ok(())) ==> stable.requires(()),
    ensures match visible {
        Err(e)=>out==Err::<(),String>(e),
        Ok(())=>(out.is_err() && preserved.ensures((),out)) ||
            (preserved.ensures((),Ok(())) && stable.ensures((),out)),
    },
{
    visible?;
    preserved()?;
    stable()
}

pub fn retire_donor<F,D>(same:Option<bool>, remove:F, empty:D) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>, D:FnOnce()->Result<(),String>,
    requires same==Some(true) ==> remove.requires(()), same!=Some(false) ==> empty.requires(()),
    ensures match same {
        Some(false)=>out.is_err() && out->Err_0@=="donor pointer changed; preserve it"@,
        Some(true)=>(out.is_err() && remove.ensures((),out)) ||
            (remove.ensures((),Ok(())) && empty.ensures((),out)),
        None=>empty.ensures((),out),
    },
{
    match same {
        Some(false)=>return Err("donor pointer changed; preserve it".to_string()),
        Some(true)=>remove()?,
        None=>(),
    }
    empty()
}

pub(crate) fn read_present<T,F>(present:bool, read:F) -> (out:Result<Option<T>,String>)
    where F:FnOnce()->Result<T,String>,
    requires present ==> read.requires(()),
    ensures if present { match out {
        Ok(Some(value))=>read.ensures((),Ok(value)), Ok(None)=>false,
        Err(e)=>read.ensures((),Err(e)),
    } } else { out==Ok::<Option<T>,String>(None) },
{
    if present { Ok(Some(read()?)) } else { Ok(None) }
}

fn pointer_value<'a>(parsed:Option<Option<&'a str>>) -> (out:Result<&'a str,String>)
    ensures match parsed {
        None => out.is_err() && out->Err_0@ == "new Git pointer is not UTF-8"@,
        Some(None) => out.is_err() && out->Err_0@ == "new Git pointer is malformed"@,
        Some(Some(path)) => out == Ok(path),
    },
{
    match parsed {
        None => Err("new Git pointer is not UTF-8".to_string()),
        Some(None) => Err("new Git pointer is malformed".to_string()),
        Some(Some(path)) => Ok(path),
    }
}

pub(crate) fn required_file<T,F>(present:bool, read:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires present ==> read.requires(()),
    ensures if present { read.ensures((),out) }
        else { out.is_err() && out->Err_0@=="required rebind file is absent"@ },
{
    if present { read() } else { Err("required rebind file is absent".to_string()) }
}

pub(crate) fn check_saved_pointer<F>(state:BackupPointer, original:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires state is CheckOriginal ==> original.requires(()),
    ensures match out {
        Ok(())=>state is Preserved || (state is CheckOriginal && original.ensures((),Ok(true))),
        Err(e)=>(state is CheckOriginal && original.ensures((),Err(e))) ||
            (e@=="preserved Git pointer identity changed or is missing"@ &&
                (state is Reject || (state is CheckOriginal && original.ensures((),Ok(false))))),
    },
{
    match state {
        BackupPointer::Preserved=>return Ok(()),
        BackupPointer::CheckOriginal=>if original()? { return Ok(()); },
        BackupPointer::Reject=>(),
    }
    Err("preserved Git pointer identity changed or is missing".to_string())
}

pub(crate) fn allocation_owner<O,D>(check:RebindLockCheck, owner:O, donor:D, backlink:bool)
    -> (out:Result<(),String>)
    where O:FnOnce()->Result<bool,String>, D:FnOnce()->Result<bool,String>,
    requires check is VerifyOwner ==> owner.requires(()), check is VerifyCompleted ==> donor.requires(()),
    ensures match check {
        RebindLockCheck::VerifyOwner=>match out {
            Ok(())=>owner.ensures((),Ok(true)),
            Err(e)=>owner.ensures((),Err(e)) ||
                (owner.ensures((),Ok(false)) && e@=="rebind ownership lock mismatch"@),
        },
        RebindLockCheck::VerifyCompleted=>match out {
            Ok(())=>donor.ensures((),Ok(false)) && backlink,
            Err(e)=>donor.ensures((),Err(e)) ||
                ((donor.ensures((),Ok(true)) || !backlink) &&
                 e@=="unlocked rebind is not a completed attachment"@),
        },
        RebindLockCheck::Reject=>out.is_err() && out->Err_0@=="unlocked rebind is not a completed attachment"@,
    },
{
    match check {
        RebindLockCheck::VerifyOwner=>{
            if owner()? { return Ok(()); }
            return Err("rebind ownership lock mismatch".to_string());
        },
        RebindLockCheck::VerifyCompleted=>{
            if rebind_unlocked_attachment(donor()?,backlink) { return Ok(()); }
        },
        RebindLockCheck::Reject=>(),
    }
    Err("unlocked rebind is not a completed attachment".to_string())
}

pub fn apply_update<W>(action:Update, reject:&str, write:W) -> (out:Result<(),String>)
    where W:FnOnce()->Result<(),String>,
    requires action is Write ==> write.requires(()),
    ensures match action {
        Update::Write=>write.ensures((),out),
        Update::Keep=>out.is_ok(),
        Update::Reject=>out.is_err() && out->Err_0@==reject@,
    },
{
    match action { Update::Write=>write(), Update::Keep=>Ok(()), Update::Reject=>Err(reject.to_string()) }
}

pub fn confirm_attachment<F>(same:bool, locked:bool, index:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires same && !locked ==> index.requires(()),
    ensures match out {
        Ok(())=>same && !locked && index.ensures((),Ok(true)),
        Err(e)=>(same && !locked && index.ensures((),Err(e))) ||
            ((!same || locked || index.ensures((),Ok(false))) && e@=="attachment changed after unlock"@),
    },
{
    if rebind_can_verify_index(same,locked) && index()? { Ok(()) }
    else { Err("attachment changed after unlock".to_string()) }
}

pub(crate) fn interrupted_lock(present:bool) -> (out:Result<(), &'static str>)
    ensures out.is_ok()==!present,
        present ==> out->Err_0@=="preserve interrupted Git lock; reconcile it before resuming"@,
{
    if present { Err("preserve interrupted Git lock; reconcile it before resuming") } else { Ok(()) }
}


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
        RetainedDirectory::Backup => s == "gitfile" || s == "metadata",
        RetainedDirectory::Donor => s == ".git",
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
        Some(tree) if tree == expected => Ok(true),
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
// verus-boundary fb8a240a9b9e0c7e97148672757482dcf0d2106eea8c26929dd88833a44aac55 Use the platform path UTF-8 conversion and keep the original Git argument error.
pub fn text(path: &Path) -> Result<&str, String> {
    path.to_str()
        .ok_or_else(|| "rebind path is not UTF-8".into())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 710a6fdd4fd112cbe2fa9cbc6e062df0849a935ffdfd65bf2cbe773909c39df5 Bind literal metadata and admit_physical to optional_input for the directory role.
fn directory(path: &Path) -> Result<bool, String> {
    inputs::optional_input(
        inputs::physical_input(
            inputs::PhysicalRole::Metadata,
            inputs::physical_metadata(path)?.as_ref(),
        ),
        || Ok(()),
        || format!("rebind directory is not physical: {}", path.display()),
    )
    .map(|entry| entry.is_some())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f6d2ecb0a11cdc03db6fee76140cfc560a01734b4ee1f796659f7d79dbd67f5a Bind directory admission to read_present, then walk_directory and retained_name to each native entry in order.
pub fn entries(path: &Path, scope: &RetainedDirectory) -> Result<(), String> {
    use crate::automatic::retirement::{Entries, walk_directory};
    read_present(directory(path)?, || {
        let entries = fs::read_dir(path).map_err(|e| e.to_string())?;
        walk_directory(Entries(entries), (), |(), entry| {
            let entry = entry.map_err(|e| e.to_string())?;
            if !retained_name(scope, entry.file_name().to_str()) {
                return Err(format!(
                    "preserve unexpected recovery entry: {}",
                    entry.path().display()
                ));
            }
            Ok(())
        })
    })?;
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 60b42bd9289b6b37e4b425d50430a3eddb1cd1a6286cd5a9627dd0e27ed341b8 Use required_file to gate native reads on the observed regular-file identity.
fn bytes(path: &Path) -> Result<Vec<u8>, String> {
    required_file(inputs::identity(path)?.is_some(), || {
        fs::read(path).map_err(|e| e.to_string())
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 95d3bf1f2b703eae4ef44c5100a45f34f70c5cb467a1df0593b678f615845db8 Bind the observed gitfile to read_present and UTF-8 and Git prefix observations to pointer_value before resolving the literal path.
pub fn pointer(checkout: &Path) -> Result<Option<PathBuf>, String> {
    let gitfile = checkout.join(".git");
    read_present(inputs::identity(&gitfile)?.is_some(), || {
        let raw = bytes(&gitfile)?;
        let path = pointer_value(
            std::str::from_utf8(&raw)
                .ok()
                .map(|text| text.strip_prefix("gitdir: ")),
        )?;
        inputs::pointer(checkout, path.trim_end_matches('\n'))
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3e134ed36f01ba2d2f0012b1d0ba61ed098e8c97a786a4da6865aa6f52b62549 Bind physical directory observations and the native JSON snapshot digest to read_present.
pub fn digest(path: &Path) -> Result<Option<String>, String> {
    read_present(directory(path)?, || {
        Ok(inputs::snapshot(path, false)?["sha256"]
            .as_str()
            .unwrap()
            .into())
    })
}
#[cfg(not(verus_keep_ghost))]
impl Scope<'_> {
    // verus-boundary 45dfd9fd922782e9bdb64ccef4a2051737b01f5e346336bff8d5d71a5094a0be Bind backup and live identity observations to rebind_backup_pointer, check_saved_pointer and rebind_metadata_preserved.
    fn preserved(&self, complete: bool) -> Result<(), String> {
        entries(self.backup, &RetainedDirectory::Backup)?;
        let saved_pointer = inputs::identity(&self.backup.join("gitfile"))?;
        check_saved_pointer(
            rebind_backup_pointer(
                inputs::same_file_input(&saved_pointer, &self.expected.gitfile),
                complete,
                saved_pointer.is_some(),
            ),
            || {
                Ok(inputs::same_file_input(
                    &inputs::identity(&self.target.join(".git"))?,
                    &self.expected.gitfile,
                ))
            },
        )?;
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
    // verus-boundary 2ef7cce651468e12a944275207b9c843aa0d521543668870de5c08329c1d5939 Compare the actual target snapshot against the selected visible hash via identity_text.
    fn visible(&self) -> Result<(), String> {
        if !super::facts::identity_text(
            inputs::snapshot(self.target, true)?["sha256"].as_str(),
            &self.expected.visible,
        ) {
            return Err("visible work changed during metadata rebind".into());
        }
        Ok(())
    }
    // verus-boundary 7dc62d90599605c2192030d0b22cc3652bab29b35398d680a0b987dfb2a3eba8 Bind Git pointers and Unix metadata to allocation_pointers, distinct_member, allowed_backlink, allocation_owner, head_state and the interrupted_lock pass.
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
        allocation_owner(
            rebind_lock_check(locked, from_target.as_ref() == Some(&metadata)),
            || {
                Ok(crate::maintenance::unchanged_report(
                    &bytes(&metadata.join("locked"))?,
                    format!("{}\n", self.token).as_bytes(),
                ))
            },
            || directory(self.donor),
            backlink == self.target.join(".git"),
        )?;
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
        let locks = ["index.lock", "HEAD.lock"];
        crate::verified_lifecycle::recover_entries((), locks.len(), |(), i| {
            interrupted_lock(inputs::physical_metadata(&metadata.join(locks[i]))?.is_some())?;
            Ok::<_, String>(())
        })?;
        Ok(Some((metadata, locked)))
    }
    // verus-boundary 2d794bbd237603ea72fa9d8d9c88469d8ce0e64418c85a814ac0335308a6c52a Supply literal donor and metadata path bytes to allocated_checkout.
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
    // verus-boundary 0b53c8e9fdab818cb26ea5bf371e8a88d2d4ba50db2bbeec9e94c7df52ba8e20 Gate the native write-tree query with read_present and compare its output using rebind_index.
    fn index(&self, r: &mut Runner, metadata: &Path) -> Result<bool, String> {
        let observed = read_present(inputs::identity(&metadata.join("index"))?.is_some(), || {
            r.text(self.location(metadata)?, &["write-tree"])
        })?;
        rebind_index(observed.as_deref().map(str::trim), self.tree).map_err(str::to_owned)
    }
    // verus-boundary 4f42395129efb1be96395f603cb813eadf98fbb1918007e163d3fd08bf591470 Bind Git, report and filesystem effects to attachment_check, initial_allocation, publish_pointer, apply_update, retire_donor and confirm_attachment.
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
            publish_pointer(
                f.write_all(&original)
                    .map(|()| f)
                    .map_err(|e| e.to_string()),
                |f| {
                    f.as_file()
                        .set_permissions(fs::Permissions::from_mode(
                            self.expected.gitfile.as_ref().unwrap().mode,
                        ))
                        .map_err(|e| e.to_string())?;
                    Ok(f)
                },
                |f| {
                    f.as_file().sync_all().map_err(|e| e.to_string())?;
                    Ok(f)
                },
                |f| {
                    f.persist_noclobber(self.backup.join("gitfile"))
                        .map_err(|e| e.to_string())
                        .map(|_| ())
                },
            )?;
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
        initial_allocation(allocation.is_some(), || {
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
            Ok(())
        })?;
        report["phase"] = value!("donor-created");
        let (metadata, locked) = self
            .allocation()?
            .ok_or("donor pointer missing after creation")?;
        report["new_metadata_path"] = value!(metadata);
        let location = self.location(&metadata)?;
        attachment_check(
            self.visible(),
            || self.preserved(true),
            || stable(r, report),
        )?;
        let head_matches = crate::maintenance::unchanged_report(
            &bytes(&metadata.join("HEAD"))?,
            format!("ref: {}\n", self.branch).as_bytes(),
        );
        let reject = "unlocked attachment has wrong branch or index";
        apply_update(metadata_update(locked, head_matches), reject, || {
            r.git(location, &["symbolic-ref", "HEAD", self.branch])?;
            Ok(())
        })?;
        apply_update(
            metadata_update(locked, self.index(r, &metadata)?),
            reject,
            || {
                r.git(location, &["read-tree", self.tree])?;
                Ok(())
            },
        )?;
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
            apply_update(
                pointer_publication(original, attached),
                "original work changed before attachment",
                || {
                    attachment_check(
                        self.visible(),
                        || self.preserved(true),
                        || stable(r, report),
                    )?;
                    let new_gitfile = bytes(&self.donor.join(".git"))?;
                    let pointer_mode = inputs::identity(&self.donor.join(".git"))?
                        .ok_or("donor pointer disappeared")?
                        .mode;
                    let mut replacement = tempfile::Builder::new()
                        .prefix(".chrono-rebind-")
                        .tempfile_in(self.target)
                        .map_err(|e| e.to_string())?;
                    publish_pointer(
                        replacement
                            .write_all(&new_gitfile)
                            .map(|()| replacement)
                            .map_err(|e| e.to_string()),
                        |f| {
                            f.as_file()
                                .set_permissions(fs::Permissions::from_mode(pointer_mode))
                                .map_err(|e| e.to_string())?;
                            Ok(f)
                        },
                        |f| {
                            f.as_file().sync_all().map_err(|e| e.to_string())?;
                            Ok(f)
                        },
                        |f| {
                            f.persist(self.target.join(".git"))
                                .map_err(|e| format!("new Git pointer publication: {e}"))
                                .map(|_| ())
                        },
                    )
                },
            )?;
            report["phase"] = value!("pointer-published");
            attachment_check(
                self.visible(),
                || self.preserved(true),
                || stable(r, report),
            )?;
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
                retire_donor(
                    pointer(self.donor)?.map(|p| p == metadata),
                    || fs::remove_file(self.donor.join(".git")).map_err(|e| e.to_string()),
                    || {
                        fs::remove_dir(self.donor)
                            .map_err(|e| format!("preserve nonempty donor: {e}"))
                    },
                )?;
            }
            report["phase"] = value!("attached");
            attachment_check(
                self.visible(),
                || self.preserved(true),
                || stable(r, report),
            )?;
            start::unlock(r, self.root, text(self.target)?, self.branch, self.head)?;
        }
        attachment_check(
            self.visible(),
            || self.preserved(true),
            || stable(r, report),
        )?;
        let (after, lock) = self
            .allocation()?
            .ok_or("completed attachment is missing")?;
        confirm_attachment(after == metadata, lock, || self.index(r, &after))?;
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
