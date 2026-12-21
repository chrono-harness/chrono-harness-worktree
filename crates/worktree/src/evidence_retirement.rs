//! Finite current custody of released file aliases; original outcomes remain data.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::automatic_verification::retirement::DirectoryRows;
#[cfg(not(verus_keep_ghost))]
use crate::automatic::retirement::{DirectoryRows, Entries};
use vstd::prelude::*;

verus! {

pub(crate) fn custody_parent<T>(metadata:Result<T,(bool,String)>) -> (out:Result<Option<T>,String>)
    ensures match metadata {
        Ok(m)=>out==Ok::<Option<T>,String>(Some(m)),
        Err((true,_))=>out==Ok::<Option<T>,String>(None),
        Err((false,e))=>out==Err::<Option<T>,String>(e),
    },
{
    match metadata {
        Ok(m)=>Ok(Some(m)), Err((true,_))=>Ok(None), Err((false,e))=>Err(e),
    }
}

pub(crate) fn resolve_entry<F>(listed:bool, probe:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires !listed ==> probe.requires(()),
    ensures if listed { out==Ok::<bool,String>(false) } else { probe.ensures((),out) },
{
    if listed { Ok(false) } else { probe() }
}

pub(crate) fn selected_parent(insert:bool, known:bool) -> (visit:bool)
    ensures visit==(insert || known),
{ insert || known }

pub(crate) fn entry_lookup<S,T,I,C>(set:S, name:T, insert:bool, add:I, contains:C) -> (out:bool)
    where I:FnOnce(S,T)->bool, C:FnOnce(S,T)->bool,
    requires insert ==> add.requires((set,name)), !insert ==> contains.requires((set,name)),
    ensures if insert { add.ensures((set,name),out) } else { contains.ensures((set,name),out) },
{
    if insert { add(set,name) } else { contains(set,name) }
}

pub(crate) fn overlap_step(observed:Result<bool,String>) -> (stop:Result<Option<()>,String>)
    ensures stop==match observed {
        Ok(false)=>Ok(None), Ok(true)=>Ok(Some(())), Err(e)=>Err(e),
    },
{
    if observed? { Ok(Some(())) } else { Ok(None) }
}

/// Only an absent parent or a nonmatching survivor permits another observation.
pub(crate) fn first_custody<T,I:DirectoryRows<Result<Option<T>,String>>>(input:I)
    -> (out:Result<Option<T>,String>)
    ensures if out == Ok(None) {
        forall|j:int| 0 <= j < input.pending().len() ==> input.pending()[j] == Ok(None)
    } else {
        exists|i:int| 0 <= i < input.pending().len() && input.pending()[i] == out &&
            (forall|j:int| 0 <= j < i ==> input.pending()[j] == Ok(None))
    },
{
    let ghost rows=input.pending();
    let ghost mut i=0int;
    let mut stream=input;
    assert(rows.skip(0) =~= rows);
    loop
        invariant 0<=i<=rows.len(), rows==input.pending(), stream.pending()==rows.skip(i),
            forall|j:int| 0<=j<i ==> rows[j]==Ok(None),
        decreases stream.pending().len(),
    {
        let Some(row)=stream.next_row() else { return Ok(None); };
        assert(row==rows[i]);
        match row {
            Ok(None)=>(),
            other=>return other,
        }
        proof {
            assert(stream.pending() =~= rows.skip(i+1));
            i=i+1;
        }
    }
}

pub(crate) fn custody_name<T,F:FnOnce()->Result<T,String>,G:FnOnce()->T>(
    components:usize, spelling:F, suffix:G) -> (out:Result<T,String>)
    requires components==1 ==> spelling.requires(()), components!=1 ==> suffix.requires(()),
    ensures if components==1 { spelling.ensures((),out) }
        else { out.is_ok() && suffix.ensures((),out->Ok_0) },
{
    if components==1 { spelling() } else { Ok(suffix()) }
}

/// A recorded absence is a successful replay. Only a still-authorized entry
/// can reach the removal journal and the unlink operation.
pub(crate) fn retire_alias<F>(decision:Result<bool,&'static str>, retire:F)
    -> (out:Result<AliasOutcome,String>)
    where F:FnOnce()->Result<(),String>,
    requires decision==Ok::<bool,&str>(true) ==> retire.requires(()),
    ensures match decision {
        Ok(false)=>out matches Ok(AliasOutcome::ObservedAbsent),
        Err(e)=>out.is_err() && out->Err_0@==e@,
        Ok(true)=>match out {
            Ok(AliasOutcome::RemovedVerifiedAbsent)=>retire.ensures((),Ok(())),
            Ok(AliasOutcome::ObservedAbsent)=>false,
            Err(e)=>retire.ensures((),Err(e)),
        },
    },
{
    match decision {
        Err(e)=>Err(e.to_string()),
        Ok(false)=>Ok(AliasOutcome::ObservedAbsent),
        Ok(true)=>{ retire()?; Ok(AliasOutcome::RemovedVerifiedAbsent) },
    }
}

pub fn unlink_alias<U,A,S>(checked:Result<(),String>, unlink:U, present:A, survivor:S)
    -> (out:Result<(),String>)
    where U:FnOnce()->Result<(),String>, A:FnOnce()->Result<bool,String>, S:FnOnce()->Result<bool,String>,
    requires checked.is_ok() ==> unlink.requires(()),
        checked.is_ok() && unlink.ensures((),Ok(())) ==> present.requires(()),
        checked.is_ok() && unlink.ensures((),Ok(())) && present.ensures((),Ok(false)) ==> survivor.requires(()),
    ensures match checked {
        Err(e)=>out==Err::<(),String>(e),
        Ok(())=>(out.is_err() && unlink.ensures((),out)) ||
            (unlink.ensures((),Ok(())) && (
                (out.is_err() && present.ensures((),Err(out->Err_0))) ||
                (out.is_err() && present.ensures((),Ok(true)) && out->Err_0@=="retired alias remains present"@) ||
                (present.ensures((),Ok(false)) && match out {
                    Ok(())=>survivor.ensures((),Ok(true)),
                    Err(e)=>survivor.ensures((),Err(e)) || (survivor.ensures((),Ok(false)) &&
                        e@=="survivor changed after alias removal; inspect partial effects"@),
                }))),
    },
{
    checked?;
    unlink()?;
    if let Err(e)=confirm_removal(present()?) { return Err(e.to_string()); }
    if !survivor()? {
        return Err("survivor changed after alias removal; inspect partial effects".to_string());
    }
    Ok(())
}


pub(crate) fn custody_path<T,F>(relative:Result<(),String>, in_state:bool, resolve:F)
    -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires relative.is_ok() && in_state ==> resolve.requires(()),
    ensures match relative {
        Err(e)=>out==Err::<T,String>(e),
        Ok(())=>if in_state { resolve.ensures((),out) } else {
            out.is_err() && out->Err_0@=="file custody selects only declared evidence state members"@
        },
    },
{
    relative?;
    if !in_state { return Err("file custody selects only declared evidence state members".to_string()); }
    resolve()
}

/// A descriptor or pathname mismatch has the same diagnostic as wrong content.
/// A failed observation retains its own error and prevents all later probes.
pub(crate) fn stable_evidence<D,P,E>(content:bool, descriptor:D, path:P, mismatch:E)
    -> (out:Result<(),String>)
    where D:FnOnce()->Result<bool,String>, P:FnOnce()->Result<bool,String>, E:FnOnce()->String,
    requires content ==> descriptor.requires(()),
        content && descriptor.ensures((),Ok(true)) ==> path.requires(()), mismatch.requires(()),
    ensures
        out.is_ok() ==> content && descriptor.ensures((),Ok(true)) && path.ensures((),Ok(true)),
        out.is_err() ==> (
            (content && descriptor.ensures((),Err(out->Err_0))) ||
            (content && descriptor.ensures((),Ok(true)) && path.ensures((),Err(out->Err_0))) ||
            (mismatch.ensures((),out->Err_0) && (!content ||
                descriptor.ensures((),Ok(false)) ||
                (descriptor.ensures((),Ok(true)) && path.ensures((),Ok(false)))))),
{
    if content && descriptor()? && path()? { Ok(()) } else { Err(mismatch()) }
}

pub(crate) fn read_evidence<T,R,E>(same:bool, read:R, changed:E) -> (out:Result<T,String>)
    where R:FnOnce()->Result<T,String>, E:FnOnce()->String,
    requires same ==> read.requires(()), !same ==> changed.requires(()),
    ensures if same { read.ensures((),out) } else { out.is_err() && changed.ensures((),out->Err_0) },
{
    if !same { return Err(changed()); }
    read()
}

pub(crate) fn finish_journal<S,W,F>(record:Result<S,String>, newline:W, sync:F)
    -> (out:Result<(),String>)
    where W:FnOnce(S)->Result<S,String>, F:FnOnce(S)->Result<(),String>,
    requires record.is_ok() ==> newline.requires((record->Ok_0,)),
        forall|s:S| sync.requires((s,)),
    ensures match record {
        Err(e)=>out==Err::<(),String>(e),
        Ok(file)=>(out.is_err() && newline.ensures((file,),Err(out->Err_0))) ||
            exists|s:S| #[trigger] newline.ensures((file,),Ok(s)) && sync.ensures((s,),out),
    },
{
    let file=newline(record?)?;
    sync(file)
}

pub struct FileSignature {
    pub(crate) device: u64,
    pub(crate) inode: u64,
    pub(crate) length: u64,
    pub(crate) mtime: i64,
    pub(crate) mtime_nsec: i64,
    pub(crate) ctime: i64,
    pub(crate) ctime_nsec: i64,
    pub(crate) mode: u32,
}

impl FileSignature {
    fn journal_fields(&self) -> (fields:(u64,u64,u64,i64,i64,i64,i64,u32))
        ensures fields.0==self.device, fields.1==self.inode, fields.2==self.length,
            fields.3==self.mtime, fields.4==self.mtime_nsec, fields.5==self.ctime,
            fields.6==self.ctime_nsec, fields.7==self.mode,
    {
        (self.device,self.inode,self.length,self.mtime,self.mtime_nsec,self.ctime,self.ctime_nsec,self.mode)
    }
}

pub(crate) fn same_signature(a: &FileSignature, b: &FileSignature) -> (same: bool)
    ensures same == (a.device == b.device && a.inode == b.inode && a.length == b.length
        && a.mtime == b.mtime && a.mtime_nsec == b.mtime_nsec && a.ctime == b.ctime
        && a.ctime_nsec == b.ctime_nsec && a.mode == b.mode),
{
    a.device == b.device && a.inode == b.inode && a.length == b.length
        && a.mtime == b.mtime && a.mtime_nsec == b.mtime_nsec && a.ctime == b.ctime
        && a.ctime_nsec == b.ctime_nsec && a.mode == b.mode
}

pub(crate) fn evidence_file(regular: bool, symlink: bool) -> (allowed: bool)
    ensures allowed == (regular && !symlink),
{ regular && !symlink }


pub(crate) fn checkout_matches(root_matches: bool, observed_head: &str, head: &str,
    observed_branch: &str, branch: &str) -> (matches: bool)
    ensures matches == (root_matches && observed_head@ == head@ && observed_branch@ == branch@),
{
    root_matches && observed_head == head && observed_branch == branch
}

/// A missing alias can be replayed. A new entry at a formerly missing path is retained.
pub(crate) fn observe_alias(present: bool, absent_at_selection: bool) -> (decision: Result<bool, &'static str>)
    ensures !present ==> decision == Ok::<bool, &str>(false),
        present && !absent_at_selection ==> decision == Ok::<bool, &str>(true),
        present && absent_at_selection ==> decision.is_err()
            && decision->Err_0@ == "evidence alias appeared after custody selection"@,
{
    if !present { Ok(false) } else if absent_at_selection {
        Err("evidence alias appeared after custody selection")
    } else { Ok(true) }
}

pub(crate) fn confirm_removal(present: bool) -> (confirmation: Result<(), &'static str>)
    ensures confirmation.is_ok() == !present,
        present ==> confirmation->Err_0@ == "retired alias remains present"@,
{
    if present { Err("retired alias remains present") } else { Ok(()) }
}

pub(crate) fn current_custody(schema: &str, root_matches: bool, released: bool,
    reason: &str, members: usize, branch: &str) -> (valid: bool)
    ensures valid == (schema@ == "chrono-evidence-custody/v1"@ && root_matches && released
        && reason@.len() != 0 && members != 0 && branch@.len() != 0),
{
    schema == "chrono-evidence-custody/v1" && root_matches && released
        && !reason.is_empty() && members != 0 && !branch.is_empty()
}

pub(crate) fn declared_member(unique: bool, owner: &str, reason: &str, digest_valid: bool)
    -> (valid: bool)
    ensures valid == (unique && owner@.len() != 0 && reason@.len() != 0 && digest_valid),
{
    unique && !owner.is_empty() && !reason.is_empty() && digest_valid
}

pub(crate) fn protects_selection(authority: bool, plan: bool, report: bool, survivor: bool)
    -> (protected: bool)
    ensures protected == (authority || plan || report || survivor),
{
    authority || plan || report || survivor
}

/// A spelling confirmed by the directory wins. An inode alone names a directory
/// entry only when that directory has exactly one observed name for the inode.
pub(crate) fn stored_spelling<T>(confirmed: Option<T>, first: Option<T>, multiple: bool) -> (name: Option<T>)
    ensures name == match confirmed {
        Some(n) => Some(n), None => if multiple { None } else { first },
    },
{
    match confirmed { Some(n) => Some(n), None => if multiple { None } else { first } }
}

pub(crate) fn content_identity(actual: &str, bytes: u64, expected: &str, length: u64) -> (same: bool)
    ensures same == (actual@ == expected@ && bytes == length),
{
    actual == expected && bytes == length
}

pub(crate) fn policy_owner(committed: bool, schema: &str, directory: bool, physical: bool, git_main: bool)
    -> (bound: bool)
    ensures bound == (committed && schema@ == "chrono-worktree-automatic-cleanup/v2"@
        && directory && (physical || git_main)),
{
    committed && schema == "chrono-worktree-automatic-cleanup/v2"
        && directory && (physical || git_main)
}

pub(crate) fn enrollment_binding(schema_matches: bool, coordinator: bool, common: bool, member: bool)
    -> (bound: bool)
    ensures bound == (schema_matches && coordinator && common && member),
{
    schema_matches && coordinator && common && member
}

pub(crate) fn owner_directory(state_member: bool, trailing_slash: bool) -> (valid: bool)
    ensures valid == (state_member && trailing_slash),
{
    state_member && trailing_slash
}

pub(crate) fn current_entry(target: bool, status: &str) -> (current: bool)
    ensures current == (target && status@ != "disposed"@),
{
    target && status != "disposed"
}

pub(crate) fn git_ownership(rows: usize, locked: bool, prunable: bool) -> (owned: bool)
    ensures owned == (rows == 1 && !locked && !prunable),
{
    rows == 1 && !locked && !prunable
}

pub(crate) fn available_enrollment(status: &str, terminal: bool, uses: usize) -> (available: bool)
    ensures available == (status@ == "active"@ && !terminal && uses == 0),
{
    status == "active" && !terminal && uses == 0
}

/// Main checkout observations are full references. Linked entries record short names or HEAD.
pub(crate) fn lock_reference<F: FnOnce() -> String>(main: bool, observed: String, linked: F)
    -> (reference: String)
    requires !main ==> linked.requires(()),
    ensures main ==> reference == observed, !main ==> linked.ensures((), reference),
{
    if main { observed } else { linked() }
}

/// Preserve the OS error exactly. Only a confirmed missing lock/alias is absent.
pub(crate) fn observed_presence<E>(observation: Result<(), E>, not_found: bool) -> (present: Result<bool, E>)
    ensures match observation {
        Ok(()) => present == Ok::<bool, E>(true),
        Err(e) => if not_found { present == Ok::<bool, E>(false) } else { present == Err::<bool, E>(e) },
    },
{
    match observation {
        Ok(()) => Ok(true), Err(e) => if not_found { Ok(false) } else { Err(e) },
    }
}

pub(crate) fn protected_source(committed: bool, indexed: bool) -> (keep: bool)
    ensures keep == (committed || indexed),
{
    committed || indexed
}

pub(crate) fn attempt_complete(failed: u64) -> (complete: bool)
    ensures complete == (failed == 0),
{
    failed == 0
}

/// The second stat is only needed when the alias still has its observed identity.
pub(crate) fn check_before_unlink<F: FnOnce() -> Result<bool, String>>(
    alias_stable: bool, survivor_stable: F,
) -> (result: Result<(), String>)
    requires alias_stable ==> survivor_stable.requires(()),
    ensures
        !alias_stable ==> (result matches Err(e) && e@ == "alias or survivor changed immediately before removal"@),
        alias_stable ==> (result.is_ok() && survivor_stable.ensures((), Ok::<bool, String>(true))
            || (result matches Err(e) && survivor_stable.ensures((), Err::<bool, String>(e)))
            || (result matches Err(e) && e@ == "alias or survivor changed immediately before removal"@
                && survivor_stable.ensures((), Ok::<bool, String>(false)))),
{
    if alias_stable && survivor_stable()? {
        Ok(())
    } else {
        Err("alias or survivor changed immediately before removal".to_string())
    }
}

pub(crate) fn same_survivor(before_dev: u64, before_ino: u64, after_dev: u64, after_ino: u64)
    -> (same: bool)
    ensures same == (before_dev == after_dev && before_ino == after_ino),
{
    before_dev == after_dev && before_ino == after_ino
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
pub(crate) enum AliasOutcome {
    RemovedVerifiedAbsent,
    ObservedAbsent,
}

pub(crate) struct Effects {
    pub(crate) removed: u64,
    pub(crate) absent: u64,
    pub(crate) failed: u64,
    pub(crate) logical_bytes: u64,
}

pub(crate) fn object_effects(outcome: Option<&AliasOutcome>, length: u64) -> (e: Effects)
    ensures match outcome {
        Some(AliasOutcome::RemovedVerifiedAbsent) => e.removed == 1 && e.absent == 0 && e.failed == 0 && e.logical_bytes == length,
        Some(AliasOutcome::ObservedAbsent) => e.removed == 0 && e.absent == 1 && e.failed == 0 && e.logical_bytes == 0,
        None => e.removed == 0 && e.absent == 0 && e.failed == 1 && e.logical_bytes == 0,
    },
{
    match outcome {
        Some(AliasOutcome::RemovedVerifiedAbsent) => Effects { removed: 1, absent: 0, failed: 0, logical_bytes: length },
        Some(AliasOutcome::ObservedAbsent) => Effects { removed: 0, absent: 1, failed: 0, logical_bytes: 0 },
        None => Effects { removed: 0, absent: 0, failed: 1, logical_bytes: 0 },
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::document::{file_identity, no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::verified_owner_publication::{
    continue_binding, has_prefix, prepared_registration_matches,
};
#[cfg(not(verus_keep_ghost))]
use crate::{
    automatic::EvidenceExclusion,
    maintenance,
    recovery::state_bytes,
    start::{self, Runner},
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    io::Write,
    os::unix::fs::{DirEntryExt, MetadataExt},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Original {
    path: String,
    sha256: String,
    length: u64,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Alias {
    original: Original,
    survivor: String,
    owner: String,
    reason: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Custody {
    schema: String,
    root: PathBuf,
    branch: String,
    current_consumers_released: bool,
    reason: String,
    authority: Original,
    exclusion: EvidenceExclusion,
    objects: Vec<Alias>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5493cc281d8ab5fa0d568c818448372d392323e5df7ebc662c93052bd460064f Feed literal metadata and the OS NotFound classification to observed_presence.
pub(crate) fn present(path: &Path) -> Result<bool, String> {
    let metadata = fs::symlink_metadata(path);
    let missing = matches!(&metadata, Err(e) if e.kind() == std::io::ErrorKind::NotFound);
    observed_presence(metadata.map(|_| ()), missing).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1689bf5deae03221cfe09eaef85ec0c501e83871e48facc0ad2e4f574013df78 Bind relative_path and has_prefix to custody_path and resolve symlink-free state members.
fn state_member(root: &Path, path: &str) -> Result<PathBuf, String> {
    custody_path(
        relative_path(path),
        has_prefix(path.as_bytes(), b".chrono-harness/state/"),
        || no_symlink_parents(root, path),
    )
}
/// Compare names within the actual parent directory. Two hard links may share
/// every file metadata field and still be independently removable names.
#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub struct SelectedEntries {
    selected: BTreeMap<(u64, u64), BTreeSet<PathBuf>>,
    directory_names: BTreeMap<(u64, u64), BTreeMap<OsString, u64>>,
}

#[cfg(not(verus_keep_ghost))]
impl SelectedEntries {
    /// Insertion returns true for a new entry; lookup returns true for an existing selection.
    // verus-boundary b781f901599e6bbd4cde78e2a9102e9a76d38fbdc4a738f9c735d739e005edb0 Feed ancestor metadata to first_custody and bind selected_parent, custody_name and entry_lookup to native directory maps.
    fn observe(&mut self, path: &Path, insert: bool) -> Result<bool, String> {
        // Preserve missing aliases on retry, even when their parent was also removed.
        let parents = path.ancestors().skip(1).map(|parent| {
            custody_parent(fs::metadata(parent).map(|m| (parent, m)).map_err(|e| {
                (
                    e.kind() == std::io::ErrorKind::NotFound,
                    format!("{}: {e}", parent.display()),
                )
            }))
        });
        let (parent, metadata) = first_custody(Entries(parents))?
            .ok_or_else(|| format!("missing custody parent: {}", path.display()))?;
        let id = (metadata.dev(), metadata.ino());
        if !selected_parent(insert, self.selected.contains_key(&id)) {
            return Ok(false);
        }
        let suffix = path.strip_prefix(parent).map_err(|e| e.to_string())?;
        let name = custody_name(
            suffix.components().count(),
            || {
                let names = match self.directory_names.entry(id) {
                    std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        let members = fs::read_dir(parent)
                            .and_then(|items| {
                                items
                                    .map(|item| item.map(|e| (e.file_name(), e.ino())))
                                    .collect()
                            })
                            .map_err(|e| format!("{}: {e}", parent.display()))?;
                        entry.insert(members)
                    }
                };
                directory_spelling(path, suffix, names)
            },
            || suffix.to_owned(),
        )?;
        let selected = self.selected.entry(id).or_default();
        Ok(entry_lookup(
            selected,
            name,
            insert,
            |s, n| s.insert(n),
            |s, n| s.contains(&n),
        ))
    }

    // verus-boundary c39b713920ec8a927c6cfe4749f0c44bec48695ba0613f00c60cd303779c6985 Request insertion of the observed directory entry through the shared physical-name lookup.
    pub fn insert(&mut self, path: &Path) -> Result<bool, String> {
        self.observe(path, true)
    }

    // verus-boundary 9cc125fbaa422e6cb0db564e87ed15d931b63abcee5126df6426222f0e6630c0 Request membership without insertion through the same physical-name lookup.
    pub fn contains(&mut self, path: &Path) -> Result<bool, String> {
        self.observe(path, false)
    }

    // verus-boundary cdf8c3c7b03431e739f198f5610a9f688e99a7b2421cc41b38afbaeb09da8aca Feed lazy survivor lookups to overlap_step and first_custody in declaration order.
    pub fn overlaps<'a>(
        &mut self,
        root: &Path,
        paths: impl IntoIterator<Item = &'a String>,
    ) -> Result<bool, String> {
        let rows = paths
            .into_iter()
            .map(|path| overlap_step(self.contains(&root.join(path))));
        Ok(first_custody(Entries(rows))?.is_some())
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 12dcec26af283076cb7c4fd970e2c260d66a0181a0ad184840608850783fc12e Use resolve_entry and stored_spelling to bind native names, canonical paths and inode observations.
fn directory_spelling(
    path: &Path,
    name: &Path,
    names: &BTreeMap<OsString, u64>,
) -> Result<PathBuf, String> {
    if !resolve_entry(names.contains_key(name.as_os_str()), || present(path))? {
        return Ok(name.to_owned());
    }
    // realpath may return the stored spelling or simply echo the requested one.
    // Accept it only if this directory lists that spelling for the observed inode.
    let inode = fs::symlink_metadata(path).map_err(|e| e.to_string())?.ino();
    let actual = fs::canonicalize(path).map_err(|e| e.to_string())?;
    let confirmed = actual.file_name().filter(|n| names.get(*n) == Some(&inode));
    let mut matches = names
        .iter()
        .filter(|(_, i)| **i == inode)
        .map(|(n, _)| n.as_os_str());
    stored_spelling(confirmed, matches.next(), matches.next().is_some())
        .map(PathBuf::from)
        .ok_or_else(|| format!("cannot identify directory entry: {}", path.display()))
}

#[cfg(not(verus_keep_ghost))]
impl FileSignature {
    // verus-boundary 094126bfe3fe9635c054714b42b797137dae2ab864d37ca3ed0b869db1b4b90e Render the eight native signature fields in the existing colon-delimited journal format.
    pub fn journal_identity(&self) -> String {
        let (dev, ino, len, mt, mn, ct, cn, mode) = self.journal_fields();
        format!("{dev}:{ino}:{len}:{mt}:{mn}:{ct}:{cn}:{mode}")
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ed6d0361db5ede198f885929392a26eae22c6fba6df31b635a2d7c378d8011bd Supply evidence_file with literal regular-file and symlink flags and extract the native Unix signature fields.
pub fn signature(meta: &fs::Metadata) -> Result<FileSignature, String> {
    if !evidence_file(meta.is_file(), meta.file_type().is_symlink()) {
        return Err("evidence member must be a physical regular file".into());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok(FileSignature {
            device: meta.dev(),
            inode: meta.ino(),
            length: meta.len(),
            mtime: meta.mtime(),
            mtime_nsec: meta.mtime_nsec(),
            ctime: meta.ctime(),
            ctime_nsec: meta.ctime_nsec(),
            mode: meta.mode(),
        })
    }
    #[cfg(not(unix))]
    {
        Err("file custody identity unsupported on this platform".into())
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7e3bc157472d1fd1f8f5015d143d216fdf32d36f836441111a8825e6b5e79d4b Bind same_signature, read_evidence, content_identity and stable_evidence to the opened handle, streamed bytes and pathname observations.
fn verified(
    root: &Path,
    path: &str,
    expected: &Original,
) -> Result<(PathBuf, FileSignature), String> {
    let physical = state_member(root, path)?;
    let before = signature(&fs::symlink_metadata(&physical).map_err(|e| e.to_string())?)?;
    let file = fs::File::open(&physical).map_err(|e| e.to_string())?;
    let (digest, length) = read_evidence(
        same_signature(
            &signature(&file.metadata().map_err(|e| e.to_string())?)?,
            &before,
        ),
        || crate::document::copy_hashed(&file, std::io::sink()),
        || format!("evidence file changed before read: {path}"),
    )?;
    stable_evidence(
        content_identity(&digest, length, &expected.sha256, expected.length),
        || {
            let current = signature(&file.metadata().map_err(|e| e.to_string())?)?;
            Ok(same_signature(&current, &before))
        },
        || {
            let current = signature(&fs::symlink_metadata(&physical).map_err(|e| e.to_string())?)?;
            Ok(same_signature(&current, &before))
        },
        || format!("evidence identity or read stability mismatch: {path}"),
    )?;
    Ok((physical, before))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fc104de79f2be27e767500bf01e71b612a893a9d0d8a22ee8ef0812f5797e8b7 Supply JSON writer, newline and filesystem sync results to finish_journal on the same native handle.
fn journal(file: &mut fs::File, record: &Value) -> Result<(), String> {
    let written = serde_json::to_writer(&mut *file, record).map_err(|e| e.to_string());
    finish_journal(
        written.map(|()| file),
        |file| {
            file.write_all(b"\n").map_err(|e| e.to_string())?;
            Ok(file)
        },
        |file| file.sync_all().map_err(|e| e.to_string()),
    )
}
#[cfg(not(verus_keep_ghost))]
impl Custody {
    #[allow(clippy::too_many_arguments)]
    // verus-boundary 03f4ac195b3b875fb62454a59a10426c03fd4a89739627bbc50b550b67736b82 Use replay_entries for both ordered passes, binding native leases, metadata, journals, counters and report updates to retire_alias, check_before_unlink, unlink_alias and object_effects.
    pub(crate) fn execute(
        self,
        r: &mut Runner,
        root: &Path,
        registrations: &Registrations,
        report: &mut Value,
        head: &str,
        plan_path: &str,
        bytes: &[u8],
        config_path: &str,
        config_bytes: &[u8],
    ) -> Result<(), String> {
        if !current_custody(
            &self.schema,
            self.root == root,
            self.current_consumers_released,
            self.reason.trim(),
            self.objects.len(),
            &self.branch,
        ) {
            return Err("current evidence custody requires exact root, finite objects and explicit consumer release".into());
        }
        let guard = self.exclusion.acquire(r, root)?;
        let selected = SelectedEntries::default();
        let originally_absent = BTreeSet::new();
        let (mut selected, originally_absent) = crate::verified_lifecycle::replay_entries(
            (selected, originally_absent),
            self.objects.len(),
            |(mut selected, mut originally_absent), i| {
                let object = &self.objects[i];
                let path = state_member(root, &object.original.path)?;
                if !present(&path)? {
                    originally_absent.insert(path.clone());
                }
                if !declared_member(
                    selected.insert(&path)?,
                    object.owner.trim(),
                    object.reason.trim(),
                    crate::document::valid_digest(&object.original.sha256),
                ) {
                    return Err("repeated or incomplete evidence custody member".into());
                }
                state_member(root, &object.survivor)?;
                maintenance::artifacts(registrations, &[&object.original.path, &object.survivor])?;
                Ok::<_, String>((selected, originally_absent))
            },
        )?;
        let report_path = report["report_path"]
            .as_str()
            .ok_or("missing attempt path")?
            .to_owned();
        let effects_path = format!("{report_path}.effects.jsonl");
        if protects_selection(
            selected.contains(&state_member(root, &self.authority.path)?)?,
            selected.contains(&state_member(root, plan_path)?)?,
            selected.contains(&state_member(root, &report_path)?)?
                || selected.contains(&state_member(root, &effects_path)?)?,
            selected.overlaps(root, self.objects.iter().map(|o| &o.survivor))?,
        ) {
            return Err("custody would retire a survivor or its own authority/input/output".into());
        }
        maintenance::artifacts(registrations, &[&self.authority.path])?;
        verified(root, &self.authority.path, &self.authority)?;
        let check = |r: &mut Runner| -> Result<(), String> {
            let observed = r.checkout_identity(root)?;
            let checkout = checkout_matches(
                observed.top == root,
                &observed.head,
                head,
                &observed.branch,
                &self.branch,
            );
            let declaration = continue_binding(checkout, || {
                Ok(prepared_registration_matches(
                    &state_bytes(root, plan_path)?,
                    bytes,
                ))
            })?;
            if !continue_binding(declaration, || {
                Ok(prepared_registration_matches(
                    &crate::configuration(root, config_path)?.1,
                    config_bytes,
                ))
            })? {
                return Err("evidence custody checkout, declaration or policy changed".into());
            }
            start::cleanliness_at(r, root, head, registrations.config())?;
            guard.stable()
        };
        check(r)?;
        let tree = r.tree(root, head)?;
        let index = start::paths(r.git(root, &["ls-files", "-z"])?)?;
        if protected_source(
            selected.overlaps(root, tree.keys())?,
            selected.overlaps(root, &index)?,
        ) {
            return Err("file custody cannot retire committed or staged source".into());
        }
        maintenance::artifacts(registrations, &[&effects_path])?;
        let mut effects = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(state_member(root, &effects_path)?)
            .map_err(|e| e.to_string())?;
        report["evidence_retirement"] = json!({"declaration":report["maintenance_plan"],
            "authority":self.authority,"effects_path":effects_path,"selected":self.objects.len(),
            "removed":0,"observed_absent":0,"failed":0,"removed_logical_bytes":0,
            "historical_producer_outcome":"unchanged","terminal_handoff":"not-claimed",
            "physical_release_bytes":null});
        journal(
            &mut effects,
            &json!({"event":"attempt-intent","head":head,
            "declaration":report["maintenance_plan"],"authority":self.authority}),
        )?;
        let (_, _, removed, absent, failed, logical) = crate::verified_lifecycle::replay_entries(
            (&mut effects, &mut *report, 0u64, 0u64, 0u64, 0u64),
            self.objects.len(),
            |(effects, report, mut removed, mut absent, mut failed, mut logical), i| {
                let object = &self.objects[i];
                guard.capabilities_stable()?;
                let result = (|| -> Result<AliasOutcome, String> {
                    let (survivor, survivor_id) =
                        verified(root, &object.survivor, &object.original)?;
                    let path = state_member(root, &object.original.path)?;
                    retire_alias(
                        observe_alias(present(&path)?, originally_absent.contains(&path)),
                        || {
                            let (path, alias_id) =
                                verified(root, &object.original.path, &object.original)?;
                            journal(
                                &mut *effects,
                                &json!({"event":"removal-intent","original":object.original,
                    "survivor":object.survivor,"alias_identity":alias_id.journal_identity(),"survivor_identity":survivor_id.journal_identity()}),
                            )?;
                            guard.capabilities_stable()?;
                            unlink_alias(
                                check_before_unlink(
                                    same_signature(
                                        &signature(
                                            &fs::symlink_metadata(&path)
                                                .map_err(|e| e.to_string())?,
                                        )?,
                                        &alias_id,
                                    ),
                                    || {
                                        let current = signature(
                                            &fs::symlink_metadata(&survivor)
                                                .map_err(|e| e.to_string())?,
                                        )?;
                                        Ok(same_signature(&current, &survivor_id))
                                    },
                                ),
                                || fs::remove_file(&path).map_err(|e| e.to_string()),
                                || present(&path),
                                || {
                                    // Unlink can change ctime and link count on the shared inode.
                                    let (_, after_id) =
                                        verified(root, &object.survivor, &object.original)?;
                                    Ok(same_survivor(
                                        survivor_id.device,
                                        survivor_id.inode,
                                        after_id.device,
                                        after_id.inode,
                                    ))
                                },
                            )
                        },
                    )
                })();
                let change = object_effects(result.as_ref().ok(), object.original.length);
                removed += change.removed;
                absent += change.absent;
                failed += change.failed;
                logical += change.logical_bytes;
                journal(
                    &mut *effects,
                    &json!({"event":"object-result","path":object.original.path,
                "status":result.as_ref().ok(),"error":result.as_ref().err()}),
                )?;
                report["evidence_retirement"]["removed"] = json!(removed);
                report["evidence_retirement"]["observed_absent"] = json!(absent);
                report["evidence_retirement"]["failed"] = json!(failed);
                report["evidence_retirement"]["removed_logical_bytes"] = json!(logical);
                Ok::<_, String>((effects, report, removed, absent, failed, logical))
            },
        )?;
        check(r)?;
        let (digest, length) = file_identity(&state_member(root, &self.authority.path)?)?;
        if !content_identity(
            &digest,
            length,
            &self.authority.sha256,
            self.authority.length,
        ) {
            return Err("custody authority changed during disposal".into());
        }
        journal(
            &mut effects,
            &json!({"event":"attempt-complete","removed":removed,
            "observed_absent":absent,"failed":failed,"removed_logical_bytes":logical}),
        )?;
        if !attempt_complete(failed) {
            return Err(format!(
                "{failed} evidence objects unresolved; independent effects retained in {effects_path}"
            ));
        }
        Ok(())
    }
}
