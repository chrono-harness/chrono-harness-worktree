//! Recreate metadata from explicit current identities; never infer a lost index.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "byte_prefix.rs"]
mod byte_prefix;
#[cfg(not(verus_keep_ghost))]
use crate::verified_owner_publication::has_prefix;
#[cfg(verus_keep_ghost)]
use byte_prefix::{has_prefix, prefix};

verus! {

pub(crate) fn unoccupied<F>(present:bool, conflict:F) -> (out:Result<(),String>)
    where F:FnOnce()->String,
    requires present ==> conflict.requires(()),
    ensures if present { out.is_err() && conflict.ensures((),out->Err_0) } else { out.is_ok() },
{
    if present { Err(conflict()) } else { Ok(()) }
}

pub(crate) fn fresh_output<F>(resuming:bool, absent:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires !resuming ==> absent.requires(()),
    ensures if resuming { out.is_ok() } else { absent.ensures((),out) },
{
    if resuming { Ok(()) } else { absent() }
}

pub(crate) fn check_inventory_row(row:usize, resuming:bool, target:bool, donor:bool,
    target_overlap:bool, donor_overlap:bool, owns:bool) -> (out:Result<(), &'static str>)
    ensures if row==0 && target { out.is_err() && out->Err_0@=="cannot rebind main worktree"@ }
        else if (donor_overlap && !(resuming && donor)) ||
            (!target && (target_overlap || (owns && !(resuming && donor)))) {
            out.is_err() && out->Err_0@=="rebind path or branch belongs to another worktree"@
        } else { out.is_ok() },
{
    if main_target(row,target) { return Err("cannot rebind main worktree"); }
    if rebind_inventory_conflict(resuming,target,donor,target_overlap,donor_overlap,owns) {
        return Err("rebind path or branch belongs to another worktree");
    }
    Ok(())
}

pub(crate) enum ObservationAction { Propose, Publish }
pub(crate) fn observation_action<F>(inspect:bool, matches:F)
    -> (out:Result<ObservationAction,&'static str>)
    where F:FnOnce()->bool,
    requires !inspect ==> matches.requires(()),
    ensures match out {
        Ok(ObservationAction::Propose)=>inspect,
        Ok(ObservationAction::Publish)=>!inspect && matches.ensures((),true),
        Err(e)=>!inspect && matches.ensures((),false) && e@=="rebind inputs changed since explicit observation"@,
    },
{
    if inspect { Ok(ObservationAction::Propose) }
    else if matches() { Ok(ObservationAction::Publish) }
    else { Err("rebind inputs changed since explicit observation") }
}

pub(crate) fn preflight<F>(continuation:Option<Result<(),String>>, source:F)
    -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires source.requires(()),
    ensures match continuation {
        Some(Err(e))=>out==Err::<(),String>(e),
        _=>source.ensures((),out),
    },
{
    if let Some(check)=continuation { check?; }
    source()
}

pub(crate) fn confirm_observation<F>(same:bool, source:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires same ==> source.requires(()),
    ensures if same { source.ensures((),out) }
        else { out.is_err() && out->Err_0@=="rebind inputs changed before preservation"@ },
{
    if same { source() } else { Err("rebind inputs changed before preservation".to_string()) }
}


pub fn registered_branch(branch: &[u8], feature: Option<&[u8]>, integration: Option<&[u8]>) -> (ok: bool)
    ensures ok == ((feature matches Some(p) && prefix(branch@, p@)) || (integration matches Some(p) && prefix(branch@, p@))),
{
    (match feature { Some(p) => has_prefix(branch, p), None => false })
        || (match integration { Some(p) => has_prefix(branch, p), None => false })
}

/// The inputs are normalized absolute Unix paths. A shared text prefix stops
/// being an ancestor at a component boundary.
pub fn path_within(path: &[u8], ancestor: &[u8]) -> (inside: bool)
    ensures inside == (prefix(path@, ancestor@) && (path@.len() == ancestor@.len()
        || (ancestor@.len() > 0 && ancestor@[ancestor@.len()-1] == 47u8)
        || (ancestor@.len() < path@.len() && path@[ancestor@.len() as int] == 47u8))),
{
    has_prefix(path, ancestor) && (path.len() == ancestor.len()
        || (ancestor.len() > 0 && ancestor[ancestor.len()-1] == 47u8)
        || (ancestor.len() < path.len() && path[ancestor.len()] == 47u8))
}

pub fn rebind_overlap(left: &[u8], right: &[u8]) -> (overlaps: bool)
    ensures overlaps == (path_within_spec(left@, right@) || path_within_spec(right@, left@)),
{ path_within(left, right) || path_within(right, left) }

pub open spec fn path_within_spec(path: Seq<u8>, ancestor: Seq<u8>) -> bool {
    prefix(path, ancestor) && (path.len() == ancestor.len()
        || (ancestor.len() > 0 && ancestor[ancestor.len()-1] == 47u8)
        || (ancestor.len() < path.len() && path[ancestor.len() as int] == 47u8))
}

pub fn registered_backup(path: &[u8]) -> (ok: bool)
    ensures ok == prefix(path@, seq![46u8,99u8,104u8,114u8,111u8,110u8,111u8,45u8,104u8,97u8,114u8,110u8,101u8,115u8,115u8,47u8,115u8,116u8,97u8,116u8,101u8,47u8]),
{ has_prefix(path, &[46u8,99u8,104u8,114u8,111u8,110u8,111u8,45u8,104u8,97u8,114u8,110u8,101u8,115u8,115u8,47u8,115u8,116u8,97u8,116u8,101u8,47u8]) }

pub fn separate_allocation(old: &[u8], donor: &[u8]) -> (ok: bool)
    ensures ok == !prefix(old@, donor@),
{ !has_prefix(old, donor) }

pub fn one_member(count: usize) -> (ok: bool) ensures ok == (count == 1) { count == 1 }

pub fn protected_areas(target_root: bool, target_common: bool, target_donor: bool, donor_root: bool, donor_common: bool) -> (conflict: bool)
    ensures conflict == (target_root || target_common || target_donor || donor_root || donor_common),
{ target_root || target_common || target_donor || donor_root || donor_common }

pub fn usable_checkout<F: FnOnce() -> Result<bool, String>>(status: i32, same_top: bool, index: F) -> (out: Result<bool, String>)
    requires status == 0 && same_top ==> index.requires(()),
    ensures if status == 0 && same_top { index.ensures((), out) } else { out == Ok::<bool, String>(false) },
{ if status == 0 && same_top { index() } else { Ok(false) } }

/// Missing or undecodable old links are observations. A readable conflicting
/// link always rejects, including when the other side names this checkout.
pub fn original_link(observed: Option<bool>, previously_linked: bool, disagreement: &'static str) -> (out: Result<bool, &'static str>)
    ensures match observed {
        Some(true) => out == Ok::<bool, &str>(true),
        Some(false) => out == Err::<bool, &str>(disagreement),
        None => out == Ok::<bool, &str>(previously_linked),
    },
{
    match observed { Some(true) => Ok(true), Some(false) => Err(disagreement), None => Ok(previously_linked) }
}

pub fn original_metadata_owned(present: bool, linked: bool) -> (admitted: bool)
    ensures admitted == (!present || linked), { !present || linked }

pub fn main_target(row: usize, target: bool) -> (reject: bool)
    ensures reject == (row == 0 && target), { row == 0 && target }

pub enum RebindIdentity { Plan, Source, Config, BranchIndex }

/// Revalidate each observation before requesting the next Git or filesystem input.
pub fn check_rebind_identity(kind: RebindIdentity, matches: bool) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == matches,
        !matches ==> out->Err_0@ == match kind {
            RebindIdentity::Plan => "rebind plan changed"@,
            RebindIdentity::Source => "rebind source or branch changed"@,
            RebindIdentity::Config => "rebind configuration changed"@,
            RebindIdentity::BranchIndex => "rebind branch HEAD or explicit index tree mismatch"@,
        },
{
    if matches { return Ok(()); }
    Err(match kind {
        RebindIdentity::Plan => "rebind plan changed",
        RebindIdentity::Source => "rebind source or branch changed",
        RebindIdentity::Config => "rebind configuration changed",
        RebindIdentity::BranchIndex => "rebind branch HEAD or explicit index tree mismatch",
    })
}


pub fn rebind_inventory_conflict(
    resuming: bool, target: bool, donor: bool, overlaps_target: bool,
    overlaps_donor: bool, owns_branch: bool,
) -> (conflict: bool)
    ensures conflict == ((overlaps_donor && !(resuming && donor))
        || (!target && (overlaps_target || (owns_branch && !(resuming && donor))))),
{
    let own_donor = resuming && donor;
    (overlaps_donor && !own_donor) || (!target && (overlaps_target || (owns_branch && !own_donor)))
}

pub fn rebind_observation_mode_invalid(inspect: bool, has_expected: bool) -> (wrong_mode: bool)
    ensures wrong_mode == ((inspect && has_expected) || (!inspect && !has_expected)),
{
    inspect == has_expected
}

}

#[cfg(not(verus_keep_ghost))]
use crate::document::{no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::{
    maintenance,
    rebind_inputs::{self, Expected, PhysicalInput, PhysicalRole},
    recovery,
    start::Runner,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    os::unix::ffi::OsStrExt,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Binding {
    path: String,
    branch: String,
    index_tree: String,
    metadata_id: String,
    backup: String,
    donor: String,
    pub(crate) expected: Option<Expected>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 48e4ffb84c6c75de2ac175ac1fcfb9edc96913b74ee60f3f9a606dfa6c934651 Feed literal filesystem presence to unoccupied using the original path diagnostic.
fn absent(path: &Path) -> Result<(), String> {
    unoccupied(rebind_inputs::physical_metadata(path)?.is_some(), || {
        format!("rebind output already exists: {}", path.display())
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a15a50b5f7449833033569533ff17f46e15f2c4d6f2be9b3ebe2ef0911d86988 Use native path resolution and fresh_output to check new donor locations before use.
pub fn new_path(root: &Path, path: &str, resuming: bool) -> Result<PathBuf, String> {
    let path = root.join(path);
    let parent = fs::canonicalize(path.parent().ok_or("rebind output lacks parent")?)
        .map_err(|e| e.to_string())?;
    let result = parent.join(path.file_name().ok_or("rebind output lacks name")?);
    fresh_output(resuming, || absent(&result))?;
    Ok(result)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 614fba74f3780e49538564a7dac6b156e0e6c18e282ac36abe41706cc7bbd8ba Pass the normalized Unix path bytes to rebind_overlap.
fn overlap(a: &Path, b: &Path) -> bool {
    rebind_overlap(a.as_os_str().as_bytes(), b.as_os_str().as_bytes())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9acfed641bf22e71478902aa434f5f729058b7a122b0b47394c10a4e9d92f07a Bind retained bytes, checkout and branch OIDs and committed configuration to check_rebind_identity in observation order.
fn stable_source(
    r: &mut Runner,
    root: &Path,
    report: &Value,
    plan_path: &str,
    bytes: &[u8],
    branch: &str,
    head: &str,
) -> Result<(), String> {
    check_rebind_identity(
        RebindIdentity::Plan,
        maintenance::unchanged_report(&recovery::state_bytes(root, plan_path)?, bytes),
    )?;
    check_rebind_identity(
        RebindIdentity::Source,
        facts::identity_text(report["source_commit"].as_str(), &r.oid(root, "HEAD")?),
    )?;
    check_rebind_identity(
        RebindIdentity::Source,
        facts::identity_text(Some(&r.oid(root, branch)?), head),
    )?;
    let config_path = report["config_path"].as_str().unwrap();
    let current = fs::read(root.join(config_path)).map_err(|e| e.to_string())?;
    let recorded = r.blob(root, report["source_commit"].as_str().unwrap(), config_path)?;
    check_rebind_identity(
        RebindIdentity::Config,
        maintenance::unchanged_report(&current, &recorded),
    )?;
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
impl Binding {
    // verus-boundary e859008669d97a0a602ff390ab165c367f23db10c137d5e68567a7a04b2625ce Bind native Git references and inventory to recover_entries, check_inventory_row, protected_areas, original_link, observation_action and confirm_observation.
    pub(crate) fn execute(
        self,
        r: &mut Runner,
        root: &Path,
        registrations: &Registrations,
        token: &str,
        report: &mut Value,
        head: &str,
        plan_path: &str,
        bytes: &[u8],
        inspect: bool,
        continuation: Option<&crate::rebind_resume::Continuation>,
    ) -> Result<(), String> {
        facts::full_oid(&self.index_tree)?;
        relative_path(&self.metadata_id)?;
        if !one_member(Path::new(&self.metadata_id).components().count()) {
            return Err("metadata_id must name one explicit worktrees member".into());
        }
        if rebind_observation_mode_invalid(inspect, self.expected.is_some()) {
            return Err(
                "inspection requires expected:null; rebind requires observed identities".into(),
            );
        }
        let branch = format!("refs/heads/{}", self.branch);
        r.git(root, &["check-ref-format", &branch])?;
        let workflow = registrations.workflow();
        if !registered_branch(
            self.branch.as_bytes(),
            workflow["feature_prefix"].as_str().map(str::as_bytes),
            workflow["integration_prefix"].as_str().map(str::as_bytes),
        ) {
            return Err("rebind branch lacks a registered work prefix".into());
        }
        let references = [
            (branch.clone(), head),
            (format!("{head}^{{commit}}"), head),
            (
                format!("{}^{{tree}}", self.index_tree),
                self.index_tree.as_str(),
            ),
        ];
        crate::verified_lifecycle::recover_entries(&mut *r, references.len(), |runner, i| {
            let (reference, expected) = &references[i];
            let oid = runner.oid(root, reference)?;
            check_rebind_identity(
                RebindIdentity::BranchIndex,
                facts::identity_text(Some(&oid), expected),
            )?;
            Ok::<_, String>(runner)
        })?;
        let requested = root.join(&self.path);
        let target_kind = fs::symlink_metadata(&requested).map_err(|e| e.to_string())?;
        if !matches!(
            rebind_inputs::physical_input(PhysicalRole::Target, Some(&target_kind)),
            PhysicalInput::Use
        ) {
            return Err("rebind target must be a real directory".into());
        }
        let target = fs::canonicalize(&requested).map_err(|e| e.to_string())?;
        let common =
            fs::canonicalize(root.join(r.text(root, &["rev-parse", "--git-common-dir"])?.trim()))
                .map_err(|e| e.to_string())?;
        let parent = common.join("worktrees");
        if matches!(
            rebind_inputs::physical_input(
                PhysicalRole::Metadata,
                rebind_inputs::physical_metadata(&parent)?.as_ref()
            ),
            PhysicalInput::Reject
        ) {
            return Err("worktree metadata parent must be absent or a physical directory".into());
        }
        let metadata = parent.join(&self.metadata_id);
        let donor = new_path(root, &self.donor, continuation.is_some())?;
        if !separate_allocation(
            self.metadata_id.as_bytes(),
            donor.file_name().unwrap().as_bytes(),
        ) {
            return Err(
                "choose a donor basename distinct from the old metadata allocation prefix".into(),
            );
        }
        relative_path(&self.backup)?;
        if !registered_backup(self.backup.as_bytes()) {
            return Err("rebind backup must be under registered state".into());
        }
        maintenance::artifacts(registrations, &[&self.backup])?;
        let backup = no_symlink_parents(root, &self.backup)?;
        fresh_output(continuation.is_some(), || absent(&backup))?;
        if protected_areas(
            overlap(&target, root),
            overlap(&target, &common),
            overlap(&target, &donor),
            overlap(&donor, root),
            overlap(&donor, &common),
        ) {
            return Err("rebind paths overlap protected source, metadata or donor".into());
        }
        let inventory = r.inventory(root)?;
        crate::verified_lifecycle::recover_entries((), inventory.len(), |(), i| {
            let row = &inventory[i];
            let path = Path::new(row.get("worktree").ok_or("worktree inventory lacks path")?);
            check_inventory_row(
                i,
                continuation.is_some(),
                path == target,
                path == donor,
                overlap(path, &target),
                overlap(path, &donor),
                row.get("branch") == Some(&branch),
            )?;
            Ok::<_, String>(())
        })?;
        report["destination"] = value!(target);
        report["branch_ref"] = value!(self.branch);
        report["base"] = value!(head);
        report["head"] = value!(head);
        report["index_tree"] = value!(self.index_tree);
        report["index_origin"] = value!("explicit-plan");
        report["original_outcome"] = value!("unknown");
        report["metadata_path"] = value!(metadata);
        report["backup_path"] = value!(backup);
        report["donor_path"] = value!(donor);
        if let Some(resume) = continuation {
            resume.matches(report)?;
            report["visible_before"] = value!(self.expected.as_ref().unwrap().visible);
            report["observed_inputs"] = value!(self.expected);
            return self.finish(
                r,
                root,
                report,
                &target,
                &metadata,
                &backup,
                &donor,
                &branch,
                head,
                token,
                plan_path,
                bytes,
                continuation,
            );
        }
        let observed = rebind_inputs::observe(&target, &metadata)?;
        report["observed_inputs"] = value!(observed.expected);
        report["visible_inputs"] = observed.visible["entries"].clone();
        report["visible_before"] = value!(observed.expected.visible);
        report["original_gitfile_bytes"] = value!(observed.gitfile_bytes);
        report["original_metadata"] = value!(observed.metadata);
        // A healthy attached checkout belongs to ordinary maintenance, even with a missing old receipt.
        let attached = r.command(&target, &["rev-parse", "--show-toplevel"])?;
        if usable_checkout(
            attached.exit_code,
            Path::new(attached.stdout.trim()) == target,
            || {
                Ok(r.command(&target, &["ls-files", "--stage", "-z"])?
                    .exit_code
                    == 0)
            },
        )? {
            return Err("checkout metadata is usable; use ordinary maintenance".into());
        }
        let pointer = observed
            .gitfile_bytes
            .as_deref()
            .and_then(|b| std::str::from_utf8(b).ok())
            .and_then(|s| s.strip_prefix("gitdir: "));
        let pointer = pointer
            .map(|p| rebind_inputs::pointer(&target, p.trim_end_matches('\n')))
            .transpose()?;
        let linked = original_link(
            pointer.as_ref().map(|p| p == &metadata),
            false,
            "original .git pointer differs from explicit metadata member",
        )?;
        let linked = if observed.metadata.is_some() {
            let backlink = match fs::read(metadata.join("gitdir")) {
                Ok(bytes) => std::str::from_utf8(&bytes)
                    .ok()
                    .map(|p| rebind_inputs::pointer(&metadata, p.trim_end_matches('\n')))
                    .transpose()?,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(e) => return Err(e.to_string()),
            };
            original_link(
                backlink.as_ref().map(|p| p == &target.join(".git")),
                linked,
                "selected metadata belongs to another checkout",
            )?
        } else {
            linked
        };
        if !original_metadata_owned(observed.metadata.is_some(), linked) {
            return Err(
                "existing metadata has no usable relationship to the explicit target".into(),
            );
        }
        stable_source(r, root, report, plan_path, bytes, &branch, head)?;
        if let ObservationAction::Propose = observation_action(inspect, || {
            self.expected
                .as_ref()
                .is_some_and(|e| rebind_inputs::same_expected(e, &observed.expected))
        })? {
            let mut binding = self.clone();
            binding.expected = Some(observed.expected);
            report["proposed_plan"] = value!({"schema":"chrono-worktree-maintenance/v1","operation":"rebind","head":head,"binding":binding});
            return Ok(());
        }
        report["plan_path"] = value!(plan_path);
        report["plan_sha256"] = value!(crate::document::sha256(bytes));
        report["expected_inputs_digest"] =
            value!(crate::document::digest(&value!(observed.expected))?);
        recovery::publish_fields(
            root,
            report,
            "chrono-worktree-rebind-intent/v1",
            ".rebind-intent.json",
            "rebind_intent",
            &[
                "operation",
                "source_root",
                "source_commit",
                "config_path",
                "config_sha256",
                "registry_digest",
                "destination",
                "branch_ref",
                "head",
                "index_tree",
                "metadata_path",
                "backup_path",
                "donor_path",
                "lock_reason",
                "report_path",
                "visible_before",
                "plan_path",
                "plan_sha256",
                "expected_inputs_digest",
            ],
        )?;
        confirm_observation(
            rebind_inputs::same_expected(
                &rebind_inputs::observe(&target, &metadata)?.expected,
                &observed.expected,
            ),
            || stable_source(r, root, report, plan_path, bytes, &branch, head),
        )?;
        self.finish(
            r, root, report, &target, &metadata, &backup, &donor, &branch, head, token, plan_path,
            bytes, None,
        )
    }
    // verus-boundary 699349ef4bcd4f3a6a5c6566c8135504d611cdc605456dfcb0e469857838e2de Pass actual attachment paths, expected identities and continuation stability through preflight to the shared Scope.
    fn finish(
        &self,
        r: &mut Runner,
        root: &Path,
        report: &mut Value,
        target: &Path,
        metadata: &Path,
        backup: &Path,
        donor: &Path,
        branch: &str,
        head: &str,
        token: &str,
        plan_path: &str,
        bytes: &[u8],
        continuation: Option<&crate::rebind_resume::Continuation>,
    ) -> Result<(), String> {
        let scope = crate::rebind_steps::Scope {
            root,
            target,
            metadata,
            backup,
            donor,
            branch,
            head,
            tree: &self.index_tree,
            token,
            expected: self
                .expected
                .as_ref()
                .ok_or("rebind expected identities missing")?,
        };
        scope.finish(r, report, |r, report| {
            preflight(continuation.map(|resume| resume.stable()), || {
                stable_source(r, root, report, plan_path, bytes, branch, head)
            })
        })
    }
}
