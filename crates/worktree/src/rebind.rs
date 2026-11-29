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
fn absent(path: &Path) -> Result<(), String> {
    match rebind_inputs::physical_metadata(path)? {
        None => Ok(()),
        Some(_) => Err(format!("rebind output already exists: {}", path.display())),
    }
}
#[cfg(not(verus_keep_ghost))]
fn new_path(root: &Path, path: &str, resuming: bool) -> Result<PathBuf, String> {
    let path = root.join(path);
    let parent = fs::canonicalize(path.parent().ok_or("rebind output lacks parent")?)
        .map_err(|e| e.to_string())?;
    let result = parent.join(path.file_name().ok_or("rebind output lacks name")?);
    if !resuming {
        absent(&result)?;
    }
    Ok(result)
}
#[cfg(not(verus_keep_ghost))]
fn overlap(a: &Path, b: &Path) -> bool {
    rebind_overlap(a.as_os_str().as_bytes(), b.as_os_str().as_bytes())
}
#[cfg(not(verus_keep_ghost))]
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
        for (reference, expected) in [
            (branch.clone(), head),
            (format!("{head}^{{commit}}"), head),
            (
                format!("{}^{{tree}}", self.index_tree),
                self.index_tree.as_str(),
            ),
        ] {
            let oid = r.oid(root, &reference)?;
            check_rebind_identity(
                RebindIdentity::BranchIndex,
                facts::identity_text(Some(&oid), expected),
            )?;
        }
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
        if continuation.is_none() {
            absent(&backup)?;
        }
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
        for (i, row) in inventory.iter().enumerate() {
            let path = Path::new(row.get("worktree").ok_or("worktree inventory lacks path")?);
            if main_target(i, path == target) {
                return Err("cannot rebind main worktree".into());
            }
            if rebind_inventory_conflict(
                continuation.is_some(),
                path == target,
                path == donor,
                overlap(path, &target),
                overlap(path, &donor),
                row.get("branch") == Some(&branch),
            ) {
                return Err("rebind path or branch belongs to another worktree".into());
            }
        }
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
        if inspect {
            let mut binding = self.clone();
            binding.expected = Some(observed.expected);
            report["proposed_plan"] = value!({"schema":"chrono-worktree-maintenance/v1","operation":"rebind","head":head,"binding":binding});
            return Ok(());
        }
        if !self
            .expected
            .as_ref()
            .is_some_and(|e| rebind_inputs::same_expected(e, &observed.expected))
        {
            return Err("rebind inputs changed since explicit observation".into());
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
        if !rebind_inputs::same_expected(
            &rebind_inputs::observe(&target, &metadata)?.expected,
            &observed.expected,
        ) {
            return Err("rebind inputs changed before preservation".into());
        }
        stable_source(r, root, report, plan_path, bytes, &branch, head)?;
        self.finish(
            r, root, report, &target, &metadata, &backup, &donor, &branch, head, token, plan_path,
            bytes, None,
        )
    }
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
            if let Some(resume) = continuation {
                resume.stable()?;
            }
            stable_source(r, root, report, plan_path, bytes, branch, head)
        })
    }
}
