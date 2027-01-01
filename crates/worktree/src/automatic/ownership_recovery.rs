//! Explicit recovery of a bound enrollment after a mount-device renumbering.
use super::super::facts;
use vstd::prelude::*;

verus! {

pub fn remounted_identity(old_device: u64, old_inode: u64, device: u64, inode: u64,
    previous_device: u64, current_device: u64) -> (same: bool)
    ensures same == (old_device == previous_device && device == current_device &&
        old_device != device && old_inode == inode),
{
    old_device == previous_device && device == current_device &&
        old_device != device && old_inode == inode
}

pub fn recovery_admission(binding: bool, quiescent: bool, birth: bool,
    failed: bool, attachment: bool, source: bool) -> (out: Result<(), &'static str>)
    ensures
        out.is_ok() == (binding && quiescent && birth && failed && attachment && source),
        !binding ==> out == Err::<(), &str>("ownership recovery binding mismatch"),
        binding && !quiescent ==> out == Err::<(), &str>("ownership recovery requires a quiescent established birth"),
        binding && quiescent && !birth ==> out == Err::<(), &str>("ownership recovery birth original mismatch"),
        binding && quiescent && birth && !failed ==> out == Err::<(), &str>("ownership recovery failure original mismatch"),
        binding && quiescent && birth && failed && !attachment ==> out == Err::<(), &str>("ownership recovery physical attachment mismatch"),
        binding && quiescent && birth && failed && attachment && !source ==> out == Err::<(), &str>("ownership recovery source mismatch"),
{
    if !binding { return Err("ownership recovery binding mismatch"); }
    if !quiescent { return Err("ownership recovery requires a quiescent established birth"); }
    if !birth { return Err("ownership recovery birth original mismatch"); }
    if !failed { return Err("ownership recovery failure original mismatch"); }
    if !attachment { return Err("ownership recovery physical attachment mismatch"); }
    if !source { return Err("ownership recovery source mismatch"); }
    Ok(())
}

pub fn recovery_publication_member(actual: &[u8], before: &[u8], after: &[u8]) -> (matches: bool)
    ensures matches == (actual@ == before@ || actual@ == after@),
{
    facts::equal_bytes(actual, before) || facts::equal_bytes(actual, after)
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::{
    io::Read,
    os::unix::fs::{MetadataExt, OpenOptionsExt},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Request {
    path: PathBuf,
    ledger_sha256: String,
    owner_sha256: String,
    birth: Receipt,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 82b06e13294884fddca49c6fbfd60a54cfd0588de7f0d480291b5a33eb634902 Decode the two decimal components of a previously retained native device/inode identity.
fn identity_parts(identity: &str) -> Result<(u64, u64), String> {
    let (device, inode) = identity
        .split_once(':')
        .ok_or("invalid ownership identity")?;
    Ok((
        device.parse().map_err(|_| "invalid ownership device")?,
        inode.parse().map_err(|_| "invalid ownership inode")?,
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fcde9c5473fd266e98e393baa60949e3e38d2675a5a6f3556f494d5d8bdd593b Bind the current regular-file identity and uid/link observations before taking the existing kernel lease without replacing it.
fn current_lease(path: &Path) -> Result<Lease, String> {
    let metadata = fs::symlink_metadata(path).map_err(|error| error.to_string())?;
    if !metadata.is_file() || metadata.uid() != unsafe { libc::geteuid() } || metadata.nlink() != 1
    {
        return Err("ownership recovery requires an owned, unlinked regular lease".into());
    }
    let current = crate::ownership::identity(path)?;
    Lease::acquire(path, Some(&current), false, true, None)?
        .ok_or("ownership recovery lease is busy".into())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 221140c1056e59137392faf7d63079b37361d3551b87f9096937df603ccc827a Read only a no-follow owned regular enrollment record, preserving symlink, hardlink and uid mismatches.
fn record_bytes(path: &Path) -> Result<Vec<u8>, String> {
    let before = directory_id(path)?;
    let mut file = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|error| error.to_string())?;
    let metadata = file.metadata().map_err(|error| error.to_string())?;
    if !metadata.is_file() || metadata.uid() != unsafe { libc::geteuid() } || metadata.nlink() != 1
    {
        return Err("ownership recovery record is not an owned unlinked regular file".into());
    }
    let opened = format!("{}:{}", metadata.dev(), metadata.ino());
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)
        .map_err(|error| error.to_string())?;
    if opened != before || directory_id(path)? != opened {
        return Err("ownership recovery record changed during read".into());
    }
    Ok(bytes)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6772d534f85453993483a6ec932229b56f891e6c142e5e02df9845c24047813a Read fixed native identity strings and pass their parsed components to the strict remount relation.
fn same_object(old: &str, current: &str, old_device: u64, device: u64) -> Result<bool, String> {
    let (od, oi) = identity_parts(old)?;
    let (nd, ni) = identity_parts(current)?;
    Ok(remounted_identity(od, oi, nd, ni, old_device, device))
}

#[cfg(not(verus_keep_ghost))]
impl Request {
    // verus-boundary d9c8672c37c0fc8e20f59e2e79042bdfddd57734b74cb19511426a544ab2b94e Supply owned records, kernel leases, sealed originals and live Git/policy observations to recovery_admission, remounted_identity and recovery_publication_member. Use record_recovery to order final rechecks, resumable pair writes and readback. Native JSON/path field projection remains trusted.
    pub(crate) fn execute(
        self,
        r: &mut Runner,
        root: &Path,
        config_path: &str,
        config_bytes: &[u8],
        report: &mut Value,
        head: &str,
        tree: &str,
        token: &str,
        plan_path: &str,
        plan_bytes: &[u8],
        failed_path: String,
        failed_sha256: String,
    ) -> Result<(), String> {
        let failed = Receipt {
            path: failed_path,
            sha256: failed_sha256,
        };
        let inputs = PolicyInputs::load(r, root, config_path, config_bytes)?
            .ok_or("ownership recovery requires adopted cleanup")?;
        let target = absolute(&self.path, false)?;
        if inputs.policy.coordinator_root != root
            || target == root
            || inputs.policy.schema != "chrono-worktree-automatic-cleanup/v2"
        {
            return Err(
                "ownership recovery requires the original linked-checkout coordinator".into(),
            );
        }
        let directory =
            no_symlink_parents(root, inputs.policy.state_directory.trim_end_matches('/'))?;
        let namespace = open_namespace(&inputs, &directory, true, None)?;
        let record =
            prepare_enrollment_directory(&directory, &target, &EnrollmentAccess::Existing)?;
        let record_lease = crate::ownership::DirectoryLease::acquire(&record, true, None)?
            .ok_or("ownership recovery metadata is busy")?;
        for name in ["gate.lock", "retirement.json", "handoff.json"] {
            if !retirement::absent(&record.join(name))? {
                return Err("ownership recovery has an unresolved metadata transition".into());
            }
        }
        let admission = current_lease(&no_symlink_parents(&record, "metadata.lease")?)?;
        let ledger_path = no_symlink_parents(&record, "ledger.json")?;
        let owner_path = no_symlink_parents(&record, "owner.json")?;
        let actual_ledger = record_bytes(&ledger_path)?;
        let actual_owner = record_bytes(&owner_path)?;
        let recovery_name = format!("ownership-recovery-{}.json", sha256(plan_bytes));
        let recovery_path = format!("{}{recovery_name}", inputs.policy.state_directory);
        let saved_path = no_symlink_parents(root, &recovery_path)?;
        let saved = match fs::read(&saved_path) {
            Ok(bytes) => Some(bytes),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(error) => return Err(error.to_string()),
        };
        let (old_ledger, old_owner) = if let Some(bytes) = &saved {
            let original = json(bytes)?;
            if original["schema"] != "chrono-worktree-ownership-recovery/v1"
                || original["plan_sha256"] != sha256(plan_bytes)
            {
                return Err("ownership recovery intent mismatch".into());
            }
            (
                serde_json::from_value::<Vec<u8>>(original["ledger_bytes"].clone())
                    .map_err(|_| "ownership recovery original ledger missing")?,
                serde_json::from_value::<Vec<u8>>(original["owner_bytes"].clone())
                    .map_err(|_| "ownership recovery original owner missing")?,
            )
        } else {
            (actual_ledger.clone(), actual_owner.clone())
        };
        let mut ledger: Ledger = decode(&old_ledger)?;
        let owner = json(&old_owner)?;
        let binding = sha256(&old_ledger) == self.ledger_sha256
            && sha256(&old_owner) == self.owner_sha256
            && ledger.schema == "chrono-worktree-enrollment-state/v2"
            && ledger.coordinator_root == root
            && ledger.common == inputs.common
            && ledger.entries.len() == 1
            && ledger.retired_leases.is_empty()
            && owner
                == value!({"schema":"chrono-worktree-enrollment-owner/v2",
                "coordinator_root":root,"common":inputs.common,"path":target,
                "admission_id":ledger.admission_id});
        recovery_admission(binding, true, true, true, true, true).map_err(String::from)?;
        let old = ledger.entries[0].clone();
        old.check_agents()?;
        let task_owner = old
            .ownership
            .as_ref()
            .ok_or("ownership recovery task lease missing")?;
        let quiescent = old.path == target
            && old.status == "active"
            && old.enrollment["kind"] == "birth"
            && matches!(old.adopted_birth, Some(AdoptedBirth::Established))
            && old.uses.is_empty()
            && old.attempts.is_empty()
            && old.cache_attempts.is_empty()
            && old.terminal.is_none()
            && old.cleanup.is_none()
            && !old.cache_only
            && !old.report_handoff_pending()
            && task_owner.generation > 0
            && old.enrollment["pending_explicit_cleanup"].is_null()
            && old.enrollment["age_retirement"].is_null()
            && old.enrollment["observed_explicit_removal"].is_null()
            && old.enrollment["ownership_recovery"].is_null();
        recovery_admission(true, quiescent, true, true, true, true).map_err(String::from)?;
        relative_path(&task_owner.path)?;
        if !task_owner.path.starts_with(&inputs.policy.state_directory) {
            return Err("ownership recovery task lease outside its namespace".into());
        }
        let task = current_lease(&no_symlink_parents(root, &task_owner.path)?)?;
        let metadata_old = ledger
            .admission_id
            .as_deref()
            .ok_or("ownership recovery admission missing")?;
        let (old_device, _) = identity_parts(metadata_old)?;
        let (device, _) = identity_parts(admission.id())?;
        let attached = attachment(r, &target)?;
        let attachment_matches = same_object(metadata_old, admission.id(), old_device, device)?
            && same_object(&task_owner.id, task.id(), old_device, device)?
            && same_object(
                &old.attachment.gitfile_id,
                &attached.gitfile_id,
                old_device,
                device,
            )?
            && same_object(
                &old.attachment.metadata_id,
                &attached.metadata_id,
                old_device,
                device,
            )?
            && old.attachment.gitfile_sha256 == attached.gitfile_sha256
            && old.attachment.metadata == attached.metadata;
        let birth_bytes = crate::recovery::state_bytes(root, &self.birth.path)?;
        let birth = json(&birth_bytes)?;
        let birth_matches = old.enrollment["sealed_receipt"] == value!(self.birth)
            && sha256(&birth_bytes) == self.birth.sha256
            && birth["status"] == "created"
            && birth["operation"] == "start"
            && birth["source_root"] == value!(root)
            && birth["destination"] == value!(target)
            && birth["branch_ref"] == old.branch
            && birth["base"] == old.enrollment["observed_head"]
            && birth["report_path"] == old.enrollment["receipt"]["report_path"]
            && birth["config_path"] == config_path
            && birth["config_sha256"] == old.enrollment["policy_inputs"][config_path];
        let failure_bytes = crate::recovery::state_bytes(root, &failed.path)?;
        let failure = json(&failure_bytes)?;
        let failed_matches = sha256(&failure_bytes) == failed.sha256
            && failure["status"] == "failed"
            && failure["source_root"] == value!(root)
            && failure["report_path"] == failed.path
            && matches!(
                failure["operation"].as_str(),
                Some("import" | "finish" | "migrate")
            )
            && failure["config_path"] == config_path
            && failure["config_sha256"] == sha256(config_bytes)
            && failure["error"] == "ownership lease identity changed; preserve work";
        crate::recovery::verify_inputs(root, &birth)?;
        crate::recovery::verify_inputs(root, &failure)?;
        crate::maintenance::identity(r, root, &target, old.current_branch(), head, None)?;
        let original_head = old.enrollment["observed_head"]
            .as_str()
            .ok_or("ownership recovery birth HEAD missing")?;
        r.git(
            &target,
            &["merge-base", "--is-ancestor", original_head, head],
        )?;
        start::exact_checkout(r, &target, tree)?;
        let source_matches = r.oid(&target, &format!("{head}^{{tree}}"))? == tree
            && r.text(&target, &["write-tree"])?.trim() == tree;
        if fs::read(no_symlink_parents(&attached.metadata, "gitdir")?)
            .map_err(|error| error.to_string())?
            != format!("{}\n", target.join(".git").display()).as_bytes()
        {
            return Err("ownership recovery Git backlink mismatch".into());
        }
        recovery_admission(
            true,
            true,
            birth_matches,
            failed_matches,
            attachment_matches,
            source_matches,
        )
        .map_err(String::from)?;
        ledger.admission_id = Some(admission.id().into());
        ledger.entries[0].attachment = attached;
        ledger.entries[0].ownership.as_mut().unwrap().id = task.id().into();
        let gate = Gate {
            path: record.join("metadata.lease"),
            token: token.into(),
            lease: Some(admission),
            directory: Some(record_lease),
        };
        let mut manager = Manager {
            inputs,
            ledger,
            directory,
            scope: target.clone(),
            record_directory: record,
            _namespace: namespace,
            _gate: gate,
        };
        manager.adopt_live_policy(r)?;
        manager.inputs.report_source(report);
        manager.check_entry(r, &manager.ledger.entries[0], head, None)?;
        let retained = value!({"schema":"chrono-worktree-ownership-recovery/v1",
            "plan_path":plan_path,"plan_sha256":sha256(plan_bytes),
            "declaration_input":crate::recovery::retained_input(root,plan_path,plan_bytes,"bytes"),
            "head":head,"index_tree":tree,"ledger_bytes":old_ledger,"owner_bytes":old_owner,
            "birth":self.birth,"original_result":{"input":crate::recovery::retained_input(root,&self.birth.path,&birth_bytes,"receipt")},
            "failed":failed,"prior_report":{"input":crate::recovery::retained_input(root,&failed.path,&failure_bytes,"receipt")},
            "admission_id":manager.ledger.admission_id,
            "attachment":manager.ledger.entries[0].attachment,"task_id":task.id(),
            "policy_source_root":manager.inputs.source_root,
            "policy_source_commit":manager.inputs.source_head,
            "policy_sha256":sha256(&manager.inputs.policy_bytes),
            "generation":task_owner.generation,"work_outcome":"unchanged"});
        if let Some(bytes) = &saved {
            if json(bytes)? != retained {
                return Err("ownership recovery intent changed".into());
            }
        }
        let receipt = manager
            .originals()
            .immutable_reconciled(&recovery_name, &retained)?;
        report["intent"] = value!(receipt);
        manager.ledger.entries[0].enrollment["ownership_recovery"] = value!(receipt);
        let mut after_ledger =
            serde_json::to_vec_pretty(&manager.ledger).map_err(|error| error.to_string())?;
        after_ledger.push(b'\n');
        let mut after_owner =
            serde_json::to_vec_pretty(&value!({"schema":"chrono-worktree-enrollment-owner/v2",
            "coordinator_root":root,"common":manager.inputs.common,"path":target,
            "admission_id":manager.ledger.admission_id}))
            .map_err(|error| error.to_string())?;
        after_owner.push(b'\n');
        if !recovery_publication_member(&actual_ledger, &old_ledger, &after_ledger)
            || !recovery_publication_member(&actual_owner, &old_owner, &after_owner)
        {
            return Err("ownership recovery state changed outside its publication".into());
        }
        crate::verified_lifecycle::record_recovery(
            (r, &manager),
            (),
            |(r, manager), ()| {
                manager.stable(r)?;
                task.stable()?;
                if record_bytes(&ledger_path)? != actual_ledger
                    || record_bytes(&owner_path)? != actual_owner
                    || crate::recovery::state_bytes(root, plan_path)? != plan_bytes
                    || crate::recovery::state_bytes(root, &self.birth.path)? != birth_bytes
                    || crate::recovery::state_bytes(root, &failed.path)? != failure_bytes
                {
                    return Err("ownership recovery inputs changed".to_owned());
                }
                crate::maintenance::identity(r, root, &target, old.current_branch(), head, None)?;
                start::exact_checkout(r, &target, tree)?;
                manager.check_entry(r, &manager.ledger.entries[0], head, None)?;
                manager
                    .originals()
                    .protect_originals(&manager.ledger, |e| {
                        manager.policy_binding(e).map(|_| ())
                    })?;
                Ok((r, manager))
            },
            |(r, manager)| {
                write_bytes(&ledger_path, &after_ledger, false)?;
                write_bytes(&owner_path, &after_owner, false)?;
                Ok((r, manager))
            },
            |(r, manager)| {
                manager.stable(r)?;
                task.stable()?;
                manager.check_entry(r, &manager.ledger.entries[0], head, None)?;
                if record_bytes(&ledger_path)? != after_ledger
                    || record_bytes(&owner_path)? != after_owner
                {
                    return Err("ownership recovery publication readback mismatch".to_owned());
                }
                Ok((r, manager))
            },
        )?;
        report["ownership_recovery"] = value!({"path":target,"receipt":receipt,
            "previous_ledger_sha256":self.ledger_sha256,"previous_owner_sha256":self.owner_sha256,
            "generation":task_owner.generation,"lease_files_replaced":false,
            "work_outcome":"unchanged","cleanup":"not-attempted"});
        Ok(())
    }
}
