//! 生命周期选择直接供清理所有者调用；文件存在性与租约由外部接口提供。
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
pub(crate) mod cli;
#[cfg(verus_keep_ghost)]
#[path = "host_config.rs"]
pub(crate) mod host_config;
#[cfg(verus_keep_ghost)]
#[path = "check_inputs/local_pair.rs"]
pub(crate) mod local_pair;
#[cfg(not(verus_keep_ghost))]
pub use crate::check_inputs::local_pair::{
    endpoint_matches, full_local_baseline, input_capture_scope, pinned_file_matches,
    retained_tool_matches,
};
#[cfg(verus_keep_ghost)]
pub use local_pair::{
    endpoint_matches, full_local_baseline, input_capture_scope, pinned_file_matches,
    retained_tool_matches,
};
#[cfg(verus_keep_ghost)]
#[path = "check_inputs/observation_age.rs"]
pub(crate) mod observation_age;
#[cfg(verus_keep_ghost)]
#[path = "process.rs"]
pub(crate) mod process;
#[cfg(not(verus_keep_ghost))]
pub use crate::check_inputs::observation_age::{ObservationAgeReply, observation_age_reply};
#[cfg(verus_keep_ghost)]
pub use observation_age::{ObservationAgeReply, observation_age_reply};
#[cfg(verus_keep_ghost)]
#[path = "default_branch.rs"]
pub(crate) mod default_branch;
#[cfg(verus_keep_ghost)]
#[path = "evidence_retirement.rs"]
pub(crate) mod evidence_retirement;
#[cfg(verus_keep_ghost)]
#[path = "facts.rs"]
pub(crate) mod facts;
#[cfg(verus_keep_ghost)]
#[path = "fetch_recovery.rs"]
pub(crate) mod fetch_recovery;
#[cfg(verus_keep_ghost)]
#[path = "registration.rs"]
pub(crate) mod registration;

#[cfg(verus_keep_ghost)]
#[path = "prepared.rs"]
pub(crate) mod prepared;

#[cfg(verus_keep_ghost)]
#[path = "child_io.rs"]
pub(crate) mod child_io;
#[cfg(verus_keep_ghost)]
#[path = "ownership.rs"]
pub(crate) mod ownership;
#[cfg(verus_keep_ghost)]
#[path = "process_fds.rs"]
pub(crate) mod process_fds;
#[cfg(verus_keep_ghost)]
#[path = "reconstruct.rs"]
pub(crate) mod reconstruct;
#[cfg(verus_keep_ghost)]
#[path = "removal.rs"]
pub(crate) mod removal;
#[cfg(verus_keep_ghost)]
#[path = "retention.rs"]
pub(crate) mod retention;
#[cfg(verus_keep_ghost)]
#[path = "retention_session.rs"]
pub(crate) mod retention_session;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "automatic/producer/body.rs"]
pub mod copied_body;

#[cfg(verus_keep_ghost)]
#[path = "document.rs"]
mod document;
#[cfg(not(verus_keep_ghost))]
pub use crate::document::add_stream_bytes;
#[cfg(verus_keep_ghost)]
pub use document::add_stream_bytes;

#[cfg(verus_keep_ghost)]
#[path = "automatic/operation_scopes.rs"]
pub mod operation_scopes;

#[cfg(verus_keep_ghost)]
#[path = "automatic/standalone_expiry.rs"]
mod standalone_expiry;
#[cfg(verus_keep_ghost)]
pub use standalone_expiry::report_owner_matches;

#[cfg(verus_keep_ghost)]
#[path = "remote.rs"]
pub mod remote;
#[cfg(not(verus_keep_ghost))]
pub use crate::remote::{Advertised, already_absent, record_ref, retained_branch, single_endpoint};
#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
pub use crate::remote::{RemoteCheck, RemoteSelection};
#[cfg(verus_keep_ghost)]
pub use remote::{Advertised, already_absent, record_ref, retained_branch, single_endpoint};

#[cfg(verus_keep_ghost)]
#[path = "maintenance_signal.rs"]
pub(crate) mod maintenance_signal;

#[cfg(verus_keep_ghost)]
#[path = "maintenance.rs"]
pub(crate) mod maintenance_verification;
#[cfg(not(verus_keep_ghost))]
pub use crate::maintenance::{removed_checkout, retained_reference_ancestor_required};
#[cfg(verus_keep_ghost)]
pub(crate) use maintenance_verification::recovery_inventory_matches;
#[cfg(verus_keep_ghost)]
pub use maintenance_verification::{removed_checkout, retained_reference_ancestor_required};

#[cfg(verus_keep_ghost)]
#[path = "check_inputs.rs"]
pub(crate) mod check_inputs;
#[cfg(not(verus_keep_ghost))]
pub use crate::check_inputs::{
    accepts_input_entry, dedicated_input_path, full_paths_distinct, unchanged_input,
};
#[cfg(verus_keep_ghost)]
pub use check_inputs::usable_input_component;
#[cfg(verus_keep_ghost)]
pub use check_inputs::{
    accepts_input_entry, dedicated_input_path, full_paths_distinct, unchanged_input,
};

#[cfg(verus_keep_ghost)]
#[path = "start.rs"]
pub(crate) mod start_verification;
#[cfg(not(verus_keep_ghost))]
pub use crate::start::{detached_checkout_matches, select_report_input_scope};
#[cfg(verus_keep_ghost)]
pub use start_verification::{detached_checkout_matches, select_report_input_scope};

#[cfg(verus_keep_ghost)]
#[path = "automatic.rs"]
// The ordinary automatic module owns formatting of its runtime child modules.
// This proof-only alias has a different module directory and must not traverse them.
#[rustfmt::skip]
mod automatic_verification;
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::{
    MissingCacheObservation, absence_probe_required, absent_attachment_conflict, admission_handoff,
    known_absent_enrollment, missing_cache_observation, publish_enrollment_record,
    retain_cleanup_attempt, unfinished_cleanup_publication,
};
#[cfg(verus_keep_ghost)]
pub(crate) use automatic_verification::{
    ManagedUseOutcome, ProcessOutcome, binds_completed_use, finish_error, managed_use_outcome,
    may_start_managed_use, process_outcome,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::{
    MissingCacheObservation, absence_probe_required, absent_attachment_conflict, admission_handoff,
    known_absent_enrollment, missing_cache_observation, publish_enrollment_record,
    retain_cleanup_attempt, unfinished_cleanup_publication,
};

#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::age::{
    admits_age_policy, age_preservation_required, age_window_passed, idle_due, reusable_release,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::age::{
    admits_age_policy, age_preservation_required, age_window_passed, idle_due, reusable_release,
};

#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::cache_adoption::{
    current_main_custody, custody_declaration, custody_generation, custody_paths, main_cache_target,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::cache_adoption::{
    current_main_custody, custody_declaration, custody_generation, custody_paths, main_cache_target,
};

#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::inventory::append_action_index;
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::migration::{
    adopted_policy_binding_error, checkout_migration_ready, policy_migration_decision,
    policy_state_conflict, policy_state_present, store_current_policy,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::scope::{authorized_owner, owner_completed};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::service::{
    maintenance_exclusions, maintenance_has_events, maintenance_retention_phase, next_enrollment,
    validate_activation_sequence,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::inventory::append_action_index;
#[cfg(verus_keep_ghost)]
pub use automatic_verification::migration::{
    adopted_policy_binding_error, checkout_migration_ready, policy_migration_decision,
    policy_state_conflict, policy_state_present, store_current_policy,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::scope::{authorized_owner, owner_completed};
#[cfg(verus_keep_ghost)]
pub(crate) use automatic_verification::service::{maintenance_complete, standalone_expiry_ready};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::service::{
    maintenance_exclusions, maintenance_has_events, maintenance_retention_phase, next_enrollment,
    validate_activation_sequence,
};

#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::producer::rolling::{
    clamp_rolling_deadline, rolling_disposal, rolling_keep, temporary_idle,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::producer::{
    ProducerDeclarations, ProducerLookupError, ProducerNamespaceMember, find_producer_declaration,
    producer_namespace_member, producer_namespace_retired, take_resolved_store,
    visit_producer_stores,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::producer::rolling::{
    clamp_rolling_deadline, rolling_disposal, rolling_keep, temporary_idle,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::producer::{
    ProducerDeclarations, ProducerLookupError, ProducerNamespaceMember, find_producer_declaration,
    producer_namespace_member, producer_namespace_retired, producer_visit_prefix,
    take_resolved_store, visit_producer_stores,
};

#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::retirement::{expired_original, retire_cache_history, retire_history};
#[cfg(not(verus_keep_ghost))]
pub use crate::recovery::{
    ImportedPolicyReceipt, RecoveryResult, imported_policy_receipt_valid,
    imported_policy_source_commit, recovery_result,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::retirement::{
    expired_original, retire_cache_history, retire_history,
};
#[cfg(verus_keep_ghost)]
#[path = "rebind.rs"]
pub(crate) mod rebind;
#[cfg(not(verus_keep_ghost))]
pub use crate::rebind::{
    RebindIdentity, check_rebind_identity, rebind_inventory_conflict,
    rebind_observation_mode_invalid,
};
#[cfg(verus_keep_ghost)]
pub use rebind::{
    RebindIdentity, check_rebind_identity, rebind_inventory_conflict,
    rebind_observation_mode_invalid,
};
#[cfg(verus_keep_ghost)]
#[path = "rebind_inputs.rs"]
pub(crate) mod rebind_inputs;
#[cfg(not(verus_keep_ghost))]
pub use crate::rebind_inputs::{RebindEntry, rebind_entry, rebind_observation_matches};
#[cfg(verus_keep_ghost)]
pub use rebind_inputs::{RebindEntry, rebind_entry, rebind_observation_matches};
#[cfg(verus_keep_ghost)]
#[path = "rebind_steps.rs"]
pub(crate) mod rebind_steps;
#[cfg(not(verus_keep_ghost))]
pub use crate::rebind_steps::{
    BackupPointer, RebindLockCheck, rebind_attachment_matches, rebind_backup_pointer,
    rebind_can_verify_index, rebind_index, rebind_lock_check, rebind_metadata_preserved,
    rebind_unlocked_attachment,
};
#[cfg(verus_keep_ghost)]
pub use rebind_steps::{
    BackupPointer, RebindLockCheck, rebind_attachment_matches, rebind_backup_pointer,
    rebind_can_verify_index, rebind_index, rebind_lock_check, rebind_metadata_preserved,
    rebind_unlocked_attachment,
};
#[cfg(verus_keep_ghost)]
#[path = "rebind_resume.rs"]
pub(crate) mod rebind_resume;
#[cfg(not(verus_keep_ghost))]
pub use crate::rebind_resume::{
    first_rebind_mismatch, rebind_intent_header, rebind_intent_paths, rebind_intent_source,
    rebind_original_plan_matches, rebind_resume_path_distinct,
};
#[cfg(verus_keep_ghost)]
pub use rebind_resume::{
    first_rebind_mismatch, rebind_intent_header, rebind_intent_paths, rebind_intent_source,
    rebind_original_plan_matches, rebind_resume_path_distinct,
};

#[cfg(verus_keep_ghost)]
#[path = "recovery.rs"]
#[rustfmt::skip]
mod recovery_verification;
#[cfg(verus_keep_ghost)]
pub use recovery_verification::{
    ImportedPolicyReceipt, RecoveryResult, imported_policy_receipt_valid,
    imported_policy_source_commit, recovery_result, required_text,
};

#[cfg(not(verus_keep_ghost))]
pub use crate::{direct_cleanup, successful_report_status};
#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
#[rustfmt::skip]
mod cli_status_owner;
#[cfg(verus_keep_ghost)]
pub use cli_status_owner::{direct_cleanup, successful_report_status};

#[cfg(verus_keep_ghost)]
#[path = "log_retention.rs"]
pub mod log_retention;
#[cfg(not(verus_keep_ghost))]
pub use crate::log_retention;

#[cfg(verus_keep_ghost)]
#[path = "contributor.rs"]
mod contributor;
#[cfg(not(verus_keep_ghost))]
pub use crate::contributor::{ProviderOutcome, provider_outcome};
#[cfg(verus_keep_ghost)]
pub use contributor::{ProviderOutcome, provider_outcome};

#[cfg(verus_keep_ghost)]
#[path = "allocation.rs"]
mod allocation;
#[cfg(not(verus_keep_ghost))]
pub use crate::allocation::{
    allocatable_head, allocation_can_switch, candidate_path, contributor_base_preflight,
    defer_backend_disk, disk_decision, fresh_selection, immediate_disk_check, incompatible_resume,
    insufficient_disk, prepared_destination, registered_preflight, registered_resume,
    resume_selection, unregistered_destination,
};
#[cfg(verus_keep_ghost)]
pub use allocation::{
    allocatable_head, allocation_can_switch, candidate_path, contributor_base_preflight,
    defer_backend_disk, disk_decision, fresh_selection, immediate_disk_check, incompatible_resume,
    insufficient_disk, prepared_destination, registered_preflight, registered_resume,
    resume_selection, unregistered_destination,
};

#[cfg(verus_keep_ghost)]
#[path = "publication.rs"]
mod publication;
#[cfg(not(verus_keep_ghost))]
pub use crate::publication::{
    checkpoint_change, finalization_allowed, finalize_checkpoint_allowed, retained_relation,
};
#[cfg(verus_keep_ghost)]
pub use publication::{
    checkpoint_change, finalization_allowed, finalize_checkpoint_allowed, retained_relation,
};

#[cfg(verus_keep_ghost)]
#[path = "host_service.rs"]
mod host_service;
#[cfg(not(verus_keep_ghost))]
pub use crate::host_service::{service_record_matches, service_update_allowed};
#[cfg(verus_keep_ghost)]
pub use host_service::{service_record_matches, service_update_allowed};

#[cfg(verus_keep_ghost)]
#[path = "host_cleanup.rs"]
mod host_cleanup;
#[cfg(not(verus_keep_ghost))]
pub use crate::host_cleanup::{
    clean_lanes_expired, host_name_batch_exit, host_notification_outcome, host_removal_allowed,
    host_round_outcome, host_status_stream, manifest_eligible, preview_lanes_expired,
};
#[cfg(verus_keep_ghost)]
pub use host_cleanup::{
    clean_lanes_expired, host_name_batch_exit, host_notification_outcome, host_removal_allowed,
    host_round_outcome, host_status_stream, manifest_eligible, preview_lanes_expired,
};

verus! {
/// Classify one Git index row against the commit whose checkout is being cleaned.
pub fn index_entry_changed(stage: &str, mode: &str, oid: &str, expected: Option<(&str, &str)>)
    -> (out: Result<bool, &'static str>)
    ensures
        if stage@ == "0"@ {
            match expected {
                Some((tree_mode, tree_oid)) => out == Ok::<bool, &str>(
                    mode@ != tree_mode@ || oid@ != tree_oid@),
                None => out == Ok::<bool, &str>(true),
            }
        } else if stage@ == "1"@ || stage@ == "2"@ || stage@ == "3"@ {
            out == Ok::<bool, &str>(true)
        } else {
            out.is_err() && out->Err_0@ == "invalid Git index stage"@
        },
{
    if stage == "0" {
        Ok(match expected {
            Some((tree_mode, tree_oid)) => mode != tree_mode
                || oid != tree_oid,
            None => true,
        })
    } else if stage == "1" || stage == "2"
        || stage == "3" {
        Ok(true)
    } else {
        Err("invalid Git index stage")
    }
}

pub fn reuse_cached_observation(cached_fresh: bool, matching_context: bool, current_fresh: bool)
    -> (reuse: bool)
    ensures reuse == (cached_fresh && matching_context && current_fresh),
{ cached_fresh && matching_context && current_fresh }

pub fn log_owner_can_report(exit: i32, stderr_empty: bool) -> (valid: bool)
    ensures valid <==> (stderr_empty && (exit == 0 || exit == 1)),
{
    stderr_empty && (exit == 0 || exit == 1)
}

pub fn accept_log_report<T>(exit: i32, report: Option<T>, has_errors: bool)
    -> (result: Result<Option<T>, ()>)
    ensures
        result.is_ok() <==> ((!has_errors && exit == 0)
            || (has_errors && report.is_some() && exit == 1)),
        result.is_ok() ==> result == Ok::<Option<T>, ()>(report),
{
    if (!has_errors && exit == 0) || (has_errors && report.is_some() && exit == 1) {
        Ok(report)
    } else {
        Err(())
    }
}


/// 普通消费交接不改变观察、导入、迁移或部署的现有资格边界。
pub fn ordinary_admission(operation: &str) -> (selected: bool)
    ensures selected <==> (operation@ == "use"@ || operation@ == "check"@
        || operation@ == "bootstrap"@),
{
    operation == "use" || operation == "check"
        || operation == "bootstrap"
}

/// Finish consumes a prior enrollment. Only owner deployment excludes other addresses.
pub enum EnrollmentAccess { Existing, Shared, Exclusive }

/// Only existing-only callers need a probe. A successful probe never
/// authorizes creating a replacement directory or publishing a new owner.
pub fn enrollment_initialization<F: FnOnce() -> Result<bool, String>>(
    access: &EnrollmentAccess, probe: F, missing: &str,
) -> (out: Result<bool, String>)
    requires matches!(access, EnrollmentAccess::Existing) ==> probe.requires(()),
    ensures
        out == Ok::<bool, String>(true) <==> !matches!(access, EnrollmentAccess::Existing),
        matches!(access, EnrollmentAccess::Existing) ==> match out {
            Ok(_) => probe.ensures((), Ok(true)),
            Err(error) => probe.ensures((), Err(error))
                || (probe.ensures((), Ok(false)) && error@ == missing@),
        },
{
    if !matches!(access, EnrollmentAccess::Existing) {
        return Ok(true);
    }
    if probe()? { Ok(false) } else { Err(missing.to_string()) }
}

pub fn enrollment_access(operation: &str) -> (access: EnrollmentAccess)
    ensures access == if operation@ == "finish"@ { EnrollmentAccess::Existing }
        else if operation@ == "deploy-owner"@ { EnrollmentAccess::Exclusive }
        else { EnrollmentAccess::Shared },
{
    if operation == "finish" { EnrollmentAccess::Existing }
    else if operation == "deploy-owner" { EnrollmentAccess::Exclusive }
    else { EnrollmentAccess::Shared }
}

/// An address left by failed admission has no checkout policy consumer.
pub fn enrolled_policy_required(entries: usize) -> (required: bool)
    ensures required <==> entries > 0,
{
    entries > 0
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
pub enum Disposition {
    Dispose,
    FinishDispose,
    Retain,
    EvidenceRetain,
}

pub fn select_artifact(disposition: &Disposition, release_reusable: bool,
    release_evidence: bool) -> (selected: bool)
    ensures selected <==> match *disposition {
        Disposition::Dispose => true,
        Disposition::FinishDispose => release_reusable,
        Disposition::Retain => false,
        Disposition::EvidenceRetain => release_evidence,
    },
{
    match disposition {
        Disposition::Dispose => true,
        Disposition::FinishDispose => release_reusable,
        Disposition::Retain => false,
        Disposition::EvidenceRetain => release_evidence,
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
pub enum CleanupStage {
    Pending,
    InProgress,
    WaitingForConsumers,
    Retained,
    Failed,
    CachesReleased,
    Disposed,
}


/// Never retire a checkout through the age policy of its own coordinator.
pub fn age_candidate(cache_only: bool, coordinator: bool) -> (eligible: bool)
    ensures eligible == (!cache_only && !coordinator),
{
    !cache_only && !coordinator
}

/// Only a linked, non-cache checkout can accumulate continuous idle time.
pub fn observe_idle_mode(cache_only: bool, coordinator: bool, continuous: bool, status: &str)
    -> (idle: bool)
    ensures idle == (!cache_only && !coordinator && continuous
        && (status@ == "active"@ || status@ == "terminal"@ || status@ == "retained"@)),
{
    age_candidate(cache_only, coordinator) && continuous
        && (status == "active" || status == "terminal" || status == "retained")
}

/// Git's lock file includes one final newline and must match the original token exactly.
pub fn original_idle_lock(lock: &[u8], token: &[u8]) -> (ours: bool)
    ensures ours == (lock@ == token@.push(10u8)),
{
    if lock.len() == 0 || lock.len() - 1 != token.len() || lock[lock.len() - 1] != 10u8 {
        return false;
    }
    let mut i = 0;
    while i < token.len()
        invariant
            lock.len() == token.len() + 1,
            lock@[token.len() as int] == 10u8,
            0 <= i <= token.len(),
            forall|j: int| 0 <= j < i ==> lock@[j] == token@[j],
        decreases token.len() - i,
    {
        if lock[i] != token[i] {
            assert(lock@[i as int] != token@.push(10u8)[i as int]);
            return false;
        }
        i += 1;
    }
    assert(lock@ =~= token@.push(10u8));
    true
}

pub open spec fn continues_observation(attached: bool, old: Option<&str>, head: &str,
    since: Option<u64>) -> bool {
    attached && since.is_some() && match old {
        Some(previous) => previous@ == head@,
        None => false,
    }
}

/// A changed registration or HEAD starts a new window. Even a successful
/// write only establishes a starting point, never eligibility for this pass.
pub fn idle_observation<S, E, R, C>(state: S, attached: bool, old: Option<&str>,
    head: &str, since: Option<u64>, restart: R, check: C)
    -> (out: Result<bool, E>)
    where R: FnOnce(S) -> Result<(), E>, C: FnOnce(S) -> Result<bool, E>,
    requires restart.requires((state,)), check.requires((state,)),
    ensures
        continues_observation(attached, old, head, since) ==> check.ensures((state,), out),
        !continues_observation(attached, old, head, since) ==> match out {
            Ok(eligible) => !eligible && restart.ensures((state,), Ok(())),
            Err(error) => restart.ensures((state,), Err(error)),
        },
{
    if attached && since.is_some() && matches!(old, Some(previous) if previous == head) {
        check(state)
    } else {
        restart(state)?;
        Ok(false)
    }
}

pub enum IdleAction<E> { Continue, BoundArtifacts, Preserve, Reset(E) }

pub fn after_idle<E>(observed: Result<bool, E>, prompt: bool) -> (action: IdleAction<E>)
    ensures action == match observed {
        Ok(true) => IdleAction::Continue,
        Ok(false) if prompt => IdleAction::BoundArtifacts,
        Ok(false) => IdleAction::Preserve,
        Err(error) => IdleAction::Reset(error),
    },
{
    match observed {
        Ok(true) => IdleAction::Continue,
        Ok(false) => if prompt { IdleAction::BoundArtifacts } else { IdleAction::Preserve },
        Err(error) => IdleAction::Reset(error),
    }
}

/// A settled pass still needs a live attachment check under the original lease.
pub fn settled_age_candidate(status: &str, cache_pending: Option<bool>,
    stage: Option<&CleanupStage>, missing_receipt: bool) -> (recheck: bool)
    ensures recheck == ((status@ == "active"@ || status@ == "retained"@)
        && cache_pending == Some(false) && !missing_receipt && match stage {
            Some(s) => *s == CleanupStage::CachesReleased || *s == CleanupStage::Retained,
            None => false,
        }),
{
    (status == "active" || status == "retained") && matches!(cache_pending, Some(false))
        && matches!(stage, Some(CleanupStage::CachesReleased | CleanupStage::Retained))
        && !missing_receipt
}

/// In kernel mode the lease must belong to this policy. An unowned legacy entry
/// can only be observed by the legacy policy.
pub fn enrollment_owner_error(kernel: bool, in_state_directory: Option<bool>)
    -> (error: Option<&'static str>)
    ensures error == match in_state_directory {
        None if kernel => Some("kernel enrollment ownership is missing; preserve legacy/unknown work"),
        Some(inside) if !kernel || !inside => Some("enrollment ownership policy mismatch"),
        _ => None,
    },
{
    match in_state_directory {
        None if kernel => Some("kernel enrollment ownership is missing; preserve legacy/unknown work"),
        Some(inside) if !kernel || !inside => Some("enrollment ownership policy mismatch"),
        _ => None,
    }
}

/// Matching HEAD alone cannot authorize the main cache of another clone.
pub fn same_main_checkout(same_root: bool, same_common: bool, observed: &str, expected: &str)
    -> (bound: bool)
    ensures bound == (same_root && same_common && observed@ == expected@),
{
    same_root && same_common && observed == expected
}

/// A policy adoption may change the registered set, never the uniqueness requirement.
pub fn valid_main_ownership(count: usize, unique: usize, adopted: bool, exact: bool)
    -> (valid: bool)
    ensures valid == (count == unique && (adopted || exact)),
{
    count == unique && (adopted || exact)
}

/// Reuse the coordinator's immutable registry only for the same commit and entry.
pub fn same_registry_snapshot(head: &str, source: &str, entry: &str, registered: &str)
    -> (reuse: bool)
    ensures reuse == (head@ == source@ && entry@ == registered@),
{
    head == source && entry == registered
}

pub fn release_generation(schema: Option<&str>, same_path: bool, same_attachment: bool,
    generation: Option<u64>) -> (out: Result<u64, &'static str>)
    ensures out == if !same_path || !same_attachment || (match schema {
        Some(s) => s@ != "chrono-main-cache-release/v1"@, None => true,
    }) {
        Err("main cache release does not bind this enrollment")
    } else {
        match generation {
            Some(n) => Ok(n),
            None => Err("main cache release generation missing"),
        }
    },
{
    if !matches!(schema, Some(s) if s == "chrono-main-cache-release/v1")
        || !same_path || !same_attachment {
        Err("main cache release does not bind this enrollment")
    } else {
        match generation {
            Some(n) => Ok(n),
            None => Err("main cache release generation missing"),
        }
    }
}

/// History belongs to a finished checkout after all local responsibilities leave.
pub fn terminal_history_ready(uses: usize, pending_report: bool, cache_only: bool,
    artifacts_only: bool, cache_pending: Option<bool>) -> (ready: bool)
    ensures ready == (uses == 0 && !pending_report && !cache_only && !artifacts_only
        && cache_pending == Some(false)),
{
    uses == 0 && !pending_report && !cache_only && !artifacts_only
        && matches!(cache_pending, Some(false))
}

/// Actual archive receipts can carry inline terminal facts or the older original.
pub fn terminal_history_handoff(inline: Option<bool>, receipt_matches: bool,
    original_matches: bool) -> (bound: bool)
    ensures bound == (match inline {
        Some(eq) => eq || receipt_matches,
        None => receipt_matches && original_matches,
    }),
{
    match inline {
        Some(eq) => eq || receipt_matches,
        None => receipt_matches && original_matches,
    }
}

/// The recorded progress and the producer's reported effect must both establish disposal.
pub fn terminal_history_result(handoff: bool, same_checkout: bool, same_head: bool,
    disposed_progress: bool, same_receipt: bool, status: &str, removal: &str) -> (verified: bool)
    ensures verified == (handoff && same_checkout && same_head && disposed_progress && same_receipt
        && cleanup_stage(false,status@,removal@) == CleanupStage::Disposed),
{
    handoff && same_checkout && same_head && disposed_progress && same_receipt
        && matches!(cleanup_result(false, status, removal), CleanupStage::Disposed)
}

/// A historical observation may retain a finished cache attempt from its owner.
pub fn historical_cache_attempt(historical: bool, pending: bool, completed: bool,
    attempt_generation: u64, owner_generation: u64) -> (eligible: bool)
    ensures eligible == (historical && !pending && completed && attempt_generation <= owner_generation),
{
    historical && !pending && completed && attempt_generation <= owner_generation
}

pub struct CacheHistoryBinding {
    pub receipt_matches: bool,
    pub result_checkout_matches: bool,
    pub result_generation_matches: bool,
    pub result_intent_matches: bool,
    pub intent_checkout_matches: bool,
    pub intent_attachment_matches: bool,
    pub intent_generation_matches: bool,
    pub owner_matches: bool,
}

/// Cache rotation consumes both the original result and the intent for its generation.
pub fn cache_history_result(binding: &CacheHistoryBinding, status: &str) -> (verified: bool)
    ensures verified == (status@ == "cleaned"@ && binding.receipt_matches
        && binding.result_checkout_matches && binding.result_generation_matches
        && binding.result_intent_matches && binding.intent_checkout_matches
        && binding.intent_attachment_matches && binding.intent_generation_matches && binding.owner_matches),
{
    status == "cleaned" && binding.receipt_matches && binding.result_checkout_matches
        && binding.result_generation_matches && binding.result_intent_matches
        && binding.intent_checkout_matches && binding.intent_attachment_matches
        && binding.intent_generation_matches && binding.owner_matches
}

pub open spec fn cleanup_stage(cache: bool, status: Seq<char>, removal: Seq<char>) -> CleanupStage {
    if status != "cleaned"@ { CleanupStage::Failed }
    else if cache { CleanupStage::CachesReleased }
    else if removal == "verified-absent"@ || removal == "already-absent"@ {
        CleanupStage::Disposed
    } else { CleanupStage::Retained }
}

pub fn cleanup_result(cache: bool, status: &str, removal: &str) -> (stage: CleanupStage)
    ensures stage == cleanup_stage(cache, status@, removal@),
{
    if status != "cleaned" { CleanupStage::Failed }
    else if cache { CleanupStage::CachesReleased }
    else if removal == "verified-absent" || removal == "already-absent" {
        CleanupStage::Disposed
    } else { CleanupStage::Retained }
}

pub struct CleanupOutcome {
    pub cache: bool,
    pub cleaned: bool,
    pub stage: CleanupStage,
}

pub open spec fn cleanup_field(value: Option<&str>) -> Seq<char> {
    match value { Some(text) => text@, None => ""@ }
}

/// 原 JSON 观察只投影字段；缓存资格、成功与终态优先级由同一证明根决定。
pub fn observed_cleanup_result(cache: bool, enrollment_status: &str,
    age_outcome: Option<&str>, status: Option<&str>, removal: Option<&str>)
    -> (out: CleanupOutcome)
    ensures out.cache == (cleanup_field(age_outcome) == "reusable-source-preserved"@
            || cleanup_field(age_outcome) == "no-disposable-output-retained-checkout"@
            || (cache && cleanup_field(age_outcome)
                != "expired-checkout-verified-absent-source-branches-retained"@)),
        out.cleaned == (cleanup_field(status) == "cleaned"@),
        out.stage == cleanup_stage(out.cache && enrollment_status@ != "terminal"@,
            cleanup_field(status), cleanup_field(removal)),
{
    let age = match age_outcome { Some(value) => value, None => "" };
    let cache_outcome = age == "reusable-source-preserved"
        || age == "no-disposable-output-retained-checkout"
        || (cache && age != "expired-checkout-verified-absent-source-branches-retained");
    let status = match status { Some(value) => value, None => "" };
    let removal = match removal { Some(value) => value, None => "" };
    let cleaned = status == "cleaned";
    let stage = cleanup_result(cache_outcome && enrollment_status != "terminal",
        status, removal);
    CleanupOutcome { cache: cache_outcome, cleaned, stage }
}

pub fn active_cache(status: &str, pending: bool) -> (active: bool)
    ensures active == (status@ == "active"@ && pending),
{
    status == "active" && pending
}

/// Only a terminal handoff bound to specific outputs can run before checkout expiry.
pub fn prompt_artifacts(status: &str, artifacts_only: bool, evidence: bool,
    bound: bool, exclusive: bool) -> (ready: bool)
    ensures ready == (status@ == "terminal"@ && artifacts_only && !evidence && bound && exclusive),
{
    status == "terminal" && artifacts_only && !evidence && bound && exclusive
}

pub fn select_cleanup(status: &str, cache_pending: bool, maintenance: bool, artifacts_only: bool) -> (selected: bool)
    ensures selected <==> (status@ == "terminal"@
        || (status@ == "active"@ && cache_pending)
        || (status@ == "retained"@ && maintenance && !artifacts_only)),
{
    status == "terminal"
        || active_cache(status, cache_pending)
        || (status == "retained" && maintenance && !artifacts_only)
}

/// Age admits a visited enrollment to the existing ownership and custody checks.
pub fn select_drain(status: &str, cache_pending: bool, maintenance: bool,
    artifacts_only: bool, age_due: bool) -> (selected: bool)
    ensures selected <==> (age_due || status@ == "terminal"@
        || (status@ == "active"@ && cache_pending)
        || (status@ == "retained"@ && maintenance && !artifacts_only)),
{
    age_due || select_cleanup(status, cache_pending, maintenance, artifacts_only)
}


pub enum DrainTarget { UnknownOwner, ExcludedPath, AcquireLease, Unowned }

/// An excluded checkout can only release an active pending cache in cache-only mode.
pub fn drain_target(kernel: bool, owned: bool, excluded: bool, active_cache: bool, cache_only: bool)
    -> (target: DrainTarget)
    ensures target == (if kernel && !owned { DrainTarget::UnknownOwner }
        else if excluded && !(active_cache && cache_only) { DrainTarget::ExcludedPath }
        else if owned { DrainTarget::AcquireLease } else { DrainTarget::Unowned }),
{
    if kernel && !owned { DrainTarget::UnknownOwner }
    else if excluded && !(active_cache && cache_only) { DrainTarget::ExcludedPath }
    else if owned { DrainTarget::AcquireLease }
    else { DrainTarget::Unowned }
}

pub enum DrainLease<L, E> { Held(L), Busy, Failed(E) }

/// Preserve the real capability or acquisition error from the kernel adapter.
pub fn drain_lease<L, E>(observation: Result<Option<L>, E>) -> (lease: DrainLease<L,E>)
    ensures lease == (match observation {
        Ok(Some(held)) => DrainLease::Held(held),
        Ok(None) => DrainLease::Busy,
        Err(error) => DrainLease::Failed(error),
    }),
{
    match observation {
        Ok(Some(held)) => DrainLease::Held(held),
        Ok(None) => DrainLease::Busy,
        Err(error) => DrainLease::Failed(error),
    }
}

pub fn drain_uses_released(remaining: usize) -> (released: bool)
    ensures released == (remaining == 0),
{
    remaining == 0
}

pub fn retain_evidence(disposal_authorized: bool, evidence_present: bool) -> (retain: bool)
    ensures retain <==> (!disposal_authorized && evidence_present),
{
    !disposal_authorized && evidence_present
}

pub fn accepts_enrollment_branch(kind: &str, registered: bool) -> (accepted: bool)
    ensures accepted <==> (kind@ == "import"@
        || (kind@ == "birth"@ && registered)),
{
    kind == "import" || (kind == "birth" && registered)
}

pub fn accepts_cleanup_branch(kind: &str, registered: bool) -> (accepted: bool)
    ensures accepted <==> (kind@ == "import"@ || registered),
{
    kind == "import" || registered
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum AdoptedPolicySource {
    ImportedOriginal,
    Current,
    RetainedTarget,
}

/// A legacy address observation preserves history. Only a producer that captured
/// the same terminal generation before removal can establish physical disposal.
#[derive(PartialEq, Eq, Debug)]
pub enum ExplicitRemovalBinding { Physical, Historical, Reject }

pub fn explicit_removal_binding(claims_binding: bool, terminal_matches: Option<bool>)
    -> (binding: ExplicitRemovalBinding)
    ensures
        (binding is Physical) == (claims_binding && terminal_matches == Some(true)),
        (binding is Historical) == (!claims_binding && terminal_matches.is_none()),
        (binding is Reject) == !(claims_binding && terminal_matches == Some(true)
            || !claims_binding && terminal_matches.is_none()),
{
    match (claims_binding, terminal_matches) {
        (true, Some(true)) => ExplicitRemovalBinding::Physical,
        (false, None) => ExplicitRemovalBinding::Historical,
        _ => ExplicitRemovalBinding::Reject,
    }
}

pub struct AutomaticCleanupReceipt {
    pub schema_matches: bool,
    pub cleanup_operation: bool,
    pub automatic: bool,
    pub host_matches: bool,
    pub config_matches: bool,
    pub attempt_matches: bool,
    pub token_matches: bool,
}

/// The report owner, invocation and policy all identify the same automatic cleanup.
pub fn automatic_receipt_matches(r: &AutomaticCleanupReceipt) -> (matches: bool)
    ensures matches == (r.schema_matches && r.cleanup_operation && r.automatic && r.host_matches
        && r.config_matches && r.attempt_matches && r.token_matches),
{
    r.schema_matches && r.cleanup_operation && r.automatic && r.host_matches
        && r.config_matches && r.attempt_matches && r.token_matches
}

pub fn published_cleanup_receipt(r: &AutomaticCleanupReceipt, status: &str,
    inline: Option<bool>, original_receipt: bool) -> (matches: bool)
    ensures matches == (r.schema_matches && r.cleanup_operation && r.automatic && r.host_matches
        && r.config_matches && r.attempt_matches && r.token_matches
        && (status@ == "cleaned"@ || status@ == "failed"@)
        && (match inline { Some(equal) => equal, None => original_receipt })),
{
    automatic_receipt_matches(r) && (status == "cleaned" || status == "failed")
        && (match inline { Some(equal) => equal, None => original_receipt })
}

pub fn artifacts_only_terminal(status: &str, artifacts_only: bool, disposing_evidence: bool) -> (applies: bool)
    ensures applies == (status@ == "disposed"@ && artifacts_only && !disposing_evidence),
{
    status == "disposed" && artifacts_only && !disposing_evidence
}

pub fn preserved_cleanup_consumed_terminal(r: &AutomaticCleanupReceipt, released_and_sealed: bool,
    checkout_matches: bool, head_matches: bool, status: &str, removal: &str,
    same_receipt: bool, same_input: bool) -> (consumed: bool)
    ensures consumed == (r.schema_matches && r.cleanup_operation && r.automatic && r.host_matches
        && r.config_matches && r.attempt_matches && r.token_matches && released_and_sealed
        && checkout_matches && head_matches && status@ == "cleaned"@ && removal@ == "preserved"@
        && same_receipt && same_input),
{
    automatic_receipt_matches(r) && released_and_sealed && checkout_matches && head_matches
        && status == "cleaned" && removal == "preserved" && same_receipt && same_input
}

pub struct CleanupBinding<'a> {
    pub token: &'a str,
    pub report_path: &'a str,
    pub checkout: &'a str,
    pub branch: &'a str,
    pub head: &'a str,
    pub registry_digest: &'a str,
}

/// Match a published interrupted cleanup to the current terminal enrollment.
pub fn binds_interrupted_cleanup(operation: &str, original: &CleanupBinding, expected: &CleanupBinding)
    -> (bound: bool)
    ensures bound <==> (operation@ == "cleanup"@
        && original.token@ == expected.token@
        && original.report_path@ == expected.report_path@
        && original.checkout@ == expected.checkout@
        && original.branch@ == expected.branch@
        && original.head@ == expected.head@
        && original.registry_digest@ == expected.registry_digest@),
{
    operation == "cleanup"
        && original.token == expected.token
        && original.report_path == expected.report_path
        && original.checkout == expected.checkout
        && original.branch == expected.branch
        && original.head == expected.head
        && original.registry_digest == expected.registry_digest
}

pub struct ManagedUseBinding<'a> {
    pub schema: &'a str,
    pub checkout: &'a str,
    pub operation: &'a str,
    pub report_path: &'a str,
    pub process_path: &'a str,
    pub joined: bool,
}

pub fn binds_use_intent(intent: &ManagedUseBinding, result: &ManagedUseBinding,
    report_path: &str, process_path: &str) -> (bound: bool)
    ensures bound <==> (intent.schema@ == "chrono-worktree-managed-use-intent/v2"@
        && result.schema@ == "chrono-worktree-managed-use-result/v1"@
        && !intent.joined && result.joined
        && intent.checkout@ != ""@ && intent.checkout@ == result.checkout@
        && intent.operation@ != ""@ && intent.operation@ == result.operation@
        && intent.report_path@ == report_path@ && result.report_path@ == report_path@
        && intent.process_path@ == process_path@ && result.process_path@ == process_path@),
{
    intent.schema == "chrono-worktree-managed-use-intent/v2"
        && result.schema == "chrono-worktree-managed-use-result/v1"
        && !intent.joined && result.joined
        && intent.checkout != "" && intent.checkout == result.checkout
        && intent.operation != "" && intent.operation == result.operation
        && intent.report_path == report_path
        && result.report_path == report_path
        && intent.process_path == process_path
        && result.process_path == process_path
}

pub fn needs_enrollment_report(cache_only: bool, pending_use: bool, pending_handoff: bool) -> (needed: bool)
    ensures needed == (!cache_only || pending_use || pending_handoff),
{
    !cache_only || pending_use || pending_handoff
}

pub fn imported_policy_required(kind: &str, migrated: bool) -> (required: bool)
    ensures required <==> (kind@ == "import"@ && !migrated),
{
    kind == "import" && !migrated
}

pub fn restore_present_import(imported: bool, maintenance: bool,
    managed_originals: bool) -> (restore: bool)
    ensures restore <==> (imported && maintenance && managed_originals),
{
    imported && maintenance && managed_originals
}

pub fn adopted_policy_source(kind: &str, migrated: bool, head: &str, current_head: &str,
    digest: &str, current_digest: &str) -> (source: AdoptedPolicySource)
    ensures
        (source == AdoptedPolicySource::ImportedOriginal) <==>
            (kind@ == "import"@ && !migrated),
        (source == AdoptedPolicySource::Current) <==>
            (!(kind@ == "import"@ && !migrated)
                && head@ == current_head@ && digest@ == current_digest@),
        (source == AdoptedPolicySource::RetainedTarget) <==>
            (!(kind@ == "import"@ && !migrated)
                && (head@ != current_head@ || digest@ != current_digest@)),
{
    if imported_policy_required(kind, migrated) { AdoptedPolicySource::ImportedOriginal }
    else if head == current_head && digest == current_digest {
        AdoptedPolicySource::Current
    } else { AdoptedPolicySource::RetainedTarget }
}






}
