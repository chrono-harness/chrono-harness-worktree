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
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::check_inputs::local_pair::{capture as capture_local, output_arguments};
#[cfg(not(verus_keep_ghost))]
pub use crate::check_inputs::local_pair::{
    capture_arguments, endpoint_matches, full_local_baseline, input_capture_scope,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::prepared::Scope as CaptureScope;
#[cfg(verus_keep_ghost)]
pub use local_pair::{
    capture_arguments, endpoint_matches, full_local_baseline, input_capture_scope,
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
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::verified_attention::agent_pending as recorded_identity;
#[cfg(verus_keep_ghost)]
#[path = "agent_pending.rs"]
#[rustfmt::skip]
pub mod recorded_identity;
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
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::ownership_recovery::{
    recovery_admission, recovery_publication_member, remounted_identity,
};
#[cfg(not(verus_keep_ghost))]
use crate::rebind;
#[cfg(not(verus_keep_ghost))]
use crate::{ownership, prepared, process_fds, registration, removal, retention_session};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::ownership_recovery::{
    recovery_admission, recovery_publication_member, remounted_identity,
};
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
pub use crate::remote::{Cleanup as RemoteCleanup, RemoteCheck, RemoteSelection};
#[cfg(verus_keep_ghost)]
pub use remote::{Advertised, already_absent, record_ref, retained_branch, single_endpoint};

#[cfg(verus_keep_ghost)]
#[path = "maintenance_signal.rs"]
pub(crate) mod maintenance_signal;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::maintenance_signal::{
    RequestContext, adoption, context_owner, deliver_hint, in_round, round_depth, signal_policy,
    wake_notice, wake_socket,
};

#[cfg(verus_keep_ghost)]
#[path = "maintenance.rs"]
pub(crate) mod maintenance_verification;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::maintenance::{
    Cleanup as LocalCleanup, CleanupStep, Retention, artifacts as check_artifacts,
    checkout_effects, cleanup_preflight, cleanup_reference, cleanup_steps, delete_matching_ref,
    detached_cleanup, discard_directory, explicit_binding, fetch_absence, guarded_unlock,
    joined_effect, maintenance_artifacts, maintenance_option, maintenance_status, reach_commit,
    receipt_digest, recovery_index, registration_conflict, report_field, resume_publication,
    retention_count, retention_proof, stable_inputs, start_context, target_present,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::maintenance::{removed_checkout, retained_reference_ancestor_required};
#[cfg(verus_keep_ghost)]
pub(crate) use maintenance_verification::recovery_inventory_matches;
#[cfg(verus_keep_ghost)]
pub use maintenance_verification::{removed_checkout, retained_reference_ancestor_required};

#[cfg(verus_keep_ghost)]
#[path = "check_inputs.rs"]
pub(crate) mod check_inputs;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::check_inputs::{
    FullPolicy, bind_report, observe_input_directory, prepared_originals, publish, publish_origin,
    publish_resumed_origin, request_bytes, verify_input_identity,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::check_inputs::{
    accepts_input_entry, dedicated_input_path, full_paths_distinct, unchanged_input,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::prepared::participation;
#[cfg(verus_keep_ghost)]
pub use check_inputs::usable_input_component;
#[cfg(verus_keep_ghost)]
pub use check_inputs::{
    accepts_input_entry, dedicated_input_path, full_paths_distinct, unchanged_input,
};

#[cfg(verus_keep_ghost)]
#[path = "start.rs"]
pub(crate) mod start_verification;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::allocation::{
    AllocationPolicy, Rejection, acquire_pair, allocation_source, candidate_at,
    complete_preparation, contributor_command, create_directory, disk_capacity, disk_pair,
    fresh_route, head_timestamp, initialization_status, initialized, lease_result, new_space,
    notify_refusal, owned_resume, pending_retry, pool_busy, pool_entry, preparation_result,
    prepare_step, prepared_identity, record_disk, record_disk_for_target, rejection,
    release_reservation, request_mode, switch_checkout, vacant_target, valid_stale_key,
    validate_preparation,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::host_config::read_policy;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::ownership::{DirectoryLease, KernelAttempts, Lease};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::recovery::{
    ExpectedResult, bind_report_inputs, observe_rebind_result, observe_result, retained_bytes,
    retained_input, state_bytes, state_bytes_for_consumer, verify_inputs,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::retention::{
    Inventory as RetentionInventory, publication_read_scope, publish_owned_original,
    published_output_scope, reference_report,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub const READ_SCOPE: fn(&std::path::Path) -> Result<crate::retention::ReadScope, String> =
    crate::retention::read_scope;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub const BIND_REPORT_INPUTS_FOR_CONSUMER: fn(
    &std::path::Path,
    &serde_json::Value,
    Option<&str>,
) -> Result<(), String> = crate::recovery::bind_report_inputs_for_consumer;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub const SETTLE_REPORT: fn(&std::path::Path, &serde_json::Value) -> Result<(), String> =
    crate::recovery::settle_report;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub const RELEASE_MANAGED_PROCESS_ORIGINAL: fn(
    &std::path::Path,
    &serde_json::Value,
) -> Result<(), String> = crate::recovery::release_managed_process_original;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::start::{
    GitRead, admit_gitlink, cached_input, check_identity_fields, check_untracked, checkout_lock,
    git_environment, live_checkout, module_source, parse_inventory, paths as git_paths,
    pending_paths, process_record, registry_order, select_blob, transport_receipt,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::start::{
    after_intent, check_input_cleanliness, cleanliness, prepare_report, publication_result,
    registered_policy, registered_policy_inputs, registrations, with_report, write_report,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::start::{detached_checkout_matches, select_report_input_scope};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::{
    removal::{Guard as RemovalGuard, GuardWrites},
    retention_session::Session as RetentionSession,
};
#[cfg(verus_keep_ghost)]
pub use start_verification::{detached_checkout_matches, select_report_input_scope};

#[cfg(verus_keep_ghost)]
#[path = "automatic.rs"]
// The ordinary automatic module owns formatting of its runtime child modules.
// This proof-only alias has a different module directory and must not traverse them.
#[rustfmt::skip]
mod automatic_verification;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::NativeAttempts;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::{
    Attempt as CleanupAttempt, DrainAction, Entry as LifecycleEntry, Ledger as LifecycleLedger,
    LifecycleOriginals, ManagedProcessOriginals, ManagedRequest, Manager, Policy, PolicyInputs,
    Receipt, RemovalAction, action_command, adopted_original, adoption_matches, anchor_files,
    attachment, attention_reminder, bind_process, bootstrap_allowed, bootstrap_command,
    canonical_command, complete_status, drain_action, exceeds_history, expiry_check,
    explicit_generation, finish_process, gate_retry, generation_valid, inventory_entry,
    live_policy, main_admission, managed_command, managed_entry, managed_request,
    mark_explicit_disposed, namespace_write, open_records, owner_binding, parse_policy,
    pending_action, persist_record, policy_format, policy_namespace, probe_evidence,
    process_stream, protect_adoption, record_disposal, registered_action, registered_operation,
    reminder, removal_action, removal_trace, replace_prepared, row_status, scope_allowed,
    selected_owner, settle_adoption, status_pass, validate_stage, verify_explicit_git_removal,
    write_json,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::child_io::{capture, exit_observation, poll_observation, release_on_drop};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::{
    registration::{Client as RegistrationClient, Registrations},
    start::{CheckoutIdentity, Runner},
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use libc::{ECHILD, WNOHANG, waitpid};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use miniz_oxide::inflate::decompress_to_vec_zlib_with_limit;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub const RUN_PROCESS: fn(
    &std::path::Path,
    &crate::process::CommandSpec,
    &[u8],
) -> Result<crate::process::ProcessResult, String> = crate::process::run_process;
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::{
    MissingCacheObservation, absence_probe_required, absent_attachment_conflict, admission_handoff,
    known_absent_enrollment, missing_cache_observation, publish_enrollment_record,
    retain_cleanup_attempt, unfinished_cleanup_publication,
};
#[cfg(verus_keep_ghost)]
pub(crate) use automatic_verification::{
    GitProcess, ManagedRequest, ManagedUseOutcome, ProcessOutcome, RemovalArguments,
    attach_completion, authorize_completion, binds_completed_use, check_arguments,
    complete_managed_use, finish_error, git_invocation, incomplete_removal, managed_command,
    managed_entry, managed_request, managed_use_outcome, may_start_managed_use,
    participating_check, process_outcome, recorded_tool, removal_step, removal_trace,
    selected_inputs,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::{
    MissingCacheObservation, absence_probe_required, absent_attachment_conflict, admission_handoff,
    known_absent_enrollment, missing_cache_observation, publish_enrollment_record,
    retain_cleanup_attempt, unfinished_cleanup_publication,
};

#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::age::{
    AgeAction, AgePolicy, AgeRows, SourceCommit, activity, activity_after_writes,
    activity_timestamp, age_action, age_decision, age_lock_matches, blob_output, branch_lookup,
    cache_generation, cache_targets, checkout_change_nanos, clear_observation, confirm_settled,
    created_commit, direct_commit, git_activity, held_cache_roots, idle_cache_plan, idle_policy,
    no_age_effect, preserve_or_settle, recheck_idle, require_reuse_age, retained_history,
    retained_identity, retirement_check, retirement_identity, same_open_file, source_commit,
    store_snapshot, verify_snapshot,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::age::{
    admits_age_policy, age_preservation_required, age_window_passed, cache_selection_ready,
    cache_subset, idle_due, known_cache_effect, needs_cache_recovery, reusable_release,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::age::{
    admits_age_policy, age_preservation_required, age_window_passed, cache_selection_ready,
    cache_subset, idle_due, known_cache_effect, needs_cache_recovery, reusable_release,
};

#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::cache_adoption::{
    advance_owner, already_managed, cache_receipt, cache_release, custody_delta,
    disposable_selection, extend_custody, protected_history, publish_adoption, qualified_adoption,
    recheck_custody,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::cache_adoption::{
    current_main_custody, custody_declaration, custody_generation, custody_paths, main_cache_target,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::migration::{
    MigrationFailure, binding_source, changed_policy, checkout_change, current_binding,
    historical_source, migration_blob, migration_branch, migration_enrollment, migration_receipt,
    migration_source, policy_admission, policy_snapshots, protect_migration, recheck_policy,
    settle_migration, transfer_birth,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::cache_adoption::{
    current_main_custody, custody_declaration, custody_generation, custody_paths, main_cache_target,
};

#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::inventory::append_action_index;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::inventory::{
    Report as InventoryReport, declaration_measurement, elapsed_millis, inventory_pass,
    inventory_receipt, inventory_status, observe_root, partial_rows, persist_inventory,
    publish_inventory, record_once, snapshot_index, status_available, timed_measurement, timestamp,
    unknown_policy, worktree_measurement,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::migration::{
    adopted_policy_binding_error, checkout_migration_ready, policy_migration_decision,
    policy_state_conflict, policy_state_present, store_current_policy,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::operation_scopes::{
    Resource, Scope as CommandScope, checkout_component, cleanup as cleanup_scopes, cleanup_claims,
    decode_claim, enter as enter_scope, implicit_claim, publish_claim, recover_staging,
    release_claim, resolve_claim, resource_kind, scope_required, sweep_claim,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::scope::{
    Admission, Owner as ScopeOwner, Scan as ScopeScan, absent_address, account_entry,
    address_admission, audited_round, baseline_result, bounded_input, checked_subtree,
    enter_directory, file_charge, final_scan, observed_identity, owner_observation, owner_rounds,
    pinned_scope, pointer_step, registered_link, registration_target, report_original,
    run_admitted, same_owner, scope_status, slot_result,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::scope::{authorized_owner, owner_completed};
#[cfg(not(verus_keep_ghost))]
#[cfg(feature = "producer-birth-test")]
#[doc(hidden)]
pub use crate::automatic::service::{
    Hint, QueueIo, checked_scratch, cleanup_disposition, drain_address, drain_enrollments, handoff,
    host_maintenance, inherited_socket, launch_descriptors, linked_access, linked_observation,
    linked_probe, linked_result, linked_scratch_lease, linked_slot_lease, linked_sweep,
    locked_cleanup, maintain, peek_result, physical_retention, producer_receipt, queued_service,
    read_socket, retry_attachment, round_configuration, round_executor, run_linked_scratch,
    scoped_round, secure_socket, service_binding, service_options, service_queue, socket_failure,
    terminal_binding, wake_result,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::service::{
    maintenance_exclusions, maintenance_has_events, maintenance_retention_phase, next_enrollment,
    validate_activation_sequence,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::inventory::append_action_index;
#[cfg(verus_keep_ghost)]
pub use automatic_verification::inventory::companion_gaps;
#[cfg(verus_keep_ghost)]
pub use automatic_verification::migration::{
    adopted_policy_binding_error, checkout_migration_ready, policy_migration_decision,
    policy_state_conflict, policy_state_present, store_current_policy,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::scope::{authorized_owner, history_address, owner_completed};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::scope::{
    companion_mode, managed_owner, managed_scope, stable_companion, unowned_attachment,
};
#[cfg(verus_keep_ghost)]
pub use automatic_verification::service::{
    history_custody, history_generation, history_handoff, history_obligations, history_recheck,
    history_record, history_use, maintenance_exclusions, maintenance_has_events,
    maintenance_retention_phase, next_enrollment, prepare_history, validate_activation_sequence,
};
#[cfg(verus_keep_ghost)]
pub(crate) use automatic_verification::service::{
    maintenance_complete, retention_receipt, standalone_expiry_ready,
};

#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::artifact_disposal::{
    DisposalAdmission, ObservedFile, Usage, add_measure, admit_disposal, allocation_bytes, dispose,
    dispose_entry, dispose_recorded, identity as disposal_identity, measure_leaf, measure_node,
    observed_artifact_footprint, observed_metadata, paths as disposal_paths, protect_source,
    publish_entry, recheck_effect, registered as registered_artifacts, remove_generation,
    source_safe, verified_removal,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::producer::rolling::{
    Policy as RollingPolicy, allocation_report, allow_missing, before_unlink, disposal_intent,
    finish_retirement, idle_member, idle_seconds, physical_allocation, physical_expiry,
    publish_retired, publish_terminal, reached_deadline, retirement_ready, rolling_deadline,
    stage_retirement, staged_binding, staged_rights, terminal_once, trash_entry, trash_owner,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::producer::rolling::{
    clamp_rolling_deadline, rolling_disposal, rolling_keep, temporary_idle,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::producer::{
    DirectoryAttempts, DirectoryGate, DrainRoute, GateEvent, OwnerBinding, ProducerPolicy,
    Reference as ProducerReference, Releases, SnapshotAdmission, Store as ProducerStore,
    accept_attempt, accept_owned, acquire_directory, activate_partition, admit_birth,
    admit_snapshot, bind_coordinator, body_exclusion, capture_stdin, capture_streams,
    commit_reference, consumer_publication, drain_reads_current, drain_records, drain_result,
    drain_route, drop_binding, exact_registration, generated_directory, generated_identity,
    join_capture, legacy_member, load_if_held, metadata_gate, namespace_birth, object_address,
    object_exclusion, open_identity, ordinary_released, outputs_absent, owner_unchanged,
    partition_entry, partition_source, partition_write, physical_record, producer_intent,
    producer_ownership, published_bytes, recover_before_open, reference_signal, reference_state,
    registered_namespace, retain_receipt, retained_directory, save_object, sealed_publication,
    snapshot_matches, source_identity, stable_allocation, store_resolution, temporary_outputs,
    unique_operation,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::producer::{
    ProducerDeclarations, ProducerLookupError, ProducerNamespaceMember, find_producer_declaration,
    producer_namespace_member, producer_namespace_retired, take_resolved_store,
    visit_producer_stores,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::standalone_expiry::{
    directory_effect, name_token, protect_dependencies, related_file, report_member, restore_shared,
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
#[cfg(verus_keep_ghost)]
pub(crate) use automatic_verification::producer::{
    ProducerPolicy, declares, declares_operation, load_if_held, metadata_gate, operation_names,
    operation_producer,
};

#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::automatic::retirement::{
    DirectoryRows, Entries, address_vacant, checked_member, child_batch, finish_address,
    member_effect, member_read, note as retirement_note, registered_address, remove_capability,
    resume_candidate, resume_locked, retire_members, retired_pass, retired_suffix,
    retirement_admission, retirement_candidate, retirement_owner, retirement_snapshot,
    save_retirement, stable_retirement, walk_directory,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::automatic::retirement::{expired_original, retire_cache_history, retire_history};
#[cfg(not(verus_keep_ghost))]
pub use crate::recovery::{
    ImportedPolicyReceipt, RecoveryResult, imported_policy_receipt_valid,
    imported_policy_source_commit, recovery_result,
};
#[cfg(verus_keep_ghost)]
pub(crate) use automatic_verification::retirement::retired_creator;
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
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::{fetch_recovery::publish as publish_fetch_intent, publication::bootstrap_capture};
#[cfg(verus_keep_ghost)]
pub use publication::{
    checkpoint_change, finalization_allowed, finalize_checkpoint_allowed, retained_relation,
};

#[cfg(verus_keep_ghost)]
#[path = "host_service.rs"]
mod host_service;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::document::{
    bound_file, checked_component, copy_hashed, decode, digest, file_identity, no_symlink_parents,
    path_segment, physical_path, relative_input,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::evidence_retirement::{signature as evidence_signature, unlink_alias};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::host_cleanup::{
    Decision, RemovalIntent, Selection, age_retention, allocation_queue, bare_directories,
    bare_fields, blob_count, check_retained, cleanup_modes, cleanup_policy, cleanup_request,
    complete_round, confirm_removal, consume_request, custody_identity, event_candidate,
    event_identity, event_name, event_pass, explicit_item, finish_events, guarded_disposal,
    host_argument, ignored_mode, intent_directories, intent_matches, lane_action, lane_dispatch,
    lane_request, legacy_delete, legacy_due, legacy_request, maintenance_output, manifest_dispatch,
    manifest_input, manifest_root, metadata_copy, move_residue, name_batch, name_outcome,
    now_seconds, observation_limit, open_queue, persist_intent, physical_directory,
    prepare_retained, preserve_history, preserve_residue, preview_admin, preview_item,
    preview_or_store, receipt_error, recorded_removal, recovery_path, registered_entry,
    removal_age, removal_confirmed, remove_entry, repair_pointer, request_id, round_items,
    saved_ancestry, settle_requests, source_status, stored_tree, submit_request, tree_insert,
    unchanged_source, unfinished, unregister_checkout, verify_ignored_ref,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::host_service::enroll;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::host_service::{
    bootout_result, manage_service, manager_call, queue_trigger, remove_units, retire_service,
    service_arguments, service_output, service_platform, service_process, service_state,
    stop as stop_manager, systemd_units, trigger_args, unlink_result,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::host_service::{service_record_matches, service_update_allowed};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::rebind::new_path;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::rebind_inputs::snapshot;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::rebind_resume::resume_attempt;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::rebind_steps::{
    RetainedDirectory, digest as rebind_digest, entries, pointer as rebind_pointer,
    text as rebind_text,
};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use crate::rebind_steps::{
    Update, apply_update, attachment_check as rebind_attachment_check, confirm_attachment,
    retire_donor,
};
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
/// Ghost history records calls. Only a run of consecutive retries must be
/// finite for termination. The native adapter imposes no retry limit.
pub trait AttemptSource<A,T> {
    spec fn history(&self) -> Seq<(A,T)>;
    spec fn remaining(&self) -> nat;
    spec fn retry(reply:T) -> bool;
    fn attempt(&mut self, arg:A) -> (reply:T)
        ensures final(self).history()==old(self).history().push((arg,reply)),
            Self::retry(reply) ==> final(self).remaining()<old(self).remaining();
}

/// None requests another observation. Stop exactly at the first Some.
pub fn first_reply<T,I:AttemptSource<(),Option<T>>>(io:&mut I) -> (out:T)
    requires I::retry(None),
    ensures
        final(io).history().take(old(io).history().len() as int)==old(io).history(),
        final(io).history().len()>old(io).history().len(),
        final(io).history().last().1==Some(out),
        forall|i:int| old(io).history().len()<=i<final(io).history().len()-1 ==>
            (#[trigger] final(io).history()[i]).1.is_none(),
{
    let ghost start=io.history().len() as int;
    assert(io.history().take(start) =~= io.history());
    loop
        invariant
            I::retry(None), start==old(io).history().len(), start<=io.history().len(),
            io.history().take(start)==old(io).history(),
            forall|i:int| start<=i<io.history().len() ==> (#[trigger] io.history()[i]).1.is_none(),
        decreases io.remaining(),
    {
        let ghost prior=io.history();
        let reply=io.attempt(());
        assert(io.history().take(start) =~= prior.take(start));
        assert(io.history().last().1==reply);
        if let Some(value)=reply { return value; }
    }
}

/// Consume a fallible stream without reading past the first error. At EOF
/// return the last successful observation, or None for an empty directory.
pub fn observe_entries<T,E,I:AttemptSource<(),Option<Result<T,E>>>>(io:&mut I)
    -> (out:Result<Option<T>,E>)
    requires forall|v:T| I::retry(Some(Ok(v))),
    ensures ({
        let start = old(io).history().len() as int;
        let h = final(io).history();
        &&& h.take(start) == old(io).history()
        &&& start < h.len()
        &&& forall|i:int| start <= i < h.len()-1 ==>
            (#[trigger] h[i]).1.is_some() && h[i].1.unwrap().is_ok()
        &&& match out {
            Err(e) => h.last().1 == Some(Err(e)),
            Ok(last) => h.last().1.is_none() && match last {
                None => h.len() == start + 1,
                Some(v) => h.len() > start + 1 && h[h.len()-2].1 == Some(Ok(v)),
            },
        }
    }),
{
    let ghost start=io.history().len() as int;
    assert(io.history().take(start) =~= io.history());
    let mut observed = None;
    loop
        invariant
            forall|v:T| I::retry(Some(Ok(v))),
            start == old(io).history().len(), start <= io.history().len(),
            io.history().take(start) == old(io).history(),
            forall|i:int| start <= i < io.history().len() ==>
                (#[trigger] io.history()[i]).1.is_some() && io.history()[i].1.unwrap().is_ok(),
            match observed {
                None => io.history().len() == start,
                Some(v) => io.history().len() > start && io.history().last().1 == Some(Ok(v)),
            },
        decreases io.remaining(),
    {
        let ghost prior=io.history();
        let item=io.attempt(());
        assert(io.history().take(start) =~= prior.take(start));
        assert(io.history().last().1==item);
        match item {
            None => return Ok(observed),
            Some(Err(e)) => return Err(e),
            Some(Ok(value)) => observed = Some(value),
        }
    }
}

pub(crate) fn write_progress<E>(remaining: usize, result: Result<usize,E>, interrupted: bool, stalled: E)
    -> (out: Result<usize,E>)
    ensures out == match result {
        Err(e) => if interrupted { Ok(0usize) } else { Err(e) },
        Ok(n) => if n == 0 || n > remaining { Err(stalled) } else { Ok(n) },
    },
{
    match result {
        Err(_) if interrupted => Ok(0),
        Err(e) => Err(e),
        Ok(n) if n == 0 || n > remaining => Err(stalled),
        Ok(n) => Ok(n),
    }
}

/// An invalid trace has no result. Successful writes advance exactly by the
/// count observed at the current offset. No call may follow a terminal event.
pub open spec fn write_trace<E>(h:Seq<(usize,(Result<usize,E>,bool))>, start:int, len:usize)
    -> Option<Result<usize,Option<E>>>
    decreases h.len(),
{
    if h.len()==0 || h.len()<=start { Some(Ok(0usize)) }
    else {
        match write_trace(h.drop_last(),start,len) {
            Some(Ok(at)) if at<len && h.last().0==at => Some(match h.last().1 {
                (Err(e),intr)=>if intr { Ok(at) } else { Err(Some(e)) },
                (Ok(n),_)=>if n==0 || at+n>len { Err(None) } else { Ok((at+n) as usize) },
            }),
            _=>None,
        }
    }
}

pub fn write_complete<E,I:AttemptSource<usize,(Result<usize,E>,bool)>>(len:usize, io:&mut I)
    -> (out:Result<(),Option<E>>)
    requires forall|e:E| I::retry((Err(e),true)),
    ensures final(io).history().take(old(io).history().len() as int)==old(io).history(),
        write_trace(final(io).history(),old(io).history().len() as int,len)==
            Some(match out { Ok(())=>Ok(len), Err(e)=>Err(e) }),
{
    let ghost start=io.history().len() as int;
    assert(io.history().take(start) =~= io.history());
    let mut at=0usize;
    while at<len
        invariant at<=len, start==old(io).history().len(), start<=io.history().len(),
            forall|e:E| I::retry((Err(e),true)),
            io.history().take(start)==old(io).history(),
            write_trace(io.history(),start,len)==Some(Ok(at)),
        decreases len-at, io.remaining(),
    {
        let ghost prior=io.history();
        let (result,interrupted)=io.attempt(at);
        assert(io.history().drop_last() =~= prior);
        assert(io.history().take(start) =~= prior.take(start));
        assert(io.history().last()==(at,(result,interrupted)));
        let observed=match result { Ok(n)=>Ok(n),Err(e)=>Err(Some(e)) };
        at+=write_progress(len-at,observed,interrupted,None)?;
    }
    Ok(())
}

/// The JSON writer, newline and flush share one sink. Only a complete frame
/// reaches flush, and no later operation can replace an earlier error.
pub(crate) fn diagnostic_frame<S,E,N,F>(encoded:Result<S,E>, newline:N, flush:F)
    -> (out:Result<(),E>)
    where N:FnOnce(S)->Result<S,E>, F:FnOnce(S)->Result<(),E>,
    requires forall|s:S| newline.requires((s,)) && flush.requires((s,)),
    ensures match encoded {
        Err(e) => out == Err::<(),E>(e),
        Ok(s) => (out.is_err() && newline.ensures((s,),Err(out->Err_0))) ||
            exists|next:S| #[trigger] newline.ensures((s,),Ok(next)) && flush.ensures((next,),out),
    },
{
    let writer = newline(encoded?)?;
    flush(writer)
}

/// The child may need EOF to exit. Consume the pipe before handing off to wait.
#[doc(hidden)]
pub fn close_diagnostic<W,C,T,F:FnOnce(C)->T>(writer:&mut Option<W>, child:C, wait:F)
    -> (out:T)
    requires wait.requires((child,)),
    ensures final(writer).is_none(), wait.ensures((child,),out),
{
    writer.take();
    wait(child)
}

pub enum TerminalOriginal { Absent, Completion, Unknown }

pub(crate) fn terminal_original(schema: Option<&str>) -> (kind: TerminalOriginal)
    ensures
        (kind is Absent) == facts::names(schema, "chrono-worktree-absent-adoption-receipt/v1"@),
        (kind is Completion) == facts::names(schema, "chrono-worktree-terminal/v1"@),
        (kind is Unknown) == (!facts::names(schema, "chrono-worktree-absent-adoption-receipt/v1"@)
            && !facts::names(schema, "chrono-worktree-terminal/v1"@)),
{
    if facts::identity_text(schema, "chrono-worktree-absent-adoption-receipt/v1") {
        TerminalOriginal::Absent
    } else if facts::identity_text(schema, "chrono-worktree-terminal/v1") {
        TerminalOriginal::Completion
    } else { TerminalOriginal::Unknown }
}

/// An absence observation can retain history but never authorizes a new handoff.
pub(crate) fn absence_original(status: &str, receipt: bool, binding: bool, original_head: Option<&str>,
    head: &str, retained: &str, disposal: bool, artifacts: bool,
    observation: Option<&str>, outcomes: Option<&str>, completion: Option<&str>) -> (valid: bool)
    ensures valid == (status@ == "disposed"@ && receipt && binding && facts::names(original_head, head@)
        && head@ == retained@ && !disposal && !artifacts
        && facts::names(observation, "already-absent"@) && facts::names(outcomes, "unchanged"@)
        && facts::names(completion, "not-claimed"@)),
{
    status == "disposed" && receipt && binding && facts::identity_text(original_head, head)
        && head == retained && !disposal && !artifacts
        && facts::identity_text(observation, "already-absent") && facts::identity_text(outcomes, "unchanged")
        && facts::identity_text(completion, "not-claimed")
}

pub(crate) fn completion_original(path: bool, attachment: bool, original_head: Option<&str>, head: &str,
    original_retained: Option<&str>, retained: &str, disposal: Option<bool>, dispose: bool,
    artifacts: Option<bool>, artifacts_only: bool, handoff: Option<&str>) -> (valid: bool)
    ensures valid == (path && attachment && facts::names(original_head, head@)
        && facts::names(original_retained, retained@) && disposal == Some(dispose)
        && artifacts == Some(artifacts_only)
        && facts::names(handoff, "caller-joined-owned-jobs-and-established-completion"@)),
{
    path && attachment && facts::identity_text(original_head, head)
        && facts::identity_text(original_retained, retained) && disposal == Some(dispose)
        && artifacts == Some(artifacts_only)
        && facts::identity_text(handoff, "caller-joined-owned-jobs-and-established-completion")
}

/// Each visit receives exactly the state returned by its predecessor. The
/// first failed read or save ends the pass before any later entry is visited.
#[verifier::prophetic]
pub open spec fn visited_prefix<S,E,F: Fn(S, usize) -> Result<S,E>>(
    initial: S, visit: F, states: Seq<S>, end: usize,
) -> bool {
    states.len() == end + 1 && states[0] == initial &&
        forall|j:usize| j < end ==> #[trigger] visit.ensures(
            (states[j as int], j), Ok(states[j as int + 1]))
}

pub fn recover_entries<S,E,F: Fn(S, usize) -> Result<S,E>>(
    initial: S, count: usize, visit: F,
) -> (out: Result<(), E>)
    requires forall|s:S, i:usize| i < count ==> visit.requires((s, i)),
    ensures match out {
        Ok(()) => exists|states:Seq<S>| #[trigger] visited_prefix(initial,visit,states,count),
        Err(e) => exists|states:Seq<S>, i:usize| i < count &&
            #[trigger] visited_prefix(initial,visit,states,i) &&
            visit.ensures((states[i as int], i), Err(e)),
    },
{
    replay_entries(initial,count,visit)?;
    Ok(())
}

/// Consumers replaying migration and custody receipts also need the final state.
pub fn replay_entries<S,E,F: Fn(S, usize) -> Result<S,E>>(
    initial: S, count: usize, visit: F,
) -> (out: Result<S, E>)
    requires forall|s:S, i:usize| i < count ==> visit.requires((s, i)),
    ensures match out {
        Ok(s) => exists|states:Seq<S>| #[trigger] visited_prefix(initial,visit,states,count) && states[count as int] == s,
        Err(e) => exists|states:Seq<S>, i:usize| i < count &&
            #[trigger] visited_prefix(initial,visit,states,i) &&
            visit.ensures((states[i as int], i), Err(e)),
    },
{
    let mut i = 0;
    let ghost mut states = seq![initial];
    let mut state = initial;
    while i < count
        invariant
            i <= count,
            forall|s:S, k:usize| k < count ==> visit.requires((s, k)),
            visited_prefix(initial,visit,states,i),
            state == states[i as int],
        decreases count - i,
    {
        match visit(state, i) {
            Err(e) => return Err(e),
            Ok(next) => {
                proof {
                    let prev = states;
                    states = states.push(next);
                    assert forall|j:usize| j <= i implies #[trigger] visit.ensures(
                        (states[j as int], j), Ok(states[j as int + 1])) by {
                        if j < i {
                            assert(visit.ensures((prev[j as int], j), Ok(prev[j as int + 1])));
                        }
                    }
                }
                state = next;
            },
        }
        i += 1;
    }
    assert(visited_prefix(initial,visit,states,count));
    Ok(state)
}

/// A missing OS variable leaves the accumulated map untouched. Native
/// lookups distinguish absence from a read error. Explicit values use the
/// same insertion operation, after the inherited pass has completed.
pub(crate) fn command_variable<'a,S,R,P>(
    state:S, name:Option<&'a str>, required:bool, read:R, put:P,
) -> (out:Result<S,String>)
    where R:FnOnce(&'a str)->Result<Option<String>,String>,
          P:FnOnce(S,&'a str,String)->S,
    requires name matches Some(key) ==> read.requires((key,)),
        forall|key:&'a str,v:String| name == Some(key) &&
            #[trigger] read.ensures((key,),Ok(Some(v))) ==> put.requires((state,key,v)),
    ensures match name {
        None => out.is_err() && out->Err_0@ == "environment name"@,
        Some(key) => match out {
            Err(e) => read.ensures((key,),Err(e)) || (required && read.ensures((key,),Ok(None))
                && e@ == "environment value"@),
            Ok(next) => (!required && read.ensures((key,),Ok(None)) && next == state)
                || exists|v:String| #[trigger] read.ensures((key,),Ok(Some(v)))
                    && put.ensures((state,key,v),next),
        },
    },
{
    let Some(key) = name else { return Err("environment name".to_string()); };
    match read(key)? {
        None if required => Err("environment value".to_string()),
        None => Ok(state),
        Some(v) => Ok(put(state,key,v)),
    }
}

#[verifier::prophetic]
pub open spec fn replay_failure<S,F:Fn(S,usize)->Result<S,String>>(
    initial:S, visit:F, count:usize, out:Result<S,String>,
) -> bool {
    out matches Err(e) && exists|states:Seq<S>,i:usize| i < count &&
        #[trigger] visited_prefix(initial,visit,states,i) &&
        visit.ensures((states[i as int],i),Err(e))
}

/// Both lists are mandatory. Finish inherited reads before handling a
/// missing values table, and start overrides with the entire inherited map.
pub(crate) fn command_environment<S,I,V>(
    initial:S, inherit:Option<usize>, values:Option<usize>, read:I, assign:V,
) -> (out:Result<S,String>)
    where I:Fn(S,usize)->Result<S,String>, V:Fn(S,usize)->Result<S,String>,
    requires forall|s:S,i:usize| inherit.is_some() && i<inherit.unwrap()
            ==> read.requires((s,i)),
        forall|s:S,i:usize| values.is_some() && i<values.unwrap()
            ==> assign.requires((s,i)),
    ensures match inherit {
        None => out.is_err() && out->Err_0@ == "missing command environment"@,
        Some(n) => replay_failure(initial,read,n,out) ||
            exists|before:Seq<S>| #[trigger] visited_prefix(initial,read,before,n) &&
                match values {
                    None => out.is_err() && out->Err_0@ == "missing command environment values"@,
                    Some(m) => replay_failure(before[n as int],assign,m,out) ||
                        exists|after:Seq<S>| #[trigger] visited_prefix(before[n as int],assign,after,m)
                            && out == Ok(after[m as int]),
                },
    },
{
    let Some(n) = inherit else { return Err("missing command environment".to_string()); };
    let inherited = replay_entries(initial,n,read)?;
    let Some(m) = values else { return Err("missing command environment values".to_string()); };
    replay_entries(inherited,m,assign)
}

pub(crate) fn command_limits<'a>(program:Option<&'a str>, seconds:Option<u64>, limit:Option<u64>)
    -> (out:Result<(&'a str,u64,usize),&'static str>)
    ensures out == if program.is_none() { Err("command path UTF-8") }
        else if seconds.is_none() { Err("registered command timeout") }
        else if limit.is_none() { Err("registered output limit") }
        else { Ok((program.unwrap(),seconds.unwrap(),limit.unwrap() as usize)) },
{
    Ok((program.ok_or("command path UTF-8")?,
        seconds.ok_or("registered command timeout")?,
        limit.ok_or("registered output limit")? as usize))
}


pub fn pending_terminal<T,H,E>(handoff: Result<Option<H>,E>, retired: bool, terminal: Option<T>)
    -> (out: Result<Option<T>,E>)
    ensures out == match handoff {
        Err(e) => Err(e),
        Ok(Some(_)) => Ok(None),
        Ok(None) => if retired { Ok(None) } else { Ok(terminal) },
    },
{
    if handoff?.is_some() || retired { Ok(None) } else { Ok(terminal) }
}

/// A report can only refer to lifecycle inputs through these schema fields.
/// Keep their error order independent of the JSON object's iteration order.
pub fn retained_pointers() -> (fields: [&'static str;12])
    ensures fields@ == seq![
        "/terminal_input","/prior_report/input","/prior_cache_attempt/intent_input",
        "/prior_cache_attempt/result/input","/original_report/result/input",
        "/unreferenced_original_receipt/input","/original_result/input","/declaration_input",
        "/age_retirement_input","/prior_age_result/input","/age_reuse/input","/prior_terminal_input",
    ],
{
    ["/terminal_input","/prior_report/input","/prior_cache_attempt/intent_input",
        "/prior_cache_attempt/result/input","/original_report/result/input",
        "/unreferenced_original_receipt/input","/original_result/input","/declaration_input",
        "/age_retirement_input","/prior_age_result/input","/age_reuse/input","/prior_terminal_input"]
}

pub fn recovery_bindings() -> (fields: [&'static str;9])
    ensures fields@ == seq![
        "recovery_intent","fetch_intent","cache_intent","main_cache_release","managed_use_receipt",
        "managed_use_intent","managed_process_original","intent","terminal_receipt",
    ],
{
    ["recovery_intent","fetch_intent","cache_intent","main_cache_release","managed_use_receipt",
        "managed_use_intent","managed_process_original","intent","terminal_receipt"]
}

pub fn recovery_pointers() -> (fields: [&'static str;3])
    ensures fields@ == seq!["/owner_deployment/receipt/path","/owner_deployment/stage_result",
        "/policy_migration/receipt/path"],
{
    ["/owner_deployment/receipt/path","/owner_deployment/stage_result","/policy_migration/receipt/path"]
}

pub fn drain_sources() -> (rows: [(bool,&'static str);4])
    ensures rows@ == seq![(false,"drain"),(false,"producer_drains"),(true,"drain"),(true,"producer_drains")],
{
    [(false,"drain"),(false,"producer_drains"),(true,"drain"),(true,"producer_drains")]
}

pub fn owner_stage<'a>(schema: Option<&str>, stage: Option<&'a str>) -> (out: Result<Option<&'a str>,String>)
    ensures if !required_text(schema,"chrono-worktree-owner-adoption/v1") { out == Ok(None) } else { match stage {
        Some(p) => out == Ok(Some(p)),
        None => out.is_err() && out->Err_0@ == "owner adoption stage path"@,
    }},
{
    if !facts::identity_text(schema,"chrono-worktree-owner-adoption/v1") { return Ok(None); }
    match stage {
        None => Err("owner adoption stage path".to_string()),
        Some(p) => Ok(Some(p)),
    }
}

/// Validate the root before using the receipt as either a path or nested input.
pub fn retained_binding(schema: &str, local: bool, format: &str) -> (out: Result<(),String>)
    ensures
        out.is_ok() == (schema@ == "chrono-worktree-retained-input/v1"@ && local &&
            (format@ == "bytes"@ || format@ == "receipt"@)),
        out.is_err() ==> out->Err_0@ == "invalid retained lifecycle input binding"@,
{
    if schema != "chrono-worktree-retained-input/v1" || !local
        || (format != "bytes" && format != "receipt") {
        return Err("invalid retained lifecycle input binding".to_string());
    }
    Ok(())
}

pub fn retained_content<F>(bytes: Vec<u8>, length: usize, matches_hash: F)
    -> (out: Result<Vec<u8>,String>)
    where F: FnOnce(&Vec<u8>) -> bool,
    requires bytes.len() == length ==> matches_hash.requires((&bytes,)),
    ensures match out {
        Ok(value) => value == bytes && bytes.len() == length && matches_hash.ensures((&bytes,),true),
        Err(e) => e@ == "original lifecycle receipt changed: retained input mismatch"@
            && (bytes.len() != length || matches_hash.ensures((&bytes,),false)),
    },
{
    if bytes.len() != length || !matches_hash(&bytes) {
        return Err("original lifecycle receipt changed: retained input mismatch".to_string());
    }
    Ok(bytes)
}

/// Reject a foreign binding before asking the owner for access. Preserve the
/// original read error, and compare the digest only for the declared length.
pub(crate) fn read_retained<R,H>(binding: Result<(),String>, read:R, length:usize, matches_hash:H)
    -> (out:Result<Vec<u8>,String>)
    where R: FnOnce() -> Result<Vec<u8>,String>, H: FnOnce(&Vec<u8>) -> bool,
    requires binding.is_ok() ==> read.requires(()),
        forall|b:Vec<u8>| b.len() == length ==> matches_hash.requires((&b,)),
    ensures match binding {
        Err(e) => out == Err(e),
        Ok(()) => (out.is_err() && read.ensures((),Err(out->Err_0))) ||
            (exists|b:Vec<u8>| #[trigger] read.ensures((),Ok(b)) &&
                match out {
                    Ok(v) => v == b && b.len() == length && matches_hash.ensures((&b,),true),
                    Err(e) => e@ == "original lifecycle receipt changed: retained input mismatch"@
                        && (b.len() != length || matches_hash.ensures((&b,),false)),
                }),
    },
{
    binding?;
    let bytes = read()?;
    assert(read.ensures((),Ok(bytes)));
    retained_content(bytes,length,matches_hash)
}

/// A role-bound reader may not retry a failed acquisition as an ordinary reader.
pub fn recovery_read<'a,G,T,E,C,O,R>(consumer: Option<&'a str>, scoped: C, ordinary: O, read: R)
    -> (out: Result<T,E>)
    where C: FnOnce(&'a str) -> Result<G,E>, O: FnOnce() -> Result<G,E>, R: FnOnce() -> Result<T,E>,
    requires read.requires(()), match consumer {
        Some(c) => scoped.requires((c,)), None => ordinary.requires(()),
    },
    ensures match consumer {
        Some(c) => (out.is_err() && scoped.ensures((c,),Err(out->Err_0)))
            || ((exists|g:G| #[trigger] scoped.ensures((c,),Ok(g))) && read.ensures((),out)),
        None => (out.is_err() && ordinary.ensures((),Err(out->Err_0)))
            || ((exists|g:G| #[trigger] ordinary.ensures((),Ok(g))) && read.ensures((),out)),
    },
{
    let _held = match consumer { Some(c) => scoped(c)?, None => ordinary()? };
    read()
}

/// An empty original is still a publication and cannot stand in for absence.
pub(crate) fn same_original(actual: Option<&[u8]>, expected: Option<&[u8]>) -> (same: bool)
    ensures same == match (actual, expected) {
        (Some(a), Some(b)) => a@ == b@,
        (None, None) => true,
        _ => false,
    },
{
    match (actual, expected) {
        (Some(a), Some(b)) => facts::equal_bytes(a, b),
        (None, None) => true,
        _ => false,
    }
}

pub fn original_file<T,F>(metadata: Result<bool,(bool,String)>, read: F)
    -> (out: Result<Option<T>,String>)
    where F: FnOnce() -> Result<T,String>,
    requires metadata == Ok(true) ==> read.requires(()),
    ensures match metadata {
        Err((missing,e)) => out == if missing { Ok(None) } else { Err(e) },
        Ok(false) => out.is_err() && out->Err_0@ == "original result is not a regular file"@,
        Ok(true) => match out {
            Ok(Some(t)) => read.ensures((),Ok(t)),
            Ok(None) => false,
            Err(e) => read.ensures((),Err(e)),
        },
    },
{
    match metadata {
        Err((true,_)) => Ok(None),
        Err((false,e)) => Err(e),
        Ok(false) => Err("original result is not a regular file".to_string()),
        Ok(true) => Ok(Some(read()?)),
    }
}

pub fn validated_state_path<T,F>(relative: Result<(),String>, in_state: bool, resolve: F)
    -> (out: Result<T,String>)
    where F: FnOnce() -> Result<T,String>,
    requires relative.is_ok() && in_state ==> resolve.requires(()),
    ensures match relative {
        Err(e) => out == Err(e),
        Ok(()) => if in_state { resolve.ensures((),out) } else {
            out.is_err() && out->Err_0@ == "maintenance inputs must be under .chrono-harness/state"@
        },
    },
{
    relative?;
    if !in_state { return Err("maintenance inputs must be under .chrono-harness/state".to_string()); }
    resolve()
}

/// The first inline drain or mismatched identity field stops the scan.
pub fn all_recovery_rows<F: Fn(usize) -> bool>(count: usize, test: F) -> (valid: bool)
    requires forall|i:usize| i < count ==> test.requires((i,)),
    ensures
        valid ==> forall|i:usize| i < count ==> test.ensures((i,),true),
        !valid ==> exists|i:usize| i < count && test.ensures((i,),false)
            && (forall|j:usize| j < i ==> test.ensures((j,),true)),
{
    let mut i = 0;
    while i < count
        invariant
            i <= count,
            forall|j:usize| j < count ==> test.requires((j,)),
            forall|j:usize| j < i ==> test.ensures((j,),true),
        decreases count - i,
    {
        if !test(i) { return false; }
        i += 1;
    }
    true
}

pub fn reject_inline_prior(report: bool, bytes: bool) -> (out: Result<(),String>)
    ensures out.is_err() == (report || bytes),
        out.is_err() ==> out->Err_0@ == "inline lifecycle prior reports are not the current contract"@,
{
    if report || bytes { Err("inline lifecycle prior reports are not the current contract".to_string()) }
    else { Ok(()) }
}

/// Decode fields before rejecting an inline drain. A malformed input
/// retains its original diagnostic even if another row has an inline report.
pub fn collect_report_inputs<S,P,M,D,H>(
    initial: S, prior: Result<(),String>, pointers: P, migrations: M, drain: D, inline: H,
) -> (out: Result<(),String>)
    where P: FnOnce(S) -> Result<S,String>, M: FnOnce(S) -> Result<S,String>,
        D: FnOnce(S) -> Result<(),String>, H: FnOnce() -> bool,
    requires prior.is_ok() ==> pointers.requires((initial,)) && inline.requires(())
        && (forall|s:S| migrations.requires((s,)) && drain.requires((s,))),
    ensures match prior {
        Err(e) => out == Err(e),
        Ok(()) => (out.is_err() && pointers.ensures((initial,),Err(out->Err_0))) ||
            (exists|p:S| #[trigger] pointers.ensures((initial,),Ok(p)) && (
                (out.is_err() && migrations.ensures((p,),Err(out->Err_0))) ||
                (exists|m:S| #[trigger] migrations.ensures((p,),Ok(m)) && (
                    (out.is_err() && drain.ensures((m,),out)) ||
                    (drain.ensures((m,),Ok(())) && match out {
                        Ok(()) => inline.ensures((),false),
                        Err(e) => inline.ensures((),true) &&
                            e@ == "inline lifecycle drain reports are not the current contract"@,
                    })
                ))
            )),
    },
{
    prior?;
    let p = pointers(initial)?;
    let m = migrations(p)?;
    drain(m)?;
    if inline() { return Err("inline lifecycle drain reports are not the current contract".to_string()); }
    Ok(())
}

/// Only validated receipt inputs are decoded after a successful read.
pub fn visit_retained<V,F,G>(format: &str, read: F, expand: G)
    -> (out: Result<(),String>)
    where F: FnOnce() -> Result<V,String>, G: FnOnce(V) -> Result<(),String>,
    requires read.requires(()), format@ == "receipt"@ ==> forall|v:V| expand.requires((v,)),
    ensures (out.is_err() && read.ensures((),Err(out->Err_0))) ||
        (exists|v:V| #[trigger] read.ensures((),Ok(v))
            && if format@ == "receipt"@ { expand.ensures((v,),out) } else { out == Ok(()) }),
{
    let bytes = read()?;
    if format == "receipt" { expand(bytes) } else { Ok(()) }
}

/// A successful protection supplies exactly the original owned by this caller.
/// The host owns the opaque identity and the JSON encoder owns its wire bytes.
#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
pub(crate) struct ReportConsumer<'a,V> {
    pub schema: &'static str,
    pub consumer: &'a str,
    pub purpose: &'static str,
    pub originals: [V; 1],
}

pub(crate) fn report_consumer<'a,V>(caller:&'a str, original:V)
    -> (claim:ReportConsumer<'a,V>)
    ensures claim.schema@ == "chrono-retention-consumer/v1"@,
        claim.consumer == caller,
        claim.purpose@ == "Lifecycle caller consumes producer original and declared receipt closure"@,
        claim.originals@ == seq![original],
{
    ReportConsumer {
        schema: "chrono-retention-consumer/v1",
        consumer: caller,
        purpose: "Lifecycle caller consumes producer original and declared receipt closure",
        originals: [original],
    }
}

/// The caller supplies Unicode whitespace classification. Use the original
/// UTF-8 byte length and pass the unmodified value to all lifecycle routes.
pub(crate) fn report_caller<'a,F>(caller:Option<&'a str>, blank:F)
    -> (out:Result<Option<&'a str>,&'static str>)
    where F:FnOnce(&'a str) -> bool,
    requires caller is Some ==> blank.requires((caller.unwrap(),)),
    ensures match caller {
        None => out == Ok::<_,&str>(None),
        Some(s) => exists|empty:bool| #[trigger] blank.ensures((s,),empty) &&
            out == if empty || s.len() > 247 {
                Err::<Option<&str>,_>("invalid bounded report consumer identity")
            } else { Ok::<_,&str>(Some(s)) },
    },
{
    let Some(s) = caller else { return Ok(None); };
    let empty = blank(s);
    assert(blank.ensures((s,),empty));
    if empty || s.len() > 247 {
        return Err("invalid bounded report consumer identity");
    }
    Ok(Some(s))
}

/// A caller receives its publication root only after retention has accepted it.
pub fn protect_consumer<'a,T,V,F>(consumer: Option<&'a str>, publication: Option<T>, protect: F)
    -> (out: Result<Option<(&'a str,V)>,String>)
    where F: FnOnce(T,&'a str) -> Result<V,String>,
    requires consumer.is_some() && publication.is_some() ==>
        protect.requires((publication.unwrap(),consumer.unwrap())),
    ensures match consumer {
        None => out == Ok(None),
        Some(c) => match publication {
            None => out.is_err() && out->Err_0@ == "report consumer requires adopted lifecycle retention"@,
            Some(p) => match out {
                Err(e) => protect.ensures((p,c),Err(e)),
                Ok(None) => false,
                Ok(Some((id,v))) => id == c && protect.ensures((p,c),Ok(v)),
            },
        },
    },
{
    let c = match consumer { None => return Ok(None), Some(c) => c };
    let p = match publication {
        None => return Err("report consumer requires adopted lifecycle retention".to_string()),
        Some(p) => p,
    };
    Ok(Some((c,protect(p,c)?)))
}

/// The failed rebind is a live resume root. Record every failure first;
/// release a managed process only if the report confirms it was joined.
pub fn settle_recovery_roles<E,J,D,R>(
    joined: bool, status: Option<&str>, operation: Option<&str>, release_process: J, diagnostic: D, release_report: R,
) -> (out: Result<(),E>)
    where J: FnOnce() -> Result<(),E>, D: FnOnce() -> Result<(),E>, R: FnOnce() -> Result<(),E>,
    requires joined ==> release_process.requires(()),
        required_text(status,"failed") ==> diagnostic.requires(()),
        !(required_text(status,"failed") && required_text(operation,"rebind")) ==> release_report.requires(()),
    ensures (joined && out.is_err() && release_process.ensures((),out)) ||
        ((!joined || release_process.ensures((),Ok(()))) &&
            ((required_text(status,"failed") && out.is_err() && diagnostic.ensures((),out)) ||
                ((!required_text(status,"failed") || diagnostic.ensures((),Ok(()))) &&
                    if required_text(status,"failed") && required_text(operation,"rebind") {
                        out == Ok(())
                    } else { release_report.ensures((),out) }))),
{
    let failed = facts::identity_text(status,"failed");
    let rebind = facts::identity_text(operation,"rebind");
    if joined { release_process()?; }
    if failed { diagnostic()?; }
    if failed && rebind { return Ok(()); }
    release_report()
}

/// Publish the full set of dependencies before dropping the inventory
/// role, then install the reverse bindings before releasing result roles.
pub fn settle_dependencies<'a,P,C,W,U,B,F>(path: Option<&'a str>, collect: C, publish: W,
    release_inventory: U, reverse: B, finish: F) -> (out: Result<(),String>)
    where C: FnOnce() -> Result<P,String>, W: FnOnce(&'a str,&P) -> Result<(),String>,
        U: FnOnce() -> Result<(),String>, B: FnOnce() -> Result<(),String>,
        F: FnOnce(&'a str) -> Result<(),String>,
    requires match path {
        None => true,
        Some(p) => collect.requires(()) && release_inventory.requires(()) &&
            reverse.requires(()) && finish.requires((p,)) &&
            forall|deps:P| publish.requires((p,&deps)),
    },
    ensures match path {
        None => out.is_err() && out->Err_0@ == "lifecycle result path"@,
        Some(p) => (out.is_err() && collect.ensures((),Err(out->Err_0))) ||
            (exists|deps:P| #[trigger] collect.ensures((),Ok(deps)) && (
                (out.is_err() && publish.ensures((p,&deps),out)) ||
                (publish.ensures((p,&deps),Ok(())) && (
                    (out.is_err() && release_inventory.ensures((),out)) ||
                    (release_inventory.ensures((),Ok(())) && (
                        (out.is_err() && reverse.ensures((),out)) ||
                        (reverse.ensures((),Ok(())) && finish.ensures((p,),out))
                    ))
                ))
            )),
    },
{
    let p = match path {
        None => return Err("lifecycle result path".to_string()),
        Some(p) => p,
    };
    let deps = collect()?;
    publish(p,&deps)?;
    release_inventory()?;
    reverse()?;
    finish(p)
}

pub fn expected_original<'a,F>(expected: Option<&str>, actual: Option<&'a [u8]>, digest: F)
    -> (out: Result<(),String>)
    where F: FnOnce(&'a [u8]) -> String,
    requires expected.is_some() && actual.is_some() ==> digest.requires((actual.unwrap(),)),
    ensures
        out.is_err() ==> out->Err_0@ == "original result presence or digest mismatch"@,
        match (expected,actual) {
            (None,None) => out.is_ok(),
            (Some(d),Some(b)) => exists|h:String| #[trigger] digest.ensures((b,),h) && out.is_ok() == (h@ == d@),
            _ => out.is_err(),
        },
{
    let valid = match (expected,actual) {
        (None,None) => true,
        (Some(d),Some(b)) => digest(b).as_str() == d,
        _ => false,
    };
    require_match(valid,"original result presence or digest mismatch".to_string())
}

pub fn failed_rebind_fields() -> (keys: [&'static str;11])
    ensures keys@ == seq!["source_root","source_commit","config_path","config_sha256",
        "registry_digest","report_path","lock_reason","destination","branch_ref","head","index_tree"],
{
    ["source_root","source_commit","config_path","config_sha256","registry_digest",
        "report_path","lock_reason","destination","branch_ref","head","index_tree"]
}

/// A failed rebind has a resume consumer only for the same intent.
/// Unknown bytes cannot upgrade an unknown outcome to a failure.
pub fn observed_outcome<F>(result: Option<RecoveryResult>, previously_failed: bool, matches: F)
    -> (out: Result<&'static str,String>)
    where F: FnOnce() -> bool,
    requires match result { Some(RecoveryResult::FailedRebind) => matches.requires(()), _ => true },
    ensures match result {
        Some(RecoveryResult::Terminal) => out.is_err() &&
            out->Err_0@ == "original result declares a terminal outcome; use its ordinary maintenance contract"@,
        Some(RecoveryResult::FailedRebind) => match out {
            Ok(s) => s@ == "failed"@ && matches.ensures((),true),
            Err(e) => e@ == "original failed rebind differs from retained intent"@ && matches.ensures((),false),
        },
        _ => out.is_ok() && out->Ok_0@ == if previously_failed { "failed"@ } else { "unknown"@ },
    },
{
    match result {
        Some(RecoveryResult::Terminal) =>
            Err("original result declares a terminal outcome; use its ordinary maintenance contract".to_string()),
        Some(RecoveryResult::FailedRebind) => if matches() { Ok("failed") }
            else { Err("original failed rebind differs from retained intent".to_string()) },
        _ => if previously_failed { Ok("failed") } else { Ok("unknown") },
    }
}

pub fn recovery_guards<'a,G,E,F>(intent: &'a str, result: &'a str, acquire: F)
    -> (out: Result<(Option<G>,Option<G>),E>)
    where F: Fn(&'a str) -> Result<Option<G>,E>,
    requires acquire.requires((intent,)), acquire.requires((result,)),
    ensures match out {
        Ok((i,r)) => acquire.ensures((intent,),Ok(i)) && acquire.ensures((result,),Ok(r)),
        Err(e) => acquire.ensures((intent,),Err(e)) ||
            ((exists|i:Option<G>| #[trigger] acquire.ensures((intent,),Ok(i))) &&
                acquire.ensures((result,),Err(e))),
    },
{
    let i = acquire(intent)?;
    Ok((i,acquire(result)?))
}

pub fn outcome_error<T,F>(present: bool, original: F) -> (out: Option<T>)
    where F: FnOnce() -> T,
    requires present ==> original.requires(()),
    ensures if present { out.is_some() && original.ensures((),out.unwrap()) } else { out == None },
{
    if present { Some(original()) } else { None }
}

pub open spec fn intent_keys() -> Seq<&'static str> {
    seq!["operation","source_root","source_commit","config_path","config_sha256",
        "registry_digest","base","destination","branch_ref","lock_reason","report_path"]
}

pub fn intent_fields() -> (keys: [&'static str;11])
    ensures keys@ == intent_keys(),
{
    ["operation","source_root","source_commit","config_path","config_sha256",
        "registry_digest","base","destination","branch_ref","lock_reason","report_path"]
}

pub fn intent_text(text: Option<&str>) -> (field: Option<&str>)
    ensures field == match text {
        Some(t) if t@.len() > 0 => Some(t),
        _ => None,
    },
{
    match text {
        Some(t) if !t.is_empty() => Some(t),
        _ => None,
    }
}

/// A JSON projection can be absent or non-text on either side. An intent
/// must carry each nonempty text field that the publisher requires.
#[verifier::prophetic]
pub open spec fn intent_read<'a,F:Fn(&'static str)->(Option<&'a str>,Option<&'a str>)>(
    read:&F, i:usize, valid:bool,
) -> bool {
    exists|pair:(Option<&'a str>,Option<&'a str>)|
        #[trigger] read.ensures((intent_keys()[i as int],),pair) &&
        valid == (pair.0 is Some && pair.1 is Some && pair.0.unwrap()@.len() > 0
            && pair.0.unwrap()@ == pair.1.unwrap()@)
}

pub fn cleanup_intent<'a,F:Fn(&'static str)->(Option<&'a str>,Option<&'a str>)>(
    schema:Option<&str>, read:F,
) -> (valid:bool)
    requires forall|key:&'static str| read.requires((key,)),
    ensures if schema matches Some(s) && s@ == "chrono-worktree-recovery-intent/v1"@ {
        if valid { forall|i:usize| i < 11 ==> #[trigger] intent_read(&read,i,true) }
        else { exists|i:usize| i < 11 && #[trigger] intent_read(&read,i,false)
            && (forall|j:usize| j < i ==> #[trigger] intent_read(&read,j,true)) }
    } else { !valid },
{
    if !facts::identity_text(schema,"chrono-worktree-recovery-intent/v1") { return false; }
    let keys = intent_fields();
    let check = |i:usize| -> (ok:bool)
        requires i < 11,
        ensures intent_read(&read,i,ok),
    {
        let pair = read(keys[i]);
        let ok = match intent_text(pair.0) {
            Some(value) => facts::identity_text(pair.1,value),
            None => false,
        };
        assert(intent_read(&read,i,ok));
        ok
    };
    let valid = all_recovery_rows(keys.len(),check);
    proof {
        if valid {
            assert forall|i:usize| i < 11 implies #[trigger] intent_read(&read,i,true) by {
                assert(check.ensures((i,),true));
            }
        } else {
            let i = choose|i:usize| i < 11 && #[trigger] check.ensures((i,),false)
                && (forall|j:usize| j < i ==> check.ensures((j,),true));
            assert(intent_read(&read,i,false));
            assert forall|j:usize| j < i implies #[trigger] intent_read(&read,j,true) by {
                assert(check.ensures((j,),true));
            }
        }
    }
    valid
}

/// A report without its intent cannot establish custody. Preserve the
/// first observation error and skip the second lookup after a refusal.
pub fn cleanup_custody<F:FnOnce()->Result<bool,String>>(
    report:Result<bool,String>, intent:F, missing:&str,
) -> (out:Result<(),String>)
    requires report == Ok(true) ==> intent.requires(()),
    ensures match report {
        Err(e) => out == Err::<(),String>(e),
        Ok(false) => out matches Err(e) && e@ == missing@,
        Ok(true) => match out {
            Ok(()) => intent.ensures((),Ok(true)),
            Err(e) => intent.ensures((),Err(e)) ||
                (intent.ensures((),Ok(false)) && e@ == missing@),
        },
    },
{
    if !report? || !intent()? { return Err(missing.to_string()); }
    Ok(())
}

pub fn intent_creator<T,E,F>(schema: &str, operation: Option<&str>, load: F)
    -> (out: Result<Option<T>,E>)
    where F: FnOnce() -> Result<T,E>,
    requires load.requires(()),
    ensures if schema@ == "chrono-worktree-recovery-intent/v1"@ && operation.is_some()
        && (operation.unwrap()@ == "start"@ || operation.unwrap()@ == "reconstruct"@) {
        match out {
            Err(e) => load.ensures((),Err(e)),
            Ok(Some(t)) => load.ensures((),Ok(t)),
            Ok(None) => false,
        }
    } else { out == Ok(None) },
{
    if schema == "chrono-worktree-recovery-intent/v1" &&
        (facts::identity_text(operation,"start") || facts::identity_text(operation,"reconstruct")) {
        return Ok(Some(load()?));
    }
    Ok(None)
}

/// Only an explicit unowned result selects the no-clobber file writer.
pub fn publish_intent<E,O,W>(owned: Result<bool,E>, register: O, write: W) -> (out: Result<(),E>)
    where O: FnOnce() -> Result<(),E>, W: FnOnce() -> Result<(),E>,
    requires owned == Ok(true) ==> register.requires(()),
        owned == Ok(false) ==> write.requires(()),
    ensures match owned {
        Err(e) => out == Err(e),
        Ok(true) => register.ensures((),out),
        Ok(false) => write.ensures((),out),
    },
{
    if owned? { register() } else { write() }
}

pub fn interrupted_identity(schema: &str, valid_agent: bool, operation: &str,
    root: Option<&str>, expected_root: &str, config: bool, digest: bool,
    report: bool, path: bool, token: bool, registry: bool, branch: bool, absolute: bool)
    -> (out: Result<(),String>)
    ensures
        out.is_ok() == (schema@ == "chrono-worktree-recovery-intent/v1"@ && valid_agent
            && (operation@ == "start"@ || operation@ == "reconstruct"@ || operation@ == "cleanup"@)
            && root.is_some() && root.unwrap()@ == expected_root@ && config && digest
            && report && path && token && registry && branch && absolute),
        out.is_err() ==> out->Err_0@ == if schema@ == "chrono-worktree-recovery-intent/v1"@ && valid_agent
            && (operation@ == "start"@ || operation@ == "reconstruct"@ || operation@ == "cleanup"@)
            && root.is_none() { "source root is not UTF-8"@ } else {
                "interrupted-operation/configuration identity mismatch"@
            },
{
    if schema == "chrono-worktree-recovery-intent/v1" && valid_agent
        && (operation == "start" || operation == "reconstruct" || operation == "cleanup") {
        let root = match root {
            None => return Err("source root is not UTF-8".to_string()),
            Some(p) => p,
        };
        if root == expected_root && config && digest && report && path && token
            && registry && branch && absolute { return Ok(()); }
    }
    Err("interrupted-operation/configuration identity mismatch".to_string())
}

#[verifier::prophetic]
pub open spec fn expanded_inputs<T,V>(items: Seq<T>, visit: V, out: Result<Vec<T>,String>) -> bool
    where V: Fn(&T,Vec<T>) -> Result<Vec<T>,String>,
{
    exists|r:Vec<T>| r@ == items.drop_last() && #[trigger] visit.ensures((&items.last(),r),out)
}

proof fn show_expansion<T,V>(items: Seq<T>, rest: Vec<T>, visit: V, out: Result<Vec<T>,String>)
    where V: Fn(&T,Vec<T>) -> Result<Vec<T>,String>,
    requires items.len() > 0, rest@ == items.drop_last(), visit.ensures((&items.last(),rest),out),
    ensures expanded_inputs(items,visit,out),
{
    assert(exists|r:Vec<T>| r@ == items.drop_last() && #[trigger] visit.ensures((&items.last(),r),out));
}

/// A successful step consumes the last item. Only a newly inserted
/// identity may append the inputs decoded from that item.
#[verifier::prophetic]
pub open spec fn input_step<T,S,M,V>(before: (S,Vec<T>), mark: M, visit: V,
    outcome: Result<(S,Vec<T>),String>) -> bool
    where M: Fn(S,&T) -> Result<(S,bool),String>,
        V: Fn(&T,Vec<T>) -> Result<Vec<T>,String>,
{
    let (seen,work) = before;
    let item = work@.last();
    work@.len() > 0 && match outcome {
        Err(e) => mark.ensures((seen,&item),Err(e)) ||
            ((exists|next:S| #[trigger] mark.ensures((seen,&item),Ok((next,true)))) &&
             expanded_inputs(work@,visit,Err(e))),
        Ok((next,w)) =>
            (mark.ensures((seen,&item),Ok((next,false))) && w@ == work@.drop_last()) ||
            (mark.ensures((seen,&item),Ok((next,true))) &&
             expanded_inputs(work@,visit,Ok(w))),
    }
}

/// Native ordered-set insertion increases cardinality exactly on a new
/// identity. The other case removes work without admitting nested inputs.
pub fn verify_worklist<T,S,N,M,V>(initial: S, inputs: Vec<T>, size: N, mark: M, visit: V)
    -> (out: Result<(),String>)
    where N: Fn(&S) -> usize, M: Fn(S,&T) -> Result<(S,bool),String>,
        V: Fn(&T,Vec<T>) -> Result<Vec<T>,String>,
    requires
        forall|s:S| size.requires((&s,)),
        forall|s:S,i:T| mark.requires((s,&i)),
        forall|i:T,w:Vec<T>| visit.requires((&i,w)),
        forall|s:S,i:T,n:usize,t:S,f:bool,m:usize|
            #[trigger] size.ensures((&s,),n) && #[trigger] mark.ensures((s,&i),Ok((t,f)))
            && #[trigger] size.ensures((&t,),m) ==> if f { n < m } else { n == m },
    ensures exists|states:Seq<(S,Vec<T>)>| states.len() > 0 && states[0] == (initial,inputs)
        && (forall|i:int| 0 <= i < states.len()-1 ==> #[trigger] input_step(states[i],mark,visit,Ok(states[i+1])))
        && match out {
            Ok(()) => states.last().1@.len() == 0,
            Err(e) => input_step(states.last(),mark,visit,Err(e)),
        },
{
    let mut seen = initial;
    let mut work = inputs;
    let mut _count = size(&seen);
    let ghost mut states = seq![(initial,inputs)];
    loop
        invariant
            states.len() > 0, states[0] == (initial,inputs), states.last() == (seen,work),
            forall|i:int| 0 <= i < states.len()-1 ==> #[trigger] input_step(states[i],mark,visit,Ok(states[i+1])),
            size.ensures((&seen,),_count),
            forall|s:S| size.requires((&s,)),
            forall|s:S,i:T| mark.requires((s,&i)),
            forall|i:T,w:Vec<T>| visit.requires((&i,w)),
            forall|s:S,i:T,n:usize,t:S,f:bool,m:usize|
                #[trigger] size.ensures((&s,),n) && #[trigger] mark.ensures((s,&i),Ok((t,f)))
                && #[trigger] size.ensures((&t,),m) ==> if f { n < m } else { n == m },
        decreases usize::MAX - _count, work.len(),
    {
        let ghost before = (seen,work);
        let item = match work.pop() {
            None => return Ok(()),
            Some(item) => item,
        };
        let (next,fresh) = match mark(seen,&item) {
            Err(e) => {
                assert(input_step(before,mark,visit,Err(e)));
                return Err(e);
            },
            Ok(pair) => pair,
        };
        let ghost rest = work;
        assert(rest@ == before.1@.drop_last());
        assert(mark.ensures((seen,&item),Ok((next,fresh))));
        _count = size(&next);
        if fresh {
            work = match visit(&item,work) {
                Err(e) => {
                    proof { show_expansion(before.1@,rest,visit,Err(e)); }
                    assert(input_step(before,mark,visit,Err(e)));
                    return Err(e);
                },
                Ok(w) => w,
            };
            assert(visit.ensures((&item,rest),Ok(work)));
            proof { show_expansion(before.1@,rest,visit,Ok(work)); }
        }
        seen = next;
        proof {
            assert(input_step(before,mark,visit,Ok((seen,work))));
            let old_states = states;
            states = states.push((seen,work));
            assert forall|i:int| 0 <= i < states.len()-1 implies
                #[trigger] input_step(states[i],mark,visit,Ok(states[i+1])) by {
                if i < old_states.len()-1 {
                    assert(input_step(old_states[i],mark,visit,Ok(old_states[i+1])));
                }
            }
        }
    }
}

/// Only a missing file permits reconstruction. A rejected existing original
/// never falls through to publication, even when its decoder fails.
pub fn reconcile_file<T,P,M>(read: Result<Vec<u8>,(bool,String)>, present: P, missing: M)
    -> (out: Result<T,String>)
    where P: FnOnce(Vec<u8>) -> Result<T,String>, M: FnOnce() -> Result<T,String>,
    requires match read {
        Ok(b) => present.requires((b,)),
        Err((absent,_)) => absent ==> missing.requires(()),
    },
    ensures match read {
        Ok(b) => present.ensures((b,),out),
        Err((absent,e)) => if absent { missing.ensures((),out) } else { out == Err(e) },
    },
{
    match read {
        Ok(bytes) => present(bytes),
        Err((true,_)) => missing(),
        Err((false,e)) => Err(e),
    }
}

pub fn lifecycle_result<'a,R,T,S,U>(path: &str, receipt: Option<(&'a str,R)>, sealed: S, unsealed: U)
    -> (out: Result<T,String>)
    where S: FnOnce(R) -> Result<T,String>, U: FnOnce() -> Result<T,String>,
    requires match receipt {
        None => unsealed.requires(()),
        Some((p,r)) => p@ == path@ ==> sealed.requires((r,)),
    },
    ensures match receipt {
        None => unsealed.ensures((),out),
        Some((p,r)) => if p@ == path@ { sealed.ensures((r,),out) } else {
            out.is_err() && out->Err_0@ == "original lifecycle result path changed"@
        },
    },
{
    match receipt {
        None => unsealed(),
        Some((p,r)) => {
            if p != path { return Err("original lifecycle result path changed".to_string()); }
            sealed(r)
        },
    }
}

/// Existing retained inputs require byte equality before reuse.
pub fn reuse_original<X,R,P>(reuse: bool, file_exists: X, same: R, publish: P)
    -> (out: Result<(),String>)
    where X: FnOnce() -> bool, R: FnOnce() -> Result<bool,String>, P: FnOnce() -> Result<(),String>,
    requires reuse ==> file_exists.requires(()) && same.requires(()), publish.requires(()),
    ensures ((!reuse || file_exists.ensures((),false)) && publish.ensures((),out))
        || (reuse && file_exists.ensures((),true) && (
            (same.ensures((),Ok(true)) && out.is_ok()) ||
            (out.is_err() && (same.ensures((),Err(out->Err_0)) ||
                (same.ensures((),Ok(false)) && out->Err_0@ == "retained lifecycle input changed"@))))),
{
    if reuse && file_exists() {
        if !same()? { return Err("retained lifecycle input changed".to_string()); }
        return Ok(());
    }
    publish()
}

pub fn original_owner<I,A>(opened: Result<Option<I>,String>, accepts: A)
    -> (out: Result<Option<I>,String>)
    where A: FnOnce(&I) -> Result<bool,String>,
    requires match opened { Ok(Some(i)) => accepts.requires((&i,)), _ => true },
    ensures match opened {
        Ok(Some(i)) => match out {
            Err(e) => accepts.ensures((&i,),Err(e)),
            Ok(Some(owner)) => owner == i && accepts.ensures((&i,),Ok(true)),
            Ok(None) => accepts.ensures((&i,),Ok(false)),
        },
        _ => out == opened,
    },
{
    match opened? {
        Some(i) => if accepts(&i)? { Ok(Some(i)) } else { Ok(None) },
        None => Ok(None),
    }
}

/// The publication guard stays live through replacement and dependency binding.
pub fn publish_automatic<I,D,P,G,A,W,B,C,U>(owner: Result<Option<I>,String>,
    dependencies: G, create: A, write: W, bind: B, complete: C, plain: U)
    -> (out: Result<(),String>)
    where G: FnOnce() -> Result<D,String>, A: FnOnce(I) -> Result<P,String>,
        W: FnOnce(&P) -> Result<(),String>, B: FnOnce(D) -> Result<(),String>,
        C: FnOnce(P) -> Result<(),String>, U: FnOnce() -> Result<(),String>,
    requires match owner {
        Err(_) => true,
        Ok(None) => plain.requires(()),
        Ok(Some(i)) => dependencies.requires(()) && create.requires((i,)) &&
            (forall|p:P| write.requires((&p,)) && complete.requires((p,))) &&
            (forall|d:D| bind.requires((d,))),
    },
    ensures match owner {
        Err(e) => out == Err(e),
        Ok(None) => plain.ensures((),out),
        Ok(Some(i)) => (out.is_err() && dependencies.ensures((),Err(out->Err_0))) ||
            (exists|d:D| #[trigger] dependencies.ensures((),Ok(d)) &&
                ((out.is_err() && create.ensures((i,),Err(out->Err_0))) ||
                (exists|p:P| #[trigger] create.ensures((i,),Ok(p)) &&
                    ((out.is_err() && write.ensures((&p,),out)) ||
                        (write.ensures((&p,),Ok(())) && (
                            (out.is_err() && bind.ensures((d,),out)) ||
                            (bind.ensures((d,),Ok(())) && complete.ensures((p,),out)))))))),
    },
{
    match owner? {
        None => plain(),
        Some(i) => {
            let deps = dependencies()?;
            let publication = create(i)?;
            write(&publication)?;
            bind(deps)?;
            complete(publication)
        },
    }
}

/// Releasing the producer's recovery role requires durable ledger attachment.
pub fn record_recovery<S,T,E,A,W,R>(state: S, receipt: T, attach: A, save: W, release: R)
    -> (out: Result<S,E>)
    where A: FnOnce(S,T) -> Result<S,E>, W: FnOnce(S) -> Result<S,E>, R: FnOnce(S) -> Result<S,E>,
    requires attach.requires((state,receipt)),
        forall|s:S| save.requires((s,)) && release.requires((s,)),
    ensures (out.is_err() && attach.ensures((state,receipt),out)) ||
        (exists|a:S| #[trigger] attach.ensures((state,receipt),Ok(a)) &&
            ((out.is_err() && save.ensures((a,),out)) ||
                (exists|saved:S| #[trigger] save.ensures((a,),Ok(saved)) && release.ensures((saved,),out)))),
{
    let attached = attach(state,receipt)?;
    let saved = save(attached)?;
    release(saved)
}

pub fn managed_lease<'a,T,L,F>(owner: Option<(&'a T,bool)>, gate: bool, acquire: F)
    -> (out: Result<Option<L>,String>)
    where F: FnOnce(&'a T) -> Result<Option<L>,String>,
    requires match owner { Some((o,true)) => gate ==> acquire.requires((o,)), _ => true },
    ensures match owner {
        None => out.is_err() && out->Err_0@ == "enrollment has no kernel ownership; preserve legacy state"@,
        Some((o,inside)) => if gate && inside { acquire.ensures((o,),out) } else {
            out.is_err() && out->Err_0@ == "enrollment lease policy mismatch"@
        },
    },
{
    let (o,inside) = match owner {
        Some(v) => v,
        None => return Err("enrollment has no kernel ownership; preserve legacy state".to_string()),
    };
    if !gate || !inside { return Err("enrollment lease policy mismatch".to_string()); }
    acquire(o)
}

/// Ownership is relevant only after both checkout fields match.
pub fn interrupted_use_binding(path: bool, attachment: bool, owner: Option<(bool,bool)>)
    -> (out: Result<(),String>)
    ensures
        out.is_ok() == (path && attachment && owner == Some((true,true))),
        out.is_err() ==> out->Err_0@ == if path && attachment && owner.is_none() {
            "missing use ownership"@
        } else { "interrupted use intent binding changed; preserve record"@ },
{
    if path && attachment {
        match owner {
            None => return Err("missing use ownership".to_string()),
            Some((true,true)) => return Ok(()),
            _ => (),
        }
    }
    Err("interrupted use intent binding changed; preserve record".to_string())
}

pub fn birth_recovery_needed<F>(adopted: bool, kind: Option<&str>, sealed: bool, recovered: bool, ready: F)
    -> (out: Result<bool,String>)
    where F: FnOnce() -> Result<(),String>,
    requires ready.requires(()),
    ensures if !adopted && required_text(kind,"birth") && !sealed && !recovered {
        out == Ok(true)
    } else {
        match out { Ok(b) => !b && ready.ensures((),Ok(())), Err(e) => ready.ensures((),Err(e)) }
    },
{
    if adopted || !facts::identity_text(kind,"birth") || sealed || recovered {
        ready()?;
        return Ok(false);
    }
    Ok(true)
}

pub fn release_interrupted_birth<'a,L,V,R,H>(adopted: Option<AdoptedBirth>,
    source: Option<&'a str>, report: Option<&'a str>, stable: L, validate: V, release: R, recheck: H)
    -> (out: Result<(),String>)
    where H: FnOnce() -> Result<(),String>, L: FnOnce() -> Result<(),String>, V: FnOnce(&'a str) -> Result<(),String>,
        R: FnOnce(&'a str,&'a str) -> Result<(),String>,
    requires stable.requires(()), recheck.requires(()), forall|p:&'a str| validate.requires((p,)),
        forall|s:&'a str,p:&'a str| release.requires((s,p)),
    ensures match adopted {
        Some(AdoptedBirth::InterruptedNotEstablished) =>
            (out.is_err() && stable.ensures((),out)) ||
            (stable.ensures((),Ok(())) && match (source,report) {
                (None,_) => out.is_err() && out->Err_0@ == "birth original source root"@,
                (Some(_),None) => out.is_err() && out->Err_0@ == "birth original report path"@,
                (Some(s),Some(p)) => (out.is_err() && validate.ensures((p,),out)) ||
                    (validate.ensures((p,),Ok(())) && ((out.is_err() && release.ensures((s,p),out)) ||
                        (release.ensures((s,p),Ok(())) && recheck.ensures((),out)))),
            }),
        _ => out == Ok(()),
    },
{
    if let Some(AdoptedBirth::InterruptedNotEstablished) = adopted {
        stable()?;
        let s = match source { Some(s) => s, None => return Err("birth original source root".to_string()) };
        let p = match report { Some(p) => p, None => return Err("birth original report path".to_string()) };
        validate(p)?;
        release(s,p)?;
        recheck()?;
    }
    Ok(())
}

pub fn reconciled_birth<V>(schema: Option<&str>, bound: bool, verify: V)
    -> (out: Result<(),String>)
    where V: FnOnce() -> Result<(),String>,
    requires verify.requires(()),
    ensures if required_text(schema,"chrono-worktree-interrupted-birth/v2") && bound {
        verify.ensures((),out)
    } else { out.is_err() && out->Err_0@ == "interrupted birth reconciliation binding changed"@ },
{
    if !facts::identity_text(schema,"chrono-worktree-interrupted-birth/v2") || !bound {
        return Err("interrupted birth reconciliation binding changed".to_string());
    }
    verify()
}

pub fn birth_report_source(inside: bool, source: Option<&str>) -> (out: Result<&str,String>)
    ensures if !inside {
        out.is_err() && out->Err_0@ == "birth original report is outside registered lifecycle evidence"@
    } else { match source {
        Some(s) => out == Ok(s),
        None => out.is_err() && out->Err_0@ == "birth original source root"@,
    }},
{
    if !inside {
        return Err("birth original report is outside registered lifecycle evidence".to_string());
    }
    match source { Some(s) => Ok(s), None => Err("birth original source root".to_string()) }
}

pub fn seal_enrollment(status: &str, kind: Option<&str>, report: bool) -> (out: Result<(),String>)
    ensures out.is_ok() == (status@ == "active"@ && required_text(kind,"birth") && report),
        out.is_err() ==> out->Err_0@ == "birth enrollment changed before receipt publication"@,
{
    require_match(status == "active" && facts::identity_text(kind,"birth") && report,
        "birth enrollment changed before receipt publication".to_string())
}

/// Keep the exclusive lease for the caller's subsequent cache or terminal handoff.
pub fn finish_recovery<S,L,A,U,B>(owned: bool, state: S, acquire: A, uses: U, birth: B)
    -> (out: Result<Option<L>,String>)
    where A: FnOnce(&S) -> Result<Option<L>,String>,
        U: FnOnce(S,&L) -> Result<S,String>, B: FnOnce(S,&L) -> Result<(),String>,
    requires owned ==> acquire.requires((&state,)) &&
        (forall|l:L| uses.requires((state,&l))) &&
        (forall|s:S,l:L| birth.requires((s,&l))),
    ensures if !owned { out == Ok(None) } else {
        match out {
            Ok(None) => false,
            Ok(Some(l)) => acquire.ensures((&state,),Ok(Some(l))) &&
                (exists|s:S| #[trigger] uses.ensures((state,&l),Ok(s)) && birth.ensures((s,&l),Ok(()))),
            Err(e) => acquire.ensures((&state,),Err(e))
                || (acquire.ensures((&state,),Ok(None)) && e@ == "worktree has live registered consumers; preserve it"@)
                || (exists|l:L| #[trigger] acquire.ensures((&state,),Ok(Some(l))) &&
                    (uses.ensures((state,&l),Err(e)) ||
                        (exists|s:S| #[trigger] uses.ensures((state,&l),Ok(s)) && birth.ensures((s,&l),Err(e))))),
        }
    },
{
    if !owned { return Ok(None); }
    let lease = match acquire(&state)? {
        None => return Err("worktree has live registered consumers; preserve it".to_string()),
        Some(l) => l,
    };
    let next = uses(state,&lease)?;
    birth(next,&lease)?;
    Ok(Some(lease))
}

pub fn finish_route(cache_only: bool, denied: Option<&str>) -> (out: Result<bool,String>)
    ensures match denied {
        Some(error) => out.is_err() && out->Err_0@ == error@,
        None => out == Ok(cache_only),
    },
{
    match denied { Some(error) => Err(error.to_string()), None => Ok(cache_only) }
}

pub fn landing_pin<'a,F>(pin: Option<&'a str>, retained: &str, validate: F) -> (out: Result<(),String>)
    where F: FnOnce(&'a str) -> Result<(),String>,
    requires match pin { Some(p) => validate.requires((p,)), None => true },
    ensures match pin {
        None => out == Ok(()),
        Some(p) => (out.is_err() && validate.ensures((p,),out)) ||
            (validate.ensures((p,),Ok(())) && if p@ == retained@ { out == Ok(()) }
                else { out.is_err() && out->Err_0@ == "verified landing pin differs from retained reference"@ }),
    },
{
    if let Some(p) = pin {
        validate(p)?;
        if p != retained { return Err("verified landing pin differs from retained reference".to_string()); }
    }
    Ok(())
}

pub fn snapshot_artifacts(only: bool, dispose: bool, idle: bool, leased: bool) -> (take: bool)
    ensures take == (only && !dispose && idle && leased),
{
    only && !dispose && idle && leased
}

/// Never probe the report directory or its parents. A generation read error
/// preserves the artifact, while an unsafe path aborts the handoff.
pub fn finish_artifact<T,P,G>(selected: bool, parent: bool, child: bool, path: P, generation: G)
    -> (out: Result<Option<Result<String,String>>,String>)
    where P: FnOnce() -> Result<Option<T>,String>, G: FnOnce(T) -> Result<String,String>,
    requires path.requires(()), forall|p:T| generation.requires((p,)),
    ensures if selected && !parent && !child {
        match out {
            Err(e) => path.ensures((),Err(e)),
            Ok(None) => path.ensures((),Ok(None)),
            Ok(Some(g)) => exists|p:T| #[trigger] path.ensures((),Ok(Some(p))) && generation.ensures((p,),g),
        }
    } else { out == Ok(None) },
{
    if !selected || parent || child { return Ok(None); }
    match path()? { None => Ok(None), Some(p) => Ok(Some(generation(p))) }
}

pub fn previous_terminal<T>(previous: Option<(T,bool)>) -> (history: Option<T>)
    ensures history == match previous { Some((receipt,false)) => Some(receipt), _ => None },
{
    match previous { Some((receipt,false)) => Some(receipt), _ => None }
}

/// Absence is the only metadata result that permits untracked operation.
pub fn retention_inventory<I,F>(policy: Result<(),(bool,String)>, connect: F)
    -> (out: Result<Option<I>,String>)
    where F: FnOnce() -> Result<I,String>,
    requires policy.is_ok() ==> connect.requires(()),
    ensures match policy {
        Err((missing,e)) => out == if missing { Ok(None) } else { Err(e) },
        Ok(()) => match out {
            Ok(Some(i)) => connect.ensures((),Ok(i)),
            Ok(None) => false,
            Err(e) => connect.ensures((),Err(e)),
        },
    },
{
    match policy {
        Err((true,_)) => Ok(None),
        Err((false,e)) => Err(e),
        Ok(()) => Ok(Some(connect()?)),
    }
}

/// Only sessions that accepted explicit read scopes may enter the weak cache.
pub fn retention_session<S,C,O,F,R>(cached: Option<C>, open: O, enable: F, register: R)
    -> (out: Result<C,String>)
    where O: FnOnce() -> Result<S,String>, F: FnOnce(S) -> Result<S,String>, R: FnOnce(S) -> C,
    requires cached.is_none() ==> open.requires(()) &&
        (forall|s:S| enable.requires((s,)) && register.requires((s,))),
    ensures match cached {
        Some(c) => out == Ok(c),
        None => (out.is_err() && open.ensures((),Err(out->Err_0))) ||
            (exists|s:S| #[trigger] open.ensures((),Ok(s)) && match out {
                Err(e) => enable.ensures((s,),Err(e)),
                Ok(c) => exists|ready:S| #[trigger] enable.ensures((s,),Ok(ready)) && register.ensures((ready,),c),
            }),
    },
{
    if let Some(c) = cached { return Ok(c); }
    let session = open()?;
    let ready = enable(session)?;
    Ok(register(ready))
}

/// Both ordinary reads and report references bind the release token to
/// the inventory that actually issued it.
pub fn held_original<I,G,F,B>(inventory: Result<Option<I>,String>, acquire: F, bind: B)
    -> (out: Result<Option<G>,String>)
    where F: FnOnce(&I) -> Result<Option<u64>,String>, B: FnOnce(I,u64) -> G,
    requires match inventory {
        Ok(Some(i)) => acquire.requires((&i,)) && (forall|token:u64| bind.requires((i,token))),
        _ => true,
    },
    ensures match inventory {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(None),
        Ok(Some(i)) => match out {
            Err(e) => acquire.ensures((&i,),Err(e)),
            Ok(None) => acquire.ensures((&i,),Ok(None)),
            Ok(Some(g)) => exists|token:u64| #[trigger] acquire.ensures((&i,),Ok(Some(token))) &&
                bind.ensures((i,token),g),
        },
    },
{
    let owner = match inventory? { None => return Ok(None), Some(i) => i };
    match acquire(&owner)? {
        None => Ok(None),
        Some(token) => Ok(Some(bind(owner,token))),
    }
}

pub fn report_role<F>(slot: &str, hash: F) -> (role: String)
    where F: FnOnce(&str) -> String,
    requires hash.requires((slot,)),
    ensures exists|h:String| #[trigger] hash.ensures((slot,),h) && role@ == "current-report:"@ + h@,
{
    let digest = hash(slot);
    let mut role = "current-report:".to_string();
    role.push_str(digest.as_str());
    role
}

pub fn selected_publication<T,F>(accepted: Result<bool,String>, build: F)
    -> (out: Result<Option<T>,String>)
    where F: FnOnce() -> T,
    requires accepted == Ok(true) ==> build.requires(()),
    ensures match accepted {
        Err(e) => out == Err(e),
        Ok(false) => out == Ok(None),
        Ok(true) => out.is_ok() && out->Ok_0.is_some() && build.ensures((),out->Ok_0.unwrap()),
    },
{
    if accepted? { Ok(Some(build())) } else { Ok(None) }
}

pub fn publication_prefix(directory: &str) -> (prefix: String)
    ensures prefix@ == directory@ + "/"@,
{
    let mut prefix = directory.to_string();
    prefix.push_str("/");
    prefix
}

/// A component prefix includes its final slash. Only a complete prefix
/// can yield a byte offset at which to borrow the member name.
pub fn publication_offset(path: &[u8], prefix: &[u8]) -> (start: Option<usize>)
    ensures start == if prefix.len() > 0 && prefix@[prefix.len()-1] == 47u8
        && rebind::path_within_spec(path@,prefix@) { Some(prefix.len()) } else { None },
        start.is_some() ==> start.unwrap() <= path.len() &&
            path@.take(start.unwrap() as int) == prefix@,
{
    if prefix.len() == 0 || prefix[prefix.len()-1] != 47u8 || !rebind::path_within(path,prefix) {
        return None;
    }
    assert(path@.take(prefix.len() as int) =~= prefix@);
    Some(prefix.len())
}

pub fn publication_member(suffix: Option<&str>) -> (out: Result<String,String>)
    ensures match suffix {
        Some(name) => out.is_ok() && out->Ok_0@ == name@,
        None => out.is_err() && out->Err_0@ == "member outside publication"@,
    },
{
    match suffix {
        Some(name) => Ok(name.to_string()),
        None => Err("member outside publication".to_string()),
    }
}

pub fn replacement_address<T,F>(relative: Result<String,String>, published: &str, reserve: F)
    -> (out: Result<T,String>)
    where F: FnOnce() -> Result<T,String>,
    requires reserve.requires(()),
    ensures match relative {
        Err(e) => out == Err(e),
        Ok(p) => if p@ == published@ { reserve.ensures((),out) }
            else { out.is_err() && out->Err_0@ == "replacement outside publication"@ },
    },
{
    if relative?.as_str() != published {
        return Err("replacement outside publication".to_string());
    }
    reserve()
}

/// Only the admitted path may be opened. Sync the same file after writing
/// all of the original bytes, preserving the first error.
pub fn write_admitted<'a,P,F,O,W,S>(admitted: Result<P,String>, bytes: &'a [u8], open: O, write: W, sync: S)
    -> (out: Result<(),String>)
    where O: FnOnce(P) -> Result<F,String>, W: FnOnce(F,&'a [u8]) -> Result<F,String>,
        S: FnOnce(F) -> Result<(),String>,
    requires admitted.is_ok() ==> open.requires((admitted.unwrap(),)),
        forall|f:F| write.requires((f,bytes)),
        forall|f:F| sync.requires((f,)),
    ensures match admitted {
        Err(e) => out == Err(e),
        Ok(p) => (out.is_err() && open.ensures((p,),Err(out->Err_0))) ||
            (exists|f:F| #[trigger] open.ensures((p,),Ok(f)) &&
                ((out.is_err() && write.ensures((f,bytes),Err(out->Err_0))) ||
                    (exists|written:F| #[trigger] write.ensures((f,bytes),Ok(written)) &&
                        sync.ensures((written,),out)))),
    },
{
    let file = open(admitted?)?;
    let written = write(file,bytes)?;
    sync(written)
}

pub fn finish_publication<F>(open: &mut bool, complete: F) -> (out: Result<(),String>)
    where F: FnOnce() -> Result<(),String>,
    requires complete.requires(()),
    ensures !*final(open), complete.ensures((),out),
{
    *open = false;
    complete()
}

pub fn close_unfinished<F>(open: bool, close: F) -> (out: Result<(),String>)
    where F: FnOnce() -> Result<(),String>,
    requires open ==> close.requires(()),
    ensures if open { close.ensures((),out) } else { out == Ok(()) },
{
    if open { close() } else { Ok(()) }
}

pub fn create_output<I,P,A,D,F>(inventory: Result<Option<I>,String>, directory: bool,
    adopted: A, mkdir: D, file: F) -> (out: Result<Option<P>,String>)
    where A: FnOnce(I,bool) -> Result<Option<P>,String>, D: FnOnce() -> Result<(),String>,
        F: FnOnce() -> Result<(),String>,
    requires match inventory {
        Err(_) => true,
        Ok(Some(i)) => adopted.requires((i,directory)),
        Ok(None) => if directory { mkdir.requires(()) } else { file.requires(()) },
    },
    ensures match inventory {
        Err(e) => out == Err(e),
        Ok(Some(i)) => adopted.ensures((i,directory),out),
        Ok(None) => match out {
            Ok(Some(_)) => false,
            Ok(None) => if directory { mkdir.ensures((),Ok(())) } else { file.ensures((),Ok(())) },
            Err(e) => if directory { mkdir.ensures((),Err(e)) } else { file.ensures((),Err(e)) },
        },
    },
{
    if let Some(owner) = inventory? { return adopted(owner,directory); }
    if directory { mkdir()?; } else { file()?; }
    Ok(None)
}

pub fn copy_original<P,C,F>(publication: Option<P>, copy: C, plain: F) -> (out: Result<(),String>)
    where C: FnOnce(P) -> Result<(),String>, F: FnOnce() -> Result<(),String>,
    requires match publication { Some(p) => copy.requires((p,)), None => plain.requires(()) },
    ensures match publication { Some(p) => copy.ensures((p,),out), None => plain.ensures((),out) },
{
    match publication { Some(p) => copy(p), None => plain() }
}

pub enum RetentionScope<'a> {
    Inputs,
    Output(&'a str),
    Publication(&'a str),
}

pub fn scope_fields<'a>(scope: RetentionScope<'a>) -> (fields: (Option<&'a str>,bool))
    ensures fields == match scope {
        RetentionScope::Inputs => (None,true),
        RetentionScope::Output(path) => (Some(path),false),
        RetentionScope::Publication(path) => (Some(path),true),
    },
{
    match scope {
        RetentionScope::Inputs => (None,true),
        RetentionScope::Output(p) => (Some(p),false),
        RetentionScope::Publication(p) => (Some(p),true),
    }
}

/// OS paths outside the root and non-UTF-8 paths have distinct diagnostics.
pub fn relative_output<'a,F>(relative: Option<Option<&'a str>>, validate: F) -> (out: Result<String,String>)
    where F: FnOnce(&'a str) -> Result<(),String>,
    requires forall|s:&'a str| validate.requires((s,)),
    ensures match relative {
        None => out.is_err() && out->Err_0@ == "output outside adopted host"@,
        Some(None) => out.is_err() && out->Err_0@ == "output path UTF8"@,
        Some(Some(p)) => match out {
            Ok(text) => text@ == p@ && validate.ensures((p,),Ok(())),
            Err(e) => validate.ensures((p,),Err(e)),
        },
    },
{
    match relative {
        None => Err("output outside adopted host".to_string()),
        Some(None) => Err("output path UTF8".to_string()),
        Some(Some(p)) => { validate(p)?; Ok(p.to_string()) },
    }
}

pub fn output_fragment(bytes: &[u8]) -> (valid: bool)
    ensures valid == (forall|i:int| 0 <= i < bytes.len() ==> #[trigger] bytes@[i] != 47),
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|k:int| 0 <= k < i ==> #[trigger] bytes@[k] != 47,
        decreases bytes.len() - i,
    {
        if bytes[i] == b'/' { return false; }
        i += 1;
    }
    true
}

pub fn output_address(prefix: &[u8], suffix: &[u8]) -> (out: Result<(),String>)
    ensures out.is_ok() == ((forall|i:int| 0 <= i < prefix.len() ==> #[trigger] prefix@[i] != 47)
        && (forall|j:int| 0 <= j < suffix.len() ==> #[trigger] suffix@[j] != 47)),
        out.is_err() ==> out->Err_0@ == "output address prefix/suffix"@,
{
    if !output_fragment(prefix) || !output_fragment(suffix) {
        return Err("output address prefix/suffix".to_string());
    }
    Ok(())
}

/// A create collision may reopen an existing file only for an unpinned lease.
pub fn open_ownership<T,C,O>(create: bool, pinned: bool, new_file: C, existing: O)
    -> (out: Result<T,String>)
    where C: FnOnce() -> Result<T,(bool,String)>, O: FnOnce(bool) -> Result<T,String>,
    requires new_file.requires(()), existing.requires((true,)), existing.requires((false,)),
    ensures if !create { existing.ensures((false,),out) } else {
        (match out {
            Ok(f) => new_file.ensures((),Ok(f)),
            Err(e) => new_file.ensures((),Err((false,e))) ||
                (pinned && new_file.ensures((),Err((true,e)))),
        }) || (!pinned && existing.ensures((true,),out) &&
             exists|e:String| #[trigger] new_file.ensures((),Err((true,e))))
    },
{
    if !create { return existing(false); }
    match new_file() {
        Ok(f) => Ok(f),
        Err((true,_)) if !pinned => existing(true),
        Err((_,e)) => Err(e),
    }
}

pub fn lease_binding<F>(expected: Option<&str>, observed: &str, pathname: F)
    -> (out: Result<(),String>)
    where F: FnOnce() -> Result<String,String>,
    requires pathname.requires(()),
    ensures if expected.is_some() && expected.unwrap()@ != observed@ {
        out.is_err() && out->Err_0@ == "ownership lease identity changed; preserve work"@
    } else {
        (out.is_err() && pathname.ensures((),Err(out->Err_0))) ||
        (exists|p:String| #[trigger] pathname.ensures((),Ok(p)) &&
            if p@ == observed@ { out.is_ok() } else {
                out.is_err() && out->Err_0@ == "ownership lease identity changed; preserve work"@
            })
    },
{
    if !ownership::lease_identity(expected,observed) ||
        !ownership::lease_identity(Some(observed),pathname()?.as_str()) {
        return Err("ownership lease identity changed; preserve work".to_string());
    }
    Ok(())
}

pub fn stable_ownership<F>(directory: bool, file: bool, dir: bool, expected: &str, inode: F)
    -> (out: Result<(),String>)
    where F: FnOnce() -> String,
    requires inode.requires(()),
    ensures
        out.is_err() ==> out->Err_0@ == "held ownership lease identity changed"@,
        if dir == directory && file != directory {
            exists|id:String| #[trigger] inode.ensures((),id) && out.is_ok() == (id@ == expected@)
        } else { out.is_err() },
{
    if !ownership::lease_kind(directory,file,dir) ||
        !ownership::lease_identity(Some(expected),inode().as_str()) {
        return Err("held ownership lease identity changed".to_string());
    }
    Ok(())
}

pub fn checked_capability<T,E,F>(stable: Result<(),E>, duplicate: F) -> (out: Result<T,E>)
    where F: FnOnce() -> Result<T,E>,
    requires stable.is_ok() ==> duplicate.requires(()),
    ensures match stable { Err(e) => out == Err(e), Ok(()) => duplicate.ensures((),out) },
{
    stable?;
    duplicate()
}

pub fn held_lease<T,F>(lease: T, validate: F) -> (out: Result<T,String>)
    where F: FnOnce(&T) -> Result<(),String>,
    requires validate.requires((&lease,)),
    ensures match out {
        Ok(t) => t == lease && validate.ensures((&lease,),Ok(())),
        Err(e) => validate.ensures((&lease,),Err(e)),
    },
{
    validate(&lease)?;
    Ok(lease)
}

pub fn locking_mode<T,X,S>(exclusive: bool, write: X, read: S) -> (out: T)
    where X: FnOnce() -> T, S: FnOnce() -> T,
    requires if exclusive { write.requires(()) } else { read.requires(()) },
    ensures if exclusive { write.ensures((),out) } else { read.ensures((),out) },
{
    if exclusive { write() } else { read() }
}

pub fn machine_lock<T,F>(inherited: Result<bool,String>, lock: F) -> (out: Result<T,String>)
    where F: FnOnce() -> Result<T,String>,
    requires inherited == Ok(false) ==> lock.requires(()),
    ensures match inherited {
        Err(e) => out == Err(e),
        Ok(true) => out.is_err() && out->Err_0@ == "nested machine cleanup refused; preserve work"@,
        Ok(false) => lock.ensures((),out),
    },
{
    if inherited? { return Err("nested machine cleanup refused; preserve work".to_string()); }
    lock()
}

pub fn copy_start<E,A>(fd: i32, alias: A) -> (out: Result<i32,E>)
    where A: FnOnce() -> E,
    requires fd < 3 ==> alias.requires(()),
    ensures if fd < 3 { out.is_err() && alias.ensures((),out->Err_0) } else { out == Ok(202) },
{
    if fd < 3 { Err(alias()) } else { Ok(202) }
}

pub fn copy_capability<T,E,R>(first: Result<(T,i32),E>, retry: R) -> (out: Result<T,E>)
    where R: FnOnce(i32) -> Result<T,E>,
    requires retry.requires((256,)),
    ensures match first {
        Err(e) => out == Err(e),
        Ok((copy,n)) => if n == 255 { retry.ensures((256,),out) } else { out == Ok(copy) },
    },
{
    let (copy,n) = first?;
    if process_fds::reserved_copy(n) { retry(256) } else { Ok(copy) }
}

pub fn keep_capability_scope(id: u64, removed: u64) -> (keep: bool)
    ensures keep == (id != removed),
{
    id != removed
}

pub fn directory_identity(device: u64, inode: u64, target_device: u64, target_inode: u64)
    -> (same: bool)
    ensures same == (device == target_device && inode == target_inode),
{
    device == target_device && inode == target_inode
}

pub fn descriptor_environment(text: Option<Option<&str>>) -> (out: Result<Option<&str>,String>)
    ensures match text {
        None => out == Ok(None),
        Some(None) => out.is_err() && out->Err_0@ == "ownership list is not UTF-8"@,
        Some(Some(list)) => out == Ok(Some(list)),
    },
{
    match text {
        None => Ok(None),
        Some(None) => Err("ownership list is not UTF-8".to_string()),
        Some(Some(list)) => Ok(Some(list)),
    }
}

/// Each observation is either end of list, a malformed field, or a parsed
/// number. Preserve the input order and stop at the first bad field.
pub fn inherited_descriptors<I:AttemptSource<(),Option<Option<i32>>>>(source:&mut I)
    -> (out:Result<Vec<i32>,String>)
    requires forall|fd:i32| I::retry(Some(Some(fd))),
    ensures ({
        let start=old(source).history().len() as int;
        let h=final(source).history();
        let end=h.len()-1;
        start<=end && h.take(start)==old(source).history() &&
        (forall|i:int| start<=i<end ==> ((#[trigger] h[i]).1 matches Some(Some(fd)) && fd>=3 &&
            forall|j:int| start<=j<i ==> (#[trigger] h[j]).1!=Some(Some(fd)))) &&
        match out {
            Ok(fds)=>h.last().1.is_none() && fds.len()==end-start &&
                forall|i:int| 0<=i<fds.len() ==> h[start+i].1==Some(Some(#[trigger] fds@[i])),
            Err(e)=>match h.last().1 {
                None=>false,
                Some(None)=>e@=="invalid ownership descriptor"@,
                Some(Some(fd))=>e@=="invalid or duplicate ownership descriptor"@ &&
                    (fd<3 || exists|i:int| start<=i<end && (#[trigger] h[i]).1==Some(Some(fd))),
            },
        }
    }),
{
    let mut seen=process_fds::descriptor_set();
    let mut fds=Vec::<i32>::new();
    let ghost start=source.history().len() as int;
    assert(source.history().take(start) =~= source.history());
    loop
        invariant
            forall|fd:i32| I::retry(Some(Some(fd))),
            start==old(source).history().len(), source.history().take(start)==old(source).history(),
            source.history().len()==start+fds.len(),
            vstd::std_specs::btree::btree_set_inv(&seen),
            forall|fd:i32| seen@.contains(fd) <==>
                exists|i:int| start<=i<source.history().len() &&
                    (#[trigger] source.history()[i]).1==Some(Some(fd)),
            forall|i:int| 0<=i<fds.len() ==> source.history()[start+i].1==Some(Some(#[trigger] fds@[i])),
            forall|i:int| start<=i<source.history().len() ==>
                ((#[trigger] source.history()[i]).1 matches Some(Some(fd)) && fd>=3 &&
                forall|j:int| start<=j<i ==> (#[trigger] source.history()[j]).1!=Some(Some(fd))),
        decreases source.remaining(),
    {
        let ghost prior=source.history();
        let item=source.attempt(());
        assert(source.history().take(start) =~= prior.take(start));
        assert(source.history().last().1==item);
        let Some(parsed)=item else {return Ok(fds);};
        let Some(fd)=parsed else {return Err("invalid ownership descriptor".to_string());};
        let ghost before=seen@;
        if !process_fds::insert_descriptor(&mut seen,fd) {
            proof {
                if fd>=3 {
                    assert(before.contains(fd));
                    let i=choose|i:int| start<=i<prior.len() && (#[trigger] prior[i]).1==Some(Some(fd));
                    assert(source.history()[i].1==Some(Some(fd)));
                }
            }
            return Err("invalid or duplicate ownership descriptor".to_string());
        }
        assert(!before.contains(fd));
        fds.push(fd);
        assert forall|n:i32| seen@.contains(n) <==>
            exists|i:int| start<=i<source.history().len() &&
                (#[trigger] source.history()[i]).1==Some(Some(n)) by {
            if n==fd { assert(source.history()[prior.len() as int].1==Some(Some(n))); }
            else if before.contains(n) {
                let i=choose|i:int| start<=i<prior.len() && (#[trigger] prior[i]).1==Some(Some(n));
                assert(source.history()[i].1==Some(Some(n)));
            }
        }
    }
}

pub fn unbound_descriptors(bound: bool) -> (out: Result<(),String>)
    ensures out.is_ok() == !bound,
        out.is_err() ==> out->Err_0@ == "ownership descriptors already bound"@,
{
    if bound { Err("ownership descriptors already bound".to_string()) } else { Ok(()) }
}

/// The child must hide every original before making a duplicate inheritable.
pub fn child_flags<E,O,C>(originals: usize, copies: usize, hide_original: O, expose_copy: C) -> (out: Result<(),E>)
    where O: Fn(usize) -> Result<(),E>, C: Fn(usize) -> Result<(),E>,
    requires forall|i:usize| i < originals ==> hide_original.requires((i,)),
        forall|i:usize| i < copies ==> expose_copy.requires((i,)),
    ensures
        out.is_ok() ==> (forall|i:usize| i < originals ==> hide_original.ensures((i,),Ok(()))) &&
            (forall|i:usize| i < copies ==> expose_copy.ensures((i,),Ok(()))),
        out.is_err() ==> (exists|i:usize| i < originals && hide_original.ensures((i,),out) &&
            (forall|j:usize| j < i ==> hide_original.ensures((j,),Ok(())))) ||
            ((forall|i:usize| i < originals ==> hide_original.ensures((i,),Ok(()))) &&
             exists|i:usize| i < copies && expose_copy.ensures((i,),out) &&
                (forall|j:usize| j < i ==> expose_copy.ensures((j,),Ok(())))),
{
    let mut i = 0;
    while i < originals
        invariant i <= originals, forall|j:usize| j < originals ==> hide_original.requires((j,)),
            forall|j:usize| j < i ==> hide_original.ensures((j,),Ok(())),
        decreases originals - i,
    {
        hide_original(i)?;
        i += 1;
    }
    let mut j = 0;
    while j < copies
        invariant j <= copies, forall|k:usize| k < copies ==> expose_copy.requires((k,)),
            forall|k:usize| k < j ==> expose_copy.ensures((k,),Ok(())),
            forall|k:usize| k < originals ==> hide_original.ensures((k,),Ok(())),
        decreases copies - j,
    {
        expose_copy(j)?;
        j += 1;
    }
    Ok(())
}

/// A live maintenance round always forwards its capabilities. The
/// command-line marker additionally requires a policy or an inherited context.
pub fn maintenance_carrier<P,C>(active: bool, policy: P, context: C)
    -> (out: Result<Option<bool>,String>)
    where P: FnOnce() -> Result<bool,String>, C: FnOnce() -> bool,
    requires active ==> policy.requires(()) && context.requires(()),
    ensures if !active { out == Ok(None) } else {
        match out {
            Err(e) => policy.ensures((),Err(e)),
            Ok(None) => false,
            Ok(Some(flag)) => (flag && policy.ensures((),Ok(true))) ||
                (policy.ensures((),Ok(false)) && context.ensures((),flag)),
        }
    },
{
    if !active { return Ok(None); }
    Ok(Some(policy()? || context()))
}

pub fn session_line<W>(read: Result<usize,String>, line: String, wait: W)
    -> (out: Result<String,String>)
    where W: FnOnce() -> Result<String,String>,
    requires read == Ok(0) ==> wait.requires(()),
    ensures match read {
        Err(e) => out == Err(e),
        Ok(n) => if n == 0 {
            out.is_err() && (wait.ensures((),Ok(out->Err_0)) || wait.ensures((),Err(out->Err_0)))
        } else { out == Ok(line) },
    },
{
    if read? == 0 { return Err(wait()?); }
    Ok(line)
}

pub fn session_request<S,T,F,R>(state: S, send: F, response: R) -> (out: Result<T,String>)
    where F: FnOnce(S) -> Result<S,String>, R: FnOnce(S) -> Result<T,String>,
    requires send.requires((state,)), forall|s:S| response.requires((s,)),
    ensures (out.is_err() && send.ensures((state,),Err(out->Err_0))) ||
        (exists|s:S| #[trigger] send.ensures((state,),Ok(s)) && response.ensures((s,),out)),
{
    let sent = send(state)?;
    response(sent)
}

/// The wire decoder reports the original response on a length or shape mismatch.
pub fn stream_original<'a,S,W,R>(ready: Result<S,String>, bytes: &'a [u8], write: W, response: R)
    -> (out: Result<bool,String>)
    where W: FnOnce(S,&'a [u8]) -> Result<S,String>, R: FnOnce(S) -> Result<bool,String>,
    requires forall|s:S| write.requires((s,bytes)), forall|s:S| response.requires((s,)),
    ensures match ready {
        Err(e) => out == Err(e),
        Ok(s) => (out.is_err() && write.ensures((s,bytes),Err(out->Err_0))) ||
            (exists|t:S| #[trigger] write.ensures((s,bytes),Ok(t)) && response.ensures((t,),out)),
    },
{
    let sent = write(ready?,bytes)?;
    response(sent)
}

pub fn stream_ready<T,M,E>(session: T, length: usize, accepts: M, explain: E)
    -> (out: Result<T,String>)
    where M: FnOnce(usize) -> bool, E: FnOnce() -> String,
    requires accepts.requires((length,)), explain.requires(()),
    ensures match out {
        Ok(s) => s == session && accepts.ensures((length,),true),
        Err(e) => accepts.ensures((length,),false) && explain.ensures((),e),
    },
{
    if accepts(length) { Ok(session) } else { Err(explain()) }
}

/// Keep the inherited, scoped and caller-supplied file descriptions in
/// order. No child environment is installed until all copies succeed.
pub fn gather_descriptors<S,E,L,X>(inherited: Result<S,E>, local: L, extra: X)
    -> (out: Result<S,E>)
    where L: FnOnce(S) -> Result<S,E>, X: FnOnce(S) -> Result<S,E>,
    requires forall|s:S| local.requires((s,)) && extra.requires((s,)),
    ensures match inherited {
        Err(e) => out == Err(e),
        Ok(s) => (out.is_err() && local.ensures((s,),out)) ||
            (exists|next:S| #[trigger] local.ensures((s,),Ok(next)) && extra.ensures((next,),out)),
    },
{
    let scoped = local(inherited?)?;
    extra(scoped)
}

pub fn forward_carrier<C,S,T,F,R>(command: C, copies: Vec<S>, install: F, remove: R) -> (out: Option<T>)
    where F: FnOnce(C,Vec<S>) -> T, R: FnOnce(C) -> (),
    requires if copies.len() == 0 { remove.requires((command,)) } else { install.requires((command,copies)) },
    ensures if copies.len() == 0 { out == None && remove.ensures((command,),()) }
        else { out.is_some() && install.ensures((command,copies),out.unwrap()) },
{
    if copies.is_empty() {
        remove(command);
        None
    } else { Some(install(command,copies)) }
}

pub fn search_scopes<F:FnOnce()->Result<bool,String>>(inherited:Result<bool,String>, local:F)
    -> (out:Result<bool,String>)
    requires inherited==Ok(false) ==> local.requires(()),
    ensures if inherited==Ok(false) {local.ensures((),out)} else {out==inherited},
{
    if inherited? { Ok(true) } else { local() }
}

pub fn carried_directory<F>(count: usize, inspect: F) -> (out: Result<bool,String>)
    where F: Fn(usize) -> Result<bool,String>,
    requires forall|i:usize| i < count ==> inspect.requires((i,)),
    ensures if out == Ok(false) {
        forall|i:usize| i < count ==> inspect.ensures((i,),Ok(false))
    } else {
        exists|i:usize| i < count && inspect.ensures((i,),out) &&
            (forall|j:usize| j < i ==> inspect.ensures((j,),Ok(false)))
    },
{
    let mut i = 0;
    while i < count
        invariant i <= count,
            forall|j:usize| j < count ==> inspect.requires((j,)),
            forall|j:usize| j < i ==> inspect.ensures((j,),Ok(false)),
        decreases count - i,
    {
        if inspect(i)? { return Ok(true); }
        i += 1;
    }
    Ok(false)
}

/// Proof view of an external run with a terminating event. Events and
/// effects are ghost sequences; the native source reads one item at a time.
pub trait WaitSource<E,A> {
    spec fn events(&self) -> Seq<E>;
    spec fn cursor(&self) -> nat;
    spec fn effects(&self) -> Seq<A>;

    fn receive_event(&mut self) -> (event: E)
        requires old(self).cursor() < old(self).events().len(),
        ensures
            final(self).events() == old(self).events(),
            final(self).cursor() == old(self).cursor() + 1,
            final(self).effects() == old(self).effects(),
            event == old(self).events()[old(self).cursor() as int];

    fn apply_event(&mut self, action: A)
        ensures
            final(self).events() == old(self).events(),
            final(self).cursor() == old(self).cursor(),
            final(self).effects() == old(self).effects().push(action);
}

pub enum LeaseEvent { Acquired, Interrupted, Contended(u128), Failed(String) }
pub enum LeaseStop { Acquired, Unavailable, Expired, Failed(String) }
pub enum LeaseAction { Retry, Pause(u64), Stop(LeaseStop) }

pub open spec fn lock_action(event: LeaseEvent, bound: Option<u128>) -> LeaseAction {
    match event {
        LeaseEvent::Acquired => LeaseAction::Stop(LeaseStop::Acquired),
        LeaseEvent::Failed(e) => LeaseAction::Stop(LeaseStop::Failed(e)),
        LeaseEvent::Interrupted => LeaseAction::Retry,
        LeaseEvent::Contended(elapsed) => match bound {
            None => LeaseAction::Stop(LeaseStop::Unavailable),
            Some(limit) => if elapsed >= limit { LeaseAction::Stop(LeaseStop::Expired) }
                else { LeaseAction::Pause(if limit - elapsed < 10_000_000 {
                    (limit - elapsed) as u64
                } else { 10_000_000 }) },
        },
    }
}

pub fn next_lock_action(event: LeaseEvent, bound: Option<u128>) -> (action: LeaseAction)
    ensures action == lock_action(event,bound),
{
    match event {
        LeaseEvent::Acquired => LeaseAction::Stop(LeaseStop::Acquired),
        LeaseEvent::Failed(e) => LeaseAction::Stop(LeaseStop::Failed(e)),
        LeaseEvent::Interrupted => LeaseAction::Retry,
        LeaseEvent::Contended(elapsed) => {
            let limit = match bound {
                Some(n) => n,
                None => return LeaseAction::Stop(LeaseStop::Unavailable),
            };
            if elapsed >= limit { return LeaseAction::Stop(LeaseStop::Expired); }
            let remaining = limit - elapsed;
            LeaseAction::Pause(if remaining > 10_000_000 { 10_000_000 } else { remaining as u64 })
        },
    }
}

pub open spec fn pauses(events: Seq<LeaseEvent>, bound: Option<u128>) -> Seq<u64>
    decreases events.len(),
{
    if events.len() == 0 { Seq::empty() } else {
        let prior = pauses(events.drop_last(),bound);
        match lock_action(events.last(),bound) {
            LeaseAction::Pause(n) => prior.push(n),
            _ => prior,
        }
    }
}

/// Use the first stopping result. Interruptions neither sleep nor consume a
/// contention timeout. The clock and kernel determine which runs terminate.
pub fn wait_lease<I: WaitSource<LeaseEvent,u64>>(io: &mut I, bound: Option<u128>)
    -> (end: LeaseStop)
    requires exists|k:int| old(io).cursor() <= k < old(io).events().len() &&
        (#[trigger] lock_action(old(io).events()[k],bound)) is Stop,
    ensures
        final(io).events() == old(io).events(),
        old(io).cursor() < final(io).cursor() <= old(io).events().len(),
        lock_action(old(io).events()[final(io).cursor()-1],bound) == LeaseAction::Stop(end),
        forall|k:int| old(io).cursor() <= k < final(io).cursor()-1 ==>
            !((#[trigger] lock_action(old(io).events()[k],bound)) is Stop),
        final(io).effects() == old(io).effects() + pauses(
            old(io).events().subrange(old(io).cursor() as int,final(io).cursor()-1),bound),
{
    let ghost start = io.cursor() as int;
    let ghost events = io.events();
    let ghost stop = choose|k:int| start <= k < events.len() && (#[trigger] lock_action(events[k],bound)) is Stop;
    assert(events.subrange(start,start) =~= Seq::<LeaseEvent>::empty());
    loop
        invariant
            io.events() == events, events == old(io).events(), start == old(io).cursor(),
            start <= io.cursor() <= stop < events.len(),
            lock_action(events[stop],bound) is Stop,
            forall|k:int| start <= k < io.cursor() ==> !((#[trigger] lock_action(events[k],bound)) is Stop),
            io.effects() == old(io).effects() + pauses(events.subrange(start,io.cursor() as int),bound),
        decreases stop - io.cursor(),
    {
        let ghost i = io.cursor() as int;
        let event = io.receive_event();
        match next_lock_action(event,bound) {
            LeaseAction::Stop(end) => return end,
            LeaseAction::Pause(n) => io.apply_event(n),
            LeaseAction::Retry => (),
        }
        proof {
            let before = events.subrange(start,i);
            let prefix = events.subrange(start,i+1);
            assert(prefix.drop_last() =~= before);
            assert(prefix.last() == events[i]);
            assert(io.effects() =~= old(io).effects() + pauses(prefix,bound));
        }
    }
}

pub fn finish_lease<T,H,B>(end: LeaseStop, hold: H, busy: B)
    -> (out: Result<Option<T>,String>)
    where H: FnOnce() -> Result<T,String>, B: FnOnce() -> String,
    requires hold.requires(()), busy.requires(()),
    ensures match end {
        LeaseStop::Acquired => match out {
            Ok(Some(t)) => hold.ensures((),Ok(t)),
            Ok(None) => false,
            Err(e) => hold.ensures((),Err(e)),
        },
        LeaseStop::Unavailable => out == Ok(None),
        LeaseStop::Expired => out.is_err() && busy.ensures((),out->Err_0),
        LeaseStop::Failed(e) => out == Err(e),
    },
{
    match end {
        LeaseStop::Acquired => Ok(Some(hold()?)),
        LeaseStop::Unavailable => Ok(None),
        LeaseStop::Expired => Err(busy()),
        LeaseStop::Failed(e) => Err(e),
    }
}

pub enum MaintenanceEvent<T> { Observation(T), Complete(Result<T,String>) }


/// Emit each row before reading the next frame. A read or decoding error
/// terminates the run just like an explicit error reply from the owner.
pub fn observe_rows<T,I: WaitSource<MaintenanceEvent<T>,T>>(io: &mut I)
    -> (out: Result<T,String>)
    requires exists|k:int| old(io).cursor() <= k < old(io).events().len() &&
        (#[trigger] old(io).events()[k]) is Complete,
    ensures
        final(io).events() == old(io).events(),
        old(io).cursor() < final(io).cursor() <= old(io).events().len(),
        old(io).events()[final(io).cursor()-1] == MaintenanceEvent::Complete(out),
        final(io).effects().len() == old(io).effects().len() + final(io).cursor() - old(io).cursor() - 1,
        final(io).effects().take(old(io).effects().len() as int) == old(io).effects(),
        forall|k:int| old(io).cursor() <= k < final(io).cursor()-1 ==>
            #[trigger] old(io).events()[k] == MaintenanceEvent::Observation(
                final(io).effects()[old(io).effects().len() + k - old(io).cursor()]),
{
    let ghost start = io.cursor() as int;
    let ghost prior = io.effects();
    let ghost events = io.events();
    let ghost stop = choose|k:int| start <= k < events.len() && (#[trigger] events[k]) is Complete;
    assert(prior.take(prior.len() as int) =~= prior);
    loop
        invariant
            io.events() == events, events == old(io).events(), start == old(io).cursor(),
            prior == old(io).effects(),
            start <= io.cursor() <= stop < events.len(), events[stop] is Complete,
            io.effects().len() == prior.len() + io.cursor() - start,
            io.effects().take(prior.len() as int) == prior,
            forall|k:int| start <= k < io.cursor() ==>
                #[trigger] events[k] == MaintenanceEvent::Observation(io.effects()[prior.len() + k - start]),
        decreases stop - io.cursor(),
    {
        match io.receive_event() {
            MaintenanceEvent::Observation(row) => io.apply_event(row),
            MaintenanceEvent::Complete(result) => return result,
        }
        assert(io.effects().take(prior.len() as int) =~= prior);
    }
}

/// The native iterator yields the SCM_RIGHTS descriptors in wire order.
pub trait Rights<T> {
    spec fn pending(&self) -> Seq<T>;
    fn next_right(&mut self) -> (fd: Option<T>)
        ensures match fd {
            None => old(self).pending().len() == 0,
            Some(t) => old(self).pending().len() > 0 && t == old(self).pending()[0]
                && final(self).pending() == old(self).pending().drop_first(),
        };
}

/// Reject an invalid marker before consuming any rights. Secure each
/// descriptor before retaining it or fetching the next one.
pub fn receive_rights<T,I: Rights<T>,F>(bytes: usize, marker: u8, truncated: bool,
    received: Vec<T>, iter: I, secure: F) -> (out: Result<Vec<T>,String>)
    where F: Fn(&T) -> Result<(),String>,
    requires forall|t:T| secure.requires((&t,)),
    ensures
        if bytes != 1 || marker != 1 || truncated {
            out.is_err() && (out->Err_0)@ == "invalid removal descriptor transfer"@
        } else {
            match out {
                Ok(all) => all@ == received@ + iter.pending() &&
                    forall|j:int| 0 <= j < iter.pending().len() ==>
                        #[trigger] secure.ensures((&iter.pending()[j],),Ok(())),
                Err(e) => exists|k:int| 0 <= k < iter.pending().len() &&
                    #[trigger] secure.ensures((&iter.pending()[k],),Err(e)) &&
                    (forall|j:int| 0 <= j < k ==> #[trigger] secure.ensures((&iter.pending()[j],),Ok(()))),
            }
        },
{
    match retention_session::check_descriptor_marker(bytes,marker,truncated) {
        Err(e) => return Err(e.to_string()),
        Ok(()) => (),
    }
    let ghost original = received@;
    let ghost rights = iter.pending();
    let mut collected = received;
    let mut source = iter;
    let ghost mut n: int = 0;
    assert(rights.take(n) =~= Seq::<T>::empty());
    assert(rights.skip(n) =~= rights);
    loop
        invariant
            original == received@, rights == iter.pending(),
            bytes == 1, marker == 1, !truncated,
            0 <= n <= rights.len(), source.pending() == rights.skip(n),
            collected@ == original + rights.take(n),
            forall|t:T| secure.requires((&t,)),
            forall|j:int| 0 <= j < n ==> #[trigger] secure.ensures((&rights[j],),Ok(())),
        decreases rights.len() - n,
    {
        let fd = match source.next_right() {
            None => {
                assert(rights.take(n) =~= rights);
                return Ok(collected);
            },
            Some(fd) => fd,
        };
        assert(fd == rights[n]);
        secure(&fd)?;
        collected.push(fd);
        proof {
            assert(source.pending() =~= rights.skip(n+1));
            assert(collected@ =~= original + rights.take(n+1));
            n = n + 1;
        }
    }
}

#[verifier::prophetic]
pub open spec fn transfer_step<T,S,Q,R>(state: S, prior: Vec<T>, query: Q, receive: R,
    out: Result<(S,Vec<T>,bool),String>) -> bool
    where Q: Fn(S,usize) -> Result<(S,usize),String>,
        R: Fn(&S,Vec<T>) -> Result<Vec<T>,String>,
{
    (out.is_err() && query.ensures((state,prior.len()),Err(out->Err_0))) ||
    exists|s:S,n:usize| #[trigger] query.ensures((state,prior.len()),Ok((s,n))) &&
        if n > 32 {
            out.is_err() && (out->Err_0)@ == "invalid removal descriptor count"@
        } else if n == 0 {
            out == Ok((s,prior,true))
        } else {
            (out.is_err() && receive.ensures((&s,prior),Err(out->Err_0))) ||
            exists|all:Vec<T>| #[trigger] receive.ensures((&s,prior),Ok(all)) &&
                if all.len() != prior.len() + n {
                    out.is_err() && (out->Err_0)@ == "incomplete removal descriptor transfer"@
                } else {
                    out == Ok((s,all,n < 32))
                }
        }
}

pub fn descriptor_batch<T,S,Q,R>(state: S, prior: Vec<T>, query: &Q, receive: &R)
    -> (out: Result<(S,Vec<T>,bool),String>)
    where Q: Fn(S,usize) -> Result<(S,usize),String>,
        R: Fn(&S,Vec<T>) -> Result<Vec<T>,String>,
    requires
        query.requires((state,prior.len())),
        forall|s:S| receive.requires((&s,prior)),
        forall|s:S,all:Vec<T>| #[trigger] receive.ensures((&s,prior),Ok(all)) ==>
            prior.len() <= all.len() && all@.take(prior.len() as int) == prior@,
    ensures
        transfer_step(state,prior,*query,*receive,out),
        out matches Ok((_,all,done)) ==> all@.take(prior.len() as int) == prior@ &&
            (!done ==> all.len() == prior.len() + 32),
{
    let offset = prior.len();
    let (session,count) = query(state,offset)?;
    match retention_session::read_descriptor_batch(count) {
        Err(e) => return Err(e.to_string()),
        Ok(false) => {
            assert(prior@.take(prior.len() as int) =~= prior@);
            return Ok((session,prior,true));
        },
        Ok(true) => (),
    }
    let all = receive(&session,prior)?;
    match retention_session::batch_finished(count,all.len() - offset) {
        Err(e) => Err(e.to_string()),
        Ok(done) => Ok((session,all,done)),
    }
}

#[verifier::prophetic]
pub open spec fn transfer_history<T,S,Q,R>(initial: S, query: Q, receive: R,
    h: Seq<(S,Vec<T>)>, out: Result<Vec<T>,String>) -> bool
    where Q: Fn(S,usize) -> Result<(S,usize),String>,
        R: Fn(&S,Vec<T>) -> Result<Vec<T>,String>,
{
    h.len() > 0 && h[0].0 == initial && h[0].1.len() == 0 &&
        (forall|i:int| 0 <= i < h.len()-1 ==>
            #[trigger] transfer_step(h[i].0,h[i].1,query,receive,Ok((h[i+1].0,h[i+1].1,false))) &&
            h[i+1].1.len() == h[i].1.len() + 32 && h[i+1].1@.take(h[i].1.len() as int) == h[i].1@)
        && match out {
            Err(e) => transfer_step(h.last().0,h.last().1,query,receive,Err(e)),
            Ok(all) => exists|s:S| #[trigger] transfer_step(h.last().0,h.last().1,query,receive,Ok((s,all,true))),
        }
}

/// Every continuation consumes a full batch. The vector length bounds
/// progress without prescribing a timeout or a number of owner requests.
pub fn collect_rights<T,S,Q,R>(initial: S, query: Q, receive: R)
    -> (out: Result<Vec<T>,String>)
    where Q: Fn(S,usize) -> Result<(S,usize),String>,
        R: Fn(&S,Vec<T>) -> Result<Vec<T>,String>,
    requires
        forall|s:S,n:usize| query.requires((s,n)),
        forall|s:S,v:Vec<T>| receive.requires((&s,v)),
        forall|s:S,v:Vec<T>,w:Vec<T>| #[trigger] receive.ensures((&s,v),Ok(w)) ==>
            v.len() <= w.len() && w@.take(v.len() as int) == v@,
    ensures exists|h:Seq<(S,Vec<T>)>| #[trigger] transfer_history(initial,query,receive,h,out),
{
    let mut state = initial;
    let mut received = Vec::new();
    let ghost mut h = seq![(initial,received)];
    loop
        invariant
            h.len() > 0, h[0].0 == initial, h[0].1.len() == 0, h.last() == (state,received),
            forall|i:int| 0 <= i < h.len()-1 ==>
                #[trigger] transfer_step(h[i].0,h[i].1,query,receive,Ok((h[i+1].0,h[i+1].1,false))) &&
                h[i+1].1.len() == h[i].1.len() + 32 && h[i+1].1@.take(h[i].1.len() as int) == h[i].1@,
            forall|s:S,n:usize| query.requires((s,n)),
            forall|s:S,v:Vec<T>| receive.requires((&s,v)),
            forall|s:S,v:Vec<T>,w:Vec<T>| #[trigger] receive.ensures((&s,v),Ok(w)) ==>
                v.len() <= w.len() && w@.take(v.len() as int) == v@,
        decreases usize::MAX - received.len(),
    {
        let (next,all,done) = match descriptor_batch(state,received,&query,&receive) {
            Ok(batch) => batch,
            Err(e) => {
                assert(transfer_history(initial,query,receive,h,Err(e)));
                return Err(e);
            },
        };
        if done {
            assert(transfer_step(h.last().0,h.last().1,query,receive,Ok((next,all,true))));
            assert(transfer_history(initial,query,receive,h,Ok(all)));
            return Ok(all);
        }
        proof {
            let extended = h.push((next,all));
            assert forall|i:int| 0 <= i < extended.len()-1 implies
                #[trigger] transfer_step(extended[i].0,extended[i].1,query,receive,Ok((extended[i+1].0,extended[i+1].1,false))) &&
                extended[i+1].1.len() == extended[i].1.len() + 32 &&
                extended[i+1].1@.take(extended[i].1.len() as int) == extended[i].1@ by {
                if i == h.len()-1 { assert(extended[i] == h.last()); }
                else { assert(extended[i] == h[i] && extended[i+1] == h[i+1]); }
            }
            h = extended;
        }
        state = next;
        received = all;
    }
}

/// A missing policy is optional. Other metadata errors retain their diagnostic.
pub fn removal_policy(metadata: Result<(),(bool,String)>) -> (out: Result<bool,String>)
    ensures out == match metadata {
        Ok(()) => Ok(true),
        Err((missing,e)) => if missing { Ok(false) } else { Err(e) },
    },
{
    match metadata {
        Ok(()) => Ok(true),
        Err((true,_)) => Ok(false),
        Err((false,e)) => Err(e),
    }
}

pub fn removal_scope<S,D,T,O,R,B>(policy: Result<bool,String>, open: O, read: R, bind: B)
    -> (out: Result<Option<T>,String>)
    where O: FnOnce() -> Result<(S,bool),String>, R: FnOnce(S) -> Result<(S,Vec<D>),String>,
        B: FnOnce(S,Vec<D>) -> Result<T,String>,
    requires open.requires(()), forall|s:S| read.requires((s,)),
        forall|s:S,v:Vec<D>| v.len() > 0 ==> bind.requires((s,v)),
    ensures match policy {
        Err(e) => out == Err(e),
        Ok(false) => out == Ok(None),
        Ok(true) => (out.is_err() && open.ensures((),Err(out->Err_0))) ||
            (exists|s:S,granted:bool| #[trigger] open.ensures((),Ok((s,granted))) &&
                if !granted { out == Ok(None) }
                else {
                    (out.is_err() && read.ensures((s,),Err(out->Err_0))) ||
                    (exists|t:S,fds:Vec<D>| #[trigger] read.ensures((s,),Ok((t,fds))) &&
                        if fds.len() == 0 {
                            out.is_err() && (out->Err_0)@ == "missing removal descriptors"@
                        } else { match out {
                            Ok(Some(v)) => bind.ensures((t,fds),Ok(v)),
                            Ok(None) => false,
                            Err(e) => bind.ensures((t,fds),Err(e)),
                        } })
                }),
    },
{
    if !policy? { return Ok(None); }
    let (s,granted) = open()?;
    if !granted { return Ok(None); }
    let (session,fds) = read(s)?;
    match removal::require_descriptors(fds.len()) {
        Err(e) => return Err(e.to_string()),
        Ok(()) => (),
    }
    Ok(Some(bind(session,fds)?))
}

pub fn fetch_identity(schema: &str, operation: &str, source: &str, root: Option<&str>,
    config: &str, expected_config: &str, hash: &str, expected_hash: &str, registry: &str,
    remote: &str, expected_remote: &str) -> (out: Result<(),String>)
    ensures
        out.is_ok() == (schema@ == "chrono-worktree-fetch-intent/v1"@ &&
            (operation@ == "start"@ || operation@ == "reconstruct"@) &&
            root.is_some() && source@ == root.unwrap()@ && config@ == expected_config@ &&
            hash@ == expected_hash@ && registry@ != ""@ && remote@ == expected_remote@),
        out.is_err() ==> (out->Err_0)@ == if schema@ == "chrono-worktree-fetch-intent/v1"@ &&
            (operation@ == "start"@ || operation@ == "reconstruct"@) && root.is_none() {
                "source root is not UTF-8"@
            } else { "interrupted-fetch/configuration identity mismatch"@ },
{
    if schema == "chrono-worktree-fetch-intent/v1" && (operation == "start" || operation == "reconstruct") {
        let r = match root {
            Some(r) => r,
            None => return Err("source root is not UTF-8".to_string()),
        };
        if source == r && config == expected_config && hash == expected_hash
            && registry != "" && remote == expected_remote { return Ok(()); }
    }
    Err("interrupted-fetch/configuration identity mismatch".to_string())
}

pub fn fetch_addresses<F>(operation: &str, heads: bool, reason: &str, prefix: F,
    reference: &str, directory: &str, report: &str, path: &str) -> (out: Result<(),String>)
    where F: FnOnce(&str) -> bool,
    requires forall|s:&str| prefix.requires((s,)),
    ensures
        out.is_err() ==> (out->Err_0)@ == "interrupted-fetch/configuration identity mismatch"@,
        !heads ==> out.is_err(),
        heads ==> exists|s:&str,accepted:bool| #[trigger] prefix.ensures((s,),accepted)
            && s@ == operation@ + "-"@ && out.is_ok() == (accepted &&
                reference@ == "refs/chrono-harness/fetch/"@ + reason@ &&
                report@ == directory@ + reason@ + ".json"@ &&
                path@ == report@ + ".fetch-intent.json"@),
{
    if heads {
        let mut start = operation.to_string();
        start.push_str("-");
        if prefix(start.as_str()) {
            let mut expected_ref = "refs/chrono-harness/fetch/".to_string();
            expected_ref.push_str(reason);
            let mut expected = directory.to_string();
            expected.push_str(reason);
            expected.push_str(".json");
            if reference == expected_ref.as_str() && report == expected.as_str() {
                expected.push_str(".fetch-intent.json");
                if path == expected.as_str() { return Ok(()); }
            }
        }
    }
    Err("interrupted-fetch/configuration identity mismatch".to_string())
}

pub fn remote_admission(branch: &str, retained: &str, target: &str,
    feature: bool, integration: bool, endpoint: &str, option: bool, controls: bool)
    -> (out: Result<(),String>)
    ensures
        if retained@ != target@ || branch@ == target@ || !(feature || integration) {
            out.is_err() && (out->Err_0)@ ==
                "remote cleanup requires a registered work branch and the distinct configured target"@
        } else if endpoint@ == ""@ || option || controls {
            out.is_err() && (out->Err_0)@ == "invalid expected remote push URL"@
        } else { out == Ok(()) },
{
    if retained != target || branch == target || (!feature && !integration) {
        return Err("remote cleanup requires a registered work branch and the distinct configured target".to_string());
    }
    if endpoint == "" || option || controls {
        return Err("invalid expected remote push URL".to_string());
    }
    Ok(())
}

pub fn remote_endpoint(first: Option<&str>, second: Option<&str>, url: &str)
    -> (out: Result<(),String>)
    ensures
        out.is_ok() == (first.is_some() && first.unwrap()@ == url@ && second.is_none()),
        out.is_err() ==> (out->Err_0)@ == "remote must have exactly the expected push URL"@,
{
    if !single_endpoint(first,second,url) {
        return Err("remote must have exactly the expected push URL".to_string());
    }
    Ok(())
}

pub enum RemoteStep { Endpoint, Saved, Stable, Push(&'static str) }

/// Keep the native dispatcher as state, so each callback consumes the result
/// of its predecessor. An explicit retry may omit push but never the checks.
#[verifier::prophetic]
pub open spec fn dispatch_result<S,F>(state: S, absent: bool, run: F, out: Result<S,String>) -> bool
    where F: Fn(S,RemoteStep) -> Result<S,String>,
{
    (out.is_err() && run.ensures((state,RemoteStep::Stable),out)) ||
        (exists|a:S| #[trigger] run.ensures((state,RemoteStep::Stable),Ok(a)) &&
            ((out.is_err() && run.ensures((a,RemoteStep::Saved),out)) ||
            (exists|b:S| #[trigger] run.ensures((a,RemoteStep::Saved),Ok(b)) &&
                ((out.is_err() && run.ensures((b,RemoteStep::Endpoint),out)) ||
                (exists|c:S| #[trigger] run.ensures((b,RemoteStep::Endpoint),Ok(c)) &&
                    if absent { out == Ok(c) } else {
                        run.ensures((c,RemoteStep::Push("attempted-unverified")),out)
                    })))))
}

pub fn remote_dispatch<S,F>(state: S, absent: bool, run: &F) -> (out: Result<S,String>)
    where F: Fn(S,RemoteStep) -> Result<S,String>,
    requires forall|s:S,a:RemoteStep| run.requires((s,a)),
    ensures dispatch_result(state,absent,*run,out),
{
    let stable = run(state,RemoteStep::Stable)?;
    let saved = run(stable,RemoteStep::Saved)?;
    let checked = run(saved,RemoteStep::Endpoint)?;
    if absent { Ok(checked) } else { run(checked,RemoteStep::Push("attempted-unverified")) }
}

#[verifier::prophetic]
pub open spec fn final_result<S,F>(state: S, present: bool, run: F, out: Result<S,String>) -> bool
    where F: Fn(S,RemoteStep) -> Result<S,String>,
{
    if present {
        out.is_err() && (out->Err_0)@ == "remote branch absence was not verified"@
    } else {
        (out.is_err() && run.ensures((state,RemoteStep::Saved),out)) ||
        (exists|a:S| #[trigger] run.ensures((state,RemoteStep::Saved),Ok(a)) &&
            ((out.is_err() && run.ensures((a,RemoteStep::Endpoint),out)) ||
            (exists|b:S| #[trigger] run.ensures((a,RemoteStep::Endpoint),Ok(b)) &&
                run.ensures((b,RemoteStep::Stable),out))))
    }
}

pub fn remote_final<S,F>(state: S, present: bool, run: &F) -> (out: Result<S,String>)
    where F: Fn(S,RemoteStep) -> Result<S,String>,
    requires forall|s:S,a:RemoteStep| run.requires((s,a)),
    ensures final_result(state,present,*run,out),
{
    if present { return Err("remote branch absence was not verified".to_string()); }
    let saved = run(state,RemoteStep::Saved)?;
    let checked = run(saved,RemoteStep::Endpoint)?;
    run(checked,RemoteStep::Stable)
}

#[verifier::prophetic]
pub open spec fn remote_result<S,F,O>(state: S, absent: bool, run: F, observe: O,
    out: Result<(bool,&'static str),String>) -> bool
    where F: Fn(S,RemoteStep) -> Result<S,String>, O: Fn(S) -> Result<(S,Option<String>),String>,
{
    (out.is_err() && dispatch_result(state,absent,run,Err(out->Err_0))) ||
    (exists|a:S| #[trigger] dispatch_result(state,absent,run,Ok(a)) &&
        ((out.is_err() && observe.ensures((a,),Err(out->Err_0))) ||
        (exists|b:S,seen:Option<String>| #[trigger] observe.ensures((a,),Ok((b,seen))) &&
            ((out.is_err() && final_result(b,seen.is_some(),run,Err(out->Err_0))) ||
            (exists|c:S| #[trigger] final_result(b,seen.is_some(),run,Ok(c)) &&
                out == Ok((!absent,if absent { "already-absent" } else { "verified-absent" })))))))
}

pub fn remote_complete<S,F,O>(state: S, absent: bool, run: &F, observe: &O)
    -> (out: Result<(bool,&'static str),String>)
    where F: Fn(S,RemoteStep) -> Result<S,String>, O: Fn(S) -> Result<(S,Option<String>),String>,
    requires forall|s:S,a:RemoteStep| run.requires((s,a)), forall|s:S| observe.requires((s,)),
    ensures remote_result(state,absent,*run,*observe,out),
{
    let checked = remote_dispatch(state,absent,run)?;
    let (s,seen) = observe(checked)?;
    let _last = remote_final(s,seen.is_some(),run)?;
    Ok((!absent,if absent { "already-absent" } else { "verified-absent" }))
}

pub fn remote_cleanup<S,F,O>(initial: S, head: &str, retry: bool, run: F, observe: O)
    -> (out: Result<(bool,&'static str),String>)
    where F: Fn(S,RemoteStep) -> Result<S,String>, O: Fn(S) -> Result<(S,Option<String>),String>,
    requires forall|s:S,a:RemoteStep| run.requires((s,a)), forall|s:S| observe.requires((s,)),
    ensures
        (out.is_err() && run.ensures((initial,RemoteStep::Endpoint),Err(out->Err_0))) ||
        (exists|a:S| #[trigger] run.ensures((initial,RemoteStep::Endpoint),Ok(a)) &&
            ((out.is_err() && run.ensures((a,RemoteStep::Saved),Err(out->Err_0))) ||
            (exists|b:S| #[trigger] run.ensures((a,RemoteStep::Saved),Ok(b)) &&
                ((out.is_err() && observe.ensures((b,),Err(out->Err_0))) ||
                (exists|s:S,seen:Option<String>| #[trigger] observe.ensures((b,),Ok((s,seen))) &&
                    if (seen.is_none() && retry) || (seen.is_some() && seen.unwrap()@ == head@) {
                        remote_result(s,seen.is_none(),run,observe,out)
                    } else { out.is_err() && (out->Err_0)@ ==
                        "remote branch changed or absent without an explicit retry plan"@ }))))),
{
    let checked = run(initial,RemoteStep::Endpoint)?;
    let saved = run(checked,RemoteStep::Saved)?;
    let (state,seen) = observe(saved)?;
    let observed = match &seen { Some(oid) => Some(oid.as_str()), None => None };
    let absent = match already_absent(observed,head,retry) {
        Ok(skip) => skip,
        Err(e) => return Err(e.to_string()),
    };
    remote_complete(state,absent,&run,&observe)
}

/// Split one native UTF-8 line at a time. The flag comes from valid_git_oid.
pub trait RefLines<'a> {
    spec fn pending(&self) -> Seq<Option<(&'a str,&'a str,bool)>>;
    fn next_ref(&mut self) -> (row: Option<Option<(&'a str,&'a str,bool)>>)
        ensures match row {
            None => old(self).pending().len() == 0,
            Some(v) => old(self).pending().len() > 0 && old(self).pending()[0] == v
                && final(self).pending() == old(self).pending().drop_first(),
        };
}

pub open spec fn advertised_result<'a>(lines: Seq<Option<(&'a str,&'a str,bool)>>,
    seen: Advertised<'a>, branch: &str, target: &str, retained: &str)
    -> Result<Option<&'a str>,&'static str>
    decreases lines.len(),
{
    if branch@ == target@ {
        Err("remote cleanup requires distinct branch and retained references")
    } else if lines.len() == 0 {
        if seen.target.is_some() && seen.target.unwrap()@ == retained@ { Ok(seen.branch) }
        else { Err("remote target does not match retained commit") }
    } else { match lines[0] {
        None => Err("invalid remote ref observation"),
        Some((oid,name,valid)) => if !valid { Err("expected full nonzero lowercase commit OID") }
            else if name@ == branch@ && seen.branch.is_none() {
                advertised_result(lines.drop_first(),Advertised { branch: Some(oid), target: seen.target },branch,target,retained)
            } else if name@ == target@ && seen.target.is_none() {
                advertised_result(lines.drop_first(),Advertised { branch: seen.branch, target: Some(oid) },branch,target,retained)
            } else { Err("unexpected or duplicate remote ref observation") },
    } }
}

/// At most two distinct refs can be admitted. A third row always fails.
pub fn advertised_refs<'a,I: RefLines<'a>>(rows: &mut I, seen: Advertised<'a>,
    branch: &str, target: &str, retained: &str) -> (out: Result<Option<&'a str>,&'static str>)
    ensures out == advertised_result(old(rows).pending(),seen,branch,target,retained),
    decreases rows.pending().len(),
{
    if branch == target {
        return Err("remote cleanup requires distinct branch and retained references");
    }
    let (oid,name,valid) = match rows.next_ref() {
        None => return retained_branch(seen,retained),
        Some(None) => return Err("invalid remote ref observation"),
        Some(Some(row)) => row,
    };
    if !valid { return Err("expected full nonzero lowercase commit OID"); }
    let next = record_ref(seen,oid,name,branch,target)?;
    advertised_refs(rows,next,branch,target,retained)
}

pub fn deletion_args(branch: &str, head: &str) -> (args: (String,String))
    ensures
        args.0@ == "--force-with-lease="@ + branch@ + ":"@ + head@,
        args.1@ == ":"@ + branch@,
{
    let mut lease = "--force-with-lease=".to_string();
    lease.push_str(branch);
    lease.push_str(":");
    lease.push_str(head);
    let mut deletion = ":".to_string();
    deletion.push_str(branch);
    (lease,deletion)
}

pub fn creation_target<'a>(default: &'a str, requested: Option<&'a str>, kind: &str,
    has_origin: bool, initial: bool, feature: bool, integration: bool)
    -> (out: Result<&'a str,&'static str>)
    ensures match requested {
        None => out == Ok::<&str,&str>(default),
        Some(name) => if kind@ == "feature"@ && has_origin && !initial && name@ != default@
            && !feature && integration { out == Ok::<&str,&str>(name) }
            else { out matches Err(e) && e@ == "--base requires a distinct registered integration branch and a feature origin"@ },
    },
{
    let Some(name) = requested else { return Ok(default); };
    if kind != "feature" || !has_origin || initial || name == default || feature || !integration {
        return Err("--base requires a distinct registered integration branch and a feature origin");
    }
    Ok(name)
}

pub(crate) fn feature_origin<'a>(current: &str, branch: Option<&str>, kind: Option<&str>,
    role: Option<&str>, configured: Option<&str>, target: Option<&'a str>, ambiguous: bool)
    -> (out: Result<&'a str,&'static str>)
    ensures if facts::names(branch,current@) && facts::names(kind,"feature"@) && !ambiguous
        && (configured matches Some(r) && facts::names(role,r@)) && target.is_some() {
        out == Ok::<&str,&str>(target.unwrap())
    } else { out matches Err(e) && e@ == "feature origin does not bind the current branch, role and target"@ },
{
    if !ambiguous && facts::identity_text(branch,current) && facts::identity_text(kind,"feature") {
        if let (Some(expected),Some(name)) = (configured,target) {
            if facts::identity_text(role,expected) { return Ok(name); }
        }
    }
    Err("feature origin does not bind the current branch, role and target")
}

pub fn remote_target(target: Option<&str>) -> (out: Result<String,String>)
    ensures match target {
        None => out.is_err() && (out->Err_0)@ == "missing workflow target"@,
        Some(name) => out.is_ok() && (out->Ok_0)@ == "refs/heads/"@ + name@,
    },
{
    match target {
        None => Err("missing workflow target".to_string()),
        Some(name) => {
            let mut reference = "refs/heads/".to_string();
            reference.push_str(name);
            Ok(reference)
        },
    }
}

pub fn registration_bound(length: usize, tree: bool, limit: usize) -> (out: Result<usize,String>)
    ensures
        if length + 256 > usize::MAX {
            out.is_err() && (out->Err_0)@ == "registration response bound overflow"@
        } else {
            out.is_ok() && out.unwrap() == if tree && limit > length + 256 { limit as int }
                else { length + 256 }
        },
{
    if length > usize::MAX - 256 { return Err("registration response bound overflow".to_string()); }
    let bound = length + 256;
    Ok(if tree && bound < limit { limit } else { bound })
}

/// Both protocol clients must prefer a capture failure to an exit diagnostic.
/// Decode the original stdout only after a clean exit.
pub fn command_response<B,T,E,D>(failure: Option<String>, code: i32,
    bytes: B, diagnostic: E, decode: D) -> (out: Result<T,String>)
    where E: FnOnce(i32) -> String, D: FnOnce(B) -> Result<T,String>,
    requires
        failure.is_none() && code != 0 ==> diagnostic.requires((code,)),
        failure.is_none() && code == 0 ==> decode.requires((bytes,)),
    ensures match failure {
        Some(e) => out == Err(e),
        None => if code != 0 { out.is_err() && diagnostic.ensures((code,),out->Err_0) }
            else { decode.ensures((bytes,),out) },
    },
{
    if let Some(e) = failure { return Err(e); }
    if code != 0 { return Err(diagnostic(code)); }
    decode(bytes)
}

pub fn prepared_path(relative: Result<(),String>, in_state: bool) -> (out: Result<(),String>)
    ensures match relative {
        Err(e) => out == Err(e),
        Ok(()) => if in_state { out == Ok(()) }
            else { out.is_err() && (out->Err_0)@ == "check artifact must be in .chrono-harness/state/"@ },
    },
{
    relative?;
    if in_state { Ok(()) } else { Err("check artifact must be in .chrono-harness/state/".to_string()) }
}

pub fn prepare_request<F>(schema: &str, source: &str, absolute: bool, native: bool,
    prepared_input: bool, send: F) -> (out: Result<(),String>)
    where F: FnOnce() -> Result<(),String>,
    requires send.requires(()),
    ensures if schema@ == "chrono-check-input-request/v1"@ && source@ == "local"@ &&
        absolute && !native && !prepared_input { send.ensures((),out) }
    else { out.is_err() && (out->Err_0)@ == "expected a local unprepared worktree request"@ },
{
    if !prepared::accepts_local_request(schema,source,absolute,native,prepared_input) {
        return Err("expected a local unprepared worktree request".to_string());
    }
    send()
}

pub fn retain_prepared<'a,F>(path: &'a str, published: Result<bool,String>, local: F)
    -> (out: Result<String,String>)
    where F: FnOnce() -> Result<(),String>,
    requires published == Ok(false) ==> local.requires(()),
    ensures match published {
        Err(e) => out == Err(e),
        Ok(true) => out.is_ok() && out.unwrap()@ == path@,
        Ok(false) => match out {
            Err(e) => local.ensures((),Err(e)),
            Ok(name) => local.ensures((),Ok(())) && name@ == path@,
        },
    },
{
    if !published? { local()?; }
    Ok(path.to_string())
}

pub fn registration_program<'a>(program: Option<&'a str>) -> (picked: &'a str)
    ensures picked == match program { Some(p) => p, None => "chrono-judge-registration" },
{
    match program { Some(p) => p, None => "chrono-judge-registration" }
}

pub(crate) fn registration_environment<'a>(path:Option<&'a String>)
    -> (binding:Option<(String,String)>)
    ensures match path {
        None=>binding.is_none(),
        Some(value)=>binding.is_some() && binding.unwrap().0@=="PATH"@ && binding.unwrap().1@==value@,
    },
{
    match path {
        Some(value)=>Some(("PATH".to_string(),value.clone())),
        None=>None,
    }
}

pub fn bind_registration<T,F>(schema: &str, configured: bool, standalone: T, bind: F)
    -> (out: Result<T,String>)
    where F: FnOnce() -> Result<T,String>,
    requires bind.requires(()),
    ensures if schema@ == "chrono-worktree-config/v3"@ && !configured { out == Ok(standalone) }
        else { bind.ensures((),out) },
{
    if schema == "chrono-worktree-config/v3" && !configured { Ok(standalone) }
    else { bind() }
}

pub fn registration_route<R,T,L,Q>(registered: Option<R>, local: L, query: Q)
    -> (out: Result<T,String>)
    where L: FnOnce() -> Result<T,String>, Q: FnOnce(R) -> Result<T,String>,
    requires registered.is_none() ==> local.requires(()),
        registered.is_some() ==> query.requires((registered.unwrap(),)),
    ensures match registered {
        None => local.ensures((),out),
        Some(r) => query.ensures((r,),out),
    },
{
    match registered { Some(r) => query(r), None => local() }
}

/// Standalone mode keeps the selected FILEMAP, but only after its paths and
/// the configuration's artifacts pass, in that order.
pub fn standalone_filemap<'a,D:Copy,P,L,F,A>(config:Option<D>,path:P,lookup:L,files:F,artifacts:A)
    -> (out:Result<D,String>)
    where P:FnOnce(D)->Option<&'a str>, L:FnOnce(&'a str)->Option<D>,
        F:FnOnce(D)->Result<(),String>, A:FnOnce(D)->Result<(),String>,
    requires forall|d:D| path.requires((d,)) && files.requires((d,)) && artifacts.requires((d,)),
        forall|p:&'a str| lookup.requires((p,)),
    ensures match config {
        None=>out.is_err() && out->Err_0@=="missing worktree host configuration"@,
        Some(c)=>(path.ensures((c,),None) && out.is_err() && out->Err_0@=="missing worktree filemap"@) ||
            exists|p:&'a str| #[trigger] path.ensures((c,),Some(p)) && (
                (lookup.ensures((p,),None) && out.is_err() && out->Err_0@=="missing worktree filemap document"@) ||
                exists|m:D| #[trigger] lookup.ensures((p,),Some(m)) && match out {
                    Ok(v)=>v==m && files.ensures((m,),Ok(())) && artifacts.ensures((c,),Ok(())),
                    Err(e)=>files.ensures((m,),Err(e)) ||
                        (files.ensures((m,),Ok(())) && artifacts.ensures((c,),Err(e))),
                }),
    },
{
    let Some(c)=config else {return Err("missing worktree host configuration".to_string());};
    let Some(p)=path(c) else {return Err("missing worktree filemap".to_string());};
    let Some(m)=lookup(p) else {return Err("missing worktree filemap document".to_string());};
    files(m)?;
    artifacts(c)?;
    Ok(m)
}

/// Only the filemap named by the selected configuration can request modes.
pub fn snapshot_reserved<'a,D,T,F,P,M>(selected:&'a str, document:F, filemap:P, marker:M)
    -> (reserved:bool)
    where F:Fn(&'a str)->Option<D>, P:FnOnce(D)->Option<&'a str>, M:FnOnce(D)->Option<T>,
    requires forall|name:&'a str| document.requires((name,)),
        forall|d:D| filemap.requires((d,)) && marker.requires((d,)),
    ensures (!reserved && document.ensures((selected,),None)) ||
        exists|c:D| #[trigger] document.ensures((selected,),Some(c)) &&
            ((!reserved && filemap.ensures((c,),None)) ||
                exists|p:&'a str| #[trigger] filemap.ensures((c,),Some(p)) &&
                    ((!reserved && document.ensures((p,),None)) ||
                        exists|d:D| #[trigger] document.ensures((p,),Some(d)) &&
                            exists|v:Option<T>| #[trigger] marker.ensures((d,),v) && reserved==v.is_some())),
{
    let Some(config)=document(selected) else {return false;};
    let Some(path)=filemap(config) else {return false;};
    let Some(map)=document(path) else {return false;};
    marker(map).is_some()
}

pub fn snapshot_tree<T,F>(reserved: bool, read: F) -> (out: Result<Option<T>,String>)
    where F: FnOnce() -> Result<T,String>,
    requires reserved ==> read.requires(()),
    ensures if !reserved { out == Ok(None) } else { match out {
        Ok(None) => false, Ok(Some(tree)) => read.ensures((),Ok(tree)), Err(e) => read.ensures((),Err(e)),
    } },
{
    if reserved { Ok(Some(read()?)) } else { Ok(None) }
}

/// Preserve the plain request exactly. A failed tree observation or mode
/// projection must never produce a request with an omitted or partial tree.
pub fn project_snapshot<R,T,M,P,A>(request:R,tree:Result<Option<T>,String>,project:P,attach:A)
    -> (out:Result<R,String>)
    where P:FnOnce(T)->Result<M,String>, A:FnOnce(R,M)->R,
    requires forall|t:T| project.requires((t,)), forall|m:M| attach.requires((request,m)),
    ensures match tree {
        Err(e)=>out==Err::<R,String>(e),
        Ok(None)=>out==Ok::<R,String>(request),
        Ok(Some(t))=>match out {
            Err(e)=>project.ensures((t,),Err(e)),
            Ok(r)=>exists|m:M| #[trigger] project.ensures((t,),Ok(m)) && attach.ensures((request,m),r),
        },
    },
{
    match tree? {
        None=>Ok(request),
        Some(t)=>Ok(attach(request,project(t)?)),
    }
}

pub fn checked_batch(paths: &[String], reply: Result<Vec<String>,String>)
    -> (out: Result<Vec<String>,String>)
    ensures match reply {
        Err(e) => out == Err(e),
        Ok(rows) => if registration::remaining_paths(paths@,rows@,0,0) {
            out == Ok(rows)
        } else { out.is_err() && (out->Err_0)@ == "registration returned paths outside the queried batch"@ },
    },
{
    let rows = reply?;
    if !registration::ordered_paths(paths,&rows) {
        return Err("registration returned paths outside the queried batch".to_string());
    }
    Ok(rows)
}

pub fn custody_path(expected: &str, observed: Option<&str>) -> (out: Result<(),String>)
    ensures
        out.is_ok() == (observed.is_some() && observed.unwrap()@ == expected@),
        out.is_err() ==> (out->Err_0)@ == "registration custody FILEMAP path differs"@,
{
    match observed {
        Some(path) if path == expected => Ok(()),
        _ => Err("registration custody FILEMAP path differs".to_string()),
    }
}

pub fn custody_reply(valid: Option<bool>) -> (out: Result<(),String>)
    ensures out.is_ok() == (valid == Some(true)),
        out.is_err() ==> (out->Err_0)@ == "registration custody FILEMAP is not valid"@,
{
    match valid {
        Some(true) => Ok(()),
        _ => Err("registration custody FILEMAP is not valid".to_string()),
    }
}

/// A target policy may only supply the document at the admitted relative path.
/// Check the same decoded document that migration will pass to the owner checks.
pub(crate) fn custody_document<'a,D,P,A,R,C,V>(path:Option<&'a str>,relative:P,approve:A,read:R,decode:C,validate:V)
    -> (out:Result<D,String>)
    where P:FnOnce(&'a str)->Result<(),String>, A:FnOnce(&'a str)->Result<(),String>,
        R:FnOnce(&'a str)->Result<Vec<u8>,String>, C:FnOnce(Vec<u8>)->Result<D,String>,
        V:FnOnce(&D)->Result<(),String>,
    requires forall|p:&'a str| relative.requires((p,)) && approve.requires((p,)) && read.requires((p,)),
        forall|bytes:Vec<u8>| decode.requires((bytes,)), forall|d:&D| validate.requires((d,)),
    ensures match path {
        None=>out.is_err() && out->Err_0@=="worktree custody FILEMAP path missing"@,
        Some(p)=>match out {
            Ok(d)=>relative.ensures((p,),Ok(())) && approve.ensures((p,),Ok(())) &&
                validate.ensures((&d,),Ok(())) &&
                exists|b:Vec<u8>| #[trigger] read.ensures((p,),Ok(b)) && decode.ensures((b,),Ok(d)),
            Err(e)=>relative.ensures((p,),Err(e)) || (relative.ensures((p,),Ok(())) &&
                (approve.ensures((p,),Err(e)) || (approve.ensures((p,),Ok(())) &&
                    (read.ensures((p,),Err(e)) ||
                        exists|b:Vec<u8>| #[trigger] read.ensures((p,),Ok(b)) &&
                            (decode.ensures((b,),Err(e)) ||
                                exists|d:D| #[trigger] decode.ensures((b,),Ok(d)) &&
                                    validate.ensures((&d,),Err(e))))))),
        },
    },
{
    let Some(p)=path else {return Err("worktree custody FILEMAP path missing".to_string());};
    relative(p)?;
    approve(p)?;
    let bytes=read(p)?;
    let document=decode(bytes)?;
    validate(&document)?;
    Ok(document)
}

pub fn artifact_component(name: &str) -> (valid: bool)
    ensures valid == (name@ != ""@ && name@ != "."@ && name@ != ".."@ && name@ != ".git"@),
{
    name != "" && name != "." && name != ".." && name != ".git"
}

pub fn artifact_directory<'a,F>(path: Option<&'a str>, strip: F) -> (out: Result<(&'a str,&'a str),String>)
    where F: FnOnce(&'a str) -> Option<&'a str>,
    requires path.is_some() ==> strip.requires((path.unwrap(),)),
    ensures match path {
        None => out.is_err() && (out->Err_0)@ == "missing artifact path"@,
        Some(p) => match out {
            Ok((prefix,physical)) => prefix == p && strip.ensures((p,),Some(physical)),
            Err(e) => strip.ensures((p,),None) && e@ == "worktree artifact must name a directory"@,
        },
    },
{
    let prefix = match path {
        Some(p) => p,
        None => return Err("missing artifact path".to_string()),
    };
    match strip(prefix) {
        Some(dir) => Ok((prefix,dir)),
        None => Err("worktree artifact must name a directory".to_string()),
    }
}

pub fn register_directory<'a>(result: &mut Vec<&'a str>, prefix: &'a str,
    relative: Result<(),String>, is_tracked: Option<bool>, components: bool)
    -> (out: Result<(),String>)
    ensures
        out.is_ok() == (relative.is_ok() && is_tracked == Some(false) && components &&
            forall|i:int| 0 <= i < old(result).len() ==> #[trigger] old(result)@[i]@ != prefix@),
        final(result)@ == if out.is_ok() { old(result)@.push(prefix) } else { old(result)@ },
        match relative {
            Err(e) => out == Err(e),
            Ok(()) => out.is_err() ==> (out->Err_0)@ == if is_tracked != Some(false) || !components {
                "invalid worktree artifact directory: "@ + prefix@
            } else { "duplicate worktree artifact directory: "@ + prefix@ },
        },
{
    relative?;
    if !matches!(is_tracked,Some(false)) || !components {
        let mut error = "invalid worktree artifact directory: ".to_string();
        error.push_str(prefix);
        return Err(error);
    }
    let mut i = 0;
    while i < result.len()
        invariant
            result@ == old(result)@, i <= result.len(), relative.is_ok(),
            is_tracked == Some(false), components,
            forall|j:int| 0 <= j < i ==> #[trigger] result@[j]@ != prefix@,
        decreases result.len() - i,
    {
        if result[i] == prefix {
            let mut error = "duplicate worktree artifact directory: ".to_string();
            error.push_str(prefix);
            return Err(error);
        }
        i += 1;
    }
    result.push(prefix);
    Ok(())
}

pub open spec fn filtered_paths(paths: Seq<String>, keep: Seq<bool>) -> Seq<Seq<char>>
    decreases keep.len(),
{
    if keep.len() == 0 { Seq::empty() } else {
        let prior = filtered_paths(paths,keep.drop_last());
        if keep.last() { prior.push(paths[keep.len()-1]@) } else { prior }
    }
}

/// Keep each occurrence independently, including repeated paths. The
/// native caller supplies only starts_with for one path and one prefix.
pub fn standalone_paths<F>(paths: &[String], prefixes: &[&str], starts: F) -> (out: Vec<String>)
    where F: Fn(&String,&str) -> bool,
    requires forall|s:&String,p:&str| starts.requires((s,p)),
    ensures exists|keep:Seq<bool>| keep.len() == paths.len() &&
        #[trigger] filtered_paths(paths@,keep) == out@.map_values(|s:String| s@) &&
        forall|i:int| 0 <= i < paths.len() ==> if #[trigger] keep[i] {
            forall|j:int| 0 <= j < prefixes.len() ==> #[trigger] starts.ensures((&paths@[i],prefixes@[j]),false)
        } else {
            exists|j:int| 0 <= j < prefixes.len() && #[trigger] starts.ensures((&paths@[i],prefixes@[j]),true)
        },
{
    let mut result = Vec::<String>::new();
    let mut i = 0;
    let ghost mut keep = Seq::<bool>::empty();
    assert(result@.map_values(|s:String| s@) =~= Seq::<Seq<char>>::empty());
    while i < paths.len()
        invariant
            i <= paths.len(), keep.len() == i,
            filtered_paths(paths@,keep) == result@.map_values(|s:String| s@),
            forall|s:&String,p:&str| starts.requires((s,p)),
            forall|k:int| 0 <= k < i ==> if #[trigger] keep[k] {
                forall|j:int| 0 <= j < prefixes.len() ==> #[trigger] starts.ensures((&paths@[k],prefixes@[j]),false)
            } else {
                exists|j:int| 0 <= j < prefixes.len() && #[trigger] starts.ensures((&paths@[k],prefixes@[j]),true)
            },
        decreases paths.len() - i,
    {
        let path = &paths[i];
        let mut j = 0;
        while j < prefixes.len() && !starts(path,prefixes[j])
            invariant
                j <= prefixes.len(), forall|s:&String,p:&str| starts.requires((s,p)),
                forall|k:int| 0 <= k < j ==> #[trigger] starts.ensures((path,prefixes@[k]),false),
            decreases prefixes.len() - j,
        { j += 1; }
        let selected = j == prefixes.len();
        if selected { result.push(path.as_str().to_string()); }
        proof {
            let next = keep.push(selected);
            assert(next.drop_last() =~= keep);
            assert(filtered_paths(paths@,next) =~= result@.map_values(|s:String| s@));
            assert forall|k:int| 0 <= k < i+1 implies if #[trigger] next[k] {
                forall|n:int| 0 <= n < prefixes.len() ==> #[trigger] starts.ensures((&paths@[k],prefixes@[n]),false)
            } else {
                exists|n:int| 0 <= n < prefixes.len() && #[trigger] starts.ensures((&paths@[k],prefixes@[n]),true)
            } by {
                if k < i { assert(next[k] == keep[k]); }
                else if !selected { assert(starts.ensures((path,prefixes@[j as int]),true)); }
            }
            keep = next;
        }
        i += 1;
    }
    result
}

/// Reject policy disagreement before consuming fixed documents. The projects
/// lookup hands its remaining document map to the workflow lookup.
pub fn load_registries<'a,S,T,C,D>(state: S, selected: &str, effective: &'a str, config: C, take: D)
    -> (out: Result<(T,T,T),String>)
    where C: FnOnce(S,&'a str) -> Option<(S,T)>,
        D: Fn(S,&T,&'static str) -> Result<(S,T),String>,
    requires
        config.requires((state,effective)),
        forall|s:S,t:T,key:&'static str| take.requires((s,&t,key)),
    ensures if selected@ != effective@ {
        out.is_err() && (out->Err_0)@ == "registration and worktree selected different fixed policies"@
    } else {
        (config.ensures((state,effective),None) && out.is_err() &&
            (out->Err_0)@ == "missing validated lifecycle configuration"@) ||
        (exists|a:S,c:T| #[trigger] config.ensures((state,effective),Some((a,c))) &&
            ((out.is_err() && take.ensures((a,&c,"projects"),Err(out->Err_0))) ||
            (exists|b:S,p:T| #[trigger] take.ensures((a,&c,"projects"),Ok((b,p))) &&
                ((out.is_err() && take.ensures((b,&c,"workflow"),Err(out->Err_0))) ||
                (exists|z:S,w:T| #[trigger] take.ensures((b,&c,"workflow"),Ok((z,w))) && out == Ok((c,p,w)))))))
    },
{
    if !registration::same_config(selected,effective) {
        return Err("registration and worktree selected different fixed policies".to_string());
    }
    let (s,c) = match config(state,effective) {
        None => return Err("missing validated lifecycle configuration".to_string()),
        Some(pair) => pair,
    };
    let (s,p) = take(s,&c,"projects")?;
    let (_,w) = take(s,&c,"workflow")?;
    Ok((c,p,w))
}

pub fn registry_document<'a,T,F>(field: &str, path: Option<&'a str>, read: F)
    -> (out: Result<T,String>)
    where F: FnOnce(&'a str) -> Option<T>,
    requires path.is_some() ==> read.requires((path.unwrap(),)),
    ensures match path {
        None => out.is_err() && (out->Err_0)@ == "missing validated registry path"@,
        Some(p) => match out {
            Ok(t) => read.ensures((p,),Some(t)),
            Err(e) => read.ensures((p,),None) && e@ == "missing validated "@ + field@ + " registry"@,
        },
    },
{
    let path = match path {
        Some(p) => p, None => return Err("missing validated registry path".to_string()),
    };
    match read(path) {
        Some(t) => Ok(t),
        None => {
            let mut error = "missing validated ".to_string();
            error.push_str(field);
            error.push_str(" registry");
            Err(error)
        },
    }
}

/// Exit code, stdout and stderr from one fully joined contributor command.
pub type ProviderReply = (u8,String,String);

pub fn provider_exit(code: i32, failure: bool, joined: bool, stdout: bool, stderr: bool)
    -> (out: Result<u8,bool>)
    ensures if failure || !joined || !stdout || !stderr { out == Err::<u8,bool>(true) }
        else if 0 <= code <= 255 { out == Ok::<u8,bool>(code as u8) }
        else { out == Err::<u8,bool>(false) },
{
    if failure || !joined || !stdout || !stderr { return Err(true); }
    if code < 0 || code > 255 { Err(false) } else { Ok(code as u8) }
}

pub fn advisory_text(messages: String, result: Result<String,String>) -> (out: String)
    ensures out@ == match result {
        Ok(text) => messages@ + text@, Err(e) => messages@ + e@ + "\n"@,
    },
{
    let mut messages = messages;
    match result {
        Ok(text) => messages.push_str(text.as_str()),
        Err(e) => { messages.push_str(e.as_str()); messages.push_str("\n"); },
    }
    messages
}

#[verifier::prophetic]
pub open spec fn advised<C,F>(prior: Seq<char>, reply: ProviderReply, pending: &C,
    run: F, out: ProviderReply) -> bool
    where F: Fn(&C,Option<&String>) -> Result<ProviderReply,String>,
{
    out.0 == reply.0 && out.1 == reply.1 && if reply.0 != 0 {
        out.2@ == prior + reply.2@
    } else {
        exists|advice:Result<ProviderReply,String>| #[trigger] run.ensures((pending,None),advice)
            && out.2@ == match advice {
                Ok(a) => prior + reply.2@ + a.2@, Err(e) => prior + reply.2@ + e@ + "\n"@,
            }
    }
}

/// Allocation has committed. Advisory failures add diagnostics only.
pub fn advise_provider<C,F>(mut prior: String, reply: ProviderReply, pending: &C, run: &F)
    -> (out: ProviderReply)
    where F: Fn(&C,Option<&String>) -> Result<ProviderReply,String>,
    requires reply.0 == 0 ==> run.requires((pending,None)),
    ensures advised(prior@,reply,pending,*run,out),
{
    prior.push_str(reply.2.as_str());
    if reply.0 == 0 {
        let result = match run(pending,None) {
            Ok(advice) => Ok(advice.2),
            Err(e) => Err(e),
        };
        prior = advisory_text(prior,result);
    }
    (reply.0,reply.1,prior)
}

#[verifier::prophetic]
pub open spec fn terminal_reply<C,F>(prior: Seq<char>, reply: ProviderReply, present: &Option<C>,
    pending: &C, run: F, out: Result<ProviderReply,String>) -> bool
    where F: Fn(&C,Option<&String>) -> Result<ProviderReply,String>,
{
    if reply.0 == 0 && present.is_some() {
            ((out.is_err() && run.ensures((&present.unwrap(),Some(&reply.1)),Err(out->Err_0))) ||
            (exists|r:ProviderReply| #[trigger] run.ensures((&present.unwrap(),Some(&reply.1)),Ok(r))
                && out.is_ok() && advised(prior + reply.2@,r,pending,run,out.unwrap())))
    } else { out.is_ok() && advised(prior,reply,pending,run,out.unwrap()) }
}

pub fn finish_provider<C,F>(mut prior: String, reply: ProviderReply, present: &Option<C>,
    pending: &C, run: &F) -> (out: Result<ProviderReply,String>)
    where F: Fn(&C,Option<&String>) -> Result<ProviderReply,String>,
    requires forall|c:C,s:Option<&String>| run.requires((&c,s)),
    ensures terminal_reply(prior@,reply,present,pending,*run,out),
{
    if reply.0 == 0 {
        if let Some(command) = present {
            prior.push_str(reply.2.as_str());
            let shown = run(command,Some(&reply.1))?;
            return Ok(advise_provider(prior,shown,pending,run));
        }
    }
    Ok(advise_provider(prior,reply,pending,run))
}

pub open spec fn diagnostics(replies: Seq<ProviderReply>) -> Seq<char>
    decreases replies.len(),
{
    if replies.len() == 0 { Seq::empty() }
    else { diagnostics(replies.drop_last()) + replies.last().2@ }
}

#[verifier::prophetic]
pub open spec fn route_trace<C,F>(providers: Seq<(C,Option<C>)>, declined: Seq<ProviderReply>,
    pending: &C, fallback: &C, run: F, out: Result<ProviderReply,String>) -> bool
    where F: Fn(&C,Option<&String>) -> Result<ProviderReply,String>,
{
    let i = declined.len() as int;
    i <= providers.len() &&
    (forall|k:int| 0 <= k < i ==> (#[trigger] declined[k]).0 == 78 &&
        run.ensures((&providers[k].0,None),Ok(declined[k]))) &&
    if i == providers.len() {
        (out.is_err() && run.ensures((fallback,None),Err(out->Err_0))) ||
        (exists|r:ProviderReply| #[trigger] run.ensures((fallback,None),Ok(r)) && out.is_ok()
            && out.unwrap().0 == r.0 && out.unwrap().1 == r.1 &&
            out.unwrap().2@ == diagnostics(declined) + r.2@)
    } else {
        (out.is_err() && run.ensures((&providers[i].0,None),Err(out->Err_0))) ||
        (exists|r:ProviderReply| #[trigger] run.ensures((&providers[i].0,None),Ok(r)) && r.0 != 78
            && terminal_reply(diagnostics(declined),r,&providers[i].1,pending,run,out))
    }
}

pub fn dispatch_providers<C,F>(providers: &[(C,Option<C>)], pending: &C, fallback: &C, run: F)
    -> (out: Result<ProviderReply,String>)
    where F: Fn(&C,Option<&String>) -> Result<ProviderReply,String>,
    requires forall|c:C,s:Option<&String>| run.requires((&c,s)),
    ensures exists|h:Seq<ProviderReply>| #[trigger] route_trace(providers@,h,pending,fallback,run,out),
{
    let mut messages = String::new();
    let mut i = 0;
    let ghost mut h = Seq::<ProviderReply>::empty();
    while i < providers.len()
        invariant
            i <= providers.len(), h.len() == i, messages@ == diagnostics(h),
            forall|c:C,s:Option<&String>| run.requires((&c,s)),
            forall|k:int| 0 <= k < i ==> (#[trigger] h[k]).0 == 78 &&
                run.ensures((&providers@[k].0,None),Ok(h[k])),
        decreases providers.len() - i,
    {
        let reply = match run(&providers[i].0,None) {
            Ok(reply) => reply,
            Err(e) => {
                assert(route_trace(providers@,h,pending,fallback,run,Err(e)));
                return Err(e);
            },
        };
        assert(run.ensures((&providers@[i as int].0,None),Ok(reply)));
        let status = provider_outcome(reply.0);
        if !matches!(status,ProviderOutcome::Unavailable) {
            assert(reply.0 != 78);
            let result = finish_provider(messages,reply,&providers[i].1,pending,&run);
            assert(terminal_reply(diagnostics(h),reply,&providers@[i as int].1,pending,run,result));
            assert(route_trace(providers@,h,pending,fallback,run,result));
            return result;
        }
        assert(reply.0 == 78);
        messages.push_str(reply.2.as_str());
        proof {
            let next = h.push(reply);
            assert(next.drop_last() =~= h);
            assert forall|k:int| 0 <= k < i+1 implies (#[trigger] next[k]).0 == 78 &&
                run.ensures((&providers@[k].0,None),Ok(next[k])) by {
                if k < i { assert(next[k] == h[k]); } else { assert(next[k] == reply); }
            }
            h = next;
        }
        i += 1;
    }
    let fallback_reply = match run(fallback,None) {
        Ok(reply) => reply,
        Err(e) => {
            assert(route_trace(providers@,h,pending,fallback,run,Err(e)));
            return Err(e);
        },
    };
    messages.push_str(fallback_reply.2.as_str());
    let result = Ok((fallback_reply.0,fallback_reply.1,messages));
    assert(route_trace(providers@,h,pending,fallback,run,result));
    result
}

#[verifier::prophetic]
pub open spec fn resolution_error<T,F: Fn(usize) -> Result<T,String>>(
    resolve: F, prior: Seq<T>, i: usize, count: usize, result: Result<Vec<T>,String>) -> bool
{
    result.is_err() && prior.len() == i && i < count && resolve.ensures((i,),Err(result->Err_0)) &&
        forall|k:usize| k < i ==> #[trigger] resolve.ensures((k,),Ok(prior[k as int]))
}

/// Resolve a whole command or provider list before invoking any provider.
pub fn resolve_commands<T,F>(count: usize, resolve: F) -> (out: Result<Vec<T>,String>)
    where F: Fn(usize) -> Result<T,String>,
    requires forall|i:usize| i < count ==> resolve.requires((i,)),
    ensures
        out.is_ok() ==> out.unwrap().len() == count &&
            forall|k:usize| k < count ==> #[trigger] resolve.ensures((k,),Ok(out.unwrap()@[k as int])),
        out.is_err() ==> exists|i:usize,prior:Seq<T>| #[trigger] resolution_error(resolve,prior,i,count,out),
{
    let mut items = Vec::new();
    let mut i = 0usize;
    while i < count
        invariant i <= count, items.len() == i,
            forall|j:usize| j < count ==> resolve.requires((j,)),
            forall|k:usize| k < i ==> #[trigger] resolve.ensures((k,),Ok(items@[k as int])),
        decreases count - i,
    {
        match resolve(i) {
            Err(e) => {
                let result = Err(e);
                assert(resolution_error(resolve,items@,i,count,result));
                return result;
            },
            Ok(item) => items.push(item),
        }
        i += 1;
    }
    Ok(items)
}

pub fn provider_options(keys: [&str;8], selection: &str, disk: &str) -> (out: Result<(),String>)
    ensures out.is_ok() == (keys[0]@ == "--host-root"@ && keys[1]@ == "--routes"@ &&
        keys[2]@ == "--kind"@ && keys[3]@ == "--name"@ && keys[4]@ == "--path"@ &&
        keys[5]@ == "--base"@ && keys[6]@ == "--selection"@ && keys[7]@ == "--allow-low-disk"@ &&
        (selection@ == "exact"@ || selection@ == "any"@) && (disk@ == "0"@ || disk@ == "1"@)),
        out.is_err() ==> (out->Err_0)@ == "invalid allocate-contributor request"@,
{
    if keys[0] != "--host-root" || keys[1] != "--routes" || keys[2] != "--kind" ||
        keys[3] != "--name" || keys[4] != "--path" || keys[5] != "--base" ||
        keys[6] != "--selection" || keys[7] != "--allow-low-disk" ||
        !(selection == "exact" || selection == "any") || !(disk == "0" || disk == "1") {
        return Err("invalid allocate-contributor request".to_string());
    }
    Ok(())
}

pub fn provider_environment(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() > 0 && forall|i:int| 0 <= i < bytes.len() ==>
        env_byte(#[trigger] bytes@[i])),
{
    if bytes.len() == 0 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant 0 < bytes.len(), i <= bytes.len(),
            forall|j:int| 0 <= j < i ==> env_byte(#[trigger] bytes@[j]),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !(b'A' <= b && b <= b'Z' || b'a' <= b && b <= b'z' ||
            b'0' <= b && b <= b'9' || b == b'_') { return false; }
        i += 1;
    }
    true
}

pub open spec fn env_byte(b: u8) -> bool {
    65 <= b <= 90 || 97 <= b <= 122 || 48 <= b <= 57 || b == 95
}

pub fn provider_eligible(kind: bool, name: &str, slash: bool, base: &str, option: bool)
    -> (eligible: bool)
    ensures eligible == (kind && name@ != ""@ && !slash && base@ != ""@ && !option),
{ kind && name != "" && !slash && base != "" && !option }

pub fn provider_list<'a,T>(selection: &str, exact: &'a [T], any: &'a [T]) -> (out: &'a [T])
    ensures out == if selection@ == "exact"@ { exact } else { any },
{
    if selection == "exact" { exact } else { any }
}

pub enum AllocationReply<'a> { Refused(u8,&'a str), Unavailable, Prepared, Claimed, Reused, Failed }

pub fn allocation_reply<'a>(refused: Option<&'a str>, started: bool, conflict: bool, status: Option<&str>, prepared: bool)
    -> (out: AllocationReply<'a>)
    ensures out == if refused.is_some() { AllocationReply::Refused(if started {73} else {2},refused.unwrap()) }
        else if !started && !conflict { AllocationReply::Unavailable }
        else if prepared && status.is_some() && status.unwrap()@ == "succeeded"@ { AllocationReply::Prepared }
        else if prepared && status.is_some() && status.unwrap()@ == "claimed"@ { AllocationReply::Claimed }
        else if status.is_some() && status.unwrap()@ == "reused"@ { AllocationReply::Reused }
        else { AllocationReply::Failed },
{
    if let Some(reason) = refused { return AllocationReply::Refused(if started {73} else {2},reason); }
    if !started && !conflict { return AllocationReply::Unavailable; }
    match status {
        Some(s) if s == "succeeded" && prepared => AllocationReply::Prepared,
        Some(s) if s == "claimed" && prepared => AllocationReply::Claimed,
        Some(s) if s == "reused" => AllocationReply::Reused,
        _ => AllocationReply::Failed,
    }
}

pub fn contributor_line(mut stdout: String, line: &str) -> (out: String)
    ensures out@ == stdout@ + line@ + "\n"@,
{
    stdout.push_str(line);
    stdout.push_str("\n");
    stdout
}

/// Advisory-only requests do not load the fallback. Otherwise validate the
/// fallback first, and prepare the selected commands before dispatch.
pub fn contributor_route<C,P,L,F>(advisory: bool, eligible: bool, prepare: P, load: L, run: F)
    -> (out: Result<ProviderReply,String>)
    where P: Fn(bool) -> Result<C,String>, L: FnOnce() -> Result<Vec<(C,Option<C>)>,String>,
        F: Fn(&C,Option<&String>) -> Result<ProviderReply,String>,
    requires prepare.requires((advisory,)), !advisory && eligible ==> prepare.requires((true,)),
        !advisory && eligible ==> load.requires(()),
        forall|c:C,s:Option<&String>| run.requires((&c,s)),
    ensures (out.is_err() && prepare.ensures((advisory,),Err(out->Err_0))) ||
        (exists|initial:C| #[trigger] prepare.ensures((advisory,),Ok(initial)) &&
            if advisory || !eligible { run.ensures((&initial,None),out) }
            else {
                (out.is_err() && prepare.ensures((true,),Err(out->Err_0))) ||
                (exists|pending:C| #[trigger] prepare.ensures((true,),Ok(pending)) &&
                    ((out.is_err() && load.ensures((),Err(out->Err_0))) ||
                    (exists|providers:Vec<(C,Option<C>)>| #[trigger] load.ensures((),Ok(providers)) &&
                        exists|h:Seq<ProviderReply>| #[trigger] route_trace(providers@,h,&pending,&initial,run,out))))
            }),
{
    let initial = prepare(advisory)?;
    if advisory || !eligible { return run(&initial,None); }
    let pending = prepare(true)?;
    let commands = load()?;
    dispatch_providers(&commands,&pending,&initial,run)
}

pub fn contributor_token<'a,F,H>(token: &str, literal: Option<&str>, env: Option<&'a str>,
    path: Option<&'a str>, variable: F, host: H) -> (out: Result<String,String>)
    where F: FnOnce(&'a str) -> Result<String,String>, H: FnOnce(&'a str) -> Result<String,String>,
    requires forall|s:&'a str| variable.requires((s,)), forall|s:&'a str| host.requires((s,)),
    ensures match literal {
        Some(value) => out.is_ok() && out.unwrap()@ == value@,
        None => match env {
            Some(name) => variable.ensures((name,),out),
            None => match path {
                Some(p) => host.ensures((p,),out),
                None => out.is_ok() && out.unwrap()@ == token@,
            },
        },
    },
{
    if let Some(value) = literal { return Ok(value.to_string()); }
    if let Some(name) = env { return variable(name); }
    if let Some(p) = path { return host(p); }
    Ok(token.to_string())
}

pub fn refusal_request(args: &[String], routes: &str) -> (out: Result<Vec<String>,String>)
    ensures if args.len() < 15 {
        out.is_err() && (out->Err_0)@ == "missing allocation arguments"@
    } else {
        out.is_ok() && out.unwrap().len() == 16 &&
        forall|k:int| 0 <= k < 16 ==> #[trigger] out.unwrap()@[k]@ ==
            if k < 2 { args@[k+1]@ } else if k == 2 { "--routes"@ }
            else if k == 3 { routes@ } else { args@[k-1]@ }
    },
{
    if args.len() < 15 { return Err("missing allocation arguments".to_string()); }
    let mut request = Vec::<String>::new();
    let mut i = 0usize;
    while i < 16
        invariant 15 <= args.len(), i <= 16, request.len() == i,
            forall|k:int| 0 <= k < i ==> #[trigger] request@[k]@ ==
                if k < 2 { args@[k+1]@ } else if k == 2 { "--routes"@ }
                else if k == 3 { routes@ } else { args@[k-1]@ },
        decreases 16 - i,
    {
        let part = if i < 2 { args[i+1].as_str() } else if i == 2 { "--routes" }
            else if i == 3 { routes } else { args[i-1].as_str() };
        request.push(part.to_string());
        i += 1;
    }
    Ok(request)
}

pub(crate) fn disk_subject<P:Copy>(second:bool, root:P, target:(P,P)) -> (out:(P,P))
    ensures out == if second { target } else { (root, root) },
{
    if second { target } else { (root, root) }
}

pub fn disk_events<T,F>(enabled: bool, sample: F) -> (out: Result<Option<[T;2]>,String>)
    where F: Fn(bool) -> Result<T,String>,
    requires enabled ==> (sample.requires((false,)) && sample.requires((true,))),
    ensures if !enabled { out == Ok(None) }
        else { match out {
            Ok(Some(pair)) => sample.ensures((false,),Ok(pair[0])) && sample.ensures((true,),Ok(pair[1])),
            Ok(None) => false,
            Err(e) => sample.ensures((false,),Err(e)) ||
                ((exists|prior:T| #[trigger] sample.ensures((false,),Ok(prior))) && sample.ensures((true,),Err(e))),
        } },
{
    if !enabled { return Ok(None); }
    let root = sample(false)?;
    let target = sample(true)?;
    Ok(Some([root,target]))
}

pub fn contributor_refusal<F>(recorded: Result<(),String>, reason: String, publish: F)
    -> (out: Result<(),String>)
    where F: FnOnce(&String),
    requires recorded.is_ok() ==> publish.requires((&reason,)),
    ensures match recorded {
        Err(e) => out == Err(e),
        Ok(()) => publish.ensures((&reason,),()) && out == Err(reason),
    },
{
    recorded?;
    publish(&reason);
    Err(reason)
}

pub open spec fn sample_text(lines: Seq<String>) -> Seq<char>
    decreases lines.len(),
{
    if lines.len() == 0 { Seq::empty() } else {
        sample_text(lines.drop_last()) + lines.last()@ + "\n"@
    }
}

pub fn sample_lines<F>(count: usize, render: F) -> (out: String)
    where F: Fn(usize) -> String,
    requires forall|i:usize| i < count ==> render.requires((i,)),
    ensures exists|lines:Seq<String>| lines.len() == count && #[trigger] sample_text(lines) == out@ &&
        forall|k:usize| k < count ==> #[trigger] render.ensures((k,),lines[k as int]),
{
    let mut text = String::new();
    let ghost mut lines = Seq::<String>::empty();
    let mut i = 0usize;
    while i < count
        invariant i <= count, lines.len() == i, text@ == sample_text(lines),
            forall|k:usize| k < count ==> render.requires((k,)),
            forall|j:usize| j < i ==> #[trigger] render.ensures((j,),lines[j as int]),
        decreases count-i,
    {
        let line = render(i);
        text = contributor_line(text,line.as_str());
        proof {
            let next = lines.push(line);
            assert(next.drop_last() =~= lines);
            lines = next;
        }
        i += 1;
    }
    text
}

/// The two pending ledger lists and their report bindings have a fixed order.
pub const RESULT_KINDS: usize = 2;

pub fn result_fields(index: usize) -> (pair: (&'static str,&'static str))
    requires index < RESULT_KINDS,
    ensures pair == if index == 0 { ("completed_uses","managed_use_receipt") }
        else { ("main_cache_releases","main_cache_release") },
{
    if index == 0 { ("completed_uses","managed_use_receipt") }
    else { ("main_cache_releases","main_cache_release") }
}

pub fn result_report_matches(schema: Option<&str>, path: bool, status: Option<&str>,
    receipt: bool) -> (accepted: bool)
    ensures accepted == ((schema.is_some() && schema.unwrap()@ == "chrono-worktree-report/v1"@) && path && receipt &&
        ((status.is_some() && status.unwrap()@ == "used"@) || (status.is_some() && status.unwrap()@ == "finished"@) || required_text(status,"failed"))),
{
    facts::identity_text(schema,"chrono-worktree-report/v1") && path && receipt &&
        (facts::identity_text(status,"used") || facts::identity_text(status,"finished")
            || facts::identity_text(status,"failed"))
}

/// The pending receipt can precede its final report. Only a missing file
/// or undecodable report is treated as unavailable, never another I/O error.
pub fn result_document<V,D>(read: Result<Vec<u8>,(bool,String)>, decode: D)
    -> (out: Result<Option<(Vec<u8>,V)>,String>)
    where D: FnOnce(&Vec<u8>) -> Result<V,String>,
    requires read.is_ok() ==> decode.requires((&read->Ok_0,)),
    ensures match read {
        Err((missing,e)) => out == if missing { Ok(None) } else { Err(e) },
        Ok(bytes) => match out {
            Err(_) => false,
            Ok(None) => exists|e:String| #[trigger] decode.ensures((&bytes,),Err(e)),
            Ok(Some((used,report))) => used == bytes && decode.ensures((&bytes,),Ok(report)),
        },
    },
{
    let bytes = match read {
        Ok(b) => b,
        Err((true,_)) => return Ok(None),
        Err((false,e)) => return Err(e),
    };
    match decode(&bytes) {
        Ok(report) => Ok(Some((bytes,report))),
        Err(e) => {
            assert(decode.ensures((&bytes,),Err(e)));
            Ok(None)
        },
    }
}

/// Bind the report inputs only after the exact original has been accepted.
/// An absent inventory has no publication requirement, an open error does.
pub fn bind_published_result<I,O,P,B>(
    matches: bool, open: O, published: P, bind: B,
) -> (out: Result<bool,String>)
    where O: FnOnce() -> Result<Option<I>,String>, P: FnOnce(&I) -> Result<bool,String>,
        B: FnOnce() -> Result<(),String>,
    requires matches ==> open.requires(()) && bind.requires(())
        && forall|i:I| published.requires((&i,)),
    ensures
        !matches ==> out == Ok(false),
        matches ==> match out {
            Ok(false) => exists|i:I| #[trigger] open.ensures((),Ok(Some(i))) && published.ensures((&i,),Ok(false)),
            Ok(true) => bind.ensures((),Ok(())) && (open.ensures((),Ok(None))
                || exists|i:I| #[trigger] open.ensures((),Ok(Some(i))) && published.ensures((&i,),Ok(true))),
            Err(e) => open.ensures((),Err(e)) ||
                (open.ensures((),Ok(None)) && bind.ensures((),Err(e))) ||
                (exists|i:I| #[trigger] open.ensures((),Ok(Some(i))) &&
                    (published.ensures((&i,),Err(e)) ||
                        (published.ensures((&i,),Ok(true)) && bind.ensures((),Err(e))))),
        },
{
    if !matches { return Ok(false); }
    if let Some(i) = open()? {
        if !published(&i)? { return Ok(false); }
    }
    bind()?;
    Ok(true)
}

/// The exact matching pending receipt is the only record being discharged.
pub fn keep_pending_result(same_receipt: bool) -> (keep: bool)
    ensures keep == !same_receipt,
{
    !same_receipt
}

pub fn guarded_result<G>(accepted: Result<bool,String>, guard: G)
    -> (out: Result<Option<G>,String>)
    ensures out == match accepted {
        Err(e) => Err(e),
        Ok(true) => Ok(Some(guard)),
        Ok(false) => Ok(None),
    },
{
    if accepted? { Ok(Some(guard)) } else { Ok(None) }
}

/// Both guards stay live until the smaller ledger is durable. Clear the
/// list field only if the matching receipts were its final members.
pub fn finish_pending_result<S,G,E,T,C,W>(
    state: S, transfer: Option<G>, trim: T, clear: C, write: W,
) -> (out: Result<S,E>)
    where T: FnOnce(S) -> Result<(S,bool),E>, C: FnOnce(S) -> Result<S,E>,
        W: FnOnce(&S) -> Result<(),E>,
    requires transfer.is_some() ==> trim.requires((state,)) &&
        (forall|s:S| clear.requires((s,)) && write.requires((&s,))),
    ensures
        transfer.is_none() ==> out == Ok(state),
        transfer.is_some() ==> match out {
            Ok(saved) => write.ensures((&saved,),Ok(())) &&
                (trim.ensures((state,),Ok((saved,false))) ||
                    exists|s:S| #[trigger] trim.ensures((state,),Ok((s,true))) && clear.ensures((s,),Ok(saved))),
            Err(e) => trim.ensures((state,),Err(e)) ||
                (exists|s:S| #[trigger] trim.ensures((state,),Ok((s,false))) && write.ensures((&s,),Err(e))) ||
                (exists|s:S| #[trigger] trim.ensures((state,),Ok((s,true))) && (clear.ensures((s,),Err(e)) ||
                    (exists|next:S| #[trigger] clear.ensures((s,),Ok(next)) && write.ensures((&next,),Err(e))))),
        },
{
    let _guards = match transfer { None => return Ok(state), Some(guards) => guards };
    let (trimmed,empty) = trim(state)?;
    let next = if empty { clear(trimmed)? } else { trimmed };
    write(&next)?;
    Ok(next)
}

/// Do not install the reverse edge until both byte identity and the
/// destination named by the original have been checked.
pub fn bind_result_original<V,D,N,A>(
    same_digest: bool, decode: D, names_report: N, attach: A,
) -> (out: Result<(),String>)
    where D: FnOnce() -> Result<V,String>, N: FnOnce(&V) -> bool, A: FnOnce(&V) -> Result<(),String>,
    requires same_digest ==> decode.requires(()) &&
        (forall|v:V| names_report.requires((&v,)) && attach.requires((&v,))),
    ensures
        !same_digest ==> out.is_err() && out->Err_0@ == "pending report handoff original changed"@,
        same_digest ==> (out.is_err() && decode.ensures((),Err(out->Err_0))) ||
            (exists|v:V| #[trigger] decode.ensures((),Ok(v)) && (
                (names_report.ensures((&v,),true) && attach.ensures((&v,),out)) ||
                (names_report.ensures((&v,),false) && out.is_err()
                    && out->Err_0@ == "pending result names another final report"@)
            )),
{
    if !same_digest { return Err("pending report handoff original changed".to_string()); }
    let v = decode()?;
    if !names_report(&v) { return Err("pending result names another final report".to_string()); }
    attach(&v)
}

/// The forward dependency must exist before either reverse edge is admitted.
pub fn bind_result_dependencies<F,B>(
    path: Option<&str>, forward: F, reverse: B,
) -> (out: Result<(),String>)
    where F: FnOnce(&str) -> Result<(),String>, B: FnOnce() -> Result<(),String>,
    requires path.is_some() ==> forward.requires((path.unwrap(),)) && reverse.requires(()),
    ensures match path {
        None => out.is_err() && out->Err_0@ == "lifecycle result path"@,
        Some(p) => (out.is_err() && forward.ensures((p,),out)) ||
            (forward.ensures((p,),Ok(())) && reverse.ensures((),out)),
    },
{
    let p = match path {
        None => return Err("lifecycle result path".to_string()),
        Some(p) => p,
    };
    forward(p)?;
    reverse()
}

pub fn result_back_reference<'a>(schema: Option<&str>, path: Option<&'a str>) -> (out: Option<&'a str>)
    ensures out == if (schema.is_some() && schema.unwrap()@ == "chrono-worktree-managed-use-result/v1"@)
        || (schema.is_some() && schema.unwrap()@ == "chrono-main-cache-release/v1"@) { path } else { None },
{
    if facts::identity_text(schema,"chrono-worktree-managed-use-result/v1")
        || facts::identity_text(schema,"chrono-main-cache-release/v1") { path } else { None }
}

/// Only pending references may acquire a guard. Return the same reference,
/// capability and bytes together, so the next step cannot reopen the source.
pub fn guarded_receipt<T,G,E,L,R>(
    pending: Result<Option<T>,E>, lock: L, read: R,
) -> (out: Result<Option<(T,G,Vec<u8>)>,E>)
    where L: FnOnce(&T) -> Result<G,E>, R: FnOnce(&T) -> Result<Vec<u8>,E>,
    requires match pending {
        Ok(Some(t)) => lock.requires((&t,)) && read.requires((&t,)),
        _ => true,
    },
    ensures match pending {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(None),
        Ok(Some(t)) => match out {
            Ok(None) => false,
            Ok(Some((source,guard,bytes))) => source == t
                && lock.ensures((&t,),Ok(guard)) && read.ensures((&t,),Ok(bytes)),
            Err(e) => lock.ensures((&t,),Err(e)) ||
                ((exists|g:G| #[trigger] lock.ensures((&t,),Ok(g))) && read.ensures((&t,),Err(e))),
        },
    },
{
    let t = match pending? { None => return Ok(None), Some(t) => t };
    let guard = lock(&t)?;
    let bytes = read(&t)?;
    Ok(Some((t,guard,bytes)))
}

/// A cleanup can substitute for a missing terminal publication only if
/// these very bytes are published and both producer and report agree.
pub fn consume_cleanup<T,G,V,E,P,S,D,M>(
    original: Result<Option<(T,G,Vec<u8>)>,E>, published: P, producer: S, decode: D, matches: M,
) -> (out: Result<bool,E>)
    where P: FnOnce(&T,usize) -> Result<bool,E>, S: FnOnce(&T) -> Result<V,E>,
        D: FnOnce(&Vec<u8>) -> Result<V,E>, M: FnOnce(&T,&V,&V) -> bool,
    requires match original {
        Ok(Some((t,_,bytes))) => published.requires((&t,bytes.len())) && producer.requires((&t,))
            && decode.requires((&bytes,)) && forall|s:V, r:V| matches.requires((&t,&s,&r)),
        _ => true,
    },
    ensures match original {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(false),
        Ok(Some((t,_,bytes))) =>
            (out != Ok(true) && published.ensures((&t,bytes.len()),out)) ||
            (published.ensures((&t,bytes.len()),Ok(true)) && (
                (out.is_err() && producer.ensures((&t,),Err(out.unwrap_err()))) ||
                (exists|s:V| #[trigger] producer.ensures((&t,),Ok(s)) && (
                    (out.is_err() && decode.ensures((&bytes,),Err(out.unwrap_err()))) ||
                    (exists|r:V| #[trigger] decode.ensures((&bytes,),Ok(r))
                        && out.is_ok() && matches.ensures((&t,&s,&r),out->Ok_0))
                ))
            )),
    },
{
    let (t,_held,bytes) = match original? { None => return Ok(false), Some(row) => row };
    if !published(&t,bytes.len())? { return Ok(false); }
    let source = producer(&t)?;
    let report = decode(&bytes)?;
    Ok(matches(&t,&source,&report))
}

/// History can be accepted without ever creating a durable completion.
pub fn recover_original<A,C>(kind: TerminalOriginal, absence: A, completion: C)
    -> (out: Result<bool,String>)
    where A: FnOnce() -> bool, C: FnOnce() -> bool,
    requires kind is Absent ==> absence.requires(()),
        kind is Completion ==> completion.requires(()),
    ensures match kind {
        TerminalOriginal::Absent => match out {
            Ok(save) => !save && absence.ensures((), true),
            Err(e) => absence.ensures((), false)
                && e@ == "original absence adoption does not bind this enrollment"@,
        },
        TerminalOriginal::Completion => match out {
            Ok(save) => save && completion.ensures((), true),
            Err(e) => completion.ensures((), false)
                && e@ == "terminal original does not establish this attachment's handoff"@,
        },
        TerminalOriginal::Unknown => out.is_err()
            && out.unwrap_err()@ == "terminal original does not establish this attachment's handoff"@,
    },
{
    match kind {
        TerminalOriginal::Absent => {
            if absence() { return Ok(false); }
            return Err("original absence adoption does not bind this enrollment".to_string());
        },
        TerminalOriginal::Completion => if completion() { return Ok(true); },
        TerminalOriginal::Unknown => {},
    }
    Err("terminal original does not establish this attachment's handoff".to_string())
}

/// Missing and retired entries do not acquire a read guard. Only an accepted
/// completion may proceed from the original to publication and binding.
pub fn with_pending<T,U,E,F: FnOnce(T) -> Result<U,E>>(pending: Option<T>, missing: U, read: F)
    -> (out: Result<U,E>)
    requires pending.is_some() ==> read.requires((pending.unwrap(),)),
    ensures match pending {
        None => out == Ok(missing),
        Some(entry) => read.ensures((entry,),out),
    },
{
    match pending { None => Ok(missing), Some(entry) => read(entry) }
}

pub fn completion_binding<G,E,F: FnOnce() -> Result<String,E>>(
    completed: bool, guard: G, bind: F,
) -> (out: Result<Option<(G,String)>,E>)
    requires completed ==> bind.requires(()),
    ensures
        !completed ==> out == Ok(None),
        completed ==> match out {
            Ok(Some((held,digest))) => held == guard && bind.ensures((),Ok(digest)),
            Ok(None) => false,
            Err(e) => bind.ensures((),Err(e)),
        },
{
    if !completed { return Ok(None); }
    Ok(Some((guard,bind()?)))
}

/// Keep the acquired read capability alive until the save has returned.
pub fn persist_handoff<S,G,E,F>(state: S, pending: Option<(G,String)>, save: F)
    -> (out: Result<S,E>)
    where F: FnOnce(S,String) -> Result<S,E>,
    requires pending.is_some() ==> save.requires((state,pending.unwrap().1)),
    ensures match pending {
        None => out == Ok(state),
        Some((_,binding)) => save.ensures((state,binding),out),
    },
{
    match pending {
        None => Ok(state),
        Some((_guard,binding)) => save(state,binding),
    }
}

/// Install the binding in memory before writing. The save sees precisely
/// that updated state, and a failed save is never a successful visit.
pub fn save_transfer<S,G,E,A,W>(
    state: S, transfer: Result<Option<(G,String)>,E>, assign: A, write: W,
) -> (out: Result<S,E>)
    where A: FnOnce(S,String) -> S, W: FnOnce(&S) -> Result<(),E>,
    requires match transfer {
        Ok(Some((_,value))) => assign.requires((state,value)) && forall|s:S| write.requires((&s,)),
        _ => true,
    },
    ensures match transfer {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(state),
        Ok(Some((_,value))) => match out {
            Ok(next) => assign.ensures((state,value),next) && write.ensures((&next,),Ok(())),
            Err(e) => exists|s:S| #[trigger] assign.ensures((state,value),s) && write.ensures((&s,),Err(e)),
        },
    },
{
    let pending = transfer?;
    persist_handoff(state,pending,|s:S, value:String| -> (r:Result<S,E>)
        requires s == state, pending.is_some(), value == pending.unwrap().1,
        ensures match r {
            Ok(next) => assign.ensures((s,value),next) && write.ensures((&next,),Ok(())),
            Err(e) => exists|next:S| #[trigger] assign.ensures((s,value),next) && write.ensures((&next,),Err(e)),
        },
    {
        let next = assign(s,value);
        write(&next)?;
        Ok(next)
    })
}

/// A held source guard precludes substitution by an earlier cleanup result.
pub fn established_publication<E, F: FnOnce() -> Result<bool, E>>(
    published: bool, guarded: bool, consumed: F,
) -> (result: Result<bool, E>)
    requires !published && !guarded ==> consumed.requires(()),
    ensures
        published ==> result == Ok(true),
        !published && guarded ==> result == Ok(false),
        !published && !guarded ==> consumed.ensures((), result),
{
    if published { Ok(true) } else if guarded { Ok(false) } else { consumed() }
}

/// An inventory, when present, has to authorize this source before hashing.
/// A held original cannot be replaced with evidence from a previous cleanup.
pub fn publication_digest<I,P,C,D>(
    inventory: Result<Option<I>,String>, guarded: bool, published: P, consumed: C, digest: D,
) -> (out: Result<String,String>)
    where P: FnOnce(&I) -> Result<bool,String>, C: FnOnce(&I) -> Result<bool,String>,
        D: FnOnce() -> Result<String,String>,
    requires digest.requires(()),
        match inventory {
            Ok(Some(i)) => published.requires((&i,)) && (!guarded ==> consumed.requires((&i,))),
            _ => true,
        },
    ensures match inventory {
        Err(e) => out == Err(e),
        Ok(None) => digest.ensures((),out),
        Ok(Some(i)) =>
            (out.is_err() && published.ensures((&i,),Err(out.unwrap_err()))) ||
            (published.ensures((&i,),Ok(true)) && digest.ensures((),out)) ||
            (published.ensures((&i,),Ok(false)) && (
                (!guarded && out.is_err() && consumed.ensures((&i,),Err(out.unwrap_err()))) ||
                (!guarded && consumed.ensures((&i,),Ok(true)) && digest.ensures((),out)) ||
                ((guarded || consumed.ensures((&i,),Ok(false))) && out.is_err()
                    && out.unwrap_err()@ == "terminal original publication is not established"@)
            )),
    },
{
    let inventory = inventory?;
    if let Some(i) = inventory.as_ref() {
        let found = published(i)?;
        let accepted = established_publication(found, guarded, || -> (r:Result<bool,String>)
            requires !guarded,
            ensures consumed.ensures((i,),r),
        { consumed(i) })?;
        require_match(accepted, "terminal original publication is not established".to_string())?;
    }
    digest()
}

/// Decode the guarded bytes once. History cannot authorize a transfer, and
/// the completion check and binding must use the very same terminal.
pub fn terminal_transfer<T,G,V,D,C,B>(
    original: Result<Option<(T,Option<G>,Vec<u8>)>,String>, decode: D, classify: C, bind: B,
) -> (out: Result<Option<(Option<G>,String)>,String>)
    where D: FnOnce(&Vec<u8>) -> Result<V,String>, C: FnOnce(&T,&V) -> Result<bool,String>,
        B: FnOnce(&T,&Vec<u8>,bool) -> Result<String,String>,
    requires match original {
        Ok(Some((t,g,bytes))) => decode.requires((&bytes,))
            && (forall|r:V| classify.requires((&t,&r,)))
            && bind.requires((&t,&bytes,g.is_some())),
        _ => true,
    },
    ensures match original {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(None),
        Ok(Some((t,g,bytes))) =>
            (out.is_err() && decode.ensures((&bytes,),Err(out->Err_0))) ||
            (exists|r:V| #[trigger] decode.ensures((&bytes,),Ok(r)) && match out {
                Ok(None) => classify.ensures((&t,&r),Ok(false)),
                Ok(Some((held,value))) => held == g && classify.ensures((&t,&r),Ok(true))
                    && bind.ensures((&t,&bytes,g.is_some()),Ok(value)),
                Err(e) => classify.ensures((&t,&r),Err(e)) ||
                    (classify.ensures((&t,&r),Ok(true))
                        && bind.ensures((&t,&bytes,g.is_some()),Err(e))),
            }),
    },
{
    let (t,guard,bytes) = match original? { None => return Ok(None), Some(row) => row };
    let document = decode(&bytes)?;
    let completed = classify(&t,&document)?;
    let guarded = guard.is_some();
    completion_binding(completed,guard,|| -> (r:Result<String,String>)
        ensures bind.ensures((&t,&bytes,guarded),r),
    { bind(&t,&bytes,guarded) })
}

/// Only serialize facts for terminals with a recorded binding.
pub fn terminal_payload<'a, T, F: FnOnce() -> T>(binding: Option<&'a str>, build: F)
    -> (result: Option<(T, &'a str)>)
    requires binding.is_some() ==> build.requires(()),
    ensures match binding {
        None => result.is_none(),
        Some(digest) => result.is_some() && result.unwrap().1 == digest
            && build.ensures((), result.unwrap().0),
    },
{
    match binding { None => None, Some(digest) => Some((build(), digest)) }
}

/// Missing handoff evidence is different from a changed durable binding.
pub fn terminal_handoff<'a, T, F>(
    terminal: Option<Option<(T, &'a str)>>, retired: bool, digest: F,
) -> (out: Result<Option<(T, &'a str)>, String>)
    where F: FnOnce(&T) -> Result<String, String>,
    requires match terminal {
        Some(Some((record, _))) if !retired => digest.requires((&record,)),
        _ => true,
    },
    ensures match terminal {
        None | Some(None) => out == Ok(None),
        Some(Some((record, binding))) =>
            if retired {
                out.is_err() && out->Err_0@ == "terminal handoff binding changed; preserve originals"@
            } else { match out {
                Ok(payload) => payload == Some((record, binding)) &&
                    exists|value:String| #[trigger] digest.ensures((&record,), Ok(value)) && value@ == binding@,
                Err(e) => digest.ensures((&record,), Err(e)) ||
                    (e@ == "terminal handoff binding changed; preserve originals"@ &&
                    exists|value:String| #[trigger] digest.ensures((&record,), Ok(value)) && value@ != binding@),
            } },
    },
{
    let (record, binding) = match terminal {
        Some(Some((record, binding))) => (record, binding),
        _ => return Ok(None),
    };
    match handoff_matches(retired, binding, || -> (r:Result<String,String>)
        requires !retired,
        ensures digest.ensures((&record,), r),
    { digest(&record) }) {
        Err(e) => Err(e),
        Ok(true) => Ok(Some((record, binding))),
        Ok(false) => Err("terminal handoff binding changed; preserve originals".to_string()),
    }
}

/// A path mismatch must not be hidden by a later I/O failure.
pub fn canonical_step<E, F: FnOnce() -> Result<bool, E>>(
    prior: Result<bool, E>, inspect: F,
) -> (out: Result<bool, E>)
    requires prior == Ok(true) ==> inspect.requires(()),
    ensures
        prior == Ok(true) ==> inspect.ensures((), out),
        prior != Ok(true) ==> out == prior,
        out == Ok(true) ==> prior == Ok(true),
{
    match prior {
        Ok(true) => inspect(),
        _ => prior,
    }
}

/// The ownership file can be opened only after the policy and namespace agree.
pub fn check_owner<F: FnOnce() -> Result<String, String>>(
    schema: &str, owner: Option<(bool, &str, F)>,
) -> (result: Result<(), String>)
    requires match owner {
        Some((true, _, read)) if schema@ == "chrono-worktree-automatic-cleanup/v2"@ => read.requires(()),
        _ => true,
    },
    ensures match owner {
        None => if schema@ == "chrono-worktree-automatic-cleanup/v2"@ {
            result.is_err() && result.unwrap_err()@ ==
                "kernel enrollment ownership is missing; preserve legacy/unknown work"@
        } else { result == Ok(()) },
        Some((inside, expected, read)) =>
            if !inside || schema@ != "chrono-worktree-automatic-cleanup/v2"@ {
                result.is_err() && result.unwrap_err()@ == "enrollment ownership policy mismatch"@
            } else { match result {
                Ok(()) => exists|id:String| #[trigger] read.ensures((), Ok(id)) && id@ == expected@,
                Err(e) => read.ensures((), Err(e)) || (e@ == "enrollment lease identity changed"@
                    && exists|id:String| #[trigger] read.ensures((), Ok(id)) && id@ != expected@),
            } },
    },
{
    let kernel = schema == "chrono-worktree-automatic-cleanup/v2";
    let scope = match &owner { None => None, Some((inside, _, _)) => Some(*inside) };
    if let Some(error) = enrollment_owner_error(kernel, scope) {
        return Err(error.to_string());
    }
    match owner {
        None => Ok(()),
        Some((_, expected, read)) => match read() {
            Err(e) => Err(e),
            Ok(id) => {
                assert(read.ensures((), Ok(id)));
                if id.as_str() == expected { Ok(()) }
                else { Err("enrollment lease identity changed".to_string()) }
            },
        },
    }
}

/// Attachment equality includes both inode identities, the Git file contents,
/// and the platform's comparison of the metadata paths.
pub fn attachment_matches(path: bool, gitfile: &str, git_id: &str, metadata_id: &str,
    original_file: &str, original_git: &str, original_metadata: &str) -> (same: bool)
    ensures same == (path && gitfile@ == original_file@ && git_id@ == original_git@
        && metadata_id@ == original_metadata@),
{
    path && gitfile == original_file && git_id == original_git && metadata_id == original_metadata
}

pub enum AttachmentCheck { Main, Linked, Reject }

pub fn attachment_check(cache_only: bool, main_adopted: bool, coordinator: bool)
    -> (action: AttachmentCheck)
    ensures
        (action is Linked) == !cache_only,
        (action is Main) == (cache_only && main_adopted && coordinator),
        (action is Reject) == (cache_only && (!main_adopted || !coordinator)),
{
    if !cache_only { AttachmentCheck::Linked }
    else if main_adopted && coordinator { AttachmentCheck::Main }
    else { AttachmentCheck::Reject }
}

/// The filesystem may report absence, a conflicting object, or an I/O error.
/// Only the first case authorizes inspection of the next lock.
pub fn inspect_locks<E, F: Fn(usize) -> Option<E>>(count: usize, inspect: F)
    -> (result: Result<(), (usize,E)>)
    requires forall|i:usize| i < count ==> inspect.requires((i,)),
    ensures match result {
        Ok(()) => forall|i:usize| i < count ==> #[trigger] inspect.ensures((i,), None),
        Err((i,e)) => i < count && inspect.ensures((i,), Some(e))
            && forall|j:usize| j < i ==> #[trigger] inspect.ensures((j,), None),
    },
{
    let mut i = 0;
    while i < count
        invariant i <= count, forall|k:usize| k < count ==> inspect.requires((k,)),
            forall|j:usize| j < i ==> #[trigger] inspect.ensures((j,), None),
        decreases count - i,
    {
        if let Some(e) = inspect(i) {
            return Err((i,e));
        }
        i += 1;
    }
    Ok(())
}

pub fn require_match<E>(observed: bool, mismatch: E) -> (out: Result<(), E>)
    ensures out == if observed { Ok(()) } else { Err(mismatch) },
{
    if observed { Ok(()) } else { Err(mismatch) }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy, serde::Serialize, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub enum AdoptedBirth {
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "established"))]
    Established,
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "interrupted-not-established"))]
    InterruptedNotEstablished,
}

pub enum BirthSource { Invalid, Imported, Adopted, Recovered, Sealed }

pub(crate) fn resolve_birth<R,S>(kind:Option<&str>, adopted:Option<AdoptedBirth>,
    sealed:bool, recovered:bool, recover:R, read:S) -> (out:Result<Option<AdoptedBirth>,String>)
    where R:FnOnce()->Result<Option<AdoptedBirth>,String>,
          S:FnOnce()->Result<Option<AdoptedBirth>,String>,
    requires recover.requires(()), read.requires(()),
    ensures if !facts::names(kind,"birth"@) {
        if adopted.is_some() {
            out.is_err() && out->Err_0@=="current birth fact belongs to another enrollment kind"@
        } else {out==Ok(None)}
    } else if adopted.is_some() {out==Ok(adopted)}
    else if !sealed && recovered {recover.ensures((),out)}
    else {read.ensures((),out)},
{
    match birth_source(kind,adopted.is_some(),sealed,recovered) {
        BirthSource::Invalid=>Err("current birth fact belongs to another enrollment kind".to_string()),
        BirthSource::Imported=>Ok(None),
        BirthSource::Adopted=>Ok(adopted),
        BirthSource::Recovered=>recover(),
        BirthSource::Sealed=>read(),
    }
}

pub(crate) fn birth_admitted(fact:Result<Option<AdoptedBirth>,String>) -> (out:Result<(),String>)
    ensures match fact {Ok(_)=>out==Ok(()),Err(e)=>out==Err(e)},
{
    fact?;
    Ok(())
}

pub(crate) fn birth_source(kind: Option<&str>, adopted: bool, sealed: bool, recovered: bool)
    -> (source: BirthSource)
    ensures
        (source is Invalid) == (!facts::names(kind, "birth"@) && adopted),
        (source is Imported) == (!facts::names(kind, "birth"@) && !adopted),
        (source is Adopted) == (facts::names(kind, "birth"@) && adopted),
        (source is Recovered) == (facts::names(kind, "birth"@) && !adopted && !sealed && recovered),
        (source is Sealed) == (facts::names(kind, "birth"@) && !adopted && (sealed || !recovered)),
{
    if !facts::identity_text(kind, "birth") {
        if adopted { BirthSource::Invalid } else { BirthSource::Imported }
    } else if adopted { BirthSource::Adopted }
    else if !sealed && recovered { BirthSource::Recovered }
    else { BirthSource::Sealed }
}

/// Before adoption protect the original address, even when its bytes are missing.
pub(crate) fn birth_guard_field(kind: Option<&str>, adopted: bool, sealed: bool)
    -> (field: Option<&'static str>)
    ensures field == if !facts::names(kind, "birth"@) || adopted { None }
        else if sealed { Some("sealed_receipt") } else { Some("recovered_receipt") },
{
    if !facts::identity_text(kind, "birth") || adopted { None }
    else if sealed { Some("sealed_receipt") } else { Some("recovered_receipt") }
}

pub(crate) fn recovered_birth(schema: Option<&str>, bound: bool, outcome: Option<&str>, terminal: Option<&str>)
    -> (fact: Result<Option<AdoptedBirth>, &'static str>)
    ensures fact == if facts::names(schema, "chrono-worktree-interrupted-birth/v2"@) && bound
        && facts::names(outcome, "not-established"@) && facts::names(terminal, "not-claimed"@) {
        Ok(Some(AdoptedBirth::InterruptedNotEstablished))
    } else { Err("recovered birth receipt does not establish this enrollment") },
{
    if facts::identity_text(schema, "chrono-worktree-interrupted-birth/v2") && bound
        && facts::identity_text(outcome, "not-established") && facts::identity_text(terminal, "not-claimed") {
        Ok(Some(AdoptedBirth::InterruptedNotEstablished))
    } else { Err("recovered birth receipt does not establish this enrollment") }
}

pub(crate) fn sealed_birth(status: Option<&str>, destination: bool, reference: Option<&str>, branch: &str)
    -> (fact: Result<Option<AdoptedBirth>, &'static str>)
    ensures fact == if (facts::names(status, "created"@) || facts::names(status, "reconstructed"@))
        && destination && facts::names(reference, branch@) { Ok(Some(AdoptedBirth::Established)) }
        else { Err("birth receipt does not establish this enrollment") },
{
    if (facts::identity_text(status, "created") || facts::identity_text(status, "reconstructed"))
        && destination && facts::identity_text(reference, branch) {
        Ok(Some(AdoptedBirth::Established))
    } else { Err("birth receipt does not establish this enrollment") }
}

pub fn ledger_snapshot<E>(observed: Result<Vec<u8>, E>, expected: &[u8], changed: E)
    -> (result: Result<(), E>)
    ensures result == match observed {
        Err(e) => Err(e),
        Ok(bytes) => if bytes@ == expected@ { Ok(()) } else { Err(changed) },
    },
{
    match observed {
        Err(e) => Err(e),
        Ok(bytes) if facts::equal_bytes(bytes.as_slice(), expected) => Ok(()),
        Ok(_) => Err(changed),
    }
}

/// Require the v2 admission lease before inspecting any entry. Foreign
/// paths stop the scan before either namespace or gate can be trusted.
pub fn ledger_update_path<P,F,N,G,R>(
    schema: &str, leased: bool, count: usize, local: F, namespace: N, gate: G, resolve: R,
) -> (out: Result<P,String>)
    where F: Fn(usize) -> bool, N: FnOnce() -> Result<(),String>,
        G: FnOnce() -> Result<(),String>, R: FnOnce() -> Result<P,String>,
    requires forall|i:usize| i < count ==> local.requires((i,)),
        namespace.requires(()), gate.requires(()), resolve.requires(()),
    ensures
        schema@ == "chrono-worktree-automatic-cleanup/v2"@ && !leased ==>
            out.is_err() && out->Err_0@ == "enrollment update requires its current admission capability"@,
        schema@ != "chrono-worktree-automatic-cleanup/v2"@ || leased ==>
            (out.is_err() && out->Err_0@ == "enrollment update cannot write another worktree"@
                && exists|j:usize| j < count && #[trigger] local.ensures((j,),false)
                    && forall|i:usize| i < j ==> #[trigger] local.ensures((i,),true)) ||
            ((forall|i:usize| i < count ==> #[trigger] local.ensures((i,),true)) &&
                ((out.is_err() && namespace.ensures((),Err(out->Err_0))) ||
                    (namespace.ensures((),Ok(())) &&
                        ((out.is_err() && gate.ensures((),Err(out->Err_0))) ||
                            (gate.ensures((),Ok(())) && resolve.ensures((),out)))))),
{
    if schema == "chrono-worktree-automatic-cleanup/v2" && !leased {
        return Err("enrollment update requires its current admission capability".to_string());
    }
    let mut j = 0;
    while j < count
        invariant j <= count,
            schema@ != "chrono-worktree-automatic-cleanup/v2"@ || leased,
            namespace.requires(()), gate.requires(()), resolve.requires(()),
            forall|i:usize| i < count ==> local.requires((i,)),
            forall|i:usize| i < j ==> #[trigger] local.ensures((i,),true),
        decreases count - j,
    {
        if !local(j) {
            return Err("enrollment update cannot write another worktree".to_string());
        }
        j += 1;
    }
    namespace()?;
    gate()?;
    resolve()
}

/// Failure to open a configured inventory cannot select the untracked
/// writer. A genuinely absent inventory requires no prior ledger read.
pub fn save_enrollment<I,W,F>(
    inventory: Result<Option<I>,String>, write: W, retained: F,
) -> (out: Result<(),String>)
    where W: FnOnce() -> Result<(),String>, F: FnOnce(I,W) -> Result<(),String>,
    requires match inventory {
        Err(_) => true,
        Ok(None) => write.requires(()),
        Ok(Some(i)) => retained.requires((i,write)),
    },
    ensures match inventory {
        Err(e) => out == Err(e),
        Ok(None) => write.ensures((),out),
        Ok(Some(i)) => retained.ensures((i,write),out),
    },
{
    match inventory? { None => write(), Some(i) => retained(i,write) }
}

pub fn enrollment_available(index: Option<usize>) -> (result: Result<(), &'static str>)
    ensures result == if index.is_some() {
        Err("path is already enrolled; preserve its original state")
    } else { Ok(()) },
{
    match index {
        Some(_) => Err("path is already enrolled; preserve its original state"),
        None => Ok(()),
    }
}

pub fn checkout_reference(branch: &str) -> (reference: String)
    ensures reference@ == if branch@ == "HEAD"@ { branch@ } else { "refs/heads/"@ + branch@ },
{
    if branch == "HEAD" { return branch.to_string(); }
    let mut reference = "refs/heads/".to_string();
    reference.push_str(branch);
    reference
}

/// A reported main reference is already qualified. A detached main checkout
/// must never borrow a branch from the linked enrollment.
pub fn branch_lock(main: Option<&str>, branch: &str) -> (reference: Option<String>)
    ensures match main {
        Some(name) => if name@ == "HEAD"@ { reference.is_none() }
            else { reference.is_some() && reference.unwrap()@ == name@ },
        None => if branch@ == "HEAD"@ { reference.is_none() }
            else { reference.is_some() && reference.unwrap()@ == "refs/heads/"@ + branch@ },
    },
{
    match main {
        Some(name) if name != "HEAD" => Some(name.to_string()),
        None if branch != "HEAD" => Some(checkout_reference(branch)),
        _ => None,
    }
}

pub fn inventory_path(observation: Option<(bool,bool,bool)>) -> (row: InventoryPath)
    ensures match observation {
        None => row is Missing,
        Some((equal, child, parent)) => if equal { row is Target }
            else if child || parent { row is Overlap } else { row is Other },
    },
{
    match observation {
        None => InventoryPath::Missing,
        Some((true, _, _)) => InventoryPath::Target,
        Some((_, child, parent)) if child || parent => InventoryPath::Overlap,
        _ => InventoryPath::Other,
    }
}

pub fn attached_destination<F: Fn(usize) -> bool>(count: usize, attached: F) -> (found: bool)
    requires forall|i:usize| i < count ==> attached.requires((i,)),
    ensures
        found ==> exists|i:usize| i < count && #[trigger] attached.ensures((i,), true),
        !found ==> forall|i:usize| i < count ==> #[trigger] attached.ensures((i,), false),
{
    let mut i = 0;
    while i < count
        invariant i <= count, forall|k:usize| k < count ==> attached.requires((k,)),
            forall|j:usize| j < i ==> #[trigger] attached.ensures((j,), false),
        decreases count - i,
    {
        if attached(i) {
            assert(attached.ensures((i,), true));
            return true;
        }
        i += 1;
    }
    false
}

/// The next capability is consulted only if every prior check succeeded.
pub fn after_check<T, E, F: FnOnce() -> Result<T, E>>(prior: Result<(), E>, next: F)
    -> (out: Result<T, E>)
    requires prior.is_ok() ==> next.requires(()),
    ensures
        prior.is_ok() ==> next.ensures((), out),
        prior.is_err() ==> out == Err(prior.unwrap_err()),
        out.is_ok() ==> prior.is_ok(),
{
    match prior { Err(e) => Err(e), Ok(()) => next() }
}

pub fn optional_check<E, F: FnOnce() -> Result<(), E>>(check: Option<F>) -> (out: Result<(), E>)
    requires check.is_some() ==> check.unwrap().requires(()),
    ensures match check { None => out == Ok(()), Some(f) => f.ensures((), out) },
{
    match check { None => Ok(()), Some(f) => f() }
}

pub fn release_gate<R,D>(leased: bool, token: &[u8], read: R, remove: D) -> (removed: bool)
    where R: FnOnce() -> Option<Vec<u8>>, D: FnOnce() -> bool,
    requires
        !leased ==> read.requires(()),
        !leased && (exists|v:Vec<u8>| #[trigger] read.ensures((),Some(v)) && v@ == token@)
            ==> remove.requires(()),
    ensures
        leased ==> !removed,
        !leased ==> exists|observed:Option<Vec<u8>>| #[trigger] read.ensures((), observed)
            && match observed {
                Some(v) if v@ == token@ => remove.ensures((), removed),
                _ => !removed,
            },
{
    if leased { return false; }
    let observed = read();
    assert(read.ensures((), observed));
    match observed {
        Some(v) if facts::equal_bytes(v.as_slice(), token) => {
            assert(read.ensures((), Some(v)));
            remove()
        },
        _ => false,
    }
}

pub fn birth_admission<E, F: FnOnce() -> Result<bool, E>>(destination: Result<bool, E>, registered: F,
    occupied: E, attached: E) -> (out: Result<(), E>)
    requires destination == Ok(false) ==> registered.requires(()),
    ensures match destination {
        Err(error) => out == Err(error),
        Ok(true) => out == Err(occupied),
        Ok(false) => match out {
            Ok(()) => registered.ensures((), Ok(false)),
            Err(error) => registered.ensures((), Err(error))
                || (error == attached && registered.ensures((), Ok(true))),
        },
    },
{
    match destination {
        Err(error) => Err(error),
        Ok(true) => Err(occupied),
        Ok(false) => match registered() {
            Err(error) => Err(error),
            Ok(true) => Err(attached),
            Ok(false) => Ok(()),
        },
    }
}

pub fn checkout_branch<'a>(current: Option<&'a str>, original: &'a str) -> (out: &'a str)
    ensures out == match current { Some(name) => name, None => original },
{
    match current { Some(name) => name, None => original }
}

/// A present non-array cannot establish completion, even without a row count.
pub fn pending_handoff(uses_null: bool, uses: Option<usize>, releases_null: bool,
    releases: Option<usize>) -> (pending: bool)
    ensures !pending == ((uses_null || uses == Some(0usize))
        && (releases_null || releases == Some(0usize))),
{
    (!uses_null && uses != Some(0)) || (!releases_null && releases != Some(0))
}

pub enum AgentCheck { Invalid, ImportedCreator, CheckReceipt, Accept }
pub fn agent_check(creator: Option<bool>, custodian: Option<bool>, birth: bool)
    -> (check: AgentCheck)
    ensures
        (check is Invalid) == (creator == Some(false) || custodian == Some(false)),
        (check is CheckReceipt) == (birth && creator != Some(false) && custodian != Some(false)),
        (check is ImportedCreator) == (!birth && creator == Some(true) && custodian != Some(false)),
        (check is Accept) == (!birth && creator.is_none() && custodian != Some(false)),
{
    match (creator, custodian) {
        (Some(false), _) | (_, Some(false)) => AgentCheck::Invalid,
        _ if birth => AgentCheck::CheckReceipt,
        (Some(true), _) => AgentCheck::ImportedCreator,
        _ => AgentCheck::Accept,
    }
}

pub(crate) fn check_enrollment_agents(
    creator: Option<(&str, &str)>, custodian: Option<(&str, &str)>, birth: bool,
) -> (check: AgentCheck)
    ensures ({
        let creator = recorded_identity::recorded_agent_valid(creator);
        let custodian = recorded_identity::recorded_agent_valid(custodian);
        &&& (check is Invalid) == (creator == Some(false) || custodian == Some(false))
        &&& (check is CheckReceipt) == (birth && creator != Some(false) && custodian != Some(false))
        &&& (check is ImportedCreator) == (!birth && creator == Some(true) && custodian != Some(false))
        &&& (check is Accept) == (!birth && creator.is_none() && custodian != Some(false))
    }),
{
    agent_check(
        recorded_identity::validate_recorded_agent(creator),
        recorded_identity::validate_recorded_agent(custodian),
        birth,
    )
}

pub fn creator_matches(current: Option<(&str,&str)>, recorded: Option<(&str,&str)>) -> (same: bool)
    ensures same == match (current, recorded) {
        (Some((a,b)), Some((c,d))) => a@ == c@ && b@ == d@,
        (None,None) => true,
        _ => false,
    },
{
    match (current,recorded) {
        (Some((a,b)),Some((c,d))) => a == c && b == d,
        (None,None) => true,
        _ => false,
    }
}

pub fn handoff_matches<E, D>(retired: bool, established: &str, digest: D)
    -> (out: Result<bool, E>)
    where D: FnOnce() -> Result<String, E>,
    requires !retired ==> digest.requires(()),
    ensures retired ==> out == Ok(false),
        !retired ==> match out {
            Err(e) => digest.ensures((), Err(e)),
            Ok(same) => exists|value:String| #[trigger] digest.ensures((), Ok(value))
                && same == (value@ == established@),
        },
{
    if retired { return Ok(false); }
    match digest() {
        Err(e) => Err(e),
        Ok(value) => {
            assert(digest.ensures((), Ok(value)));
            Ok(value.as_str() == established)
        },
    }
}

#[verifier::prophetic]
pub open spec fn skipped_enrollment<'a, F: Fn(usize) -> (bool, &'a str)>(row: F, j: usize) -> bool {
    exists|state: (bool, &'a str)| #[trigger] row.ensures((j,), state)
        && (!state.0 || state.1@ == "disposed"@)
}

/// Only the first live enrollment is authoritative for the addressed path.
pub fn current_enrollment<'a, F: Fn(usize) -> (bool, &'a str)>(count: usize, row: F) -> (out: Option<usize>)
    requires forall|i: usize| i < count ==> row.requires((i,)),
    ensures
        out.is_some() ==> out.unwrap() < count && exists|state: (bool, &'a str)|
            #[trigger] row.ensures((out.unwrap(),), state) && state.0 && state.1@ != "disposed"@,
        forall|j: usize| j < count && (out.is_none() || j < out.unwrap()) ==> #[trigger] skipped_enrollment(row, j),
{
    let mut i = 0;
    while i < count
        invariant i <= count, forall|k:usize| k < count ==> row.requires((k,)),
            forall|j:usize| j < i ==> #[trigger] skipped_enrollment(row, j),
        decreases count - i,
    {
        let state = row(i);
        assert(row.ensures((i,), state));
        if state.0 && state.1 != "disposed" {
            assert(exists|hit: (bool, &'a str)| #[trigger] row.ensures((i,), hit)
                && hit.0 && hit.1@ != "disposed"@);
            return Some(i);
        }
        assert(skipped_enrollment(row, i));
        i += 1;
    }
    None
}

/// The OS supplies path equality and component overlap. A missing path is
/// distinct from an unrelated row. The first row is the primary checkout.
pub enum InventoryPath { Missing, Target, Overlap, Other }

pub open spec fn unrelated(rows: &[InventoryPath], end: int) -> bool {
    forall|j:int| 0 <= j < end ==> rows@[j] is Other
}

pub open spec fn unique_target(rows: &[InventoryPath], end: int, k: int) -> bool {
    0 <= k < end && rows@[k] is Target
        && forall|j:int| 0 <= j < end && j != k ==> rows@[j] is Other
}

pub fn maintenance_target(source: bool, rows: &[InventoryPath]) -> (selected: Result<usize, &'static str>)
    ensures
        selected.is_ok() ==> !source && selected.unwrap() > 0
            && unique_target(rows, rows.len() as int, selected.unwrap() as int),
        forall|k:int| !source && k > 0 && #[trigger] unique_target(rows, rows.len() as int, k)
            ==> selected == Ok(k as usize),
        source || (rows.len() > 0 && rows@[0] is Target)
            ==> selected == Err("cannot maintain the source or main worktree"),
{
    if source || (rows.len() > 0 && matches!(rows[0], InventoryPath::Target)) {
        return Err("cannot maintain the source or main worktree");
    }
    let mut selected: Option<usize> = None;
    let mut duplicate = false;
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            selected.is_none() ==> unrelated(rows, i as int),
            selected.is_some() ==> 0 < selected.unwrap() < i && rows@[selected.unwrap() as int] is Target,
            !duplicate && selected.is_some() ==> unique_target(rows, i as int, selected.unwrap() as int),
            duplicate ==> forall|k:int| !unique_target(rows, rows.len() as int, k),
            !source, rows.len() > 0 ==> !(rows@[0] is Target),
        decreases rows.len() - i,
    {
        match rows[i] {
            InventoryPath::Missing | InventoryPath::Overlap => {
                assert forall|k:int| !unique_target(rows, rows.len() as int, k) by {
                    if k != i { assert(!(rows@[i as int] is Other)); }
                }
                if matches!(rows[i], InventoryPath::Missing) {
                    return Err("worktree inventory has no path");
                }
                return Err("nested or overlapping worktree must be preserved");
            },
            InventoryPath::Target => {
                if let Some(previous) = selected {
                    assert forall|k:int| !unique_target(rows, rows.len() as int, k) by {
                        if k != i { assert(!(rows@[i as int] is Other)); }
                        else { assert(!(rows@[previous as int] is Other)); }
                    }
                    duplicate = true;
                } else {
                    selected = Some(i);
                }
            },
            InventoryPath::Other => (),
        }
        i += 1;
    }
    match selected {
        Some(k) if !duplicate => Ok(k),
        _ => Err("worktree identity or ownership lock mismatch"),
    }
}

pub fn checkout_reference_matches(detached: bool, recorded: Option<&str>, reference: &str)
    -> (matches: bool)
    ensures matches == (if reference@ == "HEAD"@ { detached && recorded.is_none() }
        else { !detached && match recorded { None => false, Some(name) => name@ == reference@ } }),
{
    if reference == "HEAD" { detached && recorded.is_none() }
    else { !detached && match recorded { None => false, Some(name) => name == reference } }
}

pub fn physical_checkout(canonical: bool, top: bool, common: bool, actual_head: &str,
    head: &str, actual_branch: &str, branch: &str) -> (same: bool)
    ensures same == (canonical && top && common && actual_head@ == head@ && actual_branch@ == branch@),
{
    canonical && top && common && actual_head == head && actual_branch == branch
}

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

pub open spec fn cache_binding(binding: &CacheHistoryBinding) -> bool {
    binding.receipt_matches
        && binding.result_checkout_matches && binding.result_generation_matches
        && binding.result_intent_matches && binding.intent_checkout_matches
        && binding.intent_attachment_matches && binding.intent_generation_matches && binding.owner_matches
}

pub fn cache_records_match(binding: &CacheHistoryBinding) -> (verified: bool)
    ensures verified == cache_binding(binding),
{
    binding.receipt_matches && binding.result_checkout_matches
        && binding.result_generation_matches && binding.result_intent_matches
        && binding.intent_checkout_matches && binding.intent_attachment_matches
        && binding.intent_generation_matches && binding.owner_matches
}

/// Cache rotation consumes both the original result and the intent for its generation.
pub fn cache_history_result(binding: &CacheHistoryBinding, status: &str) -> (verified: bool)
    ensures verified == (status@ == "cleaned"@ && cache_binding(binding)),
{
    status == "cleaned" && cache_records_match(binding)
}

/// A previous failure can prompt a fresh custody check, never authorize deletion.
pub fn custody_retry(binding: &CacheHistoryBinding, status: &str, pending: bool,
    generation: u64, current: u64, same_progress: bool, same_head: bool, saved: bool)
    -> (check: bool)
    ensures check == (status@ == "failed"@ && pending && generation == current
        && same_progress && same_head && saved && cache_binding(binding)),
{
    status == "failed" && pending && generation == current && same_progress
        && same_head && saved && cache_records_match(binding)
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

/// A failed age attempt can publish a cache intent before it has an age outcome.
/// Binding its original is independent of confirming a successful disposition.
pub fn record_cache_receipt(cache: bool, cleaned: bool, same_path: bool,
    same_generation: bool, same_intent: bool) -> (bind: bool)
    ensures bind == (same_path && if cleaned {cache} else {same_generation && same_intent}),
{
    same_path && if cleaned {cache} else {same_generation && same_intent}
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

/// A live hold can defer a new disposition, but cannot settle an outstanding lock.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum ArtifactAction { Proceed, Defer, ReleaseOnly }

pub fn artifact_action(held: usize, all_remaining: bool, locked: bool) -> (action: ArtifactAction)
    ensures action == if held == 0 || !all_remaining { ArtifactAction::Proceed }
        else if locked { ArtifactAction::ReleaseOnly } else { ArtifactAction::Defer },
{
    if held == 0 || !all_remaining { ArtifactAction::Proceed }
    else if locked { ArtifactAction::ReleaseOnly }
    else { ArtifactAction::Defer }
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

/// Input verification consumes the very bytes whose identity was checked.
pub fn lifecycle_bytes<F>(bytes: Vec<u8>, actual: &str, expected: &str, verify: F)
    -> (out: Result<Vec<u8>,String>)
    where F: FnOnce(&Vec<u8>) -> Result<(),String>,
    requires actual@ == expected@ ==> verify.requires((&bytes,)),
    ensures
        actual@ != expected@ ==> out.is_err() && out.unwrap_err()@ == "original lifecycle receipt changed"@,
        actual@ == expected@ ==> match out {
            Ok(accepted) => accepted == bytes && verify.ensures((&bytes,),Ok(())),
            Err(e) => verify.ensures((&bytes,),Err(e)),
        },
{
    if actual != expected { return Err("original lifecycle receipt changed".to_string()); }
    verify(&bytes)?;
    Ok(bytes)
}

/// The report owner, invocation and policy all identify the same automatic cleanup.
pub(crate) fn cleanup_identity(schema:Option<&str>,operation:Option<&str>,automatic:Option<bool>,
    host_matches:bool,config:Option<&str>,expected_config:&str,
    path:Option<&str>,expected_path:&str,token:Option<&str>,expected_token:&str)
    -> (r:AutomaticCleanupReceipt)
    ensures r.schema_matches==facts::names(schema,"chrono-worktree-report/v1"@),
        r.cleanup_operation==facts::names(operation,"cleanup"@),r.automatic==(automatic==Some(true)),
        r.host_matches==host_matches,r.config_matches==facts::names(config,expected_config@),
        r.attempt_matches==facts::names(path,expected_path@),
        r.token_matches==facts::names(token,expected_token@),
{
    AutomaticCleanupReceipt {
        schema_matches:facts::identity_text(schema,"chrono-worktree-report/v1"),
        cleanup_operation:facts::identity_text(operation,"cleanup"),
        automatic:matches!(automatic,Some(true)),host_matches,
        config_matches:facts::identity_text(config,expected_config),
        attempt_matches:facts::identity_text(path,expected_path),
        token_matches:facts::identity_text(token,expected_token),
    }
}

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

/// Ignore retired and already reported attempts before consulting the
/// terminal. Ownership and the durable handoff precede any report access.
pub fn pending_cleanup<A,T,H,F,P>(
    retired: bool, last: Option<(A,bool)>, terminal: Option<T>, handoff: F, canonical: P,
) -> (out: Result<Option<(A,T,H)>,String>)
    where F: FnOnce() -> Result<Option<H>,String>, P: FnOnce(&A) -> bool,
    requires match last {
        Some((a,false)) if !retired && terminal.is_some() =>
            handoff.requires(()) && canonical.requires((&a,)),
        _ => true,
    },
    ensures match last {
        Some((a,false)) if !retired => match terminal {
            None => out.is_err() && out->Err_0@ == "cleanup result has no terminal owner"@,
            Some(t) => match out {
                Ok(Some((attempt,owner,binding))) => attempt == a && owner == t
                    && handoff.ensures((),Ok(Some(binding))) && canonical.ensures((&a,),true),
                Ok(None) => false,
                Err(e) => handoff.ensures((),Err(e)) ||
                    (handoff.ensures((),Ok(None)) && e@ == "cleanup result terminal facts not established"@) ||
                    ((exists|h:H| #[trigger] handoff.ensures((),Ok(Some(h))))
                        && canonical.ensures((&a,),false)
                        && e@ == "cleanup result path differs from its recorded invocation"@),
            },
        },
        _ => out == Ok(None),
    },
{
    if retired { return Ok(None); }
    let a = match last { Some((a,false)) => a, _ => return Ok(None) };
    let t = match terminal {
        Some(t) => t,
        None => return Err("cleanup result has no terminal owner".to_string()),
    };
    let binding = match handoff()? {
        Some(h) => h,
        None => return Err("cleanup result terminal facts not established".to_string()),
    };
    if !canonical(&a) {
        return Err("cleanup result path differs from its recorded invocation".to_string());
    }
    Ok(Some((a,t,binding)))
}

/// Only an unambiguous producer record can defer reading an interrupted
/// report. Missing or malformed records still need the normal read checks.
pub fn defer_cleanup(count: usize, sealed: Option<bool>, interrupted: bool,
    unknown: bool, returned: bool) -> (defer: bool)
    ensures defer == (count == 1 && sealed.is_some() &&
        (!sealed.unwrap() || (interrupted && unknown && !returned))),
{
    if count != 1 { return false; }
    match sealed {
        Some(flag) => unfinished_cleanup_publication(flag,interrupted,unknown,returned),
        None => false,
    }
}

/// Publication cannot rescue a mismatched report. The consumer must
/// validate all retained inputs before the receipt is returned for storage.
pub fn confirm_cleanup<P,V>(
    bound: bool, published: P, inputs: V,
) -> (out: Result<(),String>)
    where P: FnOnce() -> Result<bool,String>, V: FnOnce() -> Result<(),String>,
    requires bound ==> published.requires(()) && inputs.requires(()),
    ensures
        !bound ==> out.is_err() && out.unwrap_err()@ == "cleanup result does not bind this terminal attempt"@,
        bound ==> (published.ensures((),Ok(true)) && inputs.ensures((),out)) ||
            (out.is_err() && (published.ensures((),Err(out.unwrap_err())) ||
                (published.ensures((),Ok(false))
                    && out.unwrap_err()@ == "cleanup result publication is not established"@))),
{
    if !bound { return Err("cleanup result does not bind this terminal attempt".to_string()); }
    if !published()? { return Err("cleanup result publication is not established".to_string()); }
    inputs()
}

/// Read only after the producer has finished. Return the digest of the
/// checked bytes together with the capability needed for the ledger save.
pub fn read_cleanup_result<G,V,L,R,D,C,H>(
    defer: bool, lock: L, read: R, decode: D, check: C, hash: H,
) -> (out: Result<Option<(G,String)>,String>)
    where L: FnOnce() -> Result<G,String>, R: FnOnce() -> Result<Vec<u8>,String>,
        D: FnOnce(&Vec<u8>) -> Result<V,String>, C: FnOnce(&Vec<u8>,&V) -> Result<(),String>,
        H: FnOnce(&Vec<u8>) -> String,
    requires !defer ==> lock.requires(()) && read.requires(())
        && (forall|b:Vec<u8>| decode.requires((&b,)) && hash.requires((&b,)))
        && (forall|b:Vec<u8>, v:V| check.requires((&b,&v))),
    ensures
        defer ==> out == Ok(None),
        !defer ==> match out {
            Ok(None) => false,
            Ok(Some((g,digest))) => lock.ensures((),Ok(g)) &&
                exists|b:Vec<u8>| #[trigger] read.ensures((),Ok(b)) && hash.ensures((&b,),digest) &&
                    exists|v:V| #[trigger] decode.ensures((&b,),Ok(v)) && check.ensures((&b,&v),Ok(())),
            Err(e) => lock.ensures((),Err(e)) ||
                ((exists|g:G| #[trigger] lock.ensures((),Ok(g))) && (
                    read.ensures((),Err(e)) ||
                    (exists|b:Vec<u8>| #[trigger] read.ensures((),Ok(b)) && (
                        decode.ensures((&b,),Err(e)) ||
                        (exists|v:V| #[trigger] decode.ensures((&b,),Ok(v)) && check.ensures((&b,&v),Err(e)))
                    ))
                )),
        },
{
    if defer { return Ok(None); }
    let guard = lock()?;
    let bytes = read()?;
    let report = decode(&bytes)?;
    check(&bytes,&report)?;
    Ok(Some((guard,hash(&bytes))))
}

/// Decode the report directory only when the last attempt has a receipt.
pub fn cleanup_candidate<A,R,E,F>(
    eligible: bool, last: Option<(A,Option<R>)>, matches_path: F,
) -> (out: Result<Option<(A,R)>,E>)
    where F: FnOnce(&A,&R) -> Result<bool,E>,
    requires match last {
        Some((a,Some(r))) if eligible => matches_path.requires((&a,&r)),
        _ => true,
    },
    ensures match last {
        Some((a,Some(r))) if eligible => match out {
            Ok(Some(pair)) => pair == (a,r) && matches_path.ensures((&a,&r),Ok(true)),
            Ok(None) => matches_path.ensures((&a,&r),Ok(false)),
            Err(e) => matches_path.ensures((&a,&r),Err(e)),
        },
        _ => out == Ok(None),
    },
{
    if !eligible { return Ok(None); }
    match last {
        Some((attempt,Some(receipt))) => {
            if matches_path(&attempt,&receipt)? { Ok(Some((attempt,receipt))) }
            else { Ok(None) }
        },
        _ => Ok(None),
    }
}

pub fn cleanup_path(receipt: &str, attempt: &str, expected: &str) -> (valid: bool)
    ensures valid == (receipt@ == attempt@ && attempt@ == expected@),
{
    receipt == attempt && attempt == expected
}

pub fn released_record(count: usize, phase: Option<&str>, sealed: Option<bool>) -> (valid: bool)
    ensures valid == (count == 1 && phase.is_some() && phase.unwrap()@ == "released"@
        && sealed == Some(true)),
{
    count == 1 && facts::identity_text(phase,"released") && sealed == Some(true)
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

pub fn managed_use_fields<'a>(schema:Option<&'a str>,checkout:Option<&'a str>,operation:Option<&'a str>,
    report_path:Option<&'a str>,process_path:Option<&'a str>,joined:Option<bool>)
    -> (out:Option<ManagedUseBinding<'a>>)
    ensures match out {
        None => schema.is_none() || checkout.is_none() || operation.is_none() ||
            report_path.is_none() || process_path.is_none() || joined.is_none(),
        Some(b) => schema==Some(b.schema) && checkout==Some(b.checkout) &&
            operation==Some(b.operation) && report_path==Some(b.report_path) &&
            process_path==Some(b.process_path) && joined==Some(b.joined),
    },
{
    Some(ManagedUseBinding { schema:schema?,checkout:checkout?,operation:operation?,
        report_path:report_path?,process_path:process_path?,joined:joined? })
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

/// The imported policy must validate before its old report can be dropped.
/// A birth handoff never discharges a cache release.
pub fn enrollment_originals<'a,F,L>(
    kind: &str, adopted_birth: bool, adopted_policy: bool, cache_only: bool,
    in_use: bool, pending: bool, implicit: bool, local: L, report: Option<&'a str>, validate: F,
) -> (out: Result<(bool,Option<&'a str>),String>)
    where F: FnOnce() -> Result<(),String>, L: FnOnce() -> bool,
    requires kind@ == "import"@ && adopted_policy ==> validate.requires(()),
        !implicit ==> local.requires(()),
    ensures match out {
        Err(e) => kind@ == "import"@ && adopted_policy && validate.ensures((),Err(e)),
        Ok((birth,path)) => birth == (kind@ != "birth"@ || !adopted_birth)
            && (kind@ == "import"@ && adopted_policy ==> validate.ensures((),Ok(())))
            && (if (if kind@ == "import"@ { !adopted_policy }
                else { birth && (!cache_only || in_use || pending) }) {
                if implicit { path == report } else {
                    (local.ensures((),true) && path == report)
                    || (local.ensures((),false) && path == None)
                }
            } else { path == None }),
    },
{
    let birth = kind != "birth" || !adopted_birth;
    let needed = if kind == "import" {
        if adopted_policy { validate()?; }
        imported_policy_required(kind,adopted_policy)
    } else {
        birth && needs_enrollment_report(cache_only,in_use,pending)
    };
    Ok((birth, if needed && (implicit || local()) { report } else { None }))
}

pub const ORIGINAL_RECEIPTS: usize = 7;

/// Map the seven receipt slots in schema order, including the decoder
/// required by each slot. Missing birth dependencies skip both decodes.
pub fn original_receipt_slot<S,E,F,G>(
    state: S, index: usize, birth: bool, one: F, many: G,
) -> (out: Result<S,E>)
    where F: FnOnce(S,&'static str) -> Result<S,E>, G: FnOnce(S,&'static str) -> Result<S,E>,
    requires index < ORIGINAL_RECEIPTS,
        forall|s:&'static str| one.requires((state,s)),
        forall|s:&'static str| many.requires((state,s)),
    ensures match index {
        0 => if birth { one.ensures((state,"sealed_receipt"),out) } else { out == Ok(state) },
        1 => if birth { one.ensures((state,"recovered_receipt"),out) } else { out == Ok(state) },
        2 => one.ensures((state,"cache_release"),out),
        3 => many.ensures((state,"interrupted_uses"),out),
        4 => many.ensures((state,"completed_uses"),out),
        5 => many.ensures((state,"main_cache_releases"),out),
        _ => many.ensures((state,"terminal_history"),out),
    },
{
    if index < 2 && !birth { return Ok(state); }
    match index {
        0 => one(state,"sealed_receipt"),
        1 => one(state,"recovered_receipt"),
        2 => one(state,"cache_release"),
        3 => many(state,"interrupted_uses"),
        4 => many(state,"completed_uses"),
        5 => many(state,"main_cache_releases"),
        _ => many(state,"terminal_history"),
    }
}

pub fn terminal_dependency<T,H,E,F: FnOnce() -> Result<Option<H>,E>>(
    path: Option<T>, handoff: F,
) -> (out: Result<Option<T>,E>)
    requires path.is_some() ==> handoff.requires(()),
    ensures match path {
        None => out == Ok(None),
        Some(p) => match out {
            Err(e) => handoff.ensures((),Err(e)),
            Ok(None) => exists|h:H| #[trigger] handoff.ensures((),Ok(Some(h))),
            Ok(Some(v)) => v == p && handoff.ensures((),Ok(None)),
        },
    },
{
    if path.is_none() { return Ok(None); }
    match handoff()? {
        Some(h) => {
            assert(handoff.ensures((),Ok(Some(h))));
            Ok(None)
        },
        None => Ok(path),
    }
}

/// An observed removal requires all three originals, even after a terminal
/// handoff. The pending cleanup path remains an independent reference.
pub fn explicit_originals<'a>(observed: bool, cleanup: Option<&'a str>, intent: Option<&'a str>,
    terminal: Option<&'a str>, pending: Option<&'a str>,
) -> (out: Result<[Option<&'a str>;4],String>)
    ensures
        out.is_err() == (observed && (cleanup.is_none() || intent.is_none() || terminal.is_none())),
        out.is_err() ==> out->Err_0@ == "invalid observed cleanup reference"@,
        out.is_ok() ==> out->Ok_0@ == seq![if observed { cleanup } else { None },
            if observed { intent } else { None }, if observed { terminal } else { None }, pending],
{
    if !observed { return Ok([None,None,None,pending]); }
    if cleanup.is_none() || intent.is_none() || terminal.is_none() {
        return Err("invalid observed cleanup reference".to_string());
    }
    Ok([cleanup,intent,terminal,pending])
}

pub fn attempt_dependency<T>(path: T, retired: bool, pending: bool, last_pending: bool,
    index: usize, count: usize) -> (out: Option<T>)
    requires index < count,
    ensures out == if retired || pending || last_pending || index + 1 == count {
        Some(path)
    } else { None },
{
    if retain_cleanup_attempt(retired,pending || last_pending,index + 1 == count) {
        Some(path)
    } else { None }
}

pub fn disposed_dependency<'a>(cleanup: Option<(&CleanupStage,Option<&'a str>)>)
    -> (path: Option<&'a str>)
    ensures path == match cleanup {
        Some((stage,p)) if *stage is Disposed => p,
        _ => None,
    },
{
    match cleanup {
        Some((CleanupStage::Disposed,p)) => p,
        _ => None,
    }
}

pub fn use_dependencies<T,E,F>(valid: Result<(),E>, build: F) -> (out: Result<[T;2],E>)
    where F: Fn(&'static str) -> T,
    requires valid.is_ok() ==> build.requires(("use-intent-",)) && build.requires(("use-",)),
    ensures match valid {
        Err(e) => out == Err(e),
        Ok(()) => out.is_ok() && build.ensures(("use-intent-",),out->Ok_0[0])
            && build.ensures(("use-",),out->Ok_0[1]),
    },
{
    valid?;
    Ok([build("use-intent-"),build("use-")])
}

/// Only an address representable as UTF-8 has a stable retention role.
pub fn enrollment_role<F>(scope: Option<&str>, hash: F) -> (out: Result<String,String>)
    where F: FnOnce(&str) -> String,
    requires scope.is_some() ==> hash.requires((scope.unwrap(),)),
    ensures match scope {
        None => out.is_err() && out->Err_0@ == "enrollment address UTF-8"@,
        Some(s) => out.is_ok() && exists|h:String| #[trigger] hash.ensures((s,),h)
            && out->Ok_0@ == "worktree-enrollment:"@ + h@,
    },
{
    let scope = match scope {
        Some(s) => s,
        None => return Err("enrollment address UTF-8".to_string()),
    };
    let digest = hash(scope);
    let mut role = "worktree-enrollment:".to_string();
    role.push_str(digest.as_str());
    Ok(role)
}

/// Stale role members can survive an interrupted write. Reconcile with the
/// exact same role and paths before admitting any new membership.
pub fn protect_references<I,P,E,C,R,D,A>(
    inventory: Result<Option<I>,E>, collect: C, role: R, prune: D, admit: A,
) -> (out: Result<(),E>)
    where C: FnOnce() -> Result<P,E>, R: FnOnce() -> Result<String,E>,
        D: FnOnce(&I,&String,&P) -> Result<(),E>, A: FnOnce(&I,&String,&P) -> Result<(),E>,
    requires match inventory {
        Ok(Some(i)) => collect.requires(()) && role.requires(()) &&
            forall|r:String,p:P| prune.requires((&i,&r,&p)) && admit.requires((&i,&r,&p)),
        _ => true,
    },
    ensures match inventory {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(()),
        Ok(Some(i)) => (out.is_err() && collect.ensures((),Err(out->Err_0))) ||
            (exists|p:P| #[trigger] collect.ensures((),Ok(p)) && (
                (out.is_err() && role.ensures((),Err(out->Err_0))) ||
                (exists|r:String| #[trigger] role.ensures((),Ok(r)) && (
                    (out.is_err() && prune.ensures((&i,&r,&p),out)) ||
                    (prune.ensures((&i,&r,&p),Ok(())) && admit.ensures((&i,&r,&p),out))
                ))
            )),
    },
{
    let owner = match inventory? { None => return Ok(()), Some(i) => i };
    let paths = collect()?;
    let name = role()?;
    prune(&owner,&name,&paths)?;
    admit(&owner,&name,&paths)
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
