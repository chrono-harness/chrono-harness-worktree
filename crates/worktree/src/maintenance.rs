//! Explicit saved-state maintenance; this produces observations, never judge verdicts.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::facts;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn failed_report_identity(
    schema: Option<&str>, status: Option<&str>, operation_allowed: bool,
    source_matches: bool, config_matches: bool, digest_matches: bool, path_matches: bool,
) -> (accepted: bool)
    ensures accepted == (facts::names(schema, "chrono-worktree-report/v1"@) && facts::names(status, "failed"@)
        && operation_allowed && source_matches && config_matches && digest_matches && path_matches),
{
    facts::identity_text(schema, "chrono-worktree-report/v1") && facts::identity_text(status, "failed")
        && operation_allowed && source_matches && config_matches && digest_matches && path_matches
}

pub(crate) fn unchanged_report(actual: &[u8], original: &[u8]) -> (same: bool)
    ensures same == (actual@ == original@),
{
    facts::equal_bytes(actual, original)
}

pub(crate) fn direct_reference(symbolic_exit: i32) -> (direct: bool)
    ensures direct == (symbolic_exit == 1),
{
    symbolic_exit == 1
}

pub(crate) enum FetchRefAction {
    CheckCommit,
    AlreadyAbsent,
    Reject,
}

pub(crate) fn fetch_ref_action(lookup_exit: i32, allow_absent: bool) -> (action: FetchRefAction)
    ensures
        (action is CheckCommit) == (lookup_exit == 0),
        (action is AlreadyAbsent) == (lookup_exit == 1 && allow_absent),
        (action is Reject) == (lookup_exit != 0 && (lookup_exit != 1 || !allow_absent)),
{
    match lookup_exit {
        0 => FetchRefAction::CheckCommit,
        1 if allow_absent => FetchRefAction::AlreadyAbsent,
        _ => FetchRefAction::Reject,
    }
}

pub(crate) fn fetch_ref_absent(lookup_exit: i32) -> (absent: bool)
    ensures absent == (lookup_exit == 1),
{
    lookup_exit == 1
}

/// A successful removal needs independent observations from the filesystem and Git.
pub fn removed_checkout(path_absent: bool, conflicting_registration: bool) -> (absent: bool)
    ensures absent == (path_absent && !conflicting_registration),
{
    path_absent && !conflicting_registration
}

/// Exact references need no ancestry query. Only terminal recovery accepts advances.
pub fn retained_reference_ancestor_required(reference_matches: bool, allow_advance: bool)
    -> (out: Result<bool, String>)
    ensures if reference_matches { out == Ok::<bool, String>(false) }
        else if allow_advance { out == Ok::<bool, String>(true) }
        else { out.is_err() && out->Err_0@ == "retained reference changed"@ },
{
    if reference_matches { Ok(false) }
    else if allow_advance { Ok(true) }
    else { Err("retained reference changed".to_string()) }
}

pub(crate) fn recovery_inventory_matches(
    reported_head: Option<&str>, head: &str, branch_matches: bool,
    reported_lock: Option<&str>, expected_lock: Option<&str>, prunable: bool,
) -> (accepted: bool)
    ensures accepted == (facts::names(reported_head, head@) && branch_matches && !prunable
        && match expected_lock {
            Some(lock) => facts::names(reported_lock, lock@),
            None => reported_lock.is_none(),
        }),
{
    facts::identity_text(reported_head, head) && branch_matches && !prunable
        && match expected_lock {
            Some(lock) => facts::identity_text(reported_lock, lock),
            None => reported_lock.is_none(),
        }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::document::{decode, json, relative_path};
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::facts::identity_text;
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::{
    recovery::{self, ExpectedResult, state_bytes},
    start::{self, Runner},
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Receipt {
    pub(crate) path: String,
    pub(crate) sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "operation", rename_all = "lowercase", deny_unknown_fields)]
enum Plan {
    #[serde(rename = "retire-evidence")]
    RetireEvidence {
        schema: String,
        head: String,
        custody: crate::evidence_retirement::Custody,
    },
    #[serde(rename = "inspect-rebind")]
    InspectRebind {
        schema: String,
        head: String,
        binding: crate::rebind::Binding,
    },
    Rebind {
        schema: String,
        head: String,
        binding: crate::rebind::Binding,
    },
    #[serde(rename = "resume-rebind")]
    ResumeRebind {
        schema: String,
        head: String,
        intent: Receipt,
        result: ExpectedResult,
    },
    #[serde(rename = "cleanup-remote")]
    CleanupRemote {
        schema: String,
        head: String,
        retained_commit: String,
        branch: String,
        expected_url: String,
        retained_ref: String,
        retention: Retention,
        allow_absent_ref: bool,
    },
    #[serde(rename = "resume-start")]
    ResumeStart {
        schema: String,
        receipt: Receipt,
        path: PathBuf,
        branch: String,
        head: String,
    },
    Recover {
        schema: String,
        receipt: Receipt,
        head: String,
        index_tree: String,
    },
    #[serde(rename = "recover-interrupted")]
    RecoverInterrupted {
        schema: String,
        intent: Receipt,
        result: ExpectedResult,
        head: String,
        index_tree: String,
    },
    Cleanup {
        schema: String,
        path: String,
        branch: String,
        head: String,
        retained_ref: String,
        retained_commit: String,
        retention: Retention,
        discard_artifacts: Vec<String>,
        remove_branch: bool,
        allow_absent_worktree: bool,
    },
    #[serde(rename = "reconcile-cleanup")]
    ReconcileCleanup {
        schema: String,
        path: String,
        head: String,
        terminal: String,
        receipt: Receipt,
    },
    #[serde(rename = "cleanup-fetch")]
    CleanupFetch {
        schema: String,
        receipt: Receipt,
        head: String,
        retained_ref: String,
        retained_commit: String,
        allow_absent_ref: bool,
    },
    #[serde(rename = "cleanup-fetch-interrupted")]
    CleanupFetchInterrupted {
        schema: String,
        intent: Receipt,
        result: ExpectedResult,
        head: String,
        retained_ref: String,
        retained_commit: String,
        allow_absent_ref: bool,
    },
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub(crate) enum Retention {
    Ancestor,
    SameTree,
}

/// Validate the producer's saved plan against its reported cleanup effect.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn explicit_plan(root: &Path, report: &Value) -> Result<(), String> {
    let plan = &report["maintenance_plan"];
    let bytes: Vec<u8> =
        serde_json::from_value(plan["input_bytes"].clone()).map_err(|e| e.to_string())?;
    let Plan::Cleanup {
        schema,
        path,
        branch,
        head,
        retained_ref,
        retained_commit,
        remove_branch,
        ..
    } = decode(&bytes)?
    else {
        return Err("original plan does not authorize explicit cleanup".into());
    };
    if schema != "chrono-worktree-maintenance/v1"
        || plan["sha256"] != sha256(&bytes)
        || value!(root.join(path)) != report["destination"]
        || report["branch_ref"] != branch
        || report["head"] != head
        || report["base"] != head
        || report["retained_ref"] != retained_ref
        || report["retained_commit"] != retained_commit
        || report["branch_removed"] != remove_branch
    {
        return Err("explicit cleanup result differs from its original plan".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run(args: &[String]) -> Result<Value, String> {
    if args.len() != 7 {
        return Err("usage: chrono-worktree inspect-rebind|rebind|resume-rebind|resume-start|recover|recover-interrupted|cleanup|reconcile-cleanup|cleanup-fetch|cleanup-fetch-interrupted|cleanup-remote --host-root ROOT --config POLICY --plan STATE_PATH".into());
    }
    let mut values = BTreeMap::new();
    for pair in args[1..].chunks_exact(2) {
        if !["--host-root", "--config", "--plan"].contains(&pair[0].as_str())
            || pair[1].is_empty()
            || values.insert(pair[0].as_str(), pair[1].as_str()).is_some()
        {
            return Err("unknown, repeated or empty maintenance argument".into());
        }
    }
    let root = fs::canonicalize(values["--host-root"]).map_err(|e| e.to_string())?;
    let config_path = values["--config"];
    let plan_path = values["--plan"];
    let (config, config_bytes) = crate::configuration(&root, config_path)?;
    let bytes = state_bytes(&root, plan_path)?;
    let plan: Plan = decode(&bytes)?;
    let (schema, operation, head) = match &plan {
        Plan::RetireEvidence { schema, head, .. } => (schema, "retire-evidence", head),
        Plan::InspectRebind { schema, head, .. } => (schema, "inspect-rebind", head),
        Plan::Rebind { schema, head, .. } => (schema, "rebind", head),
        Plan::ResumeRebind {
            schema,
            head,
            intent,
            ..
        } => {
            if intent.sha256.len() != 64 || !intent.sha256.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("invalid rebind intent digest".into());
            }
            (schema, "resume-rebind", head)
        }
        Plan::CleanupRemote {
            schema,
            head,
            retained_commit,
            ..
        } => {
            facts::full_oid(retained_commit)?;
            (schema, "cleanup-remote", head)
        }
        Plan::ResumeStart { schema, head, .. } => (schema, "resume-start", head),
        Plan::Recover {
            schema,
            head,
            index_tree,
            receipt,
        } => {
            facts::full_oid(index_tree)?;
            if receipt.sha256.len() != 64 || !receipt.sha256.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Err("invalid original receipt digest".into());
            }
            (schema, "recover", head)
        }
        Plan::RecoverInterrupted {
            schema,
            head,
            index_tree,
            intent,
            ..
        } => {
            facts::full_oid(index_tree)?;
            if intent.sha256.len() != 64 || !intent.sha256.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("invalid recovery intent digest".into());
            }
            (schema, "recover-interrupted", head)
        }
        Plan::Cleanup {
            schema,
            head,
            retained_commit,
            discard_artifacts,
            ..
        } => {
            facts::full_oid(retained_commit)?;
            let mut seen = BTreeSet::new();
            for path in discard_artifacts {
                if !path.ends_with('/') || !seen.insert(path) {
                    return Err("invalid or duplicate artifact directory".into());
                }
                relative_path(path.trim_end_matches('/'))?;
            }
            (schema, "cleanup", head)
        }
        Plan::ReconcileCleanup {
            schema,
            head,
            terminal,
            receipt,
            ..
        } => {
            if !crate::document::valid_digest(terminal)
                || !crate::document::valid_digest(&receipt.sha256)
            {
                return Err("invalid terminal or explicit cleanup digest".into());
            }
            (schema, "reconcile-cleanup", head)
        }
        Plan::CleanupFetch {
            schema,
            receipt,
            head,
            retained_commit,
            ..
        } => {
            facts::full_oid(retained_commit)?;
            if receipt.sha256.len() != 64 || !receipt.sha256.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Err("invalid original receipt digest".into());
            }
            (schema, "cleanup-fetch", head)
        }
        Plan::CleanupFetchInterrupted {
            schema,
            intent,
            head,
            retained_commit,
            ..
        } => {
            facts::full_oid(retained_commit)?;
            if intent.sha256.len() != 64 || !intent.sha256.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("invalid fetch intent digest".into());
            }
            (schema, "cleanup-fetch-interrupted", head)
        }
    };
    facts::full_oid(head)?;
    if schema != "chrono-worktree-maintenance/v1" || args[0] != operation {
        return Err("maintenance schema or operation mismatch".into());
    }
    let origin = config.check_inputs.clone();
    let mut resume_lease = None;
    let mut explicit = None;
    let result = start::with_report(
        &root,
        config_path,
        config,
        &config_bytes,
        operation,
        if operation == "resume-start" {
            "created"
        } else if operation == "inspect-rebind" {
            "observed"
        } else if matches!(operation, "rebind" | "resume-rebind") {
            "rebound"
        } else if matches!(
            operation,
            "recover" | "recover-interrupted" | "reconcile-cleanup"
        ) {
            "recovered"
        } else {
            "cleaned"
        },
        |r, token, report| {
            if matches!(operation, "cleanup-fetch" | "cleanup-fetch-interrupted") {
                report["fetch_ref_removal"] = value!("not-attempted");
            }
            report["maintenance_plan"] = if operation == "retire-evidence" {
                value!({"path":plan_path,"sha256":sha256(&bytes),"byte_length":bytes.len()})
            } else {
                value!({"path":plan_path,"sha256":sha256(&bytes),"input_bytes":bytes})
            };
            report["recovery"] = value!(
                "Inspect original and new process evidence after partial failure; no original failure or governance verdict is rewritten."
            );
            if physical(r, &root, &["rev-parse", "--show-toplevel"])? != root {
                return Err("host root must be the actual Git checkout root".into());
            }
            let source_head = r.oid(&root, "HEAD")?;
            if r.blob(&root, &source_head, config_path)? != config_bytes {
                return Err("maintenance policy differs from source commit".into());
            }
            let host_config = r.config.host_config.clone();
            let (registrations, digest) =
                start::registrations(r, &root, &source_head, &host_config)?;
            if !registrations.filemap()["files"]
                .as_array()
                .unwrap()
                .iter()
                .any(|f| f["path"] == config_path)
            {
                return Err("maintenance policy is not registered in FILEMAP".into());
            }
            artifacts(
                &registrations,
                &[plan_path, report["report_path"].as_str().unwrap()],
            )?;
            report["source_commit"] = value!(source_head);
            report["registry_digest"] = value!(digest);
            match plan {
                Plan::RetireEvidence { head, custody, .. } => custody.execute(
                    r,
                    &root,
                    &registrations,
                    report,
                    &head,
                    plan_path,
                    &bytes,
                    config_path,
                    &config_bytes,
                ),
                Plan::InspectRebind { head, binding, .. } => binding.execute(
                    r,
                    &root,
                    &registrations,
                    token,
                    report,
                    &head,
                    plan_path,
                    &bytes,
                    true,
                    None,
                ),
                Plan::Rebind { head, binding, .. } => binding.execute(
                    r,
                    &root,
                    &registrations,
                    token,
                    report,
                    &head,
                    plan_path,
                    &bytes,
                    false,
                    None,
                ),
                Plan::ResumeRebind {
                    head,
                    intent,
                    result,
                    ..
                } => crate::rebind_resume::execute(
                    r,
                    &root,
                    &registrations,
                    report,
                    &head,
                    &intent.path,
                    &intent.sha256,
                    &result,
                    plan_path,
                    &bytes,
                ),
                Plan::CleanupRemote {
                    head,
                    retained_commit,
                    branch,
                    expected_url,
                    retained_ref,
                    retention,
                    allow_absent_ref,
                    ..
                } => crate::remote::Cleanup {
                    head,
                    retained_commit,
                    branch,
                    expected_url,
                    retained_ref,
                    retention,
                    allow_absent_ref,
                }
                .execute(r, &root, &registrations, report, || {
                    if state_bytes(&root, plan_path)? != bytes
                        || crate::configuration(&root, config_path)?.1 != config_bytes
                    {
                        return Err("remote cleanup plan or policy changed".into());
                    }
                    Ok(())
                }),
                Plan::ResumeStart {
                    receipt,
                    path,
                    branch,
                    head,
                    ..
                } => {
                    let (original, original_bytes) = failed_report(
                        &root,
                        config_path,
                        &config_bytes,
                        &registrations,
                        report,
                        &receipt,
                        &["start"],
                    )?;
                    verify_completed_checkout(&original, &path, &branch)?;
                    let base = field(&original, "base")?;
                    identity(r, &root, &path, &branch, &head, None)?;
                    r.git(&path, &["merge-base", "--is-ancestor", base, &head])?;
                    if state_bytes(&root, &receipt.path)? != original_bytes
                        || state_bytes(&root, plan_path)? != bytes
                    {
                        return Err("start receipt or recovery plan changed".into());
                    }
                    resume_lease = crate::automatic::resume_start(
                        r,
                        &root,
                        config_path,
                        &config_bytes,
                        &path,
                        &head,
                        token,
                        report,
                    )?;
                    identity(r, &root, &path, &branch, &head, None)?;
                    for name in [
                        "base",
                        "base_tree",
                        "branch_ref",
                        "branch_started_at",
                        "context",
                        "creation_kind",
                        "destination",
                    ] {
                        report[name] = original[name].clone();
                    }
                    report["reconciled_head"] = value!(head);
                    Ok(())
                }
                Plan::Recover {
                    receipt,
                    head,
                    index_tree,
                    ..
                } => recover(
                    r,
                    &root,
                    config_path,
                    &config_bytes,
                    &registrations,
                    report,
                    receipt,
                    &head,
                    &index_tree,
                ),
                Plan::RecoverInterrupted {
                    intent,
                    result,
                    head,
                    index_tree,
                    ..
                } => {
                    artifacts(&registrations, &[&intent.path])?;
                    let evidence = recovery::inspect(
                        &root,
                        config_path,
                        &config_bytes,
                        &intent.path,
                        &intent.sha256,
                        &result,
                        report,
                    )?;
                    artifacts(
                        &registrations,
                        &[field(&evidence.descriptor, "report_path")?],
                    )?;
                    release_reconciled(
                        r,
                        &root,
                        report,
                        &evidence.descriptor,
                        &head,
                        &index_tree,
                        || evidence.stable(),
                    )
                }
                Plan::Cleanup {
                    path,
                    branch,
                    head,
                    retained_ref,
                    retained_commit,
                    retention,
                    discard_artifacts,
                    remove_branch,
                    allow_absent_worktree,
                    ..
                } => {
                    let cleanup = Cleanup {
                        path: root.join(path),
                        branch,
                        head,
                        retained_ref,
                        retained_commit,
                        retention,
                        allow_retained_ref_advance: false,
                        discard_artifacts,
                        remove_branch,
                        allow_absent_worktree,
                    };
                    explicit = crate::automatic::ExplicitCleanup::prepare(
                        r,
                        &root,
                        config_path,
                        &config_bytes,
                        &cleanup,
                        token,
                        report,
                    )?;
                    cleanup.execute_checked(
                        r,
                        &root,
                        &registrations,
                        token,
                        report,
                        "explicit",
                        |r| {
                            if let Some(handoff) = &explicit {
                                handoff.stable(r)?;
                            }
                            Ok(())
                        },
                    )
                }
                Plan::ReconcileCleanup {
                    path,
                    head,
                    terminal,
                    receipt,
                    ..
                } => {
                    artifacts(&registrations, &[&receipt.path])?;
                    crate::automatic::reconcile_explicit_cleanup(
                        r,
                        &root,
                        config_path,
                        &config_bytes,
                        token,
                        &root.join(path),
                        &head,
                        &terminal,
                        &receipt,
                        report,
                    )
                }
                Plan::CleanupFetch {
                    receipt,
                    head,
                    retained_ref,
                    retained_commit,
                    allow_absent_ref,
                    ..
                } => cleanup_fetch(
                    r,
                    &root,
                    config_path,
                    &config_bytes,
                    &registrations,
                    report,
                    receipt,
                    &head,
                    &retained_ref,
                    &retained_commit,
                    allow_absent_ref,
                ),
                Plan::CleanupFetchInterrupted {
                    intent,
                    result,
                    head,
                    retained_ref,
                    retained_commit,
                    allow_absent_ref,
                    ..
                } => {
                    artifacts(&registrations, &[&intent.path])?;
                    let evidence = crate::fetch_recovery::inspect(
                        &root,
                        config_path,
                        &config_bytes,
                        &intent.path,
                        &intent.sha256,
                        &result,
                        report,
                    )?;
                    artifacts(
                        &registrations,
                        &[field(&evidence.descriptor, "report_path")?],
                    )?;
                    cleanup_fetch_ref(
                        r,
                        &root,
                        report,
                        field(&evidence.descriptor, "fetch_ref")?,
                        &head,
                        &retained_ref,
                        &retained_commit,
                        allow_absent_ref,
                        || evidence.stable(),
                    )
                }
            }
        },
    )?;
    if operation == "resume-start" && result["status"] == "created" {
        if let Some(crate::check_inputs::Policy::Full(policy)) = origin {
            crate::check_inputs::publish_resumed_origin(&root, &result, &policy)?;
        }
    }
    if let Some(handoff) = explicit {
        handoff.complete(&result)?;
    }
    drop(resume_lease);
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
pub fn verify_completed_checkout(
    original: &Value,
    path: &Path,
    branch: &str,
) -> Result<(), String> {
    let base = field(original, "base")?;
    facts::full_oid(base)?;
    let started = field(original, "branch_started_at")?;
    let token = field(original, "lock_reason")?;
    if original["destination"] != value!(path)
        || original["branch_ref"] != branch
        || original["context"]
            != value!({"base":base, "candidate":base, "dev_tip":base, "fork_point":base,
            "branch_ref":branch, "branch_started_at":started})
    {
        return Err("start receipt does not bind the requested checkout and birth context".into());
    }
    let processes = original["processes"]
        .as_array()
        .ok_or("missing start processes")?;
    let mut joined = processes
        .iter()
        .filter(|row| {
            let process = &row["process"];
            row["root"] == original["source_root"]
                && process["exit_code"] == 0
                && process["failure"].is_null()
                && process["owned_work_joined"] == true
        })
        .map(|row| &row["argv"]);
    let add = value!([
        "--no-replace-objects",
        "worktree",
        "add",
        "--lock",
        "--reason",
        token,
        "--no-track",
        "-b",
        branch,
        "--",
        path,
        base
    ]);
    let unlock = value!(["--no-replace-objects", "worktree", "unlock", path]);
    if !joined.any(|argv| argv == &add) || !joined.any(|argv| argv == &unlock) {
        return Err("start receipt has no completed Git creation and unlock".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn artifacts(registrations: &Registrations, paths: &[&str]) -> Result<(), String> {
    let paths: Vec<_> = paths.iter().map(|p| (*p).to_string()).collect();
    if !registrations
        .client
        .nonartifact_paths(registrations.config(), &paths)?
        .is_empty()
    {
        return Err("maintenance input/output lacks a registered artifact owner".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
fn physical(r: &mut Runner, root: &Path, args: &[&str]) -> Result<PathBuf, String> {
    let path = r.text(root, args)?;
    fs::canonicalize(root.join(path.trim())).map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
fn common(r: &mut Runner, root: &Path) -> Result<PathBuf, String> {
    physical(r, root, &["rev-parse", "--git-common-dir"])
}
// HEAD is Git's reserved detached checkout spelling, never a local branch name.
#[cfg(not(verus_keep_ghost))]
pub(crate) use crate::verified_lifecycle::checkout_reference;
#[cfg(not(verus_keep_ghost))]
// verus-boundary 00d52c54371a44946cd1b102c5a61e60052816260b43bb7dcc20729fbbb052d0 Expose the detached key and optional branch value from the Git map to checkout_reference_matches.
pub(crate) fn matches_checkout_reference(row: &BTreeMap<String, String>, reference: &str) -> bool {
    crate::verified_lifecycle::checkout_reference_matches(
        row.contains_key("detached"),
        row.get("branch").map(String::as_str),
        reference,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 54933fff9ce825c54bb957b5e2eb6aa5b99f38df9f0ed6c78512ebcddf4ccf38 Read Git rows and canonical OS paths for maintenance_target, recovery_inventory_matches, canonical_step and physical_checkout, forwarding the accepted checkout.
pub(crate) fn identity(
    r: &mut Runner,
    root: &Path,
    target: &Path,
    branch: &str,
    head: &str,
    lock: Option<&str>,
) -> Result<start::CheckoutIdentity, String> {
    let inventory = r.inventory(root)?;
    use crate::verified_lifecycle::{
        canonical_step, inventory_path, maintenance_target, physical_checkout, require_match,
    };
    let paths = inventory
        .iter()
        .map(|row| {
            inventory_path(row.get("worktree").map(|p| {
                let path = Path::new(p);
                (
                    path == target,
                    path.starts_with(target),
                    target.starts_with(path),
                )
            }))
        })
        .collect::<Vec<_>>();
    let row = &inventory[maintenance_target(target == root, &paths)?];
    let branch = checkout_reference(branch);
    require_match(
        recovery_inventory_matches(
            row.get("HEAD").map(String::as_str),
            head,
            matches_checkout_reference(row, &branch),
            row.get("locked").map(String::as_str),
            lock,
            row.contains_key("prunable"),
        ),
        "worktree identity or ownership lock mismatch",
    )?;
    let observed = r.checkout_identity(target)?;
    let canonical = fs::canonicalize(target).map_err(|e| e.to_string())? == target;
    let top = canonical_step(Ok(canonical), || {
        fs::canonicalize(&observed.top)
            .map(|path| path == target)
            .map_err(|e| e.to_string())
    })?;
    let common_root = canonical_step(Ok(top), || -> Result<bool, String> {
        Ok(fs::canonicalize(&observed.common).map_err(|e| e.to_string())? == common(r, root)?)
    })?;
    require_match(
        physical_checkout(
            canonical,
            top,
            common_root,
            &observed.head,
            head,
            &observed.branch,
            &branch,
        ),
        "checkout identity or common repository mismatch",
    )?;
    Ok(observed)
}
#[cfg(not(verus_keep_ghost))]
fn field<'a>(v: &'a Value, name: &str) -> Result<&'a str, String> {
    v[name]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("original report lacks {name}"))
}
#[cfg(not(verus_keep_ghost))]
fn failed_report(
    root: &Path,
    config_path: &str,
    config_bytes: &[u8],
    registrations: &Registrations,
    report: &mut Value,
    receipt: &Receipt,
    operations: &[&str],
) -> Result<(Value, Vec<u8>), String> {
    artifacts(registrations, &[&receipt.path])?;
    let bytes = state_bytes(root, &receipt.path)?;
    if !identity_text(Some(&sha256(&bytes)), &receipt.sha256) {
        return Err("original report digest mismatch".into());
    }
    let original = json(&bytes)?;
    recovery::verify_inputs(root, &original)?;
    report["prior_report"] = value!({
        "receipt":{"path":receipt.path,"sha256":receipt.sha256},
        "input":recovery::retained_input(root, &receipt.path, &bytes, "receipt")
    });
    if !failed_report_identity(
        original["schema"].as_str(),
        original["status"].as_str(),
        original["operation"].as_str().is_some_and(|operation| {
            operations
                .iter()
                .any(|name| identity_text(Some(operation), name))
        }),
        root.to_str()
            .is_some_and(|root| identity_text(original["source_root"].as_str(), root)),
        identity_text(original["config_path"].as_str(), config_path),
        identity_text(original["config_sha256"].as_str(), &sha256(config_bytes)),
        identity_text(original["report_path"].as_str(), &receipt.path),
    ) {
        return Err("original failed-operation/configuration identity mismatch".into());
    }
    Ok((original, bytes))
}
#[cfg(not(verus_keep_ghost))]
fn recover(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    config_bytes: &[u8],
    registrations: &Registrations,
    report: &mut Value,
    receipt: Receipt,
    head: &str,
    tree: &str,
) -> Result<(), String> {
    let (original, bytes) = failed_report(
        root,
        config_path,
        config_bytes,
        registrations,
        report,
        &receipt,
        &["start", "reconstruct", "cleanup", "rebind"],
    )?;
    release_reconciled(r, root, report, &original, head, tree, || {
        if !unchanged_report(&state_bytes(root, &receipt.path)?, &bytes) {
            return Err("original report changed during recovery".into());
        }
        Ok(())
    })
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn release_reconciled(
    r: &mut Runner,
    root: &Path,
    report: &mut Value,
    original: &Value,
    head: &str,
    tree: &str,
    stable: impl Fn() -> Result<(), String>,
) -> Result<(), String> {
    let target = Path::new(field(original, "destination")?);
    let branch = field(&original, "branch_ref")?;
    let base = field(&original, "base")?;
    let lock = field(&original, "lock_reason")?;
    facts::full_oid(base)?;
    identity(r, root, target, branch, head, Some(lock))?;
    r.git(target, &["merge-base", "--is-ancestor", base, head])?;
    let config_path = r.config.host_config.clone();
    let (target_registrations, _) = start::registrations(r, target, head, &config_path)?;
    start::exact_checkout(r, target, tree)?;
    if !identity_text(Some(r.text(target, &["write-tree"])?.trim()), tree) {
        return Err("reconciled index tree mismatch".into());
    }
    start::untracked(r, target, target_registrations.config())?;
    identity(r, root, target, branch, head, Some(lock))?;
    stable()?;
    start::unlock(
        r,
        root,
        target.to_str().ok_or("worktree path is not UTF-8")?,
        &checkout_reference(branch),
        head,
    )?;
    if !identity_text(Some(r.text(target, &["write-tree"])?.trim()), tree) {
        return Err("index changed while releasing recovery lock".into());
    }
    start::exact_checkout(r, target, tree)?;
    start::untracked(r, target, target_registrations.config())?;
    stable()?;
    report["destination"] = value!(target);
    report["branch_ref"] = value!(branch);
    report["head"] = value!(head);
    report["index_tree"] = value!(tree);
    report["context"] = value!({"base":base,"candidate":null,"branch_ref":branch});
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn retained_commit_reachable(
    r: &mut Runner,
    root: &Path,
    retained_commit: &str,
    current_commit: &str,
) -> Result<(), String> {
    if !identity_text(Some(current_commit), retained_commit) {
        r.git(
            root,
            &[
                "merge-base",
                "--is-ancestor",
                retained_commit,
                current_commit,
            ],
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn saved_commit(
    r: &mut Runner,
    root: &Path,
    head: &str,
    retained_ref: &str,
    retained_commit: &str,
    retention: &Retention,
) -> Result<(), String> {
    saved_commit_with_reference(
        r,
        root,
        head,
        retained_ref,
        retained_commit,
        retention,
        false,
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn saved_commit_with_reference(
    r: &mut Runner,
    root: &Path,
    head: &str,
    retained_ref: &str,
    retained_commit: &str,
    retention: &Retention,
    allow_retained_ref_advance: bool,
) -> Result<(), String> {
    let commit = format!("{head}^{{commit}}");
    let head_tree = format!("{head}^{{tree}}");
    let retained_tree = format!("{retained_commit}^{{tree}}");
    let mut argv = vec![
        "rev-parse",
        "--revs-only",
        "--end-of-options",
        retained_ref,
        &commit,
    ];
    if matches!(retention, Retention::SameTree) {
        argv.extend([head_tree.as_str(), retained_tree.as_str()]);
    }
    // Resolve these read-only inputs together at every existing guard. Missing
    // revisions can exit zero under --revs-only, so require the exact result set.
    let observed = r.text(root, &argv)?;
    let oids: Vec<_> = observed.lines().collect();
    if oids.len() != argv.len() - 3 {
        return Err("cleanup retention inputs did not resolve to the expected object IDs".into());
    }
    for oid in &oids {
        facts::full_oid(oid)?;
    }
    if retained_reference_ancestor_required(
        identity_text(Some(oids[0]), retained_commit),
        allow_retained_ref_advance,
    )? {
        retained_commit_reachable(r, root, retained_commit, oids[0])?;
    }
    if !identity_text(Some(oids[1]), head) {
        return Err("cleanup HEAD is not a commit".into());
    }
    match retention {
        Retention::Ancestor => {
            r.git(
                root,
                &["merge-base", "--is-ancestor", head, retained_commit],
            )?;
        }
        Retention::SameTree => {
            if !identity_text(Some(oids[2]), oids[3]) {
                return Err("retained commit does not preserve the exact worktree tree".into());
            }
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Cleanup {
    pub(crate) path: PathBuf,
    pub(crate) branch: String,
    pub(crate) head: String,
    pub(crate) retained_ref: String,
    pub(crate) retained_commit: String,
    pub(crate) retention: Retention,
    pub(crate) allow_retained_ref_advance: bool,
    pub(crate) discard_artifacts: Vec<String>,
    pub(crate) remove_branch: bool,
    pub(crate) allow_absent_worktree: bool,
}
#[cfg(not(verus_keep_ghost))]
impl Cleanup {
    fn disposal_paths(&self, r: &mut Runner, target: &Path) -> Result<Vec<PathBuf>, String> {
        crate::artifact_disposal::paths(r, target, &self.head, &self.discard_artifacts)
    }
    fn saved(&self, r: &mut Runner, root: &Path) -> Result<(), String> {
        saved_commit_with_reference(
            r,
            root,
            &self.head,
            &self.retained_ref,
            &self.retained_commit,
            &self.retention,
            self.allow_retained_ref_advance,
        )
    }
    fn absent(&self, r: &mut Runner, root: &Path) -> Result<(), String> {
        let path_absent = matches!(fs::symlink_metadata(&self.path),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound);
        if !path_absent {
            return Err("cleanup destination still exists".into());
        }
        let mut conflicting_registration = false;
        for row in r.inventory(root)? {
            let path = Path::new(
                row.get("worktree")
                    .ok_or("worktree inventory has no path")?,
            );
            if path.starts_with(&self.path)
                || self.path.starts_with(path)
                || (self.branch != "HEAD"
                    && row.get("branch") == Some(&checkout_reference(&self.branch)))
            {
                conflicting_registration = true;
                break;
            }
        }
        if !removed_checkout(path_absent, conflicting_registration) {
            return Err("cleanup path or branch remains in use by a registered worktree".into());
        }
        Ok(())
    }
    pub(crate) fn execute_checked(
        self,
        r: &mut Runner,
        root: &Path,
        registrations: &Registrations,
        token: &str,
        report: &mut Value,
        enrollment_kind: &str,
        guard: impl FnMut(&mut Runner) -> Result<(), String>,
    ) -> Result<(), String> {
        self.execute_with_source(
            r,
            root,
            registrations,
            token,
            report,
            enrollment_kind,
            guard,
            start::cleanliness,
        )
    }
    pub(crate) fn execute_with_source(
        mut self,
        r: &mut Runner,
        root: &Path,
        registrations: &Registrations,
        token: &str,
        report: &mut Value,
        enrollment_kind: &str,
        mut guard: impl FnMut(&mut Runner) -> Result<(), String>,
        verify_source: impl Fn(&mut Runner, &Path, &Value) -> Result<(), String>,
    ) -> Result<(), String> {
        guard(r)?;
        report["worktree_removed"] = value!(false);
        report["branch_removed"] = value!(false);
        report["artifact_disposals"] = value!([]);
        report["worktree_removal"] = value!("not-attempted");
        report["branch_removal"] = value!(if self.remove_branch {
            "not-attempted"
        } else {
            "not-requested"
        });
        let branch_ref = checkout_reference(&self.branch);
        if self.branch == "HEAD" {
            if enrollment_kind != "import" {
                return Err("detached cleanup requires explicit current enrollment".into());
            }
            self.remove_branch = false;
            report["branch_removal"] = value!("not-applicable-detached");
        } else {
            r.git(root, &["check-ref-format", &branch_ref])?;
        }
        r.git(root, &["check-ref-format", &self.retained_ref])?;
        if !self.retained_ref.starts_with("refs/heads/") || self.retained_ref == branch_ref {
            return Err("retention must name a distinct explicit local branch".into());
        }
        let workflow = registrations.workflow();
        if !crate::verified_lifecycle::accepts_cleanup_branch(
            enrollment_kind,
            ["feature_prefix", "integration_prefix"].iter().any(|k| {
                workflow[k]
                    .as_str()
                    .is_some_and(|prefix| self.branch.starts_with(prefix))
            }),
        ) {
            return Err("cleanup branch does not match a registered work prefix".into());
        }
        // Parent resolution supports an explicitly allowed absent final component without following it.
        let parent = fs::canonicalize(self.path.parent().ok_or("cleanup path has no parent")?)
            .map_err(|e| e.to_string())?;
        let target = parent.join(self.path.file_name().ok_or("cleanup path has no name")?);
        self.path = target.clone();
        self.saved(r, root)?;
        report["destination"] = value!(target);
        report["branch_ref"] = value!(self.branch);
        report["head"] = value!(self.head);
        report["base"] = value!(self.head);
        report["retained_ref"] = value!(self.retained_ref);
        report["retained_commit"] = value!(self.retained_commit);
        match fs::symlink_metadata(&target) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && self.allow_absent_worktree => {
                self.absent(r, root)?;
                report["worktree_removal"] = value!("already-absent");
            }
            Err(e) => return Err(format!("cleanup worktree unavailable: {e}")),
            Ok(_) => {
                identity(r, root, &target, &self.branch, &self.head, None)?;
                let config_path = r.config.host_config.clone();
                let (target_registrations, _) =
                    start::registrations(r, &target, &self.head, &config_path)?;
                let mut disposal = target_registrations.config().clone();
                crate::artifact_disposal::registered(
                    &self.discard_artifacts,
                    &[registrations.config(), target_registrations.config()],
                )?;
                disposal["artifacts"]
                    .as_array_mut()
                    .unwrap()
                    .retain(|a| self.discard_artifacts.iter().any(|p| a["path"] == *p));
                verify_source(r, &target, &disposal)?;
                self.disposal_paths(r, &target)?;
                let path = target.to_str().ok_or("cleanup path is not UTF-8")?;
                recovery::publish(root, report)?;
                guard(r)?;
                r.git(root, &["worktree", "lock", "--reason", token, "--", path])?;
                identity(r, root, &target, &self.branch, &self.head, Some(token))?;
                self.saved(r, root)?;
                verify_source(r, &target, &disposal)?;
                let artifacts = self.disposal_paths(r, &target)?;
                crate::artifact_disposal::dispose(
                    &target,
                    &self.discard_artifacts,
                    &artifacts,
                    report,
                    || guard(r),
                )?;
                verify_source(r, &target, &disposal)?;
                self.saved(r, root)?;
                start::unlock(r, root, path, &branch_ref, &self.head)?;
                identity(r, root, &target, &self.branch, &self.head, None)?;
                self.saved(r, root)?;
                verify_source(r, &target, &disposal)?;
                guard(r)?;
                report["worktree_removal"] = value!("attempted-unverified");
                r.git(root, &["worktree", "remove", "--force", "--", path])?;
                self.absent(r, root)?;
                report["worktree_removed"] = value!(true);
                report["worktree_removal"] = value!("verified-absent");
            }
        }
        self.saved(r, root)?;
        if self.remove_branch {
            let lookup = r.command(root, &["show-ref", "--verify", "--quiet", &branch_ref])?;
            match lookup.exit_code {
                1 if self.allow_absent_worktree => {
                    report["branch_removal"] = value!("already-absent")
                }
                0 => {
                    self.absent(r, root)?;
                    if r.oid(root, &branch_ref)? != self.head {
                        return Err("cleanup branch changed; preserve its current ref".into());
                    }
                    guard(r)?;
                    report["branch_removal"] = value!("attempted-unverified");
                    r.git(
                        root,
                        &["update-ref", "--no-deref", "-d", &branch_ref, &self.head],
                    )?;
                    let absent =
                        r.command(root, &["show-ref", "--verify", "--quiet", &branch_ref])?;
                    if !fetch_ref_absent(absent.exit_code) {
                        return Err("branch absence was not verified after deletion".into());
                    }
                    report["branch_removed"] = value!(true);
                    report["branch_removal"] = value!("verified-absent");
                }
                n => return Err(format!("cleanup branch lookup exited {n}")),
            }
        }
        guard(r)?;
        self.saved(r, root)?;
        self.absent(r, root)
    }
}

#[cfg(not(verus_keep_ghost))]
fn cleanup_fetch(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    config_bytes: &[u8],
    registrations: &Registrations,
    report: &mut Value,
    receipt: Receipt,
    head: &str,
    retained_ref: &str,
    retained_commit: &str,
    allow_absent: bool,
) -> Result<(), String> {
    let (original, bytes) = failed_report(
        root,
        config_path,
        config_bytes,
        registrations,
        report,
        &receipt,
        &["start", "reconstruct"],
    )?;
    let fetch_ref = field(&original, "fetch_ref")?;
    let expected = format!(
        "refs/chrono-harness/fetch/{}",
        field(&original, "lock_reason")?
    );
    if !crate::fetch_recovery::unresolved_fetch_report(
        fetch_ref,
        &expected,
        original["fetch_ref_removed"].as_bool(),
        original.get("base").map(Value::as_str),
        head,
    ) {
        return Err("original report does not identify this unresolved temporary fetch ref".into());
    }
    cleanup_fetch_ref(
        r,
        root,
        report,
        fetch_ref,
        head,
        retained_ref,
        retained_commit,
        allow_absent,
        || {
            if !unchanged_report(&state_bytes(root, &receipt.path)?, &bytes) {
                return Err("original report changed during fetch-ref cleanup".into());
            }
            Ok(())
        },
    )
}
#[cfg(not(verus_keep_ghost))]
fn cleanup_fetch_ref(
    r: &mut Runner,
    root: &Path,
    report: &mut Value,
    fetch_ref: &str,
    head: &str,
    retained_ref: &str,
    retained_commit: &str,
    allow_absent: bool,
    stable: impl Fn() -> Result<(), String>,
) -> Result<(), String> {
    r.git(root, &["check-ref-format", fetch_ref])?;
    r.git(root, &["check-ref-format", retained_ref])?;
    if !retained_ref.starts_with("refs/heads/") {
        return Err("fetch retention must name an explicit local branch".into());
    }
    report["fetch_ref"] = value!(fetch_ref);
    report["head"] = value!(head);
    report["retained_ref"] = value!(retained_ref);
    report["retained_commit"] = value!(retained_commit);
    saved_commit(
        r,
        root,
        head,
        retained_ref,
        retained_commit,
        &Retention::Ancestor,
    )?;
    let symbolic = r.command(root, &["symbolic-ref", "--quiet", fetch_ref])?;
    if !direct_reference(symbolic.exit_code) {
        return Err("temporary fetch ref must be a direct ref".into());
    }
    let exists = r.command(root, &["show-ref", "--verify", "--quiet", fetch_ref])?;
    match fetch_ref_action(exists.exit_code, allow_absent) {
        FetchRefAction::AlreadyAbsent => report["fetch_ref_removal"] = value!("already-absent"),
        FetchRefAction::CheckCommit => {
            if !identity_text(Some(&r.oid(root, fetch_ref)?), head) {
                return Err("temporary fetch ref changed; preserve its current value".into());
            }
            stable()?;
            saved_commit(
                r,
                root,
                head,
                retained_ref,
                retained_commit,
                &Retention::Ancestor,
            )?;
            let symbolic = r.command(root, &["symbolic-ref", "--quiet", fetch_ref])?;
            if !direct_reference(symbolic.exit_code) {
                return Err("temporary fetch ref must be a direct ref".into());
            }
            report["fetch_ref_removal"] = value!("attempted-unverified");
            r.git(root, &["update-ref", "--no-deref", "-d", fetch_ref, head])?;
            if !fetch_ref_absent(
                r.command(root, &["show-ref", "--verify", "--quiet", fetch_ref])?
                    .exit_code,
            ) {
                return Err("temporary fetch-ref absence was not verified after deletion".into());
            }
            let symbolic = r.command(root, &["symbolic-ref", "--quiet", fetch_ref])?;
            if !direct_reference(symbolic.exit_code) {
                return Err("temporary fetch-ref absence was not verified after deletion".into());
            }
            report["fetch_ref_removed"] = value!(true);
            report["fetch_ref_removal"] = value!("verified-absent");
        }
        FetchRefAction::Reject => {
            return Err(format!(
                "temporary fetch-ref lookup exited {}; absence requires an explicit retry plan",
                exists.exit_code,
            ));
        }
    }
    saved_commit(
        r,
        root,
        head,
        retained_ref,
        retained_commit,
        &Retention::Ancestor,
    )?;
    stable()
}
