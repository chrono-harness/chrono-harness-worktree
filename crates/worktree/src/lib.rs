//! Produce real Git worktrees and observations; governance remains with the judges.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
/// The event worker locks only after observing a pending datagram.
/// Manifest options are resolved separately by the manifest parser.
pub fn direct_cleanup(command: &str, force: bool) -> (needed: bool)
    ensures needed == (command@ == "maintain"@ || command@ == "host-maintenance"@
        || command@ == "remove-named"@ || command@ == "remove-exact"@
        || command@ == "sweep-expired"@ || (command@ == "clean-lanes"@ && force)
        || command@ == "cleanup"@ || command@ == "cleanup-fetch"@
        || command@ == "cleanup-fetch-interrupted"@ || command@ == "cleanup-remote"@
        || command@ == "retire-evidence"@),
{
    command == "maintain" || command == "host-maintenance"
        || command == "remove-named" || command == "remove-exact"
        || command == "sweep-expired" || (command == "clean-lanes" && force)
        || command == "cleanup" || command == "cleanup-fetch"
        || command == "cleanup-fetch-interrupted" || command == "cleanup-remote"
        || command == "retire-evidence"
}

pub fn successful_report_status(status: Option<&str>) -> (successful: bool)
    ensures successful == match status {
        None => false,
        Some(text) => text@ == "committed"@ || text@ == "unchanged"@ || text@ == "confirmed"@ || text@ == "stale"@ || text@ == "created"@ || text@ == "succeeded"@ || text@ == "reused"@ || text@ == "claimed"@
                || text@ == "reconstructed"@
                || text@ == "recovered"@
                || text@ == "cleaned"@
                || text@ == "observed"@
                || text@ == "rebound"@
                || text@ == "finished"@
                || text@ == "maintained"@
                || text@ == "maintenance-requested"@
                || text@ == "maintenance-queue-empty"@
                || text@ == "imported"@
                || text@ == "migrated"@
                || text@ == "owner-deployed"@
                || text@ == "used"@,
    },
{
    match status {
        None => false,
        Some(text) => text == "committed" || text == "unchanged" || text == "confirmed" || text == "stale" || text == "created" || text == "succeeded" || text == "reused" || text == "claimed"
            || text == "reconstructed"
            || text == "recovered"
            || text == "cleaned"
            || text == "observed"
            || text == "rebound"
            || text == "finished"
            || text == "maintained"
            || text == "maintenance-requested"
            || text == "maintenance-queue-empty"
            || text == "imported"
            || text == "migrated"
            || text == "owner-deployed"
            || text == "used",
    }
}
}

#[cfg(not(verus_keep_ghost))]
mod artifact_disposal;
#[cfg(not(verus_keep_ghost))]
pub use artifact_disposal::{ArtifactFootprint, artifact_footprint};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use artifact_disposal::{artifact_generation, dispose_generations};
#[cfg(not(verus_keep_ghost))]
mod automatic;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use automatic::age::{last_write, read_index, snapshot};
#[cfg(feature = "producer-birth-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub use automatic::inventory::worktree_action as inventory_worktree_action;
#[cfg(feature = "producer-birth-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub use automatic::inventory::{finish_inventory_writer, inventory_writer};
#[cfg(feature = "producer-birth-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub use automatic::{prepare_enrollment_directory, write_inventory_record};

#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use automatic::inventory::compact_retention_record as compact_inventory_retention_record;
#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
pub use automatic::operation_scopes::conflicting_paths;
#[cfg(not(verus_keep_ghost))]
pub use automatic::{RetainedArtifact, TemporaryHost};
#[cfg(not(verus_keep_ghost))]
mod check_inputs;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use check_inputs::local_pair::{InputWorkspace, expire_input_workspaces};
#[cfg(not(verus_keep_ghost))]
pub use check_inputs::observation_age::check as check_observation_age;
#[cfg(not(verus_keep_ghost))]
mod document;
#[cfg(not(verus_keep_ghost))]
mod evidence_retirement;
#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
pub use evidence_retirement::SelectedEntries;
#[cfg(not(verus_keep_ghost))]
pub mod facts;
#[cfg(not(verus_keep_ghost))]
mod host_config;
#[cfg(not(verus_keep_ghost))]
pub mod log_retention;
#[cfg(not(verus_keep_ghost))]
mod maintenance;
#[cfg(not(verus_keep_ghost))]
mod maintenance_signal;
#[cfg(not(verus_keep_ghost))]
pub use maintenance_signal::Policy as MaintenancePolicy;
#[cfg(not(verus_keep_ghost))]
mod child_io;
#[cfg(not(verus_keep_ghost))]
mod ownership;
#[cfg(not(verus_keep_ghost))]
mod prepared;
#[cfg(not(verus_keep_ghost))]
pub mod process;
#[cfg(not(verus_keep_ghost))]
mod process_fds;
#[cfg(not(verus_keep_ghost))]
mod rebind;
#[cfg(not(verus_keep_ghost))]
mod rebind_inputs;
#[cfg(not(verus_keep_ghost))]
mod rebind_resume;
#[cfg(not(verus_keep_ghost))]
mod rebind_steps;
#[cfg(not(verus_keep_ghost))]
mod reconstruct;
#[cfg(not(verus_keep_ghost))]
mod recovery;
#[cfg(not(verus_keep_ghost))]
mod registration;
#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
pub use registration::{registered_nonartifact_paths, registered_snapshot_request};
#[cfg(not(verus_keep_ghost))]
mod remote;
#[cfg(not(verus_keep_ghost))]
mod removal;
#[cfg(not(verus_keep_ghost))]
mod retention;
#[cfg(not(verus_keep_ghost))]
mod retention_session;
#[cfg(not(verus_keep_ghost))]
mod start;
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_attention;
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_lifecycle;
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_owner_publication;
#[cfg(not(verus_keep_ghost))]
use crate::document::{decode, no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, PartialEq, Eq)]
pub struct CliOutput {
    pub exit_code: u8,
    pub stdout: String,
    pub stderr: String,
}
#[cfg(not(verus_keep_ghost))]
mod allocation;
#[cfg(not(verus_keep_ghost))]
mod contributor;
#[cfg(not(verus_keep_ghost))]
mod default_branch;
#[cfg(not(verus_keep_ghost))]
mod fetch_recovery;
#[cfg(not(verus_keep_ghost))]
mod host_cleanup;
#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
pub use host_cleanup::select_exact;
#[cfg(not(verus_keep_ghost))]
mod host_service;
#[cfg(not(verus_keep_ghost))]
mod publication;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Git {
    pub program: String,
    #[serde(
        default,
        rename = "expected_version",
        deserialize_with = "no_git_version"
    )]
    _version: (),
    #[serde(default, rename = "sha256", deserialize_with = "no_git_digest")]
    _digest: (),
}

// A deployed null is an empty declaration. No value can reach the executor.
#[cfg(not(verus_keep_ghost))]
fn no_git_version<'de, D: serde::Deserializer<'de>>(input: D) -> Result<(), D::Error> {
    <()>::deserialize(input).map_err(|_| {
        serde::de::Error::custom("remove git.expected_version from worktree configuration")
    })
}
#[cfg(not(verus_keep_ghost))]
fn no_git_digest<'de, D: serde::Deserializer<'de>>(input: D) -> Result<(), D::Error> {
    <()>::deserialize(input)
        .map_err(|_| serde::de::Error::custom("remove git.sha256 from worktree configuration"))
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
pub fn identity_reads() -> Vec<(PathBuf, u64)> {
    document::IDENTITY_READS.with(|reads| reads.take())
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
pub fn observe_git(
    root: &Path,
    program: &str,
    env: &BTreeMap<String, String>,
) -> Result<serde_json::Value, String> {
    let observed = process::tool(root, program, &["--version".into()], env, 5, 1024)?;
    serde_json::to_value(observed).map_err(|error| error.to_string())
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
pub fn selected_policy(
    entry: &str,
    historical: bool,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<String, String> {
    host_config::read_policy(entry, historical, read).map(|resolved| resolved.selected)
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Environment {
    pub inherit: Vec<String>,
    pub values: BTreeMap<String, String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct MaintenanceOperation {
    pub program: String,
    pub args: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Config {
    #[serde(default)]
    pub(crate) allocation: Option<allocation::Policy>,
    pub schema: String,
    #[serde(default)]
    pub automatic_cleanup: Option<String>,
    #[serde(default)]
    pub agent_identity_env: Option<String>,
    #[serde(default)]
    pub check_inputs: Option<check_inputs::Policy>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub registration_program: Option<String>,
    #[serde(default)]
    pub diagnostics_program: Option<String>,
    #[serde(default)]
    pub maintenance_operations: BTreeMap<String, MaintenanceOperation>,
    pub host_config: String,
    pub remote: String,
    #[serde(default = "sync_default_branch_by_default")]
    pub sync_default_branch: bool,
    #[serde(default)]
    pub initial_remote_default: bool,
    pub git: Git,
    pub environment: Environment,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
    #[serde(default)]
    pub immutable_input_limits: BTreeMap<String, usize>,
    pub report_directory: String,
}
#[cfg(not(verus_keep_ghost))]
fn sync_default_branch_by_default() -> bool {
    true
}

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct AgentIdentity {
    id: String,
    environment: String,
}
#[cfg(not(verus_keep_ghost))]
impl AgentIdentity {
    // verus-boundary ed4b01534688cc24e9bcd5366fe8bee11db89d898fb270f0d2c0001b32df3933 Borrow the serialized identity strings as UTF-8 bytes for agent_record.
    fn valid(&self) -> bool {
        verified_attention::agent_pending::agent_record(
            self.id.as_bytes(),
            self.environment.as_bytes(),
        )
    }
    // verus-boundary 6db879ef5c476cc11fabf0f84161f8d966dbc9767bbb2d25aca6d0998753cbc7 Read the environment variable selected by agent_input and serialize agent_identifier acceptance or unknown reasons.
    fn context(config: &Config) -> serde_json::Value {
        use serde_json::json;
        use verified_attention::agent_pending::{AgentInput, agent_input};
        let name = match agent_input(config.agent_identity_env.as_deref()) {
            AgentInput::Unconfigured => {
                return json!({"status":"unknown","reason":"agent identity input is not configured"});
            }
            AgentInput::InvalidName => {
                return json!({"status":"unknown","reason":"configured agent environment name is invalid"});
            }
            AgentInput::Read(name) => name,
        };
        match std::env::var(name) {
            Ok(id) if verified_attention::agent_pending::agent_identifier(id.as_bytes()) => {
                json!({"status":"known","identity":Self {id,environment:name.to_owned()}})
            }
            _ => {
                json!({"status":"unknown","reason":"configured agent identity is missing or invalid","environment":name})
            }
        }
    }
    // verus-boundary 17b4d06abb19c02a14870cf8825605e8420a083739f2b487a1e409c12b2f1158 Decode JSON only on request from reported_agent and return the record with its agent_record verdict.
    pub(crate) fn from_report(report: &serde_json::Value) -> Result<Option<Self>, String> {
        verified_attention::agent_pending::reported_agent(
            report["agent"]["status"].as_str(),
            || {
                let identity: Self = serde_json::from_value(report["agent"]["identity"].clone())
                    .map_err(|error| format!("invalid current agent identity: {error}"))?;
                let valid = identity.valid();
                Ok((identity, valid))
            },
            "current agent identity is invalid".into(),
        )
    }
}
#[cfg(not(verus_keep_ghost))]
pub struct Start {
    pub root: PathBuf,
    pub config_path: String,
    pub kind: String,
    pub name: String,
    pub destination: PathBuf,
}

#[cfg(not(verus_keep_ghost))]
fn arguments(args: &[String]) -> Result<(Start, Option<String>), String> {
    let reconstruction = args.first().map(String::as_str) == Some("reconstruct");
    if (!reconstruction && args.first().map(String::as_str) != Some("start"))
        || args.len() != if reconstruction { 13 } else { 11 }
    {
        return Err("usage: chrono-worktree start|reconstruct --host-root ROOT --config PATH --kind feature|integration --name TASK --path DESTINATION [--plan STATE_PATH (required for reconstruct)]".into());
    }
    let mut values = BTreeMap::new();
    for pair in args[1..].chunks_exact(2) {
        if !["--host-root", "--config", "--kind", "--name", "--path"].contains(&pair[0].as_str())
            && !(reconstruction && pair[0] == "--plan")
            || pair[1].is_empty()
            || values.insert(pair[0].as_str(), pair[1].as_str()).is_some()
        {
            return Err("E_WORKTREE_ARGUMENT: unknown, repeated or empty argument".into());
        }
    }
    let root = fs::canonicalize(values["--host-root"]).map_err(|e| e.to_string())?;
    Ok((
        Start {
            destination: root.join(values["--path"]),
            root,
            config_path: values["--config"].into(),
            kind: values["--kind"].into(),
            name: values["--name"].into(),
        },
        values.get("--plan").map(|v| (*v).to_string()),
    ))
}
#[cfg(not(verus_keep_ghost))]
pub fn run(args: &[String]) -> CliOutput {
    let force = args.last().is_some_and(|arg| arg == "--force");
    let _machine = if args.first().is_some_and(|cmd| direct_cleanup(cmd, force)) {
        match ownership::DirectoryLease::machine_cleanup() {
            Ok(lease) => Some(lease),
            Err(error) => {
                return CliOutput {
                    exit_code: 2,
                    stdout: String::new(),
                    stderr: format!("E_WORKTREE: {error}\n"),
                };
            }
        }
    } else {
        None
    };
    if args
        .first()
        .is_some_and(|cmd| cmd == "acquire-maintenance-lease")
    {
        return allocation::acquire_maintenance(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "with-initialization-lease")
    {
        return allocation::initialization_command(&args[1..]);
    }
    if args.first().is_some_and(|cmd| cmd == "require-common-dir") {
        return publication::require_common_dir(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "allocate-contributor")
    {
        return contributor::dispatch(&args[1..]).unwrap_or_else(|error| CliOutput {
            exit_code: 2,
            stdout: String::new(),
            stderr: format!("E_WORKTREE: {error}\n"),
        });
    }
    if args.first().is_some_and(|cmd| {
        matches!(
            cmd.as_str(),
            "resume-registered" | "create-prepared" | "resume-prepared"
        )
    }) {
        return allocation::contributor_allocation(args);
    }
    if args.first().is_some_and(|cmd| cmd == "check-disk") {
        return allocation::disk_check(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "allocation-admission")
    {
        return allocation::admission(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|command| command == "agent-pending")
    {
        return verified_attention::agent_pending::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "host-maintenance-notify")
    {
        return host_cleanup::notify(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "host-maintenance-status")
    {
        return host_cleanup::status(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "host-maintenance-install")
    {
        return host_service::install(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "host-maintenance-uninstall")
    {
        return host_service::uninstall(&args[1..]);
    }
    if args == ["--version"] {
        return CliOutput {
            exit_code: 0,
            stdout: concat!("chrono-worktree ", env!("CARGO_PKG_VERSION"), "\n").into(),
            stderr: String::new(),
        };
    }
    if args == ["--help"] || args == ["--help=zh-CN"] {
        let guidance = if args == ["--help=zh-CN"] {
            include_str!("help.zh-CN.txt")
        } else {
            include_str!("help.txt")
        };
        let commands = "chrono-worktree sync-default --host-root ROOT\nchrono-worktree acquire-maintenance-lease --host-root ROOT\nchrono-worktree require-common-dir (--anchor CHECKOUT | --common-dir DIR) --path TARGET\nchrono-worktree agent-pending --host-root ROOT --stale-key KEY --identity-env ENV[=NAMESPACE]... [--hint TEXT] [--tree-hint TEMPLATE] [--incomplete-hint TEXT]\nchrono-worktree host-maintenance-notify --host-root ROOT\nchrono-worktree host-maintenance-status --host-root ROOT\nchrono-worktree host-maintenance-install --host-root ROOT --label-prefix PREFIX (--worker-pin PATH | --worker-source-pin PATH) [--legacy | --scope ABSOLUTE_JSON]\nchrono-worktree host-maintenance-uninstall --host-root ROOT --label-prefix PREFIX\nchrono-worktree host-maintenance --host-root ROOT [--summary|--legacy]\nchrono-worktree remove-exact --host-root ROOT --path ABSOLUTE_PATH --expected-head OID\nchrono-worktree remove-named --host-root ROOT --names NAMES\nchrono-worktree remove-named --legacy --host-root ROOT --names NAMES [--force] --summary\nchrono-worktree clean-lanes --host-root ROOT --base REV [--report-base LABEL] [--force]\nchrono-worktree clean-lanes --legacy --host-root ROOT --base REV [--report-base LABEL] --force\nchrono-worktree clean-manifest --manifest FILE [--host-root REPO | --source REPO] [--root DIR] [--min-age-min N] [--base REV] [--delete]\nchrono-worktree preview-expired --host-root ROOT --base REV [--report-base LABEL] --summary\nchrono-worktree sweep-expired --host-root ROOT --base REV\nchrono-worktree sweep-expired --legacy --host-root ROOT --base REV [--report-base LABEL] --summary\nchrono-worktree sweep-expired --host-root ROOT --base REV [--report-base LABEL] --summary\nchrono-worktree checkpoint --host-root ROOT --message-file FILE [--wait-for-maintenance] [--summary]\nchrono-worktree publish --host-root ROOT --branch BRANCH --commit REV [--summary]\nchrono-worktree finalize --host-root ROOT --branch BRANCH --writers-joined 0|1 [--summary]\nchrono-worktree mark-stale --host-root ROOT --path WORKTREE\nchrono-worktree resume-prepared --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1 [--identity-env ENV[=NAMESPACE]]... --preparation PROGRAM [ARG...]\nchrono-worktree create-prepared --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact --allow-low-disk 0|1 [--identity-env ENV[=NAMESPACE]]... --preparation PROGRAM [ARG...]\nchrono-worktree resume-registered --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any|first-registered --allow-low-disk 0|1 [--identity-env ENV[=NAMESPACE]]... --resume-check PROGRAM [ARG...]\nchrono-worktree with-initialization-lease --host-root ROOT --path PATH [--refusal-file FILE] -- PROGRAM [ARG...]\nchrono-worktree check-disk --minimum-available-percent N --low-disk-remedy TEXT --allow-low-disk 0|1 [--reuse-any 0|1] --path PATH [--path PATH]...\nchrono-worktree allocation-admission --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1 --minimum-available-percent N --low-disk-remedy TEXT\nchrono-worktree allocate-contributor --host-root ROOT --routes FILE --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1\nchrono-worktree allocate --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1 [--identity-env ENV[=NAMESPACE]]...\nchrono-worktree checkout-detached --host-root ROOT --commit OID --path DESTINATION\nchrono-worktree start --host-root ROOT --config PATH --kind feature|integration --name TASK --path DESTINATION\nchrono-worktree reconstruct --host-root ROOT --config PATH --kind feature|integration --name TASK --path DESTINATION --plan STATE_PATH\nchrono-worktree inspect-rebind|rebind|resume-rebind|recover|recover-interrupted|cleanup|reconcile-cleanup|cleanup-fetch|cleanup-fetch-interrupted|cleanup-remote|retire-evidence --host-root ROOT --config PATH --plan STATE_PATH\nchrono-worktree finish [--path WORKTREE] [--dispose-evidence] [--artifacts-only] [--retained-commit OID]\nchrono-worktree maintain [--host-root PRIMARY] [--scope ABSOLUTE_JSON [--scope-sha256 HEX]]\nchrono-worktree maintenance-service [--host-root COORDINATOR]\nchrono-worktree status [--path WORKTREE]\nchrono-worktree import --path WORKTREE\nchrono-worktree migrate --path WORKTREE [--adopt-cleanup-policy] [--adopt-cache STATE_PATH] [--adopt-fixtures STATE_PATH] [--partition-producer ID]\nchrono-worktree use [--path WORKTREE] --operation REGISTERED_OPERATION\nchrono-worktree resume-start --host-root ROOT --config PATH --plan STATE_PATH\n";
        return CliOutput {
            exit_code: 0,
            stdout: format!("{commands}{guidance}"),
            stderr: String::new(),
        };
    }
    if args.first().map(String::as_str) == Some("adopted-owner-v1") {
        return match automatic::adopted_owner(args) {
            Ok(report) => CliOutput {
                exit_code: 0,
                stdout: format!("{report}\n"),
                stderr: String::new(),
            },
            Err(error) => CliOutput {
                exit_code: 2,
                stdout: String::new(),
                stderr: format!("E_OWNER_ADOPTION: {error}\n"),
            },
        };
    }
    if args.first().map(String::as_str) == Some("check-inputs") {
        return match check_inputs::dispatch(args) {
            Ok(stdout) => CliOutput {
                exit_code: 0,
                stdout,
                stderr: String::new(),
            },
            Err(e) => CliOutput {
                exit_code: 2,
                stdout: String::new(),
                stderr: format!("E_WORKTREE_INPUTS: {e}\n"),
            },
        };
    }
    if args.first().is_some_and(|cmd| cmd == "clean-manifest") {
        return host_cleanup::clean_manifest(&args[1..]);
    }
    if args.first().is_some_and(|command| command == "clean-lanes") {
        return host_cleanup::clean_lanes(&args[1..]);
    }
    if matches!(
        args.first().map(String::as_str),
        Some("remove-named" | "preview-expired" | "sweep-expired")
    ) && args.last().is_some_and(|arg| arg == "--summary")
    {
        return host_cleanup::receipt(&args[..args.len() - 1]);
    }
    if let Some((last, command)) = args.split_last() {
        let compact = match command {
            [cmd, host, _, message, _, options @ ..] if cmd == "checkpoint" => {
                host == "--host-root"
                    && message == "--message-file"
                    && (options.is_empty()
                        || matches!(options, [wait] if wait == "--wait-for-maintenance"))
            }
            [cmd, host, _, branch, _, option, _] => {
                host == "--host-root"
                    && branch == "--branch"
                    && ((cmd == "publish" && option == "--commit")
                        || (cmd == "finalize" && option == "--writers-joined"))
            }
            _ => false,
        };
        if compact && last == "--summary" {
            return publication::summary(command);
        }
    }
    if matches!(args, [cmd, option, _, mode] if cmd == "host-maintenance" && option == "--host-root" && mode == "--legacy")
    {
        return host_cleanup::legacy_round(std::path::Path::new(&args[2]));
    }
    if args.first().is_some_and(|cmd| cmd == "host-maintenance")
        && args.last().is_some_and(|arg| arg == "--summary")
    {
        return host_cleanup::round_receipt(&args[..args.len() - 1]);
    }
    let result = if matches!(
        args.first().map(String::as_str),
        Some(
            "remove-named"
                | "remove-exact"
                | "preview-expired"
                | "sweep-expired"
                | "host-maintenance"
        )
    ) {
        host_cleanup::run(args)
    } else if matches!(
        args.first().map(String::as_str),
        Some("checkpoint" | "publish" | "finalize" | "mark-stale")
    ) {
        publication::run(args)
    } else if args.first().map(String::as_str) == Some("sync-default") {
        default_branch::run(&args[1..])
    } else if args.first().map(String::as_str) == Some("allocate") {
        allocation::run(args)
    } else if args.first().map(String::as_str) == Some("checkout-detached") {
        start::detached(args)
    } else if args.first().map(String::as_str) == Some("maintenance-service") {
        automatic::service::dispatch(args)
    } else if matches!(
        args.first().map(String::as_str),
        Some(
            "finish"
                | "maintain"
                | "status"
                | "import"
                | "migrate"
                | "use"
                | "check"
                | "bootstrap"
                | "deploy-owner"
        )
    ) {
        automatic::dispatch(args)
    } else if matches!(
        args.first().map(String::as_str),
        Some(
            "inspect-rebind"
                | "rebind"
                | "resume-rebind"
                | "resume-start"
                | "recover"
                | "recover-interrupted"
                | "cleanup"
                | "reconcile-cleanup"
                | "cleanup-fetch"
                | "cleanup-fetch-interrupted"
                | "cleanup-remote"
                | "retire-evidence"
        )
    ) {
        maintenance::run(args)
    } else {
        arguments(args).and_then(|(options, plan)| match plan {
            Some(path) => reconstruct(options, &path),
            None => start(options),
        })
    };
    match result {
        Ok(report) => CliOutput {
            exit_code: if successful_report_status(report["status"].as_str()) {
                0
            } else {
                2
            },
            stdout: format!("{}\n", serde_json::to_string(&report).unwrap()),
            stderr: automatic::attention_reminder(&report),
        },
        Err(error) => CliOutput {
            exit_code: 2,
            stdout: String::new(),
            stderr: format!("E_WORKTREE: {error}\n"),
        },
    }
}
#[cfg(not(verus_keep_ghost))]
fn configuration(root: &Path, config_path: &str) -> Result<(Config, Vec<u8>), String> {
    relative_path(config_path)?;
    if !config_path.starts_with(".chrono-harness/") {
        return Err("worktree configuration must be under .chrono-harness".into());
    }
    let bytes = fs::read(no_symlink_parents(root, config_path)?).map_err(|e| e.to_string())?;
    parse_configuration(bytes)
}
#[cfg(not(verus_keep_ghost))]
fn parse_configuration(bytes: Vec<u8>) -> Result<(Config, Vec<u8>), String> {
    let config: Config = decode(&bytes)?;
    if let Some(p) = &config.check_inputs {
        check_inputs::validate(p)?;
    }
    if (config.schema == "chrono-worktree-config/v1"
        && crate::document::json(&bytes)?.get("check_inputs").is_some())
        || (config.schema == "chrono-worktree-config/v2" && config.check_inputs.is_none())
    {
        return Err("worktree v2 requires check_inputs; v1 does not accept it".into());
    }
    if !matches!(
        config.schema.as_str(),
        "chrono-worktree-config/v1" | "chrono-worktree-config/v2" | "chrono-worktree-config/v3"
    ) || config.remote.is_empty()
        || config.remote.starts_with('-')
        || config.remote.contains(['\0', '\n', '\r'])
        || !config.host_config.starts_with(".chrono-harness/")
        || !config
            .report_directory
            .starts_with(".chrono-harness/state/")
        || !config.report_directory.ends_with('/')
    {
        return Err("invalid worktree configuration or branch kind/name".into());
    }
    if let Some(path) = &config.automatic_cleanup {
        relative_path(path)?;
        if !path.starts_with(".chrono-harness/") || path.starts_with(".chrono-harness/state/") {
            return Err("automatic cleanup policy must be a tracked .chrono-harness input".into());
        }
    }
    for (path, limit) in &config.immutable_input_limits {
        relative_path(path)?;
        if *limit == 0 || *limit > 64 * 1024 * 1024 {
            return Err("invalid declared immutable input limit".into());
        }
    }
    relative_path(&config.host_config)?;
    relative_path(config.report_directory.trim_end_matches('/'))?;
    Ok((config, bytes))
}
#[cfg(not(verus_keep_ghost))]
pub fn start(options: Start) -> Result<serde_json::Value, String> {
    if !matches!(options.kind.as_str(), "feature" | "integration") || options.name.is_empty() {
        return Err("invalid worktree branch kind/name".into());
    }
    let (config, bytes) = configuration(&options.root, &options.config_path)?;
    start::create(options, config, bytes, None)
}
#[cfg(not(verus_keep_ghost))]
pub fn reconstruct(options: Start, plan_path: &str) -> Result<serde_json::Value, String> {
    if !matches!(options.kind.as_str(), "feature" | "integration") || options.name.is_empty() {
        return Err("invalid worktree branch kind/name".into());
    }
    let (config, bytes) = configuration(&options.root, &options.config_path)?;
    let plan = reconstruct::read(&options.root, plan_path)?;
    start::create(options, config, bytes, Some(plan))
}

#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use automatic::scope::exercise_scope;
#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::maintain_host_operations;

#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use maintenance::verify_completed_checkout;

#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use maintenance_signal::announce_adopted as announce_maintenance;

#[doc(hidden)]
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::serve as serve_maintenance_socket;

#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::with_observer as with_maintenance_observer;

#[doc(hidden)]
#[cfg(all(unix, feature = "producer-birth-test"))]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::run_with_socket as run_maintenance_service_socket;

#[doc(hidden)]
#[cfg(all(unix, feature = "producer-birth-test"))]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::validate_activation as validate_maintenance_activation;

#[cfg(not(verus_keep_ghost))]
pub fn installed_tool(name: &str) -> std::path::PathBuf {
    use std::path::{Path, PathBuf};
    let name = Path::new(name);
    let on_path = std::env::var_os("PATH")
        .is_some_and(|paths| std::env::split_paths(&paths).any(|dir| dir.join(name).is_file()));
    if on_path {
        name.to_owned()
    } else {
        std::env::args_os()
            .next()
            .map(PathBuf::from)
            .and_then(|arg| {
                arg.parent()
                    .filter(|dir| !dir.as_os_str().is_empty())
                    .map(Path::to_owned)
            })
            .and_then(|dir| std::path::absolute(dir).ok())
            .map_or_else(|| name.to_owned(), |dir| dir.join(name))
    }
}
