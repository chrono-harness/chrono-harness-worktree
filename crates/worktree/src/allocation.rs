#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Allocation takes a live observation of HEAD age and a marker bound to the same HEAD.
pub fn allocatable_head(same: bool, marked: bool, age: u64, reuse: u64, limit: u64) -> (accept: bool)
    ensures accept == ((reuse < limit) && (age <= limit) && (same || marked || (age > reuse))),
{
    (reuse < limit) && (age <= limit) && (same || marked || (age > reuse))
}
/// Only the owner's single-link coordinator lock can be transferred to a selector.
pub fn transferable_maintenance_lock(owner: u32, caller: u32, links: u64) -> (allowed: bool)
    ensures allowed == (owner == caller && links == 1),
{
    owner == caller && links == 1
}
/// A possible reuse defers disk admission to the checkout owner.
pub fn immediate_disk_check(overridden: bool, reuse_any: bool, existing_directory: bool) -> (immediate: bool)
    ensures immediate == (!overridden && !reuse_any && !existing_directory),
{
    !overridden && !reuse_any && !existing_directory
}

/// A backend override still needs an immediate sample for its disk receipts.
pub fn defer_backend_disk(overridden: bool, reuse_any: bool, existing_directory: bool) -> (defer: bool)
    ensures
        defer == (!overridden && (reuse_any || existing_directory)),
        overridden ==> !defer,
{
    !overridden && (reuse_any || existing_directory)
}

/// Both sides of the percentage comparison fit the widened integer type.
pub fn insufficient_disk(free: u64, total: u64, percent: u8) -> (low: bool)
    ensures low == ((free as int) * 100 < (total as int) * (percent as int)),
{
    proof {
        vstd::arithmetic::mul::lemma_mul_upper_bound(total as int, u64::MAX as int, percent as int, u8::MAX as int);
    }
    (free as u128) * 100 < (total as u128) * (percent as u128)
}

/// The caller may override a refusal only for an insufficient sample.
pub fn disk_decision(free: u64, total: u64, percent: u8, allow: bool) -> (outcome: (bool, bool))
    ensures
        outcome.0 == (!allow && (free as int) * 100 < (total as int) * (percent as int)),
        outcome.1 == (allow && (free as int) * 100 < (total as int) * (percent as int)),
        !(outcome.0 && outcome.1),
{
    let low = insufficient_disk(free, total, percent);
    (low && !allow, low && allow)
}
/// Exact requests use their named path. A pool can require a unique branch registration
/// or explicitly select the first eligible match in Git's inventory order.
pub fn resume_selection(any: bool, exact_match: bool, branch_matches: usize, first_registered: bool) -> (eligible: bool)
    ensures eligible == (if !any { exact_match } else if first_registered { branch_matches > 0 } else { branch_matches == 1 }),
{
    if !any { exact_match } else if first_registered { branch_matches > 0 } else { branch_matches == 1 }
}
/// Resume owns the selected registration only with its lease, branch and recovery state.
pub fn registered_resume(selected: bool, lease: bool, requested_branch: bool, recovery: bool) -> (owned: bool)
    ensures owned == (selected && lease && requested_branch && !recovery),
{
    selected && lease && requested_branch && !recovery
}
/// A resume provider owns an ancestry refusal only when its registered checkout is selected
/// and Git has positively reported that the requested base is not an ancestor.
pub fn incompatible_resume(selected: bool, ancestry_status: i32) -> (refused: bool)
    ensures refused == (selected && ancestry_status == 1),
{
    selected && ancestry_status == 1
}
/// Only a registered checkout without an outstanding allocation can own base preflight.
pub fn registered_preflight(selected: bool, prepared: bool, recovering: bool) -> (owned: bool)
    ensures owned == (selected && !prepared && !recovering),
{
    selected && !prepared && !recovering
}
/// A selected contributor can perform Git base preflight for a vacant new checkout
/// or an ordinary registered resume. A retained allocation must recover its own base.
pub fn contributor_base_preflight(registered: bool, prepared: bool, vacant_fresh: bool, recovering: bool) -> (owned: bool)
    ensures owned == (!recovering && !prepared && (registered || vacant_fresh)),
{
    registered_preflight(registered, prepared, recovering) || (vacant_fresh && !prepared && !recovering)
}
/// An exact fresh provider may report an existing destination outside the Git inventory.
pub fn unregistered_destination(exact: bool, preparing: bool, registered: bool, exists: bool) -> (refusal: bool)
    ensures refusal == (exact && preparing && !registered && exists),
{
    exact && preparing && !registered && exists
}
/// The prepared allocator owns an implicit pool selection until a requested branch is registered.
/// A retained reservation takes precedence over the newly attached branch on retry.
pub fn fresh_selection(exact: bool, matching_branches: usize, reserved: bool) -> (selected: bool)
    ensures selected == (exact || matching_branches == 0 || reserved),
{
    exact || matching_branches == 0 || reserved
}
/// A retained claim selects its physical registration. Otherwise exact selection is confined to the named path.
pub fn candidate_path(pool: bool, named: bool, reserved: Option<bool>) -> (selected: bool)
    ensures selected == match reserved { Some(matches) => matches, None => pool || named },
{
    match reserved { Some(matches) => matches, None => pool || named }
}
/// An existing reservation binds the retry to this destination. Otherwise both the path
/// and the registration must be available before the selected provider may prepare the checkout.
pub fn prepared_destination(selected: bool, coordinator: bool, available: bool, reserved: bool) -> (owned: bool)
    ensures owned == (selected && coordinator && (available || reserved)),
{
    selected && coordinator && (available || reserved)
}
/// Reassignment may dispatch a branch change only with both current leases, a stable
/// attachment and a checkout observed without staged, unstaged or untracked work.
pub fn allocation_can_switch(coordinator: bool, path_lease: bool, same_attachment: bool, clean: bool) -> (allowed: bool)
    ensures allowed == (coordinator && path_lease && same_attachment && clean),
{
    coordinator && path_lease && same_attachment && clean
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    Policy, acquire_maintenance, admission, config_value, contributor_allocation, disk_check,
    initialization_command, initialization_lock, lock_path, run,
};

#[path = "pool_claim.rs"]
mod pool_claim;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::pool_claim::{self, Claim, Reservation};
    use crate::document::{no_symlink_parents, relative_path, sha256};
    use crate::ownership::Lease;
    use crate::process::{self, CommandSpec};
    use crate::start::{CheckoutIdentity, Runner};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::collections::BTreeMap;
    use std::ffi::OsStr;
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::time::{SystemTime, UNIX_EPOCH};

    #[derive(Clone, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Policy {
        namespace: String,
        pub(crate) kinds: Vec<String>,
        pins: Vec<String>,
        stale_config_key: String,
        reuse_after_seconds: u64,
        pub(crate) maximum_age_seconds: u64,
        minimum_available_percent: u64,
        maintenance_lock: String,
        initialization_locks: String,
        #[serde(default)]
        preparation: Vec<Command>,
        #[serde(default)]
        attribution_identity_env: Vec<String>,
        #[serde(default)]
        notification: Option<Command>,
        #[serde(default)]
        pub(crate) retained_ignored_directories: Vec<String>,
        #[serde(default)]
        pub(crate) index_observation_limit_bytes: Option<usize>,
        #[serde(default)]
        pub(crate) removal_timeout_seconds: Option<u64>,
    }

    #[derive(Clone, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Command {
        program: String,
        args: Vec<String>,
        timeout_seconds: u64,
        #[serde(default)]
        on_resume: bool,
        #[serde(default)]
        when_file: Option<String>,
    }

    type Row = BTreeMap<String, String>;

    struct Request<'a> {
        root: PathBuf,
        target: PathBuf,
        branch: String,
        base: &'a str,
        requested_path: &'a str,
        any: bool,
        first_registered: bool,
        allow_low_disk: bool,
        resume_check: Option<Command>,
        prepared_resume: bool,
        fresh_prepare: Option<Command>,
    }

    /// Hand the kernel lease to the process that will select and prepare the checkout.
    pub(crate) fn acquire_maintenance(args: &[String]) -> crate::CliOutput {
        let result = match args {
            [option, root] if option == "--host-root" && !root.is_empty() => {
                send_maintenance(Path::new(root))
            }
            _ => {
                return crate::CliOutput {
                    exit_code: 64,
                    stdout: String::new(),
                    stderr: "expected acquire-maintenance-lease --host-root ROOT\n".into(),
                };
            }
        };
        match result {
            Ok(exit_code) => crate::CliOutput {
                exit_code,
                stdout: String::new(),
                stderr: String::new(),
            },
            Err(reason) => crate::CliOutput {
                exit_code: 73,
                stdout: String::new(),
                stderr: format!("{reason}\n"),
            },
        }
    }

    fn send_maintenance(root: &Path) -> Result<u8, String> {
        use rustix::net::{SendAncillaryBuffer, SendAncillaryMessage, SendFlags, sendmsg};
        use std::{
            io::IoSlice,
            mem::MaybeUninit,
            os::{fd::AsFd, unix::fs::MetadataExt},
        };

        let (config, _) = crate::publication::committed_configuration(root)?;
        let policy = config
            .allocation
            .ok_or("host allocation locks are not declared")?;
        let common = crate::publication::git_common_dir(root, None)?;
        let Some(lease) = private_lease(&common, &policy.maintenance_lock)? else {
            return Ok(75);
        };
        let file = lease.capability()?;
        let metadata = file.metadata().map_err(|e| e.to_string())?;
        if !super::transferable_maintenance_lock(
            metadata.uid(),
            unsafe { libc::getuid() },
            metadata.nlink(),
        ) {
            return Err("invalid maintenance lock".into());
        }
        let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(1))];
        let mut control = SendAncillaryBuffer::new(&mut space);
        let descriptors = [file.as_fd()];
        if !control.push(SendAncillaryMessage::ScmRights(&descriptors)) {
            return Err("maintenance lease descriptor does not fit".into());
        }
        lease.stable()?;
        let count = sendmsg(
            std::io::stdout(),
            &[IoSlice::new(b"L")],
            &mut control,
            SendFlags::empty(),
        )
        .map_err(|e| e.to_string())?;
        if count != 1 {
            return Err("incomplete maintenance lease transfer".into());
        }
        Ok(0)
    }

    pub(crate) fn initialization_command(args: &[String]) -> crate::CliOutput {
        let usage = "expected with-initialization-lease --host-root ROOT --path PATH [--refusal-file FILE] -- PROGRAM [ARG...]";
        let failure = |exit_code, message: &str| crate::CliOutput {
            exit_code,
            stdout: String::new(),
            stderr: format!("{message}\n"),
        };
        let [host_key, root, path_key, path, rest @ ..] = args else {
            return failure(64, usage);
        };
        let (refusal_file, child) = match rest {
            [key, file, rest @ ..] if key == "--refusal-file" && !file.is_empty() => {
                (Some(file), rest)
            }
            _ => (None, rest),
        };
        let [separator, program, child_args @ ..] = child else {
            return failure(64, usage);
        };
        if host_key != "--host-root"
            || path_key != "--path"
            || separator != "--"
            || root.is_empty()
            || path.is_empty()
            || program.is_empty()
        {
            return failure(64, usage);
        }
        match run_initialization(Path::new(root), Path::new(path), program, child_args) {
            Ok(exit_code) => crate::CliOutput {
                exit_code,
                stdout: String::new(),
                stderr: String::new(),
            },
            Err(reason) => {
                let Some(file) = refusal_file else {
                    return failure(73, &reason);
                };
                // Only the lease owner can distinguish a refusal from a child that exits 73.
                // A new file inside the caller's private directory belongs to this invocation.
                use std::io::Write;
                match std::fs::File::create_new(file)
                    .and_then(|mut output| output.write_all(reason.as_bytes()))
                {
                    Ok(()) => crate::CliOutput {
                        exit_code: 73,
                        stdout: String::new(),
                        stderr: String::new(),
                    },
                    Err(error) => {
                        failure(73, &format!("{reason}\ncould not record refusal: {error}"))
                    }
                }
            }
        }
    }

    fn run_initialization(
        root: &Path,
        path: &Path,
        program: &str,
        args: &[String],
    ) -> Result<u8, String> {
        use std::os::unix::{fs::MetadataExt, process::ExitStatusExt};

        let (config, _) = crate::publication::committed_configuration(root)?;
        let policy = config
            .allocation
            .ok_or("host allocation locks are not declared")?;
        let common = crate::publication::git_common_dir(root, None)?;
        let checkout = crate::document::physical_path(path).map_err(|e| e.to_string())?;
        let lease = policy
            .initialization_lease(&common, &checkout)?
            .ok_or("checkout initialization is busy")?;
        let metadata = lease.capability()?.metadata().map_err(|e| e.to_string())?;
        if metadata.uid() != unsafe { libc::getuid() } || metadata.nlink() != 1 {
            return Err("invalid checkout initialization lock owner or link count".into());
        }
        // The historical allocator holds the lease in its waiting parent.
        let status = std::process::Command::new(program)
            .args(args)
            .status()
            .map_err(|e| format!("could not start initialization command {program}: {e}"))?;
        lease.stable()?;
        // Python's subprocess returncode is negative for a signal, then SystemExit
        // exposes its low byte to the calling .NET process.
        Ok(status.code().unwrap_or_else(|| -status.signal().unwrap()) as u8)
    }

    /// The existing allocator owns successful and deferred requests and emits their receipts.
    pub(crate) fn admission(args: &[String]) -> crate::CliOutput {
        let result = admission_result(args);
        match result {
            Ok(()) => crate::CliOutput {
                exit_code: 0,
                stdout: String::new(),
                stderr: String::new(),
            },
            Err((exit_code, message)) => crate::CliOutput {
                exit_code,
                stdout: String::new(),
                stderr: format!("{message}\n"),
            },
        }
    }

    fn admission_result(args: &[String]) -> Result<(), (u8, String)> {
        let [
            root_flag,
            root,
            kind_flag,
            kind,
            name_flag,
            name,
            path_flag,
            target,
            base_flag,
            base,
            selection_flag,
            selection,
            override_flag,
            override_value,
            threshold_flag,
            threshold,
            remedy_flag,
            remedy,
        ] = args
        else {
            return Err((64, "invalid allocation-admission options".into()));
        };
        if [
            root_flag,
            kind_flag,
            name_flag,
            path_flag,
            base_flag,
            selection_flag,
            override_flag,
            threshold_flag,
            remedy_flag,
        ]
        .map(String::as_str)
            != [
                "--host-root",
                "--kind",
                "--name",
                "--path",
                "--base",
                "--selection",
                "--allow-low-disk",
                "--minimum-available-percent",
                "--low-disk-remedy",
            ]
            || !matches!(selection.as_str(), "exact" | "any")
        {
            return Err((64, "invalid allocation-admission options".into()));
        }
        let percent = threshold
            .parse::<u8>()
            .ok()
            .filter(|n| *n <= 100)
            .ok_or_else(|| (64, "invalid minimum available percentage".to_string()))?;
        for (value, code, label) in [
            (kind, 64, "KIND"),
            (name, 65, "NAME"),
            (target, 66, "TARGET"),
            (base, 67, "BASE"),
        ] {
            if value.is_empty() {
                return Err((code, format!("WORKTREE_INIT_MISSING_{label}")));
            }
        }
        if !matches!(override_value.as_str(), "0" | "1") {
            return Err((64, "WORKTREE_INIT_INVALID_ALLOW_LOW_DISK".into()));
        }
        let root = Path::new(root)
            .canonicalize()
            .map_err(|e| (1, format!("HOST_CLEANUP_FAILED {e}")))?;
        let target = root.join(target);
        if !super::immediate_disk_check(override_value == "1", selection == "any", target.is_dir())
        {
            return Ok(());
        }
        for path in [&root, &target] {
            let result = disk_admission(path, percent, remedy);
            if result.is_err() {
                let _ = crate::host_cleanup::enqueue(&root);
                return result;
            }
        }
        Ok(())
    }

    /// Read-only backend check. The invoking allocator owns any maintenance notification.
    pub(crate) fn disk_check(args: &[String]) -> crate::CliOutput {
        match disk_reports(args) {
            Ok(stdout) => crate::CliOutput {
                exit_code: 0,
                stdout,
                stderr: String::new(),
            },
            Err((exit_code, message)) => crate::CliOutput {
                exit_code,
                stdout: String::new(),
                stderr: if exit_code == 78 {
                    String::new()
                } else {
                    format!("{message}\n")
                },
            },
        }
    }

    fn disk_reports(args: &[String]) -> Result<String, (u8, String)> {
        let usage = || (64, "invalid check-disk options".to_string());
        let [min, threshold, hint, remedy, flag, allow, paths @ ..] = args else {
            return Err(usage());
        };
        if min != "--minimum-available-percent"
            || hint != "--low-disk-remedy"
            || flag != "--allow-low-disk"
            || !matches!(allow.as_str(), "0" | "1")
            || paths.is_empty()
            || paths.len() % 2 != 0
        {
            return Err(usage());
        }
        let threshold = threshold
            .parse::<u8>()
            .ok()
            .filter(|n| *n <= 100)
            .ok_or_else(usage)?;
        let paths = match paths {
            [option, value, paths @ ..] if option == "--reuse-any" => {
                let [first, host, second, destination] = paths else {
                    return Err(usage());
                };
                if !matches!(value.as_str(), "0" | "1")
                    || first != "--path"
                    || host.is_empty()
                    || second != "--path"
                    || destination.is_empty()
                {
                    return Err(usage());
                }
                if super::defer_backend_disk(
                    allow == "1",
                    value == "1",
                    Path::new(destination).is_dir(),
                ) {
                    return Err((78, String::new()));
                }
                paths
            }
            _ => paths,
        };
        let mut reports = String::new();
        for pair in paths.chunks_exact(2) {
            if pair[0] != "--path" || pair[1].is_empty() {
                return Err(usage());
            }
            let path = std::path::absolute(&pair[1])
                .map_err(|e| (1, format!("HOST_CLEANUP_FAILED {e}")))?;
            let mut report =
                checked_sample(&path, Path::new(&pair[1]), threshold, remedy, allow == "1")?;
            report["event"] = json!("worktree_disk");
            reports.push_str(&report.to_string());
            reports.push('\n');
        }
        Ok(reports)
    }

    fn disk_admission(path: &Path, threshold: u8, remedy: &str) -> Result<(), (u8, String)> {
        checked_sample(path, path, threshold, remedy, false).map(|_| ())
    }

    fn checked_sample(
        path: &Path,
        label: &Path,
        threshold: u8,
        remedy: &str,
        allow: bool,
    ) -> Result<Value, (u8, String)> {
        let (refused, mut payload) = sample_disk(path, threshold, allow)?;
        payload["path"] = json!(label);
        if refused {
            return Err((
                73,
                format!(
                    "WORKTREE_LOW_DISK {payload}; need at least {threshold}% available space; {remedy}"
                ),
            ));
        }
        Ok(payload)
    }

    fn sample_disk(
        path: &Path,
        threshold: u8,
        override_low: bool,
    ) -> Result<(bool, Value), (u8, String)> {
        let parent = path.ancestors().find(|p| p.exists()).ok_or_else(|| {
            (
                1,
                format!(
                    "HOST_CLEANUP_FAILED no existing ancestor for {}",
                    path.display()
                ),
            )
        })?;
        let stat =
            rustix::fs::statvfs(parent).map_err(|e| (1, format!("HOST_CLEANUP_FAILED {e}")))?;
        let total = u64::from(stat.f_blocks);
        let free = u64::from(stat.f_bavail);
        if total == 0 || free > total || stat.f_frsize == 0 {
            return Err((
                1,
                format!(
                    "HOST_CLEANUP_FAILED invalid disk usage for {}",
                    parent.display()
                ),
            ));
        }
        let unit = u128::from(stat.f_frsize);
        let bytes = |blocks| {
            u64::try_from(u128::from(blocks) * unit)
                .map_err(|_| (1, "HOST_CLEANUP_FAILED disk size overflow".to_string()))
        };
        let total_bytes = bytes(total)?;
        let available_bytes = bytes(free)?;
        let (refused, overridden) = super::disk_decision(free, total, threshold, override_low);
        Ok((
            refused,
            json!({"path":path,"measured_path":parent,"total_bytes":total_bytes,
                        "available_bytes":available_bytes,"available_percent":100.0*(available_bytes as f64)/(total_bytes as f64),
                        "overridden":overridden}),
        ))
    }

    // verus-boundary 40c4f3c6540a1506dd8d113b3b4cb216652d988bbba4f28158446dc3215fe821 Supply the allocator report to allocation_reply and render the selected native JSON receipt, optional advisory and process diagnostic.
    pub(crate) fn contributor_allocation(args: &[String]) -> crate::CliOutput {
        // Exit 78 hands an unmodified selection to the host's existing allocator.
        use crate::verified_lifecycle::{AllocationReply, advisory_text, allocation_reply};
        let report = match run(args) {
            Ok(report) => report,
            Err(error) => {
                return crate::CliOutput {
                    exit_code: 2,
                    stdout: String::new(),
                    stderr: format!("E_WORKTREE: {error}\n"),
                };
            }
        };
        let reason = report["contributor_refusal"].as_str();
        match allocation_reply(
            reason,
            report["contributor_started"] == true,
            report["fresh_conflict"] == true,
            report["status"].as_str(),
            report["prepared"].is_object(),
        ) {
            AllocationReply::Refused(exit_code, reason) => {
                let mut stderr = format!("WORKTREE_FAILED {reason}\n");
                if let Ok(routes) = std::env::var("CHRONO_WORKTREE_REFUSAL_ROUTES") {
                    stderr = advisory_text(
                        stderr,
                        crate::contributor::refusal_advisory(args, &routes).map(|a| a.stderr),
                    );
                }
                crate::CliOutput {
                    exit_code,
                    stdout: disk_stdout(&report),
                    stderr,
                }
            }
            AllocationReply::Unavailable => crate::CliOutput {
                exit_code: 78,
                stdout: String::new(),
                stderr: String::new(),
            },
            AllocationReply::Prepared => {
                let receipt = json!({"event":"worktree_init","status":"succeeded","path":report["path"],
                    "branch":report["branch"],"base_revision":report["requested_base"],"removed_worktrees":[],
                    "validation":report["validation"],"preparation":report["prepared"],"maintenance":report["maintenance"]});
                crate::CliOutput {
                    exit_code: 0,
                    stdout: contributor_stdout(&report, &receipt),
                    stderr: String::new(),
                }
            }
            AllocationReply::Claimed => {
                let receipt = json!({"event":"worktree_init","status":"claimed","path":report["path"],
                    "branch":report["branch"],"base_revision":report["base_revision"],"removed_worktrees":[],
                    "previous_branch":report["previous_branch"],"previous_head":report["previous_head"],
                    "reuse_reason":report["reuse_reason"],"candidate_refusals":report["candidate_refusals"],
                    "maintenance":report["maintenance"],"preparation":report["prepared"]});
                crate::CliOutput {
                    exit_code: 0,
                    stdout: contributor_stdout(&report, &receipt),
                    stderr: String::new(),
                }
            }
            AllocationReply::Reused => {
                let receipt = json!({"event":"worktree_init","status":"reused","path":report["path"],
                    "branch":report["branch"],"base_revision":report["base_revision"],"removed_worktrees":[],
                    "candidate_refusals":report["candidate_refusals"],"maintenance":report["maintenance"]});
                crate::CliOutput {
                    exit_code: 0,
                    stdout: contributor_stdout(&report, &receipt),
                    stderr: String::new(),
                }
            }
            AllocationReply::Failed => crate::CliOutput {
                exit_code: 2,
                stdout: String::new(),
                stderr: if args.first().is_some_and(|mode| mode == "create-prepared") {
                    format!(
                        "WORKTREE_FAILED {} (report {})\n",
                        report["error"], report["report_path"]
                    )
                } else {
                    format!("WORKTREE_FAILED {report}\n")
                },
            },
        }
    }

    // verus-boundary 133bb3f74c18a1d95dceed78a70e110353d02942d023b9e02dab4aed081a470b Render the native JSON receipt after disk samples using contributor_line.
    fn contributor_stdout(report: &Value, receipt: &Value) -> String {
        crate::verified_lifecycle::contributor_line(disk_stdout(report), &receipt.to_string())
    }

    // verus-boundary 9909b8f60631e20e9a77daba407620220aa7958d899323ec506bb66e883f93ac Pass the JSON disk array and serializer to sample_lines.
    fn disk_stdout(report: &Value) -> String {
        let samples = report["disk"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        crate::verified_lifecycle::sample_lines(samples.len(), |i| samples[i].to_string())
    }

    pub(crate) fn run(args: &[String]) -> Result<Value, String> {
        let [
            mode,
            root_key,
            root,
            kind_key,
            kind,
            name_key,
            name,
            path_key,
            path,
            base_key,
            base,
            selection_key,
            selection,
            disk_key,
            override_disk,
            identity_options @ ..,
        ] = args
        else {
            return Err("expected allocate --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1".into());
        };
        let first_registered = mode == "resume-registered" && selection == "first-registered";
        if [
            root_key,
            kind_key,
            name_key,
            path_key,
            base_key,
            selection_key,
            disk_key,
        ]
        .map(String::as_str)
            != [
                "--host-root",
                "--kind",
                "--name",
                "--path",
                "--base",
                "--selection",
                "--allow-low-disk",
            ]
            || !(matches!(selection.as_str(), "any" | "exact") || first_registered)
            || !matches!(override_disk.as_str(), "0" | "1")
            || name.is_empty()
            || name.contains('/')
            || base.is_empty()
            || base.starts_with('-')
        {
            return Err("invalid allocation arguments".into());
        }
        let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
        let config_path = ".chrono-harness/worktree.json";
        let (config, bytes) = crate::configuration(&root, config_path)?;
        let mut policy = config
            .allocation
            .clone()
            .ok_or("host allocation policy is missing")?;
        let prepared_resume = mode == "resume-prepared";
        let resume = mode == "resume-registered" || prepared_resume;
        let fresh = mode == "create-prepared";
        let (identity_options, mut check) = if resume || fresh {
            let command_flag = if fresh || prepared_resume {
                "--preparation"
            } else {
                "--resume-check"
            };
            let split = identity_options
                .iter()
                .position(|s| s == command_flag)
                .ok_or("missing host preparation command")?;
            let (selectors, command) = identity_options.split_at(split);
            let [_, program, arguments @ ..] = command else {
                return Err("missing host preparation program".into());
            };
            if program.is_empty() {
                return Err("missing host preparation program".into());
            }
            (
                selectors,
                Some(Command {
                    program: program.clone(),
                    args: arguments.to_vec(),
                    timeout_seconds: if fresh || prepared_resume { 1800 } else { 120 },
                    on_resume: false,
                    when_file: None,
                }),
            )
        } else {
            (identity_options, None)
        };
        if !identity_options.is_empty() {
            use crate::verified_attention::agent_pending;
            if !agent_pending::accept_identity_options(!policy.attribution_identity_env.is_empty())
            {
                return Err("allocation identity specified in both policy and arguments".into());
            }
            for pair in identity_options.chunks(2) {
                let [flag, selector] = pair else {
                    return Err("missing allocation identity selector".into());
                };
                if flag != "--identity-env" || !agent_pending::valid_selector(selector.as_bytes()) {
                    return Err("invalid allocation identity selector".into());
                }
                policy.attribution_identity_env.push(selector.clone());
            }
        }
        if config.automatic_cleanup.is_some()
            || !policy.kinds.contains(kind)
            || kind.contains('/')
            || policy.namespace.is_empty()
            || policy.namespace.contains('/')
            || policy.stale_config_key.is_empty()
            || !policy
                .stale_config_key
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-')
            || policy.reuse_after_seconds >= policy.maximum_age_seconds
            || policy.minimum_available_percent > 100
        {
            return Err("invalid host allocation policy or branch kind".into());
        }
        for path in policy
            .pins
            .iter()
            .chain([&policy.maintenance_lock, &policy.initialization_locks])
        {
            relative_path(path)?;
        }
        let target = root.join(path);
        if resume && selection == "exact" && (!target.join(".git").is_file() || target.is_symlink())
        {
            return Ok(json!({"contributor_started":false}));
        }
        let parent = fs::canonicalize(target.parent().ok_or("missing destination parent")?)
            .map_err(|e| e.to_string())?;
        let target = parent.join(target.file_name().ok_or("missing destination name")?);
        let resume_check = if resume { check.take() } else { None };
        let req = Request {
            root: root.clone(),
            target,
            branch: format!("{}/{kind}/{name}", policy.namespace),
            base,
            requested_path: path,
            any: selection == "any" || first_registered,
            first_registered,
            allow_low_disk: override_disk == "1",
            resume_check,
            prepared_resume,
            fresh_prepare: check,
        };
        crate::start::with_report(
            &root,
            config_path,
            config,
            &bytes,
            "allocate",
            "created",
            |r, _, report| {
                let source = r.checkout_identity(&req.root)?;
                if source.top.canonicalize().map_err(|e| e.to_string())? != req.root
                    || r.blob(&req.root, &source.head, config_path)? != bytes
                {
                    return Err("allocation inputs differ from the invoking checkout".into());
                }
                let rows = r.inventory(&req.root)?;
                let main = PathBuf::from(
                    rows.first()
                        .and_then(|row| row.get("worktree"))
                        .ok_or("empty worktree inventory")?,
                );
                let result = allocate(r, &req, &policy, &main, &source.common, report);
                if req.resume_check.is_some() || req.fresh_prepare.is_some() {
                    if report["contributor_started"] == true {
                        report["maintenance"] = match crate::host_cleanup::enqueue(&main) {
                            Ok(installed) => {
                                json!({"status":"queued","service_installed":installed})
                            }
                            Err(reason) => json!({"status":"unavailable","reason":reason}),
                        };
                    }
                } else if let Some(command) = &policy.notification {
                    report["maintenance"] = match command.execute(r, &main, &main, &req.branch) {
                        Ok(()) => json!({"status":"queued"}),
                        Err(reason) => json!({"status":"unavailable","reason":reason}),
                    };
                }
                result
            },
        )
    }

    pub(crate) fn lock_path(common: &Path, relative: &str) -> Result<PathBuf, String> {
        let path = no_symlink_parents(common, relative)?;
        fs::create_dir_all(path.parent().ok_or("invalid lock parent")?)
            .map_err(|e| e.to_string())?;
        Ok(path)
    }

    fn lock(common: &Path, relative: &str) -> Result<Option<Lease>, String> {
        Lease::acquire(&lock_path(common, relative)?, None, true, true, None)
    }

    fn initialization_relative(directory: &str, path: &Path) -> String {
        format!("{}/{}.lock", directory, sha256(path.as_os_str().as_bytes()))
    }

    pub(crate) fn initialization_lock(
        common: &Path,
        directory: &str,
        path: &Path,
    ) -> Result<Option<Lease>, String> {
        private_lease(common, &initialization_relative(directory, path))
    }

    fn private_lease(common: &Path, relative: &str) -> Result<Option<Lease>, String> {
        use std::os::unix::fs::DirBuilderExt;
        let lock = no_symlink_parents(common, relative)?;
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(lock.parent().ok_or("invalid host lease parent")?)
            .map_err(|e| e.to_string())?;
        Lease::private_file(&lock)
    }

    impl Policy {
        pub(crate) fn wait_for_coordinator(&self, common: &Path) -> Result<Lease, String> {
            Lease::exclusive_blocking(&lock_path(common, &self.maintenance_lock)?)
        }

        pub(crate) fn coordinator_lease(&self, common: &Path) -> Result<Option<Lease>, String> {
            lock(common, &self.maintenance_lock)
        }
        pub(crate) fn initialization_lease(
            &self,
            common: &Path,
            path: &Path,
        ) -> Result<Option<Lease>, String> {
            initialization_lock(common, &self.initialization_locks, path)
        }
        pub(crate) fn checkout_leases(
            &self,
            common: &Path,
            path: &Path,
            wait_for_maintenance: bool,
        ) -> Result<(Lease, Lease), String> {
            let coordinator = if wait_for_maintenance {
                self.wait_for_coordinator(common)?
            } else {
                self.coordinator_lease(common)?
                    .ok_or("host maintenance is busy")?
            };
            let checkout = self
                .initialization_lease(common, path)?
                .ok_or("checkout initialization is busy")?;
            Ok((coordinator, checkout))
        }
        pub(crate) fn queue_directory(&self, common: &Path) -> Result<PathBuf, String> {
            let lock = no_symlink_parents(common, &self.maintenance_lock)?;
            let directory = lock.parent().ok_or("missing maintenance directory")?;
            if directory == common {
                return Err("host maintenance requires a dedicated state directory".into());
            }
            Ok(directory.to_owned())
        }
        fn attribute(
            &self,
            path: &Path,
            common: &Path,
            branch: &str,
            created: bool,
            report: &mut Value,
        ) {
            if self.attribution_identity_env.is_empty() {
                return;
            }
            let result = crate::verified_attention::agent_pending::record_allocation(
                path,
                common,
                branch,
                created,
                &self.attribution_identity_env,
            );
            report["attribution"] = match result {
                Ok(observation) => observation,
                Err(error) => json!({"recorded":false,"reason":error.to_string()}),
            };
        }

        pub(crate) fn stale_key(&self, branch: &str) -> Result<String, String> {
            if self.stale_config_key.is_empty()
                || !self
                    .stale_config_key
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-')
            {
                return Err("invalid host stale marker setting".into());
            }
            Ok(format!("branch.{branch}.{}", self.stale_config_key))
        }
    }

    fn resolve_base<'a>(
        r: &mut Runner,
        main: &Path,
        requested: &'a str,
        observe_only: bool,
    ) -> Result<(String, String, Option<&'a str>), String> {
        let mut fetched_branch = None;
        // A named remote may be configured before its first fetch.
        if let Some((remote, branch)) = requested.split_once('/') {
            if r.text(main, &["remote"])?
                .lines()
                .any(|name| name == remote)
            {
                let remote_ref = format!("refs/heads/{branch}");
                r.git(main, &["check-ref-format", &remote_ref])?;
                if observe_only {
                    let advertised = r.text(
                        main,
                        &[
                            "ls-remote",
                            "--refs",
                            "--exit-code",
                            "--",
                            remote,
                            &remote_ref,
                        ],
                    )?;
                    let tracking = format!("refs/remotes/{remote}/{branch}");
                    if advertised.trim() != format!("{}\t{}", r.oid(main, &tracking)?, remote_ref) {
                        return Err("remote base requires refresh".into());
                    }
                } else {
                    let mapping = format!("+{remote_ref}:refs/remotes/{remote}/{branch}");
                    r.git(
                        main,
                        &[
                            "fetch",
                            "--no-tags",
                            "--no-write-fetch-head",
                            "--",
                            remote,
                            &mapping,
                        ],
                    )?;
                }
                if remote == r.config.remote {
                    fetched_branch = Some(branch);
                }
            }
        }
        let reference = r
            .text(
                main,
                &[
                    "rev-parse",
                    "--symbolic-full-name",
                    "--verify",
                    "--end-of-options",
                    requested,
                ],
            )?
            .trim()
            .to_owned();
        let base = r.oid(main, &format!("{requested}^{{commit}}"))?;
        Ok((base, reference, fetched_branch))
    }

    // A selected host may supply its recovery instruction for a Git preflight refusal.
    // Recheck an unresolved base using Git's actual fetch and revision diagnostics.
    fn contributor_base<'a>(
        r: &mut Runner,
        req: &Request<'a>,
        policy: &Policy,
        report: &mut Value,
        recovery: &str,
    ) -> Result<(String, String, Option<&'a str>), String> {
        let mut command = |r: &mut Runner, argv: &[&str]| -> Result<String, String> {
            let result = r.command(&req.root, argv)?;
            if !result.owned_work_joined || !result.stderr_complete || !result.stdout_complete {
                return Err("incomplete Git observation during base preflight".into());
            }
            if result.exit_code == 0 {
                return Ok(result.stdout.trim().to_owned());
            }
            let reason = result.stderr.trim();
            let failure = json!({
                "event":"worktree_init", "status":"failed", "stage":"preflight",
                "branch":req.branch, "path":req.target, "target":req.target,
                "base_revision":req.base, "removed_worktrees":[], "reason":reason,
                "cleanup_error":null, "recovery_result":null, "recovery_action":recovery,
                "retained_material":{"branch":req.branch, "path":req.target}
            });
            let requested = req.root.join(req.requested_path);
            record_disk_for_target(
                req,
                policy,
                report,
                &requested,
                Path::new(req.requested_path),
            )?;
            report["contributor_refusal"] = json!(failure.to_string());
            // No allocation was started. The caller still receives its pending advisory.
            Err(reason.to_owned())
        };
        let mut fetched = None;
        if let Some((remote, branch)) = req.base.split_once('/') {
            if command(r, &["remote"])?.lines().any(|name| name == remote) {
                command(
                    r,
                    &["fetch", "--prune", "--no-write-fetch-head", "--", remote],
                )?;
                if remote == r.config.remote {
                    fetched = Some(branch);
                }
            }
        }
        let oid = command(
            r,
            &[
                "rev-parse",
                "--verify",
                "--end-of-options",
                &format!("{}^{{commit}}", req.base),
            ],
        )?;
        crate::facts::full_oid(&oid)?;
        let reference = command(
            r,
            &[
                "rev-parse",
                "--symbolic-full-name",
                "--verify",
                "--end-of-options",
                req.base,
            ],
        )?;
        Ok((oid, reference, fetched))
    }

    fn allocate(
        r: &mut Runner,
        req: &Request,
        policy: &Policy,
        main: &Path,
        common: &Path,
        report: &mut Value,
    ) -> Result<(), String> {
        let branch_ref = format!("refs/heads/{}", req.branch);
        r.git(main, &["check-ref-format", &branch_ref])?;
        // Existing allocation resolves its base before examining candidates. Exact resume first
        // establishes eligibility so falling through does not fetch or otherwise advance a ref.
        let early_base = if req.resume_check.is_none() && req.fresh_prepare.is_none() {
            Some(resolve_base(r, &req.root, req.base, false)?)
        } else {
            None
        };
        let source_common = common.canonicalize().map_err(|e| e.to_string())?;
        let maintenance = lock(&source_common, &policy.maintenance_lock)?;
        let initialization = policy.initialization_lease(&source_common, &req.target)?;
        let rows = r.inventory(main)?;
        let matches_requested = |row: &&Row| row.get("branch") == Some(&branch_ref);
        let selected_registration = if req.resume_check.is_some() {
            let exact = rows.iter().skip(1).any(|row| {
                Path::new(&row["worktree"]) == req.target && row.get("branch") == Some(&branch_ref)
            });
            let count = rows.iter().skip(1).filter(matches_requested).count();
            let eligible = super::resume_selection(req.any, exact, count, req.first_registered);
            if !eligible || maintenance.is_none() {
                return Ok(());
            }
            eligible
        } else {
            false
        };
        // Reserve this exact request before Git can create a directory, a ref or a checkout.
        // A retained reservation routes a retry back here, even when the first checkout was partial.
        let reservation = no_symlink_parents(
            &source_common,
            &initialization_relative(&policy.initialization_locks, &req.target),
        )?
        .with_extension("fresh");
        let recovering = match fs::symlink_metadata(&reservation) {
            Ok(meta) if meta.is_file() => true,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
            _ => {
                report["fresh_conflict"] = json!(true);
                return Err("invalid outstanding fresh allocation reservation".into());
            }
        };
        let matching_branches = rows.iter().filter(matches_requested).count();
        let fresh_selected = super::fresh_selection(!req.any, matching_branches, recovering);
        let preparing = req.fresh_prepare.is_some() && !recovering;
        let new_pool = req.any && preparing;
        let named_peer = !req.any
            && preparing
            && rows.iter().skip(1).any(|row| {
                Path::new(&row["worktree"]) == req.target
                    && row
                        .get("branch")
                        .is_some_and(|branch| branch != &branch_ref)
            });
        let Some(initialization) = initialization else {
            if req.fresh_prepare.is_some() && fresh_selected {
                report["fresh_conflict"] = json!(true);
            }
            return Err("destination initialization is busy".into());
        };
        if recovering {
            if req.fresh_prepare.is_none() || maintenance.is_none() {
                report["fresh_conflict"] = json!(true);
                return Err("retry the reserved host preparation for this destination".into());
            }
            report["contributor_started"] = json!(true);
        }
        let mut unregistered = false;
        let vacant_fresh = if req.fresh_prepare.is_some() {
            let registered = rows
                .iter()
                .any(|row| Path::new(&row["worktree"]) == req.target);
            let exists = match fs::symlink_metadata(&req.target) {
                Ok(_) => true,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
                Err(e) => return Err(e.to_string()),
            };
            unregistered = super::unregistered_destination(!req.any, preparing, registered, exists);
            let vacant = !exists && !registered && matching_branches == 0;
            if !super::prepared_destination(
                fresh_selected,
                maintenance.is_some(),
                vacant
                    || unregistered
                    || named_peer
                    || (new_pool
                        && matching_branches == 0
                        && rows
                            .iter()
                            .skip(1)
                            .any(|row| Path::new(&row["worktree"]) == req.target)),
                recovering,
            ) {
                return Ok(());
            }
            vacant
        } else {
            false
        };
        let (base, base_ref, fetched_branch) = match early_base {
            Some(resolved) => resolved,
            None => match resolve_base(r, &req.root, req.base, true) {
                Ok(resolved) => resolved,
                Err(error) => {
                    if !super::contributor_base_preflight(
                        selected_registration,
                        req.prepared_resume,
                        vacant_fresh,
                        recovering,
                    ) {
                        return Err(error);
                    }
                    let Ok(recovery) = std::env::var("CHRONO_WORKTREE_BASE_RECOVERY") else {
                        return Err(error);
                    };
                    contributor_base(r, req, policy, report, &recovery)?
                }
            },
        };
        let reservation_identity = format!("{}\n{}\n", branch_ref, base);
        let reserved = if recovering {
            Some(
                pool_claim::read(&reservation, &branch_ref, &base)?
                    .ok_or("outstanding allocation reservation disappeared")?,
            )
        } else {
            None
        };
        let mut claim = match reserved {
            Some(Reservation::Claimed(record)) if req.any || record.path == req.target => {
                Some(record)
            }
            Some(Reservation::Claimed(_)) => return Err("retry the original pool selection".into()),
            _ => None,
        };
        if unregistered {
            // Read the current leaf under the coordinator and destination leases. A link must
            // never be opened as a contributor checkout, even when its target is a directory.
            let meta = fs::symlink_metadata(&req.target).map_err(|e| e.to_string())?;
            let reason = if meta.is_dir() {
                "repository_identity"
            } else {
                "missing_or_linked_tree"
            };
            return refuse_contributor(req, policy, report, reason.into());
        }
        if rows.iter().any(|row| {
            let other = Path::new(&row["worktree"]);
            (req.target.starts_with(other) && (req.target != other || other == main))
                || (other != req.target && other.starts_with(&req.target))
        }) {
            return Err("destination overlaps a registered worktree".into());
        }
        let expected = policy
            .pins
            .iter()
            .map(|pin| r.blob(main, &base, pin).map(|bytes| (pin.clone(), bytes)))
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        let occupied = match fs::symlink_metadata(&req.target) {
            Ok(m) => {
                if m.is_symlink() {
                    return Err("destination is a symbolic link".into());
                }
                true
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => return Err(e.to_string()),
        };
        if occupied
            && !rows
                .iter()
                .any(|row| Path::new(&row["worktree"]) == req.target)
        {
            return Err("occupied destination is not a registered checkout".into());
        }
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_secs();
        let mut selected = None;
        let mut expired = std::collections::BTreeSet::new();
        let mut requested_refusal = None;
        let mut refusals = vec![];
        if maintenance.is_some() {
            // Contributor pool receipts include expired peers even when the requested
            // branch is found. A busy or inconsistent inventory belongs to the fallback.
            if req.any && (req.resume_check.is_some() || new_pool) {
                for row in rows.iter().skip(1).filter(|row| !matches_requested(row)) {
                    let path = Path::new(&row["worktree"]);
                    let _peer = if path == req.target {
                        None
                    } else {
                        let Some(lease) = policy.initialization_lease(&source_common, path)? else {
                            return Ok(());
                        };
                        Some(lease)
                    };
                    let identity = r.checkout_identity(path)?;
                    if identity.top != path
                        || identity.common.canonicalize().map_err(|e| e.to_string())?
                            != source_common
                        || row.get("HEAD") != Some(&identity.head)
                        || row.contains_key("prunable")
                    {
                        return Ok(());
                    }
                    let timestamp = head_timestamp(r, path)?;
                    if now.saturating_sub(timestamp) > policy.maximum_age_seconds {
                        expired.insert(path);
                        refusals.push(json!({"path":path,"reason":format!("expired_maintenance_pending:{}", path.display())}));
                    }
                }
            }
            // An existing checkout of this branch takes precedence over reassignment.
            let search_pool = req.any && (req.fresh_prepare.is_none() || new_pool);
            let mut candidates = rows
                .iter()
                .skip(1)
                .filter(|row| {
                    let path = Path::new(&row["worktree"]);
                    !expired.contains(path)
                        && super::candidate_path(
                            search_pool,
                            path == req.target,
                            claim.as_ref().map(|record| path == record.path),
                        )
                })
                .filter(|row| req.resume_check.is_none() || matches_requested(row))
                .collect::<Vec<_>>();
            candidates.sort_by_key(|row| row.get("branch") != Some(&branch_ref));
            for row in candidates {
                let path = Path::new(&row["worktree"]);
                let candidate_lock = if path != req.target {
                    match policy.initialization_lease(&source_common, path)? {
                        Some(lease) => Some(lease),
                        None => {
                            if recovering {
                                return Err("reserved checkout initialization is busy".into());
                            }
                            if req.resume_check.is_some() || new_pool {
                                return Ok(());
                            }
                            refusals
                                .push(json!({"path":path,"reason":"active initialization lease"}));
                            continue;
                        }
                    }
                } else {
                    None
                };
                match inspect(
                    r,
                    main,
                    &source_common,
                    row,
                    &branch_ref,
                    &base,
                    &expected,
                    policy,
                    now,
                    preparing,
                    claim.as_ref(),
                    selected_registration,
                ) {
                    Ok(Inspection::IncompatibleBase) => {
                        return refuse_contributor(req, policy, report, "incompatible_base".into());
                    }
                    Ok(Inspection::Eligible(identity, same, marked)) => {
                        if preparing && !same {
                            let reason = if marked {
                                "stale"
                            } else {
                                "head_older_than_4h"
                            };
                            claim = Some(Claim::capture(
                                &branch_ref,
                                &base,
                                path,
                                &identity.metadata,
                                &identity.branch,
                                &identity.head,
                                reason,
                                &refusals,
                            )?);
                        }
                        selected = Some((path.to_owned(), identity, same, candidate_lock));
                        break;
                    }
                    Err(reason)
                        if named_peer
                            && (reason == "head_recent"
                                || reason
                                    == format!("reuse_requires_clean_tree:{}", path.display())) =>
                    {
                        let existing_branch = reason != "head_recent"
                            && r.command(main, &["show-ref", "--verify", "--quiet", &branch_ref])?
                                .exit_code
                                == 0;
                        let refused = if existing_branch {
                            format!(
                                "allocation_failed:{}:branch_already_exists:{}",
                                path.display(),
                                req.branch
                            )
                        } else {
                            reason
                        };
                        return refuse_contributor(req, policy, report, refused);
                    }
                    Err(reason) if !search_pool || row.get("branch") == Some(&branch_ref) => {
                        return Err(reason);
                    }
                    Err(reason) => {
                        if path == req.target {
                            requested_refusal = Some(reason.clone());
                        }
                        let mut refusal = json!({"path":path,"reason":reason});
                        if new_pool {
                            refusal["branch"] =
                                json!(row.get("branch").map(String::as_str).unwrap_or("HEAD"));
                        }
                        refusals.push(refusal);
                    }
                }
            }
        }
        if let Some(check) = &req.resume_check {
            let Some((path, identity, true, _)) = selected.as_ref() else {
                return Ok(());
            };
            let pending = identity.metadata.join("chrono-worktree-allocation-pending");
            let metadata = fs::symlink_metadata(&pending);
            let ours = req.prepared_resume
                && metadata.as_ref().is_ok_and(|m| m.is_file())
                && fs::read(&pending).map_err(|e| e.to_string())?
                    == format!(
                        "resume-prepared\n{}\n{}\n{}\n",
                        identity.branch, identity.head, base
                    )
                    .as_bytes();
            let occupied = !matches!(metadata,Err(e) if e.kind()==std::io::ErrorKind::NotFound);
            if !super::registered_resume(
                selected_registration,
                maintenance.is_some(),
                identity.branch == branch_ref,
                occupied && !ours,
            ) {
                return Ok(());
            }
            if ours {
                report["contributor_started"] = json!(true);
            }
            if req.prepared_resume {
                let reference = if base_ref.is_empty() {
                    &base
                } else {
                    &base_ref
                };
                match check.preparation(r, main, path, "check", &base, reference)? {
                    Some(fields) => report["validation"] = fields,
                    None if !ours => return Ok(()),
                    None => return Err("host declined its unfinished resume preparation".into()),
                }
                if !ours {
                    use std::io::Write;
                    let mut marker = fs::File::create_new(&pending).map_err(|e| e.to_string())?;
                    report["contributor_started"] = json!(true);
                    writeln!(
                        marker,
                        "resume-prepared\n{}\n{}\n{}",
                        identity.branch, identity.head, base
                    )
                    .and_then(|()| marker.sync_all())
                    .map_err(|e| e.to_string())?;
                }
            } else if check.execute(r, path, main, &req.branch).is_err() {
                return Ok(());
            }
            report["contributor_started"] = json!(true);
        }
        if let Some(command) = &req.fresh_prepare {
            if !recovering {
                let branch = r.command(main, &["show-ref", "--verify", "--quiet", &branch_ref])?;
                if branch.exit_code == 0 && named_peer {
                    let reason = format!(
                        "allocation_failed:{}:branch_already_exists:{}",
                        req.target.display(),
                        req.branch
                    );
                    return refuse_contributor(req, policy, report, reason);
                }
                if branch.exit_code != 1 {
                    return Ok(());
                }
            }
            if claim.is_some() && selected.is_none() {
                return Err("reserved pool checkout is not registered".into());
            }
            if !recovering && selected.is_none() && (occupied || requested_refusal.is_some()) {
                return Ok(());
            }
            if recovering
                && claim.is_none()
                && selected
                    .as_ref()
                    .is_some_and(|(_, id, same, _)| !same || id.head != base)
            {
                return Err("reserved checkout branch or HEAD changed".into());
            }
            let reference = if base_ref.is_empty() {
                &base
            } else {
                &base_ref
            };
            let destination = selected
                .as_ref()
                .map(|(p, _, _, _)| p.as_path())
                .unwrap_or(&req.target);
            match command.preparation(r, main, destination, "check", &base, reference)? {
                Some(fields) => report["validation"] = fields,
                None if !recovering => return Ok(()),
                None => return Err("host declined a reserved preparation".into()),
            }
            report["requested_base"] = json!(req.base);
            if !recovering {
                use std::io::Write;
                if let Some(record) = &claim {
                    pool_claim::create(&reservation, record)?;
                    report["contributor_started"] = json!(true);
                } else {
                    let mut marker =
                        fs::File::create_new(&reservation).map_err(|e| e.to_string())?;
                    report["contributor_started"] = json!(true);
                    marker
                        .write_all(reservation_identity.as_bytes())
                        .and_then(|_| marker.sync_all())
                        .map_err(|e| e.to_string())?;
                }
            }
        }
        if report["contributor_started"] == true {
            record_disk(req, policy, report)?;
        }
        report["event"] = json!("worktree_init");
        report["base_revision"] = json!(base);
        report["branch"] = json!(req.branch);
        report["removed_worktrees"] = json!([]);
        report["candidate_refusals"] = json!(refusals);
        let (path, outcome, held) = match selected {
            Some((path, identity, true, held)) => {
                report["previous_head"] = json!(identity.head);
                (path, "reused", held)
            }
            Some((path, identity, false, held)) => {
                let current = r.checkout_identity(&path)?;
                let stable_attachment = current.head == identity.head
                    && current.branch == identity.branch
                    && current.metadata == identity.metadata
                    && current.common == identity.common
                    && current.top == identity.top;
                if let Some(record) = &claim {
                    record.attachment(
                        &current.top,
                        &current.metadata,
                        &current.branch,
                        &current.head,
                    )?;
                }
                let path_lease = held.as_ref().unwrap_or(&initialization);
                let clean = r
                    .git(
                        &path,
                        &["status", "--porcelain=v1", "--untracked-files=normal"],
                    )?
                    .is_empty();
                let coordinator = maintenance
                    .as_ref()
                    .is_some_and(|lease| lease.stable().is_ok());
                if !super::allocation_can_switch(
                    coordinator,
                    path_lease.stable().is_ok(),
                    stable_attachment,
                    clean,
                ) {
                    return Err("allocation lost its lease, identity or clean checkout".into());
                }
                r.git(
                    &path,
                    &[
                        "switch",
                        "--no-overwrite-ignore",
                        "--no-track",
                        "-c",
                        &req.branch,
                        &base,
                    ],
                )?;
                report["previous_head"] = json!(identity.head);
                policy.attribute(&path, &source_common, &branch_ref, false, report);
                report["previous_branch"] =
                    json!(identity.branch.trim_start_matches("refs/heads/"));
                (path, "claimed", held)
            }
            None => {
                if let Some(reason) = requested_refusal {
                    return Err(reason);
                }
                if occupied {
                    return Err("occupied destination cannot be claimed".into());
                }
                if maintenance.is_none() {
                    report["maintenance_busy"] = json!(true);
                }
                if !req.allow_low_disk {
                    for path in [main, req.target.parent().ok_or("invalid destination")?] {
                        let stat = rustix::fs::statvfs(path).map_err(|e| e.to_string())?;
                        if stat.f_blocks == 0
                            || u128::from(stat.f_bavail) * 100
                                < u128::from(stat.f_blocks)
                                    * u128::from(policy.minimum_available_percent)
                        {
                            return Err(
                                "insufficient available disk space for a new worktree".into()
                            );
                        }
                    }
                }
                let target = req.target.to_str().ok_or("destination is not UTF-8")?;
                let existing =
                    r.command(main, &["show-ref", "--verify", "--quiet", &branch_ref])?;
                if existing.exit_code != 1 {
                    return Err(if existing.exit_code == 0 {
                        format!("branch already exists: {}", req.branch)
                    } else {
                        existing.stderr
                    });
                }
                fs::create_dir(&req.target).map_err(|e| e.to_string())?;
                // Git selects the configured branch tracking mode from the symbolic base.
                let start = if base_ref.is_empty() {
                    &base
                } else {
                    &base_ref
                };
                let mut add = vec!["worktree", "add"];
                let native_attribution = !policy.attribution_identity_env.is_empty();
                if native_attribution {
                    add.push("--no-checkout");
                }
                add.extend(["-b", &req.branch, "--", target, start]);
                r.git(main, &add)?;
                let identity = r.checkout_identity(&req.target)?;
                if identity.head != base || identity.branch != branch_ref {
                    return Err(
                        "created checkout differs from the selected base; preserve for recovery"
                            .into(),
                    );
                }
                if native_attribution {
                    if identity.common.canonicalize().map_err(|e| e.to_string())? != source_common
                        || identity.top.canonicalize().map_err(|e| e.to_string())? != req.target
                    {
                        return Err("newly registered checkout identity differs".into());
                    }
                    policy.attribute(&req.target, &source_common, &branch_ref, true, report);
                    r.git(
                        &req.target,
                        &["reset", "--hard", "--no-recurse-submodules", "HEAD"],
                    )?;
                    r.git(
                        &req.target,
                        &[
                            "hook",
                            "run",
                            "--ignore-missing",
                            "post-checkout",
                            "--",
                            &"0".repeat(identity.head.len()),
                            &identity.head,
                            "1",
                        ],
                    )?;
                }
                (req.target.clone(), "succeeded", None)
            }
        };
        report["path"] = json!(path);
        let current = r.checkout_identity(&path)?;
        if current.branch != branch_ref
            || fs::canonicalize(&current.common).map_err(|e| e.to_string())? != source_common
            || current.top.canonicalize().map_err(|e| e.to_string())? != path
        {
            return Err("allocated worktree identity differs".into());
        }
        if let Some(record) = &claim {
            record.attachment(
                &current.top,
                &current.metadata,
                &current.branch,
                &current.head,
            )?;
            report["previous_branch"] =
                json!(record.previous_branch.trim_start_matches("refs/heads/"));
            report["previous_head"] = json!(record.previous_head);
            report["reuse_reason"] = json!(record.reuse_reason);
            report["candidate_refusals"] = json!(record.refusals);
        }
        check_pins(&path, &expected)?;
        // Persist pending initialization on the physical Git attachment. A failed
        // restore can then be completed by a repeated request for this same lane.
        let pending = current.metadata.join("chrono-worktree-allocation-pending");
        let identity = if req.prepared_resume {
            format!(
                "resume-prepared\n{}\n{}\n{}\n",
                current.branch, current.head, base
            )
        } else {
            format!("{}\n{}\n", current.branch, current.head)
        };
        if outcome != "reused" {
            use std::io::Write;
            let mut marker = fs::File::create_new(&pending).map_err(|e| e.to_string())?;
            marker
                .write_all(identity.as_bytes())
                .and_then(|()| marker.sync_all())
                .map_err(|e| e.to_string())?;
        }
        let retry = match fs::symlink_metadata(&pending) {
            Ok(meta) => {
                if !meta.is_file()
                    || fs::read(&pending).map_err(|e| e.to_string())? != identity.as_bytes()
                {
                    return Err("incomplete initialization belongs to a different HEAD".into());
                }
                true
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => return Err(e.to_string()),
        };
        let preparation = if req.prepared_resume {
            req.resume_check.as_ref()
        } else {
            req.fresh_prepare.as_ref()
        };
        if let Some(command) = preparation {
            let reference = if base_ref.is_empty() {
                &base
            } else {
                &base_ref
            };
            let prepared = command
                .preparation(r, main, &path, "prepare", &base, reference)?
                .ok_or("host declined an active preparation")?;
            check_pins(&path, &expected)?;
            report["prepared"] = prepared;
        } else {
            for cmd in &policy.preparation {
                if retry || cmd.on_resume {
                    cmd.execute(r, &path, main, &req.branch)?;
                }
            }
        }
        if retry {
            fs::remove_file(pending).map_err(|e| e.to_string())?;
        }
        if let Some(lease) = &held {
            lease.stable()?;
        }
        let key = format!("branch.{}.{}", req.branch, policy.stale_config_key);
        if config_value(r, main, &key)?.as_deref() == Some(&current.head) {
            r.git(main, &["config", "--local", "--unset-all", &key])?;
        }
        if outcome == "reused" {
            policy.attribute(&path, &source_common, &branch_ref, false, report);
        }
        if req.fresh_prepare.is_some() {
            let end = r.checkout_identity(&path)?;
            if end.branch != branch_ref
                || end.head != base
                || end.metadata != current.metadata
                || end.common != current.common
                || end.top != current.top
            {
                return Err("prepared checkout identity changed".into());
            }
            maintenance
                .as_ref()
                .ok_or("missing coordinator lease")?
                .stable()?;
            initialization.stable()?;
            if let Some(record) = &claim {
                record.attachment(&end.top, &end.metadata, &end.branch, &end.head)?;
            }
            fs::remove_file(reservation).map_err(|e| e.to_string())?;
            report["allocation"] = json!(if claim.is_some() {
                "claimed"
            } else {
                "succeeded"
            });
        } else {
            report["allocation"] = json!(outcome);
        }
        if req.resume_check.is_none() && req.fresh_prepare.is_none() {
            report["default_branch_sync"] = r.sync_default_branch(main, fetched_branch, &base);
        }
        Ok(())
    }

    // verus-boundary ed66b79f35c9f5251fd6d4f6bcc4f71ac1ce108485870853daa07bfd3595abd1 Forward the ordinary target as both measured and displayed path to record_disk_for_target.
    fn record_disk(req: &Request, policy: &Policy, report: &mut Value) -> Result<(), String> {
        record_disk_for_target(req, policy, report, &req.target, &req.target)
    }

    // verus-boundary 56d51003ed98154a0fac033bd65b73f342956fda6deae35c864258e64ea5de91 Supply root and target disk observations to disk_events and store the completed JSON pair.
    fn record_disk_for_target(
        req: &Request,
        policy: &Policy,
        report: &mut Value,
        target: &Path,
        displayed: &Path,
    ) -> Result<(), String> {
        let events = crate::verified_lifecycle::disk_events(req.allow_low_disk, |second| {
            let (path, label) = if second {
                (target, displayed)
            } else {
                (req.root.as_path(), req.root.as_path())
            };
            let (_, mut sample) = sample_disk(path, policy.minimum_available_percent as u8, true)
                .map_err(|(_, message)| message)?;
            sample["event"] = json!("worktree_disk");
            sample["path"] = json!(label);
            Ok(sample)
        })?;
        if let Some(events) = events {
            report["disk"] = json!(events);
        }
        Ok(())
    }

    // verus-boundary 508c6671438de2acd7de7d62de9048ede0696b478bde534fb560f5a1b3969de1 Supply the requested path and disk result to contributor_refusal and publish the native report field.
    fn refuse_contributor(
        req: &Request,
        policy: &Policy,
        report: &mut Value,
        reason: String,
    ) -> Result<(), String> {
        report["contributor_started"] = json!(true);
        let requested = req.root.join(req.requested_path);
        let recorded = record_disk_for_target(
            req,
            policy,
            report,
            &requested,
            Path::new(req.requested_path),
        );
        crate::verified_lifecycle::contributor_refusal(recorded, reason, |r| {
            report["contributor_refusal"] = json!(r)
        })
    }

    pub(crate) fn config_value(
        r: &mut Runner,
        root: &Path,
        key: &str,
    ) -> Result<Option<String>, String> {
        let cmd = r.command(root, &["config", "--local", "--get", key])?;
        match cmd.exit_code {
            0 => Ok(Some(cmd.stdout.trim().into())),
            1 => Ok(None),
            _ => Err(cmd.stderr),
        }
    }

    fn check_pins(path: &Path, expected: &BTreeMap<String, Vec<u8>>) -> Result<(), String> {
        for (name, bytes) in expected {
            let file = no_symlink_parents(path, name)?;
            if fs::read(file).map_err(|e| e.to_string())? != *bytes {
                return Err(format!("incompatible pin {name}"));
            }
        }
        Ok(())
    }

    fn head_timestamp(r: &mut Runner, path: &Path) -> Result<u64, String> {
        r.text(path, &["show", "-s", "--format=%ct", "HEAD"])?
            .trim()
            .parse::<u64>()
            .map_err(|e| e.to_string())
    }

    enum Inspection {
        Eligible(CheckoutIdentity, bool, bool),
        IncompatibleBase,
    }

    fn inspect(
        r: &mut Runner,
        main: &Path,
        common: &Path,
        row: &Row,
        branch_ref: &str,
        base: &str,
        pins: &BTreeMap<String, Vec<u8>>,
        policy: &Policy,
        now: u64,
        new_pool: bool,
        reserved: Option<&Claim>,
        selected_registration: bool,
    ) -> Result<Inspection, String> {
        let path = Path::new(&row["worktree"]);
        let branch = row
            .get("branch")
            .and_then(|b| b.strip_prefix("refs/heads/"))
            .ok_or(if new_pool {
                "detached_head"
            } else {
                "detached candidate"
            })?;
        if row.contains_key("locked")
            || row.contains_key("prunable")
            || path.canonicalize().map_err(|e| e.to_string())? != path
        {
            return Err("locked, prunable or linked candidate".into());
        }
        let id = r.checkout_identity(path)?;
        if id.common.canonicalize().map_err(|e| e.to_string())? != common
            || id.top.canonicalize().map_err(|e| e.to_string())? != path
            || Some(&id.head) != row.get("HEAD")
            || Some(&id.branch) != row.get("branch")
        {
            return Err("registered worktree identity differs".into());
        }
        for name in [
            "MERGE_HEAD",
            "CHERRY_PICK_HEAD",
            "REVERT_HEAD",
            "rebase-merge",
            "rebase-apply",
            "BISECT_START",
            "sequencer",
            "index.lock",
        ] {
            if id
                .metadata
                .join(name)
                .try_exists()
                .map_err(|e| e.to_string())?
            {
                return Err("worktree has an active Git operation".into());
            }
        }
        let same = id.branch == branch_ref;
        if let Some(claim) = reserved {
            if claim.attachment(path, &id.metadata, &id.branch, &id.head)?
                == pool_claim::Attachment::Target
            {
                check_pins(path, pins)?;
                return Ok(Inspection::Eligible(id, true, false));
            }
        }
        let timestamp = head_timestamp(r, path)?;
        if !same
            && id
                .metadata
                .join("chrono-worktree-allocation-pending")
                .try_exists()
                .map_err(|e| e.to_string())?
        {
            return Err("previous lane initialization is incomplete".into());
        }
        let stale = config_value(
            r,
            main,
            &format!("branch.{branch}.{}", policy.stale_config_key),
        )?
        .as_deref()
            == Some(&id.head);
        let age = now.saturating_sub(timestamp);
        if !super::allocatable_head(
            same,
            stale,
            age,
            policy.reuse_after_seconds,
            policy.maximum_age_seconds,
        ) {
            return Err(if new_pool && age <= policy.reuse_after_seconds {
                "head_recent".into()
            } else {
                "HEAD is outside its permitted reuse window".into()
            });
        }
        check_pins(path, pins).map_err(|reason| {
            if new_pool {
                if let Some(pin) = reason.strip_prefix("incompatible pin ") {
                    return format!("incompatible_pin:{pin}");
                }
            }
            reason
        })?;
        if same {
            let ancestry = r.command(path, &["merge-base", "--is-ancestor", base, "HEAD"])?;
            if super::incompatible_resume(selected_registration, ancestry.exit_code) {
                return Ok(Inspection::IncompatibleBase);
            }
            match ancestry.exit_code {
                0 => {}
                1 => return Err("existing lane has an incompatible base".into()),
                _ => {
                    return Err(format!(
                        "cannot determine registered checkout ancestry: {}",
                        ancestry.stderr
                    ));
                }
            }
        } else if !r
            .git(
                path,
                &["status", "--porcelain=v1", "--untracked-files=normal"],
            )?
            .is_empty()
        {
            return Err(if new_pool {
                format!("reuse_requires_clean_tree:{}", path.display())
            } else {
                "reassignment requires a clean checkout".into()
            });
        }
        Ok(Inspection::Eligible(id, same, stale))
    }

    impl Command {
        fn preparation(
            &self,
            r: &Runner,
            main: &Path,
            path: &Path,
            phase: &str,
            base: &str,
            reference: &str,
        ) -> Result<Option<Value>, String> {
            let mut args = self.args.clone();
            for value in [
                phase,
                main.to_str().ok_or("non-UTF8 donor")?,
                path.to_str().ok_or("non-UTF8 destination")?,
                base,
                reference,
            ] {
                args.push(value.to_owned());
            }
            let spec = CommandSpec {
                program: self.program.clone(),
                args,
                env: r.environment.clone(),
                timeout_seconds: self.timeout_seconds,
                output_limit_bytes: r.config.output_limit_bytes,
            };
            let result = process::observed(main, &spec, &[], None, spec.output_limit_bytes, None)?;
            if result.failure.is_none() && result.exit_code == 78 {
                return Ok(None);
            }
            if result.failure.is_some() || result.exit_code != 0 || !result.stdout_complete {
                return Err(format!(
                    "host {phase} failed ({}): {}",
                    result.exit_code, result.stderr
                ));
            }
            let fields: Value = serde_json::from_slice(&result.stdout_bytes)
                .map_err(|e| format!("invalid host {phase} result: {e}"))?;
            if !fields.is_object() {
                return Err(format!("host {phase} did not return an object"));
            }
            Ok(Some(fields))
        }
        fn execute(
            &self,
            r: &Runner,
            target: &Path,
            source: &Path,
            branch: &str,
        ) -> Result<(), String> {
            if let Some(relative) = &self.when_file {
                let path = no_symlink_parents(target, relative)?;
                match fs::symlink_metadata(path) {
                    Ok(metadata) if metadata.is_file() => {}
                    Ok(_) => {
                        return Err(format!("preparation condition is not a file: {relative}"));
                    }
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
                    Err(error) => return Err(error.to_string()),
                }
            }
            let args = self
                .args
                .iter()
                .map(|arg| {
                    match arg.as_str() {
                        "{source}" => source.as_os_str(),
                        "{path}" => target.as_os_str(),
                        "{branch}" => OsStr::new(branch),
                        other => OsStr::new(other),
                    }
                    .to_str()
                    .map(str::to_owned)
                    .ok_or("non-UTF8 preparation argument")
                })
                .collect::<Result<Vec<_>, _>>()?;
            let spec = CommandSpec {
                program: self.program.clone(),
                args,
                env: r.environment.clone(),
                timeout_seconds: self.timeout_seconds,
                output_limit_bytes: r.config.output_limit_bytes,
            };
            let result =
                process::observed(target, &spec, &[], None, spec.output_limit_bytes, None)?;
            if result.exit_code != 0 || result.failure.is_some() {
                return Err(format!(
                    "host preparation {} failed: {} {}",
                    self.program, result.exit_code, result.stderr
                ));
            }
            Ok(())
        }
    }
}
