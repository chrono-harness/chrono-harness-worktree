#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::*;

verus! {
/// Git records commits in whole seconds, but the preview's clock can be
/// between two seconds. At the cutoff, any elapsed fraction is significant.
pub fn preview_lanes_expired(now: u64, between_seconds: bool, head: u64, cutoff: u64) -> (expired: bool)
    ensures expired == (now as int - head as int > cutoff as int
        || (between_seconds && now as int - head as int == cutoff as int)),
{
    super::clean_lanes_expired(now, head, cutoff)
        || (between_seconds && now >= head && now - head == cutoff)
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy)]
pub(super) enum LegacySelection {
    Expired(std::time::Duration),
    Named { force: bool },
}

// Explicit cleanup and the queue worker share identity checks and physical disposal.
// Only the worker owns requests and writes the maintenance status.
#[cfg(not(verus_keep_ghost))]
fn legacy_disposition(
    main: &Path,
    common: &Path,
    policy: &Policy,
    coordinator: &Lease,
    row: &Row,
    selection: LegacySelection,
) -> Result<(&'static str, &'static str), String> {
    let path = Path::new(&row["worktree"]);
    let Some(checkout) = policy.initialization_lease(common, path)? else {
        return Ok(("retained", "initialization_in_progress"));
    };
    dispose_registered(main, common, coordinator, &checkout, row, selection)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn dispose_registered(
    main: &Path,
    common: &Path,
    coordinator: &Lease,
    checkout: &Lease,
    row: &Row,
    selection: LegacySelection,
) -> Result<(&'static str, &'static str), String> {
    use std::io::Write;
    let path = Path::new(&row["worktree"]);
    let check = |expected: &Row| -> Result<&str, String> {
        let inventory = read_inventory(main)?;
        if inventory
            .first()
            .and_then(|entry| entry.get("worktree"))
            .is_none_or(|p| Path::new(p) != main)
            || path == main
            || !inventory.iter().skip(1).any(|entry| entry == expected)
        {
            return Err("repository_identity".into());
        }
        if nested_checkout(&inventory, path) {
            return Err("nested_worktree".into());
        }
        preview_head(common, path, row)
    };
    let head = check(row)?;
    if let LegacySelection::Expired(now) = selection {
        let timestamp = read_git(main, &["show", "-s", "--format=%ct", head])?
            .trim()
            .parse::<u64>()
            .map_err(|e| e.to_string())?;
        if !super::preview_lanes_expired(
            now.as_secs(),
            now.subsec_nanos() != 0,
            timestamp,
            SIX_HOURS,
        ) {
            return Ok(("retained", "head_not_older_than_6h"));
        }
    }
    coordinator.stable()?;
    checkout.stable()?;
    check(row)?;
    let pointer = path.join(".git");
    if path.is_dir() && !pointer.try_exists().map_err(|e| e.to_string())? {
        let admin = linked_admin(common, &pointer)?.ok_or("git_backlink")?;
        let mut rebuilt = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&pointer)
            .map_err(|e| e.to_string())?;
        writeln!(rebuilt, "gitdir: {}", admin.display()).map_err(|e| e.to_string())?;
        // Repair removes Git's "prunable" observation. Recheck every other
        // field, including HEAD, branch, lock and worktree path.
        let mut repaired = row.clone();
        repaired.remove("prunable");
        check(&repaired)?;
    }
    let args = [
        "--no-replace-objects",
        "worktree",
        "remove",
        "--force",
        "--force",
        "--",
        &row["worktree"],
    ];
    if matches!(selection, LegacySelection::Named { force: false }) {
        crate::publication::bootstrap_git_with_timeout(main, &args, 1800)?;
    } else {
        let mut command = std::process::Command::new("git");
        command
            .current_dir(main)
            .env_clear()
            .env("PATH", std::env::var_os("PATH").ok_or("missing PATH")?)
            .args(args);
        crate::process_fds::forward_command(&mut command, &[])?;
        let removed = command.output().map_err(|e| e.to_string())?;
        if !removed.status.success() {
            return Err(String::from_utf8_lossy(&removed.stderr)
                .trim_end()
                .to_owned());
        }
    }
    if path.try_exists().map_err(|e| e.to_string())?
        || read_inventory(main)?
            .iter()
            .any(|entry| entry.get("worktree") == row.get("worktree"))
    {
        return Err("registration_changed".into());
    }
    let reason = match selection {
        LegacySelection::Expired(_) => "head_older_than_6h",
        LegacySelection::Named { .. } => "requested_by_name",
    };
    Ok(("removed", reason))
}

// Resolve the calling checkout before removing any registration. A linked
// checkout may itself have been selected. The coordinator survives the batch.
#[cfg(not(verus_keep_ghost))]
pub(super) fn legacy_explicit(
    root: &Path,
    names: Option<&str>,
    base: Option<&str>,
    force: bool,
) -> Result<Value, String> {
    if names.is_some_and(|names| names.split_whitespace().next().is_none()) {
        return Ok(json!({"status":"failed","classified_exit":64,"items":[]}));
    }
    let rows = match read_inventory(root).and_then(|rows| {
        if rows.is_empty() {
            Err("empty worktree inventory".into())
        } else {
            Ok(rows)
        }
    }) {
        Ok(rows) => rows,
        Err(reason) => {
            let Some(names) = names else {
                return Err(reason);
            };
            let mut seen = BTreeSet::new();
            let items = names.split_whitespace()
                .filter(|name| seen.insert(*name))
                .map(|name| json!({"name":name,"path":null,"outcome":"inventory_unavailable","reason":reason}))
                .collect::<Vec<_>>();
            return Ok(json!({"status":"failed","classified_exit":69,"items":items}));
        }
    };
    let main = Path::new(&rows[0]["worktree"]);
    let mut report = json!({"status":"failed"});
    let selected = match select(&rows, main, main, names, &mut report) {
        Ok(targets) => targets,
        Err(_) => return Ok(report),
    };
    let selection = if let Some(base) = base {
        let anchor = read_git(
            main,
            &[
                "rev-parse",
                "--verify",
                "--end-of-options",
                &format!("{base}^{{commit}}"),
            ],
        )?;
        crate::facts::full_oid(anchor.trim_end())?;
        LegacySelection::Expired(
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(|e| e.to_string())?,
        )
    } else {
        LegacySelection::Named { force }
    };
    let common = PathBuf::from(
        read_git(
            main,
            &["rev-parse", "--path-format=absolute", "--git-common-dir"],
        )?
        .trim_end_matches('\n'),
    );
    let (configuration, _) = committed_configuration(main)?;
    if configuration.automatic_cleanup.is_some() {
        return Err("cleanup is assigned to the enrolled worktree owner".into());
    }
    let policy = configuration
        .allocation
        .ok_or("host allocation policy is missing")?;
    let coordinator = policy.wait_for_coordinator(&common)?;
    let mut items = Vec::new();
    let mut code = 0;
    for row in selected {
        let outcome = legacy_disposition(main, &common, &policy, &coordinator, row, selection);
        let (state, reason, status) = match outcome {
            Ok(("removed", reason)) => ("removed", reason.to_owned(), 0),
            Ok((_, reason)) if names.is_some() => ("identity_refused", reason.to_owned(), 73),
            Ok((_, reason)) => ("skipped", reason.to_owned(), 0),
            Err(reason)
                if names.is_some()
                    && matches!(
                        reason.as_str(),
                        "repository_identity"
                            | "nested_worktree"
                            | "foreign_repository"
                            | "git_backlink"
                            | "registration_changed"
                    ) =>
            {
                ("identity_refused", reason, 73)
            }
            Err(reason) => ("failed", reason, 74),
        };
        code = code.max(status);
        items.push(json!({"path":row["worktree"],"outcome":state,"reason":reason}));
    }
    coordinator.stable()?;
    Ok(
        json!({"status":if code == 0 {"cleaned"} else {"failed"},"items":items,"classified_exit":code}),
    )
}

#[cfg(not(verus_keep_ghost))]
fn legacy_maintenance(root: &Path) -> Result<Value, String> {
    use std::fs;
    use std::io::Write;
    use std::os::unix::fs::DirBuilderExt;
    let main = PathBuf::from(primary_checkout(root)?);
    let common = PathBuf::from(
        read_git(
            &main,
            &["rev-parse", "--path-format=absolute", "--git-common-dir"],
        )?
        .trim_end_matches('\n'),
    );
    let state = queue_for_checkout(&main)?;
    let (configuration, _) = committed_configuration(&main)?;
    let policy = configuration
        .allocation
        .ok_or("host allocation policy is missing")?;
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&state)
        .map_err(|e| e.to_string())?;
    let Some(coordinator) = policy.coordinator_lease(&common)? else {
        return Ok(json!({"event":"worktree_maintenance","status":"busy","requests_consumed":0}));
    };
    let directory = crate::document::no_symlink_parents(&state, "requests")?;
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&directory)
        .map_err(|e| e.to_string())?;
    let mut requests = Vec::new();
    for entry in fs::read_dir(&directory).map_err(|e| e.to_string())? {
        let path = entry.map_err(|e| e.to_string())?.path();
        let identity = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        requests.push((path, identity.dev(), identity.ino()));
    }
    let rows = read_inventory(&main)?;
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?;
    let mut items = Vec::new();
    let mut success = true;
    for row in rows.iter().skip(1) {
        let item = match legacy_disposition(
            &main,
            &common,
            &policy,
            &coordinator,
            row,
            LegacySelection::Expired(now),
        ) {
            Ok((outcome, reason)) => {
                json!({"path":row["worktree"],"outcome":outcome,"reason":reason})
            }
            Err(error) => {
                success = false;
                json!({"path":row["worktree"],"outcome":"failed","reason":error})
            }
        };
        items.push(item);
    }
    coordinator.stable()?;
    if success {
        for (path, dev, ino) in &requests {
            match fs::symlink_metadata(path) {
                Ok(meta) if meta.dev() == *dev && meta.ino() == *ino => {
                    fs::remove_file(path).map_err(|error| error.to_string())?
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
                Ok(_) => return Err("queued event identity changed".into()),
                Err(error) => return Err(error.to_string()),
            }
        }
    }
    let result = json!({"event":"worktree_maintenance","status":if success {"succeeded"} else {"failed"},
        "items":items,"thresholds":{"reuse_seconds":14400,"remove_seconds":SIX_HOURS},
        "requests_consumed":if success {requests.len()} else {0}});
    let mut output = tempfile::NamedTempFile::new_in(&state).map_err(|e| e.to_string())?;
    serde_json::to_writer(output.as_file_mut(), &result).map_err(|e| e.to_string())?;
    writeln!(output).map_err(|e| e.to_string())?;
    output
        .persist(state.join("status.json"))
        .map_err(|e| e.to_string())?;
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn legacy_round(root: &Path) -> crate::CliOutput {
    match legacy_maintenance(root) {
        Ok(value) => crate::CliOutput {
            exit_code: if value["status"] == "failed" { 1 } else { 0 },
            stdout: format!("{value}\n"),
            stderr: String::new(),
        },
        Err(error) => crate::CliOutput {
            exit_code: 1,
            stdout: String::new(),
            stderr: format!("{}\n", json!({"status":"failed","reason":error})),
        },
    }
}
