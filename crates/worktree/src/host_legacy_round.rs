// The explicitly selected maintenance provider uses the contributor's age-only
// disposition and shared queue. The default owner has its own custody policy.
fn legacy_disposition(
    main: &Path,
    common: &Path,
    policy: &Policy,
    coordinator: &Lease,
    row: &Row,
    now: std::time::Duration,
) -> Result<(&'static str, &'static str), String> {
    use std::io::Write;
    let path = Path::new(&row["worktree"]);
    let Some(checkout) = policy.initialization_lease(common, path)? else {
        return Ok(("retained", "initialization_in_progress"));
    };
    let check = || -> Result<&str, String> {
        let inventory = read_inventory(main)?;
        if inventory
            .first()
            .and_then(|entry| entry.get("worktree"))
            .is_none_or(|p| Path::new(p) != main)
            || path == main
            || !inventory.iter().skip(1).any(|entry| entry == row)
        {
            return Err("repository_identity".into());
        }
        if nested_checkout(&inventory, path) {
            return Err("nested_worktree".into());
        }
        preview_head(common, path, row)
    };
    let head = check()?;
    let timestamp = read_git(main, &["show", "-s", "--format=%ct", head])?
        .trim()
        .parse::<u64>()
        .map_err(|e| e.to_string())?;
    if !super::preview_lanes_expired(now.as_secs(), now.subsec_nanos() != 0, timestamp, SIX_HOURS) {
        return Ok(("retained", "head_not_older_than_6h"));
    }
    coordinator.stable()?;
    checkout.stable()?;
    check()?;
    let pointer = path.join(".git");
    if path.is_dir() && !pointer.try_exists().map_err(|e| e.to_string())? {
        let admin = linked_admin(common, &pointer)?.ok_or("git_backlink")?;
        let mut rebuilt = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&pointer)
            .map_err(|e| e.to_string())?;
        writeln!(rebuilt, "gitdir: {}", admin.display()).map_err(|e| e.to_string())?;
        check()?;
    }
    // Git owns both the physical removal and registration. Blocking this call
    // preserves the explicit worker's unbounded disposal of large checkouts.
    let removed = std::process::Command::new("git")
        .current_dir(main)
        .env_clear()
        .env("PATH", std::env::var_os("PATH").ok_or("missing PATH")?)
        .args([
            "--no-replace-objects",
            "worktree",
            "remove",
            "--force",
            "--force",
            "--",
        ])
        .arg(path)
        .output()
        .map_err(|e| e.to_string())?;
    if !removed.status.success() {
        return Err(String::from_utf8_lossy(&removed.stderr)
            .trim_end()
            .to_owned());
    }
    if path.try_exists().map_err(|e| e.to_string())?
        || read_inventory(main)?
            .iter()
            .any(|entry| entry.get("worktree") == row.get("worktree"))
    {
        return Err("registration_changed".into());
    }
    Ok(("removed", "head_older_than_6h"))
}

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
        let item = match legacy_disposition(&main, &common, &policy, &coordinator, row, now) {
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
