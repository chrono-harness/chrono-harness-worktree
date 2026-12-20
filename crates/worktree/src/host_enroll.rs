#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A retained service registration permits refreshing its configuration. An initial
/// install also accepts matching files left by a previously interrupted install.
pub fn service_update_allowed(registered: bool, occupied_by_other: bool) -> (accepted: bool)
    ensures accepted == (registered || !occupied_by_other),
{
    registered || !occupied_by_other
}
}

// Included by host_service's native backend, which also owns removal and locking.
#[cfg(not(verus_keep_ghost))]
fn checked_process(
    cwd: &Path,
    program: &str,
    args: &[&str],
    extra: &[(&str, &str)],
    timeout_seconds: u64,
) -> Result<String, String> {
    let mut environment = [
        "PATH",
        "HOME",
        "MISE_DATA_DIR",
        "MISE_INSTALLS_DIR",
        "XDG_DATA_HOME",
        "XDG_CACHE_HOME",
        "TMPDIR",
    ]
    .into_iter()
    .filter_map(|key| env::var(key).ok().map(|v| (key.to_owned(), v)))
    .collect::<std::collections::BTreeMap<_, _>>();
    for &(key, value) in extra {
        environment.insert(key.to_owned(), value.to_owned());
    }
    let command = CommandSpec {
        program: program.to_string(),
        args: args.iter().map(|s| s.to_string()).collect(),
        env: environment,
        timeout_seconds,
        output_limit_bytes: 1024 * 1024,
    };
    let result = run_process(cwd, &command, &[])?;
    if result.exit_code != 0 {
        return Err(format!(
            "{program} exited {}: {}",
            result.exit_code,
            result.stderr.trim()
        ));
    }
    Ok(result.stdout)
}

#[cfg(not(verus_keep_ghost))]
fn path_text(path: &Path) -> Result<&str, String> {
    path.to_str()
        .filter(|s| !s.chars().any(char::is_control))
        .ok_or_else(|| format!("unsupported service path {}", path.display()))
}

// The service reads the primary checkout's committed profile, including when installed from a linked checkout.
#[cfg(not(verus_keep_ghost))]
fn released_worker(
    snapshot: &Path,
    runtime: &Path,
    config: &[u8],
) -> Result<(PathBuf, (String, u64)), String> {
    fs::write(snapshot.join("mise.toml"), config).map_err(|e| e.to_string())?;
    let dir = path_text(snapshot)?;
    let receipt = checked_process(
        snapshot,
        "chrono-distribution",
        &[
            "install-http",
            "--host-root",
            dir,
            "--pin",
            "mise.toml",
            "--repository",
            "chrono-harness/chrono-harness-worktree",
            "--program",
            "chrono-worktree",
            "--reserved",
            "tools",
        ],
        &[
            ("MISE_CEILING_PATHS", path_text(runtime)?),
            ("MISE_TRUSTED_CONFIG_PATHS", dir),
        ],
        180,
    )?;
    let bound: serde_json::Value = serde_json::from_str(&receipt).map_err(|e| e.to_string())?;
    if bound["installed"] != true || bound["program"] != "chrono-worktree" {
        return Err("no release for this worker platform".into());
    }
    let digest = bound["sha256"]
        .as_str()
        .filter(|v| crate::document::valid_digest(v))
        .ok_or("invalid worker digest")?;
    let source = bound["path"].as_str().ok_or("missing worker path")?;
    let bytes = bound["size"].as_u64().ok_or("missing worker size")?;
    Ok((PathBuf::from(source), (digest.to_owned(), bytes)))
}

#[cfg(not(verus_keep_ghost))]
fn build_source_worker(config: &[u8], output: &Path) -> Result<PathBuf, String> {
    let config: toml::Table =
        toml::from_str(std::str::from_utf8(config).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let tool = config
        .get("tools")
        .and_then(|tools| tools.get("cargo:chrono-harness/chrono-harness-worktree"))
        .ok_or("missing Worktree Cargo pin")?;
    let revision = tool
        .get("version")
        .and_then(toml::Value::as_str)
        .and_then(|v| v.strip_prefix("rev:"))
        .filter(|v| crate::facts::valid_git_oid(v.as_bytes()))
        .ok_or("expected a full Worktree source revision")?;
    if tool.get("crate").and_then(toml::Value::as_str) != Some("chrono-worktree")
        || tool.get("bin").and_then(toml::Value::as_str) != Some("chrono-worktree")
        || tool.get("locked").and_then(toml::Value::as_str) != Some("true")
    {
        return Err("expected a locked chrono-worktree package and binary".into());
    }

    // Build into a fresh prefix. The service must never inherit the linked caller's executable.
    let cwd = tempfile::tempdir().map_err(|e| e.to_string())?;
    let cargo_environment: Vec<_> = ["CARGO_HOME", "RUSTUP_HOME", "RUSTUP_TOOLCHAIN"]
        .into_iter()
        .filter_map(|k| env::var(k).ok().map(|v| (k, v)))
        .collect();
    let extra: Vec<_> = cargo_environment
        .iter()
        .map(|(k, v)| (*k, v.as_str()))
        .collect();
    checked_process(
        cwd.path(),
        "cargo",
        &[
            "install",
            "--locked",
            "--git",
            "https://github.com/chrono-harness/chrono-harness-worktree",
            "--rev",
            revision,
            "--bin",
            "chrono-worktree",
            "--root",
            path_text(output)?,
            "chrono-worktree",
        ],
        &extra,
        3600,
    )?;
    Ok(output.join("bin/chrono-worktree"))
}

#[cfg(not(verus_keep_ghost))]
fn stage_worker(
    primary: &Path,
    state: &Path,
    pin: &str,
    from_source: bool,
) -> Result<PathBuf, String> {
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    crate::document::relative_path(pin)?;
    let config = crate::publication::bootstrap_git(
        primary,
        &[
            "--no-replace-objects",
            "cat-file",
            "blob",
            &format!("HEAD:{pin}"),
        ],
    )?;
    let runtime = no_symlink_parents(state, "runtime")?;
    fs::create_dir_all(&runtime).map_err(|e| e.to_string())?;
    let snapshot = tempfile::tempdir_in(&runtime).map_err(|e| e.to_string())?;
    let (source, expected) = if from_source {
        (build_source_worker(&config, snapshot.path())?, None)
    } else {
        let (source, expected) = released_worker(snapshot.path(), &runtime, &config)?;
        (source, Some(expected))
    };
    let input = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(source)
        .map_err(|e| e.to_string())?;
    if !input.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err("worker must be a regular executable".into());
    }
    let mut temporary = tempfile::NamedTempFile::new_in(&runtime).map_err(|e| e.to_string())?;
    let (observed, bytes) = crate::document::copy_hashed(input, temporary.as_file_mut())?;
    if expected.is_some_and(|(digest, size)| {
        !crate::process::executable_matches(Some(&digest), &observed) || size != bytes
    }) {
        return Err("copied worker differs from its release".into());
    }
    temporary
        .as_file()
        .set_permissions(fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let destination = no_symlink_parents(&runtime, &format!("chrono-worktree-{observed}"))?;
    temporary.persist(&destination).map_err(|e| e.to_string())?;
    Ok(destination)
}

#[cfg(not(verus_keep_ghost))]
fn unit_escape(value: &str) -> String {
    value.replace('\\', "\\\\").replace('%', "%%")
}
#[cfg(not(verus_keep_ghost))]
fn unit_arg(value: &str) -> String {
    format!(
        "\"{}\"",
        unit_escape(value).replace('"', "\\\"").replace('$', "$$")
    )
}

#[cfg(not(verus_keep_ghost))]
const INTERVAL_SECONDS: u64 = 7200;

#[cfg(not(verus_keep_ghost))]
fn config_bytes(
    layout: &ServiceLayout,
    primary: &Path,
    worker: &Path,
    requests: &Path,
    legacy: bool,
    scope: Option<(&str, &str)>,
) -> Result<Vec<Vec<u8>>, String> {
    let worker = path_text(worker)?;
    let primary = path_text(primary)?;
    let queue = path_text(requests)?;
    let label = &layout.label;
    // The staged worker has no sibling tools. Resolve the host's installed
    // programs without persisting the installing shell's search path.
    let search = if layout.enrolled {
        if primary.contains(':') {
            return Err("primary checkout cannot be a PATH entry".into());
        }
        Some(format!(
            "/usr/bin:/bin:/usr/sbin:/sbin:{primary}/.chrono-harness/bin"
        ))
    } else {
        None
    };
    let operation = if layout.enrolled {
        "maintain"
    } else {
        "host-maintenance"
    };
    let mut argv = vec![worker, operation, "--host-root", primary];
    if legacy {
        argv.push("--legacy");
    }
    if let Some((path, digest)) = scope {
        argv.extend(["--scope", path, "--scope-sha256", digest]);
    }
    if layout.manager == "launchd" {
        let mut value = json!({"Label":label,"ProgramArguments":argv,
                        "RunAtLoad":true,"StartInterval":INTERVAL_SECONDS,"WorkingDirectory":primary,
                        "ProcessType":"Background","StandardOutPath":layout.state.join("worker.log"),"StandardErrorPath":layout.state.join("worker.log")});
        if let Some(search) = &search {
            value["EnvironmentVariables"] = json!({"PATH":search});
        } else {
            value["WatchPaths"] = json!([queue]);
        }
        let tmp = tempfile::NamedTempFile::new_in(&layout.state).map_err(|e| e.to_string())?;
        fs::write(
            tmp.path(),
            serde_json::to_vec(&value).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        checked_process(
            &layout.state,
            "/usr/bin/plutil",
            &["-convert", "xml1", path_text(tmp.path())?],
            &[],
            180,
        )?;
        return Ok(vec![fs::read(tmp.path()).map_err(|e| e.to_string())?]);
    }
    let environment = search.map_or_else(String::new, |path| {
        let escaped = unit_escape(&path).replace('"', "\\\"");
        format!("Environment=\"PATH={escaped}\"\n")
    });
    let mut units = vec![format!(
        "[Unit]\nDescription=Worktree maintenance\n[Service]\nType=oneshot\n{environment}ExecStart={} {operation} --host-root {}{}\n",
        unit_arg(worker),
        unit_arg(primary),
        if legacy { " --legacy".to_owned() } else { scope.map_or_else(String::new, |(s,digest)| format!(" --scope {} --scope-sha256 {digest}", unit_arg(s))) }
    )
    .into_bytes()];
    if !layout.enrolled {
        units.push(
            format!(
                "[Path]\nPathChanged={}\n[Install]\nWantedBy=default.target\n",
                unit_escape(queue)
            )
            .into_bytes(),
        );
    }
    units.push(format!("[Timer]\nOnStartupSec=60\nOnUnitActiveSec={INTERVAL_SECONDS}\n[Install]\nWantedBy=timers.target\n").into_bytes());
    Ok(units)
}

#[cfg(not(verus_keep_ghost))]
fn publish(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write;
    let parent = path.parent().ok_or("missing parent")?;
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    let mut tmp = tempfile::NamedTempFile::new_in(parent).map_err(|e| e.to_string())?;
    tmp.write_all(bytes).map_err(|e| e.to_string())?;
    tmp.persist(path).map_err(|e| e.to_string())?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn activate(layout: &ServiceLayout) -> Result<(), String> {
    if layout.manager == "launchd" {
        let (domain, _) = layout
            .target
            .rsplit_once('/')
            .ok_or("invalid launchd target")?;
        stop(
            &layout.state,
            "launchctl",
            &["bootstrap", domain, path_text(&layout.files[0])?],
        )
    } else {
        stop(&layout.state, "systemctl", &["--user", "daemon-reload"])?;
        systemd_triggers(layout, "enable")
    }
}

#[cfg(not(verus_keep_ghost))]
fn install_service(args: &[String]) -> Result<serde_json::Value, String> {
    use std::os::unix::fs::DirBuilderExt;
    let legacy = args.last().is_some_and(|option| option == "--legacy");
    let options = if legacy {
        &args[..args.len() - 1]
    } else {
        args
    };
    let (options, scope) = match options {
        [options @ .., key, path] if key == "--scope" => {
            (options, Some(path_text(Path::new(path))?))
        }
        _ => (options, None),
    };
    let [host, root, namespace, prefix, selector, pin] = options else {
        return Err("expected --host-root ROOT --label-prefix PREFIX --worker-pin PATH".into());
    };
    let from_source = match selector.as_str() {
        "--worker-pin" => false,
        "--worker-source-pin" => true,
        _ => return Err("expected --worker-pin PATH or --worker-source-pin PATH".into()),
    };
    let layout = layout(&[
        host.clone(),
        root.clone(),
        namespace.clone(),
        prefix.clone(),
    ])?;
    if layout.enrolled && legacy {
        return Err("legacy cleanup cannot own an enrolled checkout".into());
    }
    let scope = if let Some(path) = scope {
        if !layout.enrolled {
            return Err("maintenance scope requires automatic cleanup".into());
        }
        Some((
            path,
            crate::automatic::scope::read(Path::new(path), None)?.1,
        ))
    } else {
        None
    };
    let primary = PathBuf::from(crate::host_cleanup::primary_checkout(Path::new(root))?);
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&layout.state)
        .map_err(|e| e.to_string())?;
    let lock =
        Lease::exclusive_blocking(&no_symlink_parents(&layout.state, "service-control.lock")?)?;
    let record = no_symlink_parents(&layout.state, "service.json")?;
    let registered = record.try_exists().map_err(|e| e.to_string())?;
    if registered {
        let prior: ServiceRecord =
            crate::document::decode(&fs::read(&record).map_err(|e| e.to_string())?)?;
        if (prior.scope.is_some() || prior.scope_sha256.is_some())
            && prior.scope.as_deref().zip(prior.scope_sha256.as_ref())
                != scope.as_ref().map(|(p, d)| (*p, d))
        {
            return Err("installed maintenance scope changed or omitted; explicitly uninstall before replacing it".into());
        }
        if !super::service_record_matches(
            prior.manager == layout.manager,
            prior.target == layout.target,
            prior.files == layout.files,
        ) {
            return Err("inconsistent existing service registration".into());
        }
    }
    let home = env::var_os("HOME")
        .map(PathBuf::from)
        .ok_or("missing user home")?;
    let requests = no_symlink_parents(&layout.state, "requests")?;
    if !layout.enrolled {
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&requests)
            .map_err(|e| e.to_string())?;
    }
    let worker = stage_worker(&primary, &layout.state, pin, from_source)?;
    let configs = config_bytes(
        &layout,
        &primary,
        &worker,
        &requests,
        legacy,
        scope.as_ref().map(|(p, d)| (*p, d.as_str())),
    )?;
    let mut old = Vec::new();
    for path in &layout.files {
        let relative = path.strip_prefix(&home).map_err(|e| e.to_string())?;
        no_symlink_parents(&home, path_text(relative)?)?;
        let prior = match fs::read(path) {
            Ok(v) => Some(v),
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(e.to_string()),
        };
        old.push(prior);
    }
    let occupied_by_other = old
        .iter()
        .zip(&configs)
        .any(|(previous, next)| previous.as_ref().is_some_and(|value| value != next));
    if !super::service_update_allowed(registered, occupied_by_other) {
        return Err("existing unit does not belong to this installation".into());
    }
    let reloading = layout.manager == "launchd" && old[0].is_some();
    if reloading {
        let (code, reason) =
            manager_call(&layout.state, "launchctl", &["bootout", &layout.target])?;
        if code != 0 {
            let (printed, stderr) =
                manager_call(&layout.state, "launchctl", &["print", &layout.target])?;
            if printed == 0
                || !stderr.contains(&format!(
                    "Could not find service \"{}\" in domain",
                    layout.label
                ))
            {
                return Err(reason);
            }
        }
    }
    let mut service = json!({"manager":layout.manager,"target":layout.target,"files":layout.files,"provider":if legacy {"legacy"} else {"chrono-worktree"},
        "scope":if layout.manager=="launchd" {"user-login"} else {"user-session"}});
    service["interval_seconds"] = json!(INTERVAL_SECONDS);
    if let Some((path, digest)) = scope {
        service["scope"] = json!(path);
        service["scope_sha256"] = json!(digest);
    }
    service["operation"] = json!(if layout.enrolled {
        "maintain"
    } else {
        "host-maintenance"
    });
    let mut activation_attempted = false;
    let update = (|| {
        for (path, data) in layout.files.iter().zip(&configs) {
            publish(path, data)?;
        }
        activation_attempted = true;
        activate(&layout)?;
        lock.stable()?;
        publish(
            &record,
            &serde_json::to_vec(&service).map_err(|e| e.to_string())?,
        )
    })();
    if let Err(reason) = update {
        let mut errors = vec![reason];
        if activation_attempted {
            // A failed manager operation can have activated one of the units.
            // Stop this installation before restoring configuration on disk.
            let stopped = if layout.manager == "launchd" {
                stop(&layout.state, "launchctl", &["bootout", &layout.target])
            } else {
                systemd_triggers(&layout, "disable")
            };
            if let Err(error) = stopped {
                errors.push(error);
            }
        }
        for (path, previous) in layout.files.iter().zip(&old) {
            let restored = match previous {
                Some(data) => publish(path, data),
                None => remove_file(path),
            };
            if let Err(err) = restored {
                errors.push(err);
            }
        }
        if registered {
            if let Err(err) = activate(&layout) {
                errors.push(err);
            }
        } else if layout.manager == "systemd" {
            if let Err(err) = stop(&layout.state, "systemctl", &["--user", "daemon-reload"]) {
                errors.push(err);
            }
        }
        return Err(errors.join("; "));
    }
    service["status"] = json!("installed");
    if !layout.enrolled {
        let installed = crate::host_cleanup::enqueue(&primary)?;
        service["notification"] = json!({"status":"queued","service_installed":installed});
    }
    Ok(service)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn install(args: &[String]) -> crate::CliOutput {
    match install_service(args) {
        Ok(receipt) => crate::CliOutput {
            exit_code: 0,
            stdout: format!("{receipt}\n"),
            stderr: String::new(),
        },
        Err(reason) => crate::CliOutput {
            exit_code: 1,
            stdout: String::new(),
            stderr: format!("{}\n", json!({"status":"failed","reason":reason})),
        },
    }
}
