//! Install and remove the user service for the clone’s host worker.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "host_enroll.rs"]
mod host_enroll;
#[cfg(verus_keep_ghost)]
pub use host_enroll::service_update_allowed;
#[cfg(not(verus_keep_ghost))]
pub use native::service_update_allowed;

verus! {
/// Existing receipts authorize only this manager and this clone's exact label and unit paths.
pub fn service_record_matches(manager: bool, target: bool, paths: bool) -> (accepted: bool)
    ensures accepted == (manager && target && paths),
{
    manager && target && paths
}
}

#[cfg(not(verus_keep_ghost))]
#[path = "."]
mod native {
    use crate::document::{no_symlink_parents, sha256};
    use crate::ownership::Lease;
    use crate::process::{CommandSpec, run_process};
    use serde::Deserialize;
    use serde_json::json;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::{env, fs, io};

    #[derive(Deserialize)]
    struct ServiceRecord {
        manager: String,
        target: String,
        files: Vec<PathBuf>,
        scope: Option<String>,
        scope_sha256: Option<String>,
    }

    fn manager_call(root: &Path, program: &str, args: &[&str]) -> Result<(i32, String), String> {
        let mut environment = [
            "PATH",
            "HOME",
            "XDG_RUNTIME_DIR",
            "DBUS_SESSION_BUS_ADDRESS",
        ]
        .into_iter()
        .filter_map(|k| env::var(k).ok().map(|v| (k.to_owned(), v)))
        .collect::<std::collections::BTreeMap<_, _>>();
        environment.insert("LC_ALL".into(), "C".into());
        let command = CommandSpec {
            program: program.into(),
            args: args.iter().map(|s| s.to_string()).collect(),
            timeout_seconds: 45,
            output_limit_bytes: 1024 * 1024,
            env: environment,
        };
        let result = run_process(root, &command, &[])?;
        Ok((result.exit_code, result.stderr))
    }

    fn stop(root: &Path, program: &str, args: &[&str]) -> Result<(), String> {
        let (code, reason) = manager_call(root, program, args)?;
        if code == 0 {
            Ok(())
        } else {
            Err(format!("{program} exited {code}: {}", reason.trim()))
        }
    }

    fn remove_file(path: &Path) -> Result<(), String> {
        match fs::remove_file(path) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(format!("{}: {e}", path.display())),
        }
    }

    struct ServiceLayout {
        state: PathBuf,
        enrolled: bool,
        label: String,
        manager: &'static str,
        target: String,
        files: Vec<PathBuf>,
    }

    fn layout(args: &[String]) -> Result<ServiceLayout, String> {
        let [host, root, namespace, prefix] = args else {
            return Err("expected --host-root ROOT --label-prefix PREFIX".into());
        };
        if host != "--host-root"
            || namespace != "--label-prefix"
            || prefix.is_empty()
            || prefix.len() > 120
            || !prefix.as_bytes()[0].is_ascii_alphanumeric()
            || !prefix
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
        {
            return Err("invalid host service arguments".into());
        }
        let common = crate::publication::git_common_dir(Path::new(root), None)?;
        let (config, _) = crate::publication::committed_configuration(&common)?;
        let enrolled = config.automatic_cleanup.is_some();
        let state = if enrolled {
            no_symlink_parents(&common, "chrono-worktree-timer")?
        } else {
            config
                .allocation
                .ok_or("host allocation policy is missing")?
                .queue_directory(&common)?
        };
        let label = format!("{prefix}.{}", &sha256(state.as_os_str().as_bytes())[..16]);
        let home = env::var_os("HOME")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute())
            .ok_or("user home is missing")?;
        let (manager, target, files) = if cfg!(target_os = "macos") {
            // getuid observes the same real user as the historical launchd registration.
            let uid = unsafe { libc::getuid() };
            (
                "launchd",
                format!("gui/{uid}/{label}"),
                vec![
                    home.join("Library/LaunchAgents")
                        .join(format!("{label}.plist")),
                ],
            )
        } else if cfg!(target_os = "linux") {
            let units = home.join(".config/systemd/user");
            (
                "systemd",
                label.clone(),
                ["service", "path", "timer"]
                    .into_iter()
                    .filter(|ext| !enrolled || *ext != "path")
                    .map(|ext| units.join(format!("{label}.{ext}")))
                    .collect(),
            )
        } else {
            return Err("host maintenance requires launchd or systemd --user".into());
        };
        Ok(ServiceLayout {
            state,
            enrolled,
            label,
            manager,
            target,
            files,
        })
    }

    fn systemd_triggers(layout: &ServiceLayout, operation: &str) -> Result<(), String> {
        let path = format!("{}.path", layout.label);
        let timer = format!("{}.timer", layout.label);
        let mut args = vec!["--user", operation, "--now"];
        if !layout.enrolled {
            args.push(&path);
        }
        args.push(&timer);
        stop(&layout.state, "systemctl", &args)
    }

    fn remove(args: &[String]) -> Result<(), String> {
        let layout = layout(args)?;
        let ServiceLayout {
            state,
            label,
            manager,
            target,
            files,
            ..
        } = &layout;
        let record_path = no_symlink_parents(&state, "service.json")?;
        let lock = Lease::exclusive_blocking(&no_symlink_parents(&state, "service-control.lock")?)?;
        let original =
            fs::read(&record_path).map_err(|e| format!("{}: {e}", record_path.display()))?;
        let recorded: ServiceRecord =
            serde_json::from_slice(&original).map_err(|e| e.to_string())?;
        if !super::service_record_matches(
            recorded.manager == *manager,
            recorded.target == *target,
            recorded.files == *files,
        ) {
            return Err(
                "registered service differs from this clone's manager, target or unit paths".into(),
            );
        }
        if *manager == "launchd" {
            let (code, reason) = manager_call(&state, "launchctl", &["bootout", &target])?;
            if code != 0 {
                // A retry may follow a successful bootout and an interrupted file removal.
                let (printed, detail) = manager_call(&state, "launchctl", &["print", &target])?;
                let missing = format!("Could not find service \"{label}\" in domain");
                if printed == 0 || !detail.contains(&missing) {
                    return Err(format!(
                        "launchctl bootout exited {code}: {}",
                        reason.trim()
                    ));
                }
            }
        } else {
            systemd_triggers(&layout, "disable")?;
            stop(
                &state,
                "systemctl",
                &["--user", "stop", &format!("{label}.service")],
            )?;
        }
        lock.stable()?;
        if fs::read(&record_path).map_err(|e| e.to_string())? != original {
            return Err("service registration changed during removal".into());
        }
        for path in files {
            remove_file(path)?;
        }
        remove_file(&record_path)
    }

    #[path = "host_enroll.rs"]
    mod enroll;
    use super::service_record_matches;
    pub(crate) use enroll::install;
    pub use enroll::service_update_allowed;

    pub(crate) fn uninstall(args: &[String]) -> crate::CliOutput {
        match remove(args) {
            Ok(()) => crate::CliOutput {
                exit_code: 0,
                stdout: format!("{}\n", json!({"status":"uninstalled"})),
                stderr: String::new(),
            },
            Err(reason) => crate::CliOutput {
                exit_code: 1,
                stdout: String::new(),
                stderr: format!("{}\n", json!({"status":"failed","reason":reason})),
            },
        }
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{install, uninstall};
