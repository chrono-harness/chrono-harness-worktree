//! Gather the two originals used by an ordinary full local check.
use vstd::prelude::*;

verus! {
pub fn endpoint_matches(commit: Option<&str>, profile: Option<&str>, oid: &str, entry: &str) -> (accepted: bool)
    ensures accepted == (commit is Some && profile is Some && commit->Some_0@ == oid@ && profile->Some_0@ == entry@),
{
    match (commit, profile) {
        (Some(c), Some(p)) => c == oid && p == entry,
        _ => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::capture;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::document::{decode, file_identity, no_symlink_parents, sha256};
    use crate::process::{CommandSpec, resolve_program, run_process_observed};
    use crate::retention::{self, Guard, Inventory};
    use crate::start::Runner;
    use serde_json::{Value, json};
    use std::{collections::BTreeMap, fs, os::unix::fs::symlink, path::Path};

    const BASE_SNAPSHOT: &str = ".chrono-harness/state/local-base.json";

    /// Bind only the current installation. The baseline capture compares its bytes
    /// with the baseline declaration, so a changed installation fails explicitly.
    fn link_installed_tools(root: &Path, checkout: &Path, config: &Value) -> Result<(), String> {
        for tool in config["tools"].as_array().ok_or("missing baseline tools")? {
            let program = tool["program"].as_str().ok_or("missing tool program")?;
            let Some(name) = program.strip_prefix(".chrono-harness/bin/") else {
                continue;
            };
            if name.is_empty() || name.contains('/') || matches!(name, "." | "..") {
                return Err(format!("invalid installed tool path: {program}"));
            }
            let target = root.join(program);
            if !target.try_exists().map_err(|e| e.to_string())? {
                continue;
            }
            let dest = no_symlink_parents(checkout, program)?;
            fs::create_dir_all(dest.parent().unwrap()).map_err(|e| e.to_string())?;
            symlink(target.canonicalize().map_err(|e| e.to_string())?, dest)
                .map_err(|e| format!("bind baseline tool {program}: {e}"))?;
        }
        Ok(())
    }

    struct Inputs {
        command: CommandSpec,
        digest: String,
    }

    impl Inputs {
        fn produce(
            &self,
            cwd: &Path,
            args: &[&str],
            output: &str,
            consumer: &str,
            report: &mut Value,
        ) -> Result<Option<Guard>, String> {
            let mut cmd = self.command.clone();
            cmd.args = args.iter().map(|arg| (*arg).to_owned()).collect();
            cmd.args.extend(["--output".into(), output.into()]);
            let adopted = Inventory::adopted(cwd)?
                .map(|owner| owner.accepts("full-original", output))
                .transpose()?
                .unwrap_or(false);
            if adopted {
                cmd.args
                    .extend(["--report-consumer".into(), consumer.into()]);
            }
            let _scope = retention::forward_scope()?;
            let result = run_process_observed(cwd, &cmd, &[], &self.digest)?;
            report["input_processes"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "cwd":cwd, "argv":result.argv, "executable_sha256":result.sha256,
                    "exit_code":result.exit_code, "signal":result.exit_signal,
                    "failure":result.failure, "stderr":result.stderr,
                    "stdout_sha256":result.stdout_sha256
                }));
            if let Some(error) = result.failure {
                return Err(error);
            }
            if result.exit_code != 0 {
                return Err(format!(
                    "{} exited {}: {}",
                    args[0],
                    result.exit_code,
                    result.stderr.trim_end()
                ));
            }
            let guard = if adopted {
                retention::consumer_read_guard(cwd, output, consumer)?
            } else {
                None
            };
            let reply: Value = decode(&result.stdout_bytes)?;
            let retained = if adopted { &reply["result"] } else { &reply };
            let original: Value =
                decode(&fs::read(no_symlink_parents(cwd, output)?).map_err(|e| e.to_string())?)?;
            if *retained != original {
                return Err(format!("{} reply differs from {output}", args[0]));
            }
            Ok(guard)
        }
    }

    pub(crate) fn capture(
        r: &mut Runner,
        root: &Path,
        profile: &str,
        base: &str,
        candidate: &str,
        config: &Value,
        program: &str,
        token: &str,
        report: &mut Value,
    ) -> Result<(String, Option<Guard>), String> {
        let base_config = crate::host_config::read(profile, |path| r.blob(root, base, path))?;
        let baseline = &base_config.values[&base_config.selected];
        let mut env = BTreeMap::new();
        for cfg in [baseline, config] {
            for key in cfg["environment"]["inherit"]
                .as_array()
                .ok_or("missing input environment")?
            {
                let name = key.as_str().ok_or("invalid input environment name")?;
                if let Ok(value) = std::env::var(name) {
                    env.insert(name.to_owned(), value);
                }
            }
        }
        for cfg in [baseline, config] {
            for name in cfg["environment"]["credential_environment"]
                .as_array()
                .into_iter()
                .flatten()
            {
                env.remove(name.as_str().ok_or("invalid input credential name")?);
            }
        }
        let path = resolve_program(root, program, r.environment.get("PATH").map(String::as_str))?;
        if let Some(path) = r.environment.get("PATH") {
            env.entry("PATH".into()).or_insert_with(|| path.clone());
        }
        let inputs = Inputs {
            digest: file_identity(&path)?.0,
            command: CommandSpec {
                program: path
                    .to_str()
                    .ok_or("input executable must be UTF-8")?
                    .into(),
                args: vec![],
                env,
                timeout_seconds: r.config.timeout_seconds,
                output_limit_bytes: r.config.output_limit_bytes,
            },
        };
        let state = no_symlink_parents(root, ".chrono-harness/state")?;
        let stage = tempfile::Builder::new()
            .prefix("local-inputs-")
            .tempdir_in(&state)
            .map_err(|e| e.to_string())?;
        let relative = stage
            .path()
            .strip_prefix(root)
            .unwrap()
            .to_str()
            .ok_or("non-UTF-8 input workspace")?;
        let snapshot = format!("{relative}/candidate.json");
        let checkout = stage.path().join("base");
        let checkout_arg = checkout.to_str().ok_or("non-UTF-8 input checkout")?;
        report["input_workspace"] = json!(relative);
        report["input_processes"] = json!([]);
        // An independent shared clone has no persistent worktree registration in the host.
        // It checks out data only. Every command executed during capture comes from the candidate installation.
        let root_arg = root.to_str().ok_or("non-UTF-8 input root")?;
        let result = (|| {
            r.git(
                root,
                &[
                    "-c",
                    "core.hooksPath=/dev/null",
                    "clone",
                    "--shared",
                    "--no-checkout",
                    "--template=",
                    "--",
                    root_arg,
                    checkout_arg,
                ],
            )?;
            r.git(
                &checkout,
                &[
                    "-c",
                    "core.hooksPath=/dev/null",
                    "checkout",
                    "--detach",
                    base,
                ],
            )?;
            link_installed_tools(root, &checkout, baseline)?;
            let cap = |oid| {
                [
                    "capture",
                    "--host-root",
                    ".",
                    "--config",
                    profile,
                    "--commit",
                    oid,
                ]
            };
            let _candidate_guard =
                inputs.produce(root, &cap(candidate), &snapshot, token, report)?;
            let _base_guard =
                inputs.produce(&checkout, &cap(base), BASE_SNAPSHOT, token, report)?;
            let mut keys = Vec::new();
            for (cwd, file, oid) in [
                (checkout.as_path(), BASE_SNAPSHOT, base),
                (root, snapshot.as_str(), candidate),
            ] {
                let raw = fs::read(no_symlink_parents(cwd, file)?).map_err(|e| e.to_string())?;
                let original: Value = decode(&raw)?;
                if !super::endpoint_matches(
                    original["commit"].as_str(),
                    original["config_path"].as_str(),
                    oid,
                    profile,
                ) {
                    return Err(format!("wrong endpoint or profile in {file}"));
                }
                keys.push(sha256(&raw));
            }
            let pair = format!(
                ".chrono-harness/state/inputs/local/{}.json",
                sha256(keys.concat().as_bytes())
            );
            let parent = no_symlink_parents(root, &pair)?
                .parent()
                .unwrap()
                .to_owned();
            fs::create_dir_all(&parent).map_err(|e| e.to_string())?;
            // Equal snapshots select one immutable pair even when two local checks finish together.
            let _publication = crate::ownership::DirectoryLease::blocking(&parent, true)?;
            let guard = inputs.produce(
                root,
                &[
                    "pair",
                    "--host-root",
                    ".",
                    "--base-root",
                    checkout_arg,
                    "--base-snapshot",
                    BASE_SNAPSHOT,
                    "--candidate-snapshot",
                    &snapshot,
                ],
                &pair,
                token,
                report,
            )?;
            Ok((pair, guard))
        })();
        if result.is_err() {
            let _preserved = stage.keep();
        }
        result
    }
}
