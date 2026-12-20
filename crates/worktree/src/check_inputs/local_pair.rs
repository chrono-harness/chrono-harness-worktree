//! Gather the two originals used by an ordinary full local check.
use vstd::prelude::*;

verus! {
/// A named unit and collection share the same fixed DELTA projection.
pub fn input_capture_scope<'a>(scoped: bool, unit: Option<&'a str>) -> (args: Option<(&'a str,&'a str)>)
    ensures args == if !scoped { None } else { match unit {
        Some(name) => Some(("--unit", name)), None => Some(("--scope", "collection")),
    } },
{
    if !scoped { None } else { match unit {
        Some(name) => Some(("--unit", name)), None => Some(("--scope", "collection")),
    } }
}

/// The checkout under observation need not be the producer of current Git facts.
pub fn capture_arguments<'a>(
    historical: bool, root: &'a str, profile: &'a str, base: &'a str, candidate: &'a str,
    selector: Option<(&'a str, &'a str)>,
) -> (args: Vec<&'a str>)
    ensures args@ == seq![
        if selector is Some { "capture-delta" } else { "capture" },
        "--host-root", ".", "--config", profile, "--commit",
        if historical { base } else { candidate },
    ] + (if historical || selector is Some {
        seq!["--base", base, "--candidate", candidate]
    } else { seq![] }) + (if historical { seq!["--candidate-root", root] } else { seq![] })
      + (match selector { Some((flag, value)) => seq![flag, value], None => seq![] }),
{
    let mut args = Vec::new();
    args.push(if selector.is_some() { "capture-delta" } else { "capture" });
    args.push("--host-root");
    args.push(".");
    args.push("--config");
    args.push(profile);
    args.push("--commit");
    args.push(if historical { base } else { candidate });
    if historical || selector.is_some() {
        args.push("--base");
        args.push(base);
        args.push("--candidate");
        args.push(candidate);
    }
    if historical {
        args.push("--candidate-root");
        args.push(root);
    }
    if let Some((flag, value)) = selector {
        args.push(flag);
        args.push(value);
    }
    args
}

pub fn endpoint_matches(commit: Option<&str>, profile: Option<&str>, oid: &str, entry: &str) -> (accepted: bool)
    ensures accepted == (commit is Some && profile is Some && commit->Some_0@ == oid@ && profile->Some_0@ == entry@),
{
    match (commit, profile) {
        (Some(c), Some(p)) => c == oid && p == entry,
        _ => false,
    }
}
/// A complete local report binds its successful verdict to the prior acquisition.
pub fn full_local_baseline(context_matches: bool, commit_matches: bool, status: Option<&str>,
    configured_judges: bool, local: bool, full_scope: bool) -> (accepted: bool)
    ensures accepted == (context_matches && commit_matches && configured_judges && local && full_scope
        && status is Some && (status->Some_0@ == "pass"@ || status->Some_0@ == "warn"@)),
{
    context_matches && commit_matches && configured_judges && local && full_scope &&
        match status { Some(s) => s == "pass" || s == "warn", None => false }
}

pub fn pinned_file_matches(declared: &str, observed: &str, opened_length: u64, read_length: u64) -> (accepted: bool)
    ensures accepted == (declared@ == observed@ && opened_length == read_length),
{
    declared == observed && opened_length == read_length
}

pub fn retained_tool_matches(declared: &str, recorded: Option<&str>, observed: &str,
    recorded_length: Option<u64>, length: u64) -> (accepted: bool)
    ensures accepted == (recorded is Some && recorded->Some_0@ == declared@
        && observed@ == declared@ && recorded_length == Some(length)),
{
    match (recorded,recorded_length) {
        (Some(hash), Some(size)) => hash == declared && pinned_file_matches(declared, observed, size, length),
        _ => false,
    }
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::WORKSPACES;
#[cfg(not(verus_keep_ghost))]
pub(super) use native::capture;
#[cfg(not(verus_keep_ghost))]
pub use native::{InputWorkspace, expire_input_workspaces};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::automatic::directory_id;
    use crate::document::{decode, digest, file_identity, no_symlink_parents, sha256};
    use crate::ownership::DirectoryLease;
    use crate::prepared::Scope;
    use crate::process::{CommandSpec, resolve_program, run_process_observed};
    use crate::retention::{self, Guard, Inventory};
    use crate::start::Runner;
    use serde_json::{Value, json};
    use std::{
        collections::BTreeMap,
        fs, io,
        os::unix::fs::symlink,
        path::{Path, PathBuf},
        time::SystemTime,
    };

    const BASE_SNAPSHOT: &str = ".chrono-harness/state/local-base.json";
    pub(crate) const WORKSPACES: &str = ".chrono-harness/state/input-workspaces";

    pub struct InputWorkspace<'a> {
        root: &'a Path,
        path: PathBuf,
        lease: DirectoryLease,
    }

    fn owner(root: &Path, path: &Path) -> Result<String, String> {
        digest(&json!([
            "chrono-input-workspace/v1",
            directory_id(root)?,
            path.file_name()
                .and_then(|n| n.to_str())
                .ok_or("workspace name")?,
            directory_id(path)?
        ]))
    }

    impl<'a> InputWorkspace<'a> {
        pub fn allocate(root: &'a Path) -> Result<Self, String> {
            let parent = no_symlink_parents(root, WORKSPACES)?;
            fs::create_dir_all(&parent).map_err(|e| e.to_string())?;
            let stage = tempfile::Builder::new()
                .prefix("capture-")
                .tempdir_in(parent)
                .map_err(|e| e.to_string())?;
            let lease = DirectoryLease::shared(stage.path())?;
            let binding = owner(root, stage.path())?;
            use std::io::Write;
            fs::File::create_new(stage.path().join("owner"))
                .and_then(|mut file| file.write_all(binding.as_bytes()))
                .map_err(|e| e.to_string())?;
            lease.stable()?;
            Ok(Self {
                root,
                path: stage.keep(),
                lease,
            })
        }

        pub fn path(&self) -> &Path {
            &self.path
        }

        pub fn finish(self, success: bool) -> Result<bool, String> {
            self.lease.stable()?;
            if !success {
                fs::File::open(&self.path)
                    .and_then(|file| file.set_modified(SystemTime::now()))
                    .map_err(|e| e.to_string())?;
                return Ok(false);
            }
            // A child can outlive its launcher and retain the shared directory capability.
            drop(self.lease);
            reclaim(self.root, &self.path, None, |_| Ok(()))
        }
    }

    fn reclaim(
        root: &Path,
        path: &Path,
        keep: Option<u64>,
        mut source_safe: impl FnMut(&str) -> Result<(), String>,
    ) -> Result<bool, String> {
        let relative = path
            .strip_prefix(root)
            .ok()
            .and_then(|p| p.to_str())
            .ok_or("workspace outside checkout")?;
        no_symlink_parents(root, relative)?;
        let Some(lease) = DirectoryLease::acquire(path, true, None)? else {
            return Ok(false);
        };
        let binding = owner(root, path)?;
        let marker = path.join("owner");
        let eligible = || -> Result<bool, String> {
            lease.stable()?;
            no_symlink_parents(root, relative)?;
            match fs::symlink_metadata(&marker) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
                Err(e) => return Err(e.to_string()),
                Ok(m) if !m.is_file() || m.len() != binding.len() as u64 => return Ok(false),
                Ok(_) => (),
            }
            let owned = owner(root, path)? == binding
                && fs::read(&marker).map_err(|e| e.to_string())? == binding.as_bytes();
            if !owned || keep.is_none() {
                return Ok(owned);
            }
            use crate::automatic::producer::rolling::{idle_seconds, temporary_idle};
            let age = idle_seconds(path).map_err(|e| e.to_string())?;
            lease.stable()?;
            Ok(temporary_idle(age, keep.unwrap()))
        };
        if !eligible()? {
            return Ok(false);
        }
        source_safe(relative)?;
        let guard = crate::removal::Guard::one(root, relative)?;
        if let Some(guard) = &guard {
            guard.stable()?;
        }
        if !eligible()? {
            return Ok(false);
        }
        fs::remove_dir_all(path).map_err(|e| e.to_string())?;
        Ok(true)
    }

    pub fn expire_input_workspaces(
        root: &Path,
        keep: u64,
        mut source_safe: impl FnMut(&str) -> Result<(), String>,
    ) -> Result<usize, String> {
        let directory = no_symlink_parents(root, WORKSPACES)?;
        let entries = match fs::read_dir(directory) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(0),
            Err(e) => return Err(e.to_string()),
            Ok(entries) => entries,
        };
        let mut count = 0;
        let mut failures = Vec::new();
        for entry in entries {
            let entry = entry.map_err(|e| e.to_string())?;
            if entry.file_type().map_err(|e| e.to_string())?.is_dir()
                && entry
                    .file_name()
                    .to_str()
                    .is_some_and(|name| name.starts_with("capture-"))
            {
                let path = entry.path();
                match reclaim(root, &path, Some(keep), &mut source_safe) {
                    Ok(true) => count += 1,
                    Ok(false) => (),
                    // A successful capture may already have removed its own directory.
                    Err(_)
                        if matches!(fs::symlink_metadata(&path),
                        Err(error) if error.kind() == io::ErrorKind::NotFound) =>
                    {
                        ()
                    }
                    Err(error) => failures.push(format!("{}: {error}", path.display())),
                }
            }
        }
        if failures.is_empty() {
            Ok(count)
        } else {
            Err(format!(
                "removed {count}, preserved: {}",
                failures.join("; ")
            ))
        }
    }

    struct RetainedEndpoint {
        snapshot: Value,
        side: &'static str,
        context_digest: String,
        _pair_guard: Option<Guard>,
    }

    fn prior_endpoint(
        root: &Path,
        context_path: &str,
        base: &str,
        profile: &str,
        config: &Value,
    ) -> Result<Option<RetainedEndpoint>, String> {
        let context = no_symlink_parents(root, context_path)?;
        let bytes = match fs::read(context) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.to_string()),
        };
        let context: Value = decode(&bytes)?;
        let Some(pair_path) = context["retained_inputs"].as_str() else {
            return Ok(None);
        };
        crate::prepared::artifact_path(pair_path)?;
        let guard = retention::read_guard(root, pair_path)?;
        let pair: Value =
            decode(&fs::read(no_symlink_parents(root, pair_path)?).map_err(|e| e.to_string())?)?;
        let configured = digest(config)?;
        for side in ["candidate", "base"] {
            let end = &pair[side];
            if super::endpoint_matches(
                end["commit"].as_str(),
                end["config_path"].as_str(),
                base,
                profile,
            ) && end["config_digest"] == configured
            {
                return Ok(Some(RetainedEndpoint {
                    snapshot: end.clone(),
                    side,
                    context_digest: digest(&context)?,
                    _pair_guard: guard,
                }));
            }
        }
        Ok(None)
    }

    // Runner publishes the latest complete local report at this path. Its request
    // contains the exact pair read by the judges and the preparation's scope.
    fn full_baseline(
        root: &Path,
        retained: &RetainedEndpoint,
        captured: &Value,
        selected_config: &str,
    ) -> Result<bool, String> {
        let path = ".chrono-harness/state/report.json";
        let bytes = match fs::read(no_symlink_parents(root, path)?) {
            Ok(bytes) => bytes,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
            Err(error) => return Err(error.to_string()),
        };
        let report: Value = decode(&bytes)?;
        let prior = &retained.snapshot;
        let preparation = &report["preparation"]["result"];
        if !super::full_local_baseline(
            report["context_digest"] == retained.context_digest,
            report[retained.side] == prior["commit"],
            report["status"].as_str(),
            report["scope"] == "configured-judges",
            preparation["source"] == "local",
            preparation.get("scope") == Some(&Value::Null),
        ) {
            return Ok(false);
        }
        if report["request"]["config_path"] != prior["config_path"]
            || report["request"]["observations"]["retained"][retained.side] != *prior
            || prior["selection"]["platform"] != captured["selection"]["platform"]
            || (prior.get("selection").is_some()
                && prior["effective_config_path"] != selected_config)
        {
            return Err("E_INPUT_IDENTITY: retained baseline differs from the successful local report or current platform".into());
        }
        Ok(true)
    }

    fn tool_input<'a>(config: &'a Value, program: &str) -> Option<&'a Value> {
        config["environment"]["inputs"]
            .as_array()?
            .iter()
            .find(|input| input["location"] == program && input["sha256"].is_string())
    }

    // A checkout created for an upgrade may have no previous pair. The creation receipt
    // identifies the source checkout. Its installation is eligible only as fixed file data.
    fn source_installation(
        source: &Path,
        name: &str,
        declared: &str,
    ) -> Result<Option<PathBuf>, String> {
        let link = no_symlink_parents(source, ".chrono-harness/bin")?.join(name);
        let file = match fs::canonicalize(&link) {
            Ok(file) => file,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                return Err(format!(
                    "read baseline installation {}: {e}",
                    link.display()
                ));
            }
        };
        let metadata = fs::metadata(&file).map_err(|e| e.to_string())?;
        if !metadata.is_file() {
            return Ok(None);
        }
        let (observed, length) = file_identity(&file)?;
        Ok(super::pinned_file_matches(declared, &observed, metadata.len(), length).then_some(file))
    }

    /// A retained file is baseline data; capture still invokes the current producers.
    fn link_installed_tools(
        runner: &mut Runner,
        root: &Path,
        checkout: &Path,
        source_root: Option<&Path>,
        baseline: &Value,
        candidate: &Value,
        context_path: &str,
        base: &str,
        profile: &str,
    ) -> Result<Option<RetainedEndpoint>, String> {
        let mut retained = None;
        let mut source_registered = None;
        for tool in baseline["tools"]
            .as_array()
            .ok_or("missing baseline tools")?
        {
            let program = tool["program"].as_str().ok_or("missing tool program")?;
            let Some(name) = program.strip_prefix(".chrono-harness/bin/") else {
                continue;
            };
            if name.is_empty() || name.contains('/') || matches!(name, "." | "..") {
                return Err(format!("invalid installed tool path: {program}"));
            }
            let mut target = root.join(program);
            if let Some(input) = tool_input(baseline, program).filter(|pinned| {
                tool_input(candidate, program).and_then(|x| x["sha256"].as_str())
                    != pinned["sha256"].as_str()
            }) {
                let expected = input["sha256"].as_str().unwrap();
                let id = input["id"].as_str().ok_or("baseline tool input ID")?;
                if retained.is_none() {
                    retained = prior_endpoint(root, context_path, base, profile, baseline)?;
                }
                if let Some(original) = retained
                    .as_ref()
                    .filter(|end| end.snapshot["files"].get(id).is_some())
                {
                    let receipt = &original.snapshot["files"][id];
                    let address = receipt["blob"]
                        .as_str()
                        .ok_or_else(|| format!("E_INPUT_IDENTITY: {id}: missing baseline blob"))?;
                    crate::prepared::artifact_path(address)?;
                    target = no_symlink_parents(root, address)?;
                    let (observed, length) = file_identity(&target)
                        .map_err(|e| format!("E_INPUT_IDENTITY: {id}: {e}"))?;
                    if !super::retained_tool_matches(
                        expected,
                        receipt["sha256"].as_str(),
                        &observed,
                        receipt["length"].as_u64(),
                        length,
                    ) {
                        return Err(format!(
                            "E_INPUT_IDENTITY: {id}: retained baseline blob differs"
                        ));
                    }
                } else if let Some(source) = source_root {
                    let registered = match source_registered {
                        Some(known) => known,
                        None => {
                            let known = runner
                                .inventory(root)?
                                .iter()
                                .any(|row| row.get("worktree").map(Path::new) == Some(source));
                            source_registered = Some(known);
                            known
                        }
                    };
                    if registered {
                        if let Some(original) = source_installation(source, name, expected)? {
                            target = original;
                        }
                    }
                }
            }
            if !target.try_exists().map_err(|e| e.to_string())? {
                continue;
            }
            let dest = no_symlink_parents(checkout, program)?;
            fs::create_dir_all(dest.parent().unwrap()).map_err(|e| e.to_string())?;
            symlink(target.canonicalize().map_err(|e| e.to_string())?, dest)
                .map_err(|e| format!("bind baseline tool {program}: {e}"))?;
        }
        Ok(retained)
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
        source_root: Option<&Path>,
        profile: &str,
        context_path: &str,
        base: &str,
        candidate: &str,
        config: &Value,
        scope: Option<&Scope>,
        program: &str,
        token: &str,
        report: &mut Value,
    ) -> Result<(String, Option<Guard>), String> {
        let base_config =
            crate::host_config::read_policy(profile, true, |path| r.blob(root, base, path))?;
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
        let stage = InputWorkspace::allocate(root)?;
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
            let selector = super::input_capture_scope(
                scope.is_some(),
                scope.and_then(|scope| match scope {
                    Scope::Unit { unit } => Some(unit.as_str()),
                    Scope::Collect { .. } => None,
                }),
            );
            let args = |historical| {
                super::capture_arguments(historical, root_arg, profile, base, candidate, selector)
            };
            let _candidate_guard =
                inputs.produce(root, &args(false), &snapshot, token, report)?;
            let candidate_snapshot: Value = decode(
                &fs::read(no_symlink_parents(root, &snapshot)?).map_err(|e| e.to_string())?,
            )?;
            let old_inputs = baseline["environment"]["inputs"].as_array();
            let new_inputs = config["environment"]["inputs"].as_array();
            let package_changed = old_inputs.zip(new_inputs).is_some_and(|(old, new)| {
                old.iter()
                    .any(|input| input.get("relative_to_tool").is_some() && !new.contains(input))
            });
            let retained = if scope.is_none() && package_changed {
                prior_endpoint(root, context_path, base, profile, baseline)?
            } else {
                None
            };
            let reusable = match retained.as_ref() {
                Some(original)
                    if full_baseline(
                        root,
                        original,
                        &candidate_snapshot,
                        &base_config.selected,
                    )? =>
                {
                    Some(original)
                }
                _ => None,
            };
            let base_file;
            let base_root;
            let _base_guard;
            if let Some(original) = reusable {
                base_file = format!("{relative}/baseline.json");
                base_root = root;
                fs::write(
                    no_symlink_parents(root, &base_file)?,
                    serde_json::to_vec(&original.snapshot).map_err(|e| e.to_string())?,
                )
                .map_err(|e| e.to_string())?;
                _base_guard = None;
                report["retained_base_context_digest"] = json!(original.context_digest);
            } else {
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
                let _retained = link_installed_tools(
                    r,
                    root,
                    &checkout,
                    source_root,
                    baseline,
                    config,
                    context_path,
                    base,
                    profile,
                )?;
                base_file = BASE_SNAPSHOT.to_owned();
                base_root = checkout.as_path();
                _base_guard = inputs.produce(base_root, &args(true), &base_file, token, report)?;
            }
            let mut keys = Vec::new();
            for (cwd, file, oid) in [
                (base_root, base_file.as_str(), base),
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
                    base_root.to_str().ok_or("non-UTF-8 baseline root")?,
                    "--base-snapshot",
                    &base_file,
                    "--candidate-snapshot",
                    &snapshot,
                ],
                &pair,
                token,
                report,
            )?;
            Ok((pair, guard))
        })();
        report["input_workspace_disposal"] = match stage.finish(result.is_ok()) {
            Ok(removed) => json!({"removed":removed}),
            Err(error) => json!({"error":error}),
        };
        result
    }
}
