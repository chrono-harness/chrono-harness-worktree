//! Git checkpoint and fast-forward publication for host-managed worktrees.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Git diff reports an unchanged index with 0 and staged changes with 1.
pub fn checkpoint_change(diff_exit: i32) -> (changed: Option<bool>)
    ensures changed == (if diff_exit == 0 { Some(false) }
                        else if diff_exit == 1 { Some(true) } else { None }),
{
    match diff_exit { 0 => Some(false), 1 => Some(true), _ => None }
}

/// Classify a tip after Git confirms it retains the requested commit.
pub fn retained_relation(equal: bool) -> (relation: &'static str)
    ensures equal ==> relation@ == "equal"@,
            !equal ==> relation@ == "ancestor"@,
{
    if equal { "equal" } else { "ancestor" }
}

/// The compatibility caller explicitly snapshots the current branch before checking
/// the publication branch. Every local snapshot requires joined writers.
pub fn finalize_checkpoint_allowed(joined: bool, matching_branch: bool, snapshot_before_refusal: bool) -> (allowed: bool)
    ensures allowed == (joined && (matching_branch || snapshot_before_refusal)),
{
    joined && (matching_branch || snapshot_before_refusal)
}

/// A finalization can publish only after its writers join and its branch matches.
pub fn finalization_allowed(joined: bool, matching_branch: bool) -> (allowed: bool)
    ensures allowed == (joined && matching_branch),
{
    joined && matching_branch
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    bootstrap_git, bootstrap_git_with_timeout, committed_configuration, git_common_dir,
    require_common_dir, run, summary,
};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::facts::full_oid;
    use crate::process::{CommandSpec, run_process};
    use crate::start::{CheckoutIdentity, Runner};
    use serde_json::{Value, json};
    use std::collections::BTreeMap;
    use std::ffi::OsString;
    use std::fs;
    use std::os::unix::ffi::OsStringExt;
    use std::path::{Path, PathBuf};

    const CONFIG: &str = ".chrono-harness/worktree.json";

    enum Operation<'a> {
        Checkpoint { file: &'a str, wait: bool },
        Publish { branch: &'a str, revision: &'a str },
        Finalize { branch: &'a str, joined: bool },
        Stale(&'a str),
    }

    pub(crate) fn bootstrap_git(root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
        bootstrap_git_with_timeout(root, args, 30)
    }

    pub(crate) fn bootstrap_git_with_timeout(
        root: &Path,
        args: &[&str],
        timeout_seconds: u64,
    ) -> Result<Vec<u8>, String> {
        let bootstrap = CommandSpec {
            program: "git".into(),
            args: args.iter().map(|arg| (*arg).to_owned()).collect(),
            env: BTreeMap::from([(
                "PATH".into(),
                std::env::var("PATH").map_err(|e| e.to_string())?,
            )]),
            timeout_seconds,
            output_limit_bytes: 1024 * 1024,
        };
        let result = run_process(root, &bootstrap, &[])?;
        if result.exit_code != 0 {
            return Err(result.stderr);
        }
        Ok(result.stdout_bytes)
    }

    pub(crate) fn git_common_dir(root: &Path, target: Option<&str>) -> Result<PathBuf, String> {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        let mut args = vec!["--no-replace-objects"];
        if let Some(target) = target {
            args.extend(["-C", target]);
        }
        args.extend(["rev-parse", "--path-format=absolute", "--git-common-dir"]);
        let common = bootstrap_git(root, &args)?;
        let path = common
            .strip_suffix(b"\n")
            .ok_or("invalid Git common directory")?;
        Path::new(OsStr::from_bytes(path))
            .canonicalize()
            .map_err(|e| e.to_string())
    }

    pub(crate) fn require_common_dir(args: &[String]) -> crate::CliOutput {
        let invalid = |reason: &str, detail: &str| crate::CliOutput {
            exit_code: 2,
            stdout: String::new(),
            stderr: format!("{}\n", json!({"reason":reason, "detail":detail})),
        };
        let [source, anchor, path, target] = args else {
            return invalid(
                "usage",
                "expected --anchor CHECKOUT or --common-dir DIR followed by --path TARGET",
            );
        };
        if path != "--path" || !matches!(source.as_str(), "--anchor" | "--common-dir") {
            return invalid(
                "usage",
                "expected --anchor CHECKOUT or --common-dir DIR followed by --path TARGET",
            );
        }
        // Both Git observations must describe the supplied directories.
        for name in [
            "GIT_DIR",
            "GIT_COMMON_DIR",
            "GIT_WORK_TREE",
            "GIT_INDEX_FILE",
        ] {
            if std::env::var_os(name).is_some() {
                return invalid("environment", name);
            }
        }
        let anchor = Path::new(anchor);
        let expected = if source == "--anchor" {
            git_common_dir(anchor, None)
        } else if anchor.is_dir() {
            anchor.canonicalize().map_err(|e| e.to_string())
        } else {
            Err("expected a directory".into())
        };
        let expected = match expected {
            Ok(expected) => expected,
            Err(e) => return invalid("anchor", &e),
        };
        let target = Path::new(target);
        if !target.is_dir() {
            return invalid("path", "target directory is unavailable");
        }
        let target = match std::path::absolute(target) {
            Ok(target) => target,
            Err(e) => return invalid("path", &e.to_string()),
        };
        let Some(target) = target.to_str() else {
            return invalid("encoding", "target path must be UTF-8");
        };
        // Resolve Git in the independent anchor for both invocations. A relative PATH
        // entry in an unchecked target must never select the observation program.
        let actual = match git_common_dir(anchor, Some(target)) {
            Ok(actual) => actual,
            Err(e) => return invalid("repository", &e),
        };
        let code = crate::facts::common_dir_exit(
            actual.as_os_str().as_encoded_bytes(),
            expected.as_os_str().as_encoded_bytes(),
        );
        let (Some(actual), Some(expected)) = (actual.to_str(), expected.to_str()) else {
            return invalid("encoding", "common directory paths must be UTF-8");
        };
        crate::CliOutput {
            exit_code: code,
            stdout: format!(
                "{}\n",
                json!({"common_dir":actual, "expected_common_dir":expected})
            ),
            stderr: String::new(),
        }
    }

    pub(crate) fn committed_configuration(root: &Path) -> Result<(crate::Config, Vec<u8>), String> {
        // A checkpoint may include edits to its own configuration.
        let bytes = bootstrap_git(
            root,
            &[
                "--no-replace-objects",
                "cat-file",
                "blob",
                &format!("HEAD:{CONFIG}"),
            ],
        )
        .map_err(|error| format!("could not read committed worktree policy: {error}"))?;
        crate::parse_configuration(bytes)
    }

    pub(crate) fn summary(args: &[String]) -> crate::CliOutput {
        let failure = match run_with_options(args, true) {
            Ok(report)
                if matches!(
                    report["status"].as_str(),
                    Some("committed" | "unchanged" | "confirmed")
                ) =>
            {
                let fields: &[&str] = if report["event"] == "worktree_checkpoint" {
                    &["event", "status", "branch", "parent", "commit"]
                } else {
                    &[
                        "event",
                        "status",
                        "remote",
                        "endpoint",
                        "branch",
                        "required_commit",
                        "observed_tip",
                        "relation",
                    ]
                };
                let receipt: serde_json::Map<String, Value> = fields
                    .iter()
                    .map(|&name| (name.to_owned(), report[name].clone()))
                    .collect();
                return crate::CliOutput {
                    exit_code: 0,
                    stdout: format!("{}\n", Value::Object(receipt)),
                    stderr: String::new(),
                };
            }
            Ok(report) => report["error"]
                .as_str()
                .unwrap_or("worktree operation failed")
                .to_owned(),
            Err(error) => error,
        };
        let reason = match failure.as_str() {
            "checkpoint requires an attached branch" => "checkpoint_current_branch_required",
            "unmerged index" => "unmerged_index",
            "publication branch differs from current checkout" => "publication_branch_mismatch",
            "publication commit is outside the current branch" => {
                "publication_commit_outside_branch"
            }
            other => other,
        };
        crate::CliOutput {
            exit_code: 73,
            stdout: String::new(),
            stderr: format!("WORKTREE_RETAINED {reason}\n"),
        }
    }

    pub(crate) fn run(args: &[String]) -> Result<Value, String> {
        run_with_options(args, false)
    }

    fn run_with_options(args: &[String], snapshot_before_refusal: bool) -> Result<Value, String> {
        let args: Vec<_> = args.iter().map(String::as_str).collect();
        let (root, operation, status) = match args.as_slice() {
            [
                "checkpoint",
                "--host-root",
                root,
                "--message-file",
                file,
                options @ ..,
            ] if options.is_empty() || options == ["--wait-for-maintenance"] => (
                root,
                Operation::Checkpoint {
                    file,
                    wait: !options.is_empty(),
                },
                "committed",
            ),
            [
                "publish",
                "--host-root",
                root,
                "--branch",
                branch,
                "--commit",
                revision,
            ] => (root, Operation::Publish { branch, revision }, "confirmed"),
            [
                "finalize",
                "--host-root",
                root,
                "--branch",
                branch,
                "--writers-joined",
                joined @ ("0" | "1"),
            ] => (
                root,
                Operation::Finalize {
                    branch,
                    joined: *joined == "1",
                },
                "confirmed",
            ),
            ["mark-stale", "--host-root", root, "--path", target] => {
                (root, Operation::Stale(target), "stale")
            }
            _ => return Err("invalid host publication arguments".into()),
        };
        let root = Path::new(root).canonicalize().map_err(|e| e.to_string())?;
        let (config, bytes) = committed_configuration(&root)?;
        let policy = config
            .allocation
            .clone()
            .ok_or("host allocation locks are not declared")?;
        let remote = config.remote.clone();
        let target = match &operation {
            Operation::Stale(input) if !input.is_empty() => root.join(input),
            _ => root.clone(),
        }
        .canonicalize()
        .map_err(|e| e.to_string())?;
        crate::start::with_report(
            &root,
            CONFIG,
            config,
            &bytes,
            args[0],
            status,
            |r, _, report| {
                let invoking = r.checkout_identity(&root)?;
                if invoking.top.canonicalize().map_err(|e| e.to_string())? != root
                    || r.blob(&root, &invoking.head, CONFIG)? != bytes
                {
                    return Err("invoking checkout or committed policy changed".into());
                }
                let common = invoking.common.canonicalize().map_err(|e| e.to_string())?;
                let wait = matches!(operation, Operation::Checkpoint { wait: true, .. });
                let _leases = policy.checkout_leases(&common, &target, wait)?;
                let rows = r.inventory(&root)?;
                let id = r.checkout_identity(&target)?;
                let matching = rows
                    .iter()
                    .filter(|row| row.get("worktree").is_some_and(|p| Path::new(p) == target));
                let mut matching = matching.collect::<Vec<_>>();
                if matching.len() != 1 {
                    return Err("target must be registered in the invoking repository".into());
                }
                let row = matching.pop().unwrap();
                if matches!(operation, Operation::Checkpoint { .. })
                    && row.contains_key("detached")
                    && id.branch == "HEAD"
                {
                    return Err("checkpoint requires an attached branch".into());
                }
                if row.get("branch") != Some(&id.branch)
                    || row.get("HEAD") != Some(&id.head)
                    || id.common.canonicalize().map_err(|e| e.to_string())? != common
                    || id.top.canonicalize().map_err(|e| e.to_string())? != target
                {
                    return Err("worktree registration or attachment changed".into());
                }
                let branch = id
                    .branch
                    .strip_prefix("refs/heads/")
                    .ok_or("attached branch required")?;
                match operation {
                    Operation::Checkpoint { file, .. } => {
                        if id.head != invoking.head && r.blob(&target, &id.head, CONFIG)? != bytes {
                            return Err(
                                "committed checkpoint policy changed during acquisition".into()
                            );
                        }
                        checkpoint(r, &target, &id, file, report)?;
                    }
                    Operation::Publish {
                        branch: selected,
                        revision,
                    } => {
                        if branch != selected {
                            return Err("publication branch differs from current checkout".into());
                        }
                        let commit = r.oid(&target, &format!("{revision}^{{commit}}"))?;
                        publish(r, &target, &common, &remote, branch, &commit, report)?;
                    }
                    Operation::Finalize {
                        branch: selected,
                        joined,
                    } => {
                        let matching_branch = branch == selected;
                        if !super::finalize_checkpoint_allowed(
                            joined,
                            matching_branch,
                            snapshot_before_refusal,
                        ) {
                            return Err(
                                "finalization requires joined writers and a matching branch".into(),
                            );
                        }
                        let commit = checkpoint(r, &target, &id, "", report)?;
                        if !super::finalization_allowed(joined, matching_branch) {
                            return Err("publication branch differs from current checkout".into());
                        }
                        publish(r, &target, &common, &remote, branch, &commit, report)?;
                    }
                    Operation::Stale(_) => {
                        if rows
                            .first()
                            .and_then(|row| row.get("worktree"))
                            .is_some_and(|p| Path::new(p) == target)
                        {
                            return Err("main worktree cannot be returned".into());
                        }
                        let key = policy.stale_key(branch)?;
                        r.git(
                            &root,
                            &["config", "--local", "--replace-all", &key, &id.head],
                        )?;
                        report["event"] = json!("worktree_stale");
                        report["path"] = json!(target);
                        report["branch"] = json!(branch);
                        report["head"] = json!(id.head);
                    }
                }
                Ok(())
            },
        )
    }

    fn checkpoint(
        r: &mut Runner,
        path: &Path,
        id: &CheckoutIdentity,
        file: &str,
        report: &mut Value,
    ) -> Result<String, String> {
        let message = if file.is_empty() {
            b"Checkpoint working tree before publication\n".to_vec()
        } else {
            let message_path = path.join(file);
            fs::read(&message_path)
                .map_err(|error| format!("{}: {error}", message_path.display()))?
        };
        if !r.git(path, &["ls-files", "--unmerged", "-z"])?.is_empty() {
            return Err("unmerged index".into());
        }
        r.git(path, &["add", "-A", "--", "."])?;
        let diff = r.command(path, &["diff", "--cached", "--quiet", "--exit-code"])?;
        let status = match super::checkpoint_change(diff.exit_code) {
            Some(false) => "unchanged",
            Some(true) => {
                let result = r.input(path, &["commit", "-F", "-"], &message)?;
                if result.exit_code != 0 {
                    return Err(format!("Git commit failed: {}", result.stderr));
                }
                "committed"
            }
            None => return Err(format!("Git index comparison failed: {}", diff.stderr)),
        };
        let after = r.checkout_identity(path)?;
        if after.branch != id.branch {
            return Err("checkout branch changed during checkpoint".into());
        }
        report["event"] = json!("worktree_checkpoint");
        report["checkpoint"] = json!(status);
        report["commit"] = json!(after.head);
        report["parent"] = json!(id.head);
        report["branch"] = json!(id.branch);
        Ok(after.head)
    }

    fn file_url_path(url: &str) -> Result<PathBuf, String> {
        let path = url.strip_prefix("file://").ok_or("expected file URL")?;
        let path = path
            .strip_prefix("localhost/")
            .map(|p| format!("/{p}"))
            .unwrap_or_else(|| path.to_string());
        if !path.starts_with('/') {
            return Err("file remote must be local".into());
        }
        let mut input = path.bytes();
        let mut decoded = Vec::new();
        while let Some(byte) = input.next() {
            if byte == b'%' {
                let mut digit = || {
                    input
                        .next()
                        .and_then(|b| (b as char).to_digit(16))
                        .ok_or("invalid file remote encoding")
                };
                decoded.push((digit()? * 16 + digit()?) as u8);
            } else {
                decoded.push(byte);
            }
        }
        Ok(OsString::from_vec(decoded).into())
    }

    fn endpoint(
        r: &mut Runner,
        path: &Path,
        common: &Path,
        remote: &str,
    ) -> Result<String, String> {
        let urls = r.text(
            path,
            &["remote", "get-url", "--push", "--all", "--", remote],
        )?;
        let mut lines = urls.lines();
        let url = lines
            .next()
            .filter(|u| !u.is_empty())
            .ok_or("push endpoint is empty")?;
        if lines.next().is_some() {
            return Err("publication requires one push endpoint".into());
        }
        let local = if url.starts_with("file://") {
            Some(file_url_path(url)?)
        } else if !url.contains(':')
            || url.starts_with('/')
            || url.starts_with("./")
            || url.starts_with("../")
        {
            Some(path.join(url))
        } else {
            None
        };
        if let Some(local) = local {
            let local = local.canonicalize().map_err(|e| e.to_string())?;
            let git_common = r.text(
                &local,
                &["rev-parse", "--path-format=absolute", "--git-common-dir"],
            )?;
            if Path::new(git_common.trim_end())
                .canonicalize()
                .map_err(|e| e.to_string())?
                == common
            {
                return Err("publication remote is the local repository".into());
            }
            return local
                .into_os_string()
                .into_string()
                .map_err(|_| "non-UTF8 remote".into());
        }
        Ok(url.to_owned())
    }

    fn remote_tip(
        r: &mut Runner,
        path: &Path,
        url: &str,
        reference: &str,
    ) -> Result<Option<String>, String> {
        let observed = r.command(
            path,
            &["ls-remote", "--exit-code", "--heads", "--", url, reference],
        )?;
        if observed.exit_code == 2 && observed.stdout_bytes.is_empty() {
            return Ok(None);
        }
        if observed.exit_code != 0 {
            return Err(format!("remote observation failed: {}", observed.stderr));
        }
        let output = String::from_utf8(observed.stdout_bytes).map_err(|e| e.to_string())?;
        let (oid, name) = output
            .strip_suffix('\n')
            .unwrap_or(&output)
            .split_once('\t')
            .ok_or("invalid remote advertisement")?;
        if name != reference {
            return Err("unexpected remote branch advertisement".into());
        }
        full_oid(oid)?;
        Ok(Some(oid.to_owned()))
    }

    fn ancestor(r: &mut Runner, path: &Path, commit: &str, tip: &str) -> Result<bool, String> {
        let result = r.command(path, &["merge-base", "--is-ancestor", commit, tip])?;
        match result.exit_code {
            0 => Ok(true),
            1 => Ok(false),
            _ => Err(format!(
                "Git ancestry observation failed: {}",
                result.stderr
            )),
        }
    }

    fn retained(
        r: &mut Runner,
        path: &Path,
        url: &str,
        reference: &str,
        commit: &str,
    ) -> Result<Option<String>, String> {
        let Some(tip) = remote_tip(r, path, url, reference)? else {
            return Ok(None);
        };
        if tip == commit {
            return Ok(Some(tip));
        }
        r.git(
            path,
            &[
                "fetch",
                "--no-write-fetch-head",
                "--no-tags",
                "--",
                url,
                &tip,
            ],
        )?;
        Ok(ancestor(r, path, commit, &tip)?.then_some(tip))
    }

    fn publish(
        r: &mut Runner,
        path: &Path,
        common: &Path,
        remote: &str,
        branch: &str,
        commit: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        let reference = format!("refs/heads/{branch}");
        r.git(path, &["check-ref-format", &reference])?;
        if !ancestor(r, path, commit, "HEAD")? {
            return Err("publication commit is outside the current branch".into());
        }
        let url = endpoint(r, path, common, remote)?;
        let tip = match retained(r, path, &url, &reference, commit)? {
            Some(tip) => tip,
            None => {
                r.git(
                    path,
                    &["push", "--", &url, &format!("{commit}:{reference}")],
                )?;
                retained(r, path, &url, &reference, commit)?
                    .ok_or("remote does not retain the published commit")?
            }
        };
        report["event"] = json!("worktree_publication");
        report["remote"] = json!(remote);
        report["endpoint"] = json!(url);
        report["branch"] = json!(branch);
        report["required_commit"] = json!(commit);
        report["observed_tip"] = json!(tip);
        report["relation"] = json!(super::retained_relation(tip == commit));
        Ok(())
    }
}
