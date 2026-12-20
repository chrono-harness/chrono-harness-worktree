//! Physical checkout state and isolated CLI calls for allocation and default-branch sync.

use vstd::prelude::*;

verus! {
fn has_report(raw: &str) -> (available: bool)
    ensures available == (raw@ != ""@),
{
    raw != ""
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    env, fs,
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

#[cfg(not(verus_keep_ghost))]
const CHILD: &str = "CHRONO_TEST_ALLOCATION_CHILD";
#[cfg(not(verus_keep_ghost))]
const REQUEST: &str = "CHRONO_TEST_ALLOCATION_REQUEST";
#[cfg(not(verus_keep_ghost))]
const IDENTITY: &str = "CHRONO_TEST_ATTRIBUTION_ID";
#[cfg(not(verus_keep_ghost))]
const FIRST_HEAD: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
#[cfg(not(verus_keep_ghost))]
pub const FETCHED: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
#[cfg(not(verus_keep_ghost))]
const POLICY: &str = ".chrono-harness/worktree.json";

#[cfg(not(verus_keep_ghost))]
pub fn run_child() -> bool {
    let Some(base) = env::var_os(CHILD).map(PathBuf::from) else {
        return false;
    };
    assert_eq!(env::var_os("PATH").unwrap(), base.join("bin"));
    assert_eq!(env::var_os("HOME").unwrap(), base.join("home"));
    let args: Vec<String> = serde_json::from_str(&env::var(REQUEST).unwrap()).unwrap();
    let out = chrono_worktree::run(&args);
    fs::write(
        base.join("response.json"),
        json!({"exit":out.exit_code,"stdout":out.stdout,"stderr":out.stderr}).to_string(),
    )
    .unwrap();
    true
}

#[cfg(not(verus_keep_ghost))]
pub struct Host {
    _temp: tempfile::TempDir,
    test: &'static str,
    pub base: PathBuf,
    pub main: PathBuf,
    pub common: PathBuf,
}

#[cfg(not(verus_keep_ghost))]
impl Host {
    pub fn new(test: &'static str, allocation: Value) -> Self {
        let temp = tempfile::tempdir().unwrap();
        let base = temp.path().canonicalize().unwrap();
        let main = base.join("source");
        let common = main.join(".git");
        fs::create_dir(base.join("home")).unwrap();
        fs::create_dir(base.join("bin")).unwrap();
        symlink(
            env!("CARGO_BIN_EXE_mock-allocation-git"),
            base.join("bin/git"),
        )
        .unwrap();
        fs::create_dir_all(common.join("refs/heads")).unwrap();
        fs::create_dir(common.join("worktrees")).unwrap();
        fs::create_dir(main.join(".chrono-harness")).unwrap();
        fs::write(common.join("HEAD"), "ref: refs/heads/dev\n").unwrap();
        fs::write(main.join("pin"), "one").unwrap();
        let host = Self {
            _temp: temp,
            test,
            base,
            main,
            common,
        };
        host.commit_policy(FIRST_HEAD, allocation);
        host
    }

    pub fn commit_policy(&self, head: &str, allocation: Value) {
        let mut config = json!({
            "schema":"chrono-worktree-config/v3",
            "host_config":".chrono-harness/config.json",
            "remote":"origin",
            "git":{"program":"git"},
            "environment":{"inherit":["PATH","HOME"],"values":{"GIT_TERMINAL_PROMPT":"0","GIT_CONFIG_PARAMETERS":"'core.fsmonitor'='true'"}},
            "timeout_seconds":30,
            "output_limit_bytes":1048576,
            "report_directory":".chrono-harness/state/worktrees/",
            "allocation":{
                "namespace":"lane","kinds":["math"],"pins":["pin"],"stale_config_key":"worktreeStaleHead",
                "reuse_after_seconds":14400,"maximum_age_seconds":21600,"minimum_available_percent":0,
                "maintenance_lock":"worktree-maintenance/lock","initialization_locks":"worktree-initialization"
            }
        });
        config["allocation"]
            .as_object_mut()
            .unwrap()
            .extend(allocation.as_object().unwrap().clone());
        let objects = self.common.join("fixture-commits").join(head);
        fs::create_dir_all(&objects).unwrap();
        let bytes = serde_json::to_vec(&config).unwrap();
        fs::write(self.main.join(POLICY), &bytes).unwrap();
        fs::write(objects.join("worktree.json"), bytes).unwrap();
        fs::copy(self.main.join("pin"), objects.join("pin")).unwrap();
        let timestamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs();
        fs::write(objects.join("timestamp"), format!("{timestamp}\n")).unwrap();
        fs::write(self.common.join("refs/heads/dev"), format!("{head}\n")).unwrap();
    }

    pub fn mark_stale(&self, branch: &str, head: &str) {
        let marker = self.common.join("fixture-stale").join(branch);
        fs::create_dir_all(marker.parent().unwrap()).unwrap();
        fs::write(marker, format!("{head}\n")).unwrap();
    }

    pub fn sync_case(test: &'static str, scenario: &str) -> Self {
        let host = Self::new(test, json!({}));
        let config = host.main.join(POLICY);
        let mut policy: Value = serde_json::from_slice(&fs::read(&config).unwrap()).unwrap();
        policy["remote"] = json!("upstream");
        if scenario == "disabled" {
            policy["sync_default_branch"] = json!(false);
        }
        let policy = serde_json::to_vec(&policy).unwrap();
        let commits = host.common.join("fixture-commits");
        fs::write(&config, &policy).unwrap();
        fs::write(commits.join(FIRST_HEAD).join("worktree.json"), &policy).unwrap();
        let tip = if matches!(scenario, "current" | "matching" | "branch-changed") {
            FIRST_HEAD
        } else {
            fs::create_dir(commits.join(FETCHED)).unwrap();
            fs::write(commits.join(FETCHED).join("pin"), "two").unwrap();
            fs::write(commits.join(FETCHED).join("worktree.json"), policy).unwrap();
            FETCHED
        };
        fs::write(host.common.join("fixture-upstream"), tip).unwrap();
        fs::write(host.common.join("fixture-sync-case"), scenario).unwrap();
        if matches!(
            scenario,
            "unchecked"
                | "matching"
                | "dirty-other"
                | "attached"
                | "busy"
                | "diverged"
                | "branch-changed"
                | "dirty-hook"
        ) {
            fs::write(
                host.common.join("refs/heads/other"),
                format!("{FIRST_HEAD}\n"),
            )
            .unwrap();
            fs::write(host.common.join("HEAD"), "ref: refs/heads/other\n").unwrap();
        }
        match scenario {
            "dirty" | "dirty-other" | "assume-unchanged" => {
                fs::write(host.main.join("pin"), "local edits").unwrap();
            }
            "detached" => fs::write(host.common.join("HEAD"), format!("{FIRST_HEAD}\n")).unwrap(),
            "rebase" => fs::create_dir(host.common.join("rebase-merge")).unwrap(),
            "attached" => {
                let linked = host.base.join("task");
                let admin = host.common.join("worktrees/task");
                fs::create_dir(&linked).unwrap();
                fs::create_dir(&admin).unwrap();
                fs::write(admin.join("gitdir"), format!("{}/.git\n", linked.display())).unwrap();
                fs::write(admin.join("HEAD"), "ref: refs/heads/dev\n").unwrap();
                fs::write(
                    linked.join(".git"),
                    format!("gitdir: {}\n", admin.display()),
                )
                .unwrap();
                fs::write(linked.join("pin"), "task edits").unwrap();
            }
            _ => {}
        }
        host
    }

    pub fn invoke(
        &self,
        path: &Path,
        name: &str,
        options: &[&str],
        identity: Option<&str>,
        exit: u8,
    ) -> Value {
        let mut args = [
            "allocate",
            "--host-root",
            self.main.to_str().unwrap(),
            "--kind",
            "math",
            "--name",
            name,
            "--path",
            path.to_str().unwrap(),
        ]
        .to_vec();
        args.extend_from_slice(options);
        self.call(&args, identity, exit)
    }

    pub fn sync_default(&self, exit: u8) -> Value {
        self.call(
            &["sync-default", "--host-root", self.main.to_str().unwrap()],
            None,
            exit,
        )
    }

    fn call(&self, args: &[&str], identity: Option<&str>, exit: u8) -> Value {
        let mut command = Command::new(env::current_exe().unwrap());
        command
            .args(["--exact", self.test, "--nocapture"])
            .current_dir(&self.main)
            .env_clear()
            .env("PATH", self.base.join("bin"))
            .env("HOME", self.base.join("home"))
            .env(CHILD, &self.base)
            .env(REQUEST, serde_json::to_string(args).unwrap());
        if let Some(identity) = identity {
            command.env(IDENTITY, identity);
        }
        let output = command.output().unwrap();
        let fixture_error = self.base.join("fixture-error");
        assert!(
            !fixture_error.exists(),
            "{}",
            fs::read_to_string(fixture_error).unwrap()
        );
        assert!(
            output.status.success(),
            "{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let response = self.base.join("response.json");
        let result: Value = serde_json::from_slice(&fs::read(&response).unwrap()).unwrap();
        fs::remove_file(response).unwrap();
        assert_eq!(result["exit"], exit, "{result}");
        if !has_report(result["stdout"].as_str().unwrap()) {
            return result["stderr"].clone();
        }
        serde_json::from_str(result["stdout"].as_str().unwrap()).unwrap()
    }
}
