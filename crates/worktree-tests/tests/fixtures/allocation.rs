//! Physical checkout state and isolated production CLI calls for allocation tests.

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
    main: PathBuf,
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
        let mut command = Command::new(env::current_exe().unwrap());
        command
            .args(["--exact", self.test, "--nocapture"])
            .current_dir(&self.main)
            .env_clear()
            .env("PATH", self.base.join("bin"))
            .env("HOME", self.base.join("home"))
            .env(CHILD, &self.base)
            .env(REQUEST, serde_json::to_string(&args).unwrap());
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
