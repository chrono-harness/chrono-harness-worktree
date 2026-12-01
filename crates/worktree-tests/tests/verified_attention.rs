//! 提醒分类的独立边界预期；Cargo 和 Verus 消费同一生产实现。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../worktree/src/verified_attention.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_worktree::verified_attention as policy;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_protocol_requires_the_matching_admission_contract() {
    let v1 = policy::snapshot_protocol("chrono-worktree-enrollment-state/v1", false);
    let v2 = policy::snapshot_protocol("chrono-worktree-enrollment-state/v2", true);
    let extra = policy::snapshot_protocol("chrono-worktree-enrollment-state/v1", true);
    let missing = policy::snapshot_protocol("chrono-worktree-enrollment-state/v2", false);
    let unknown = policy::snapshot_protocol("unknown", true);
    proof {
        reveal_strlit("chrono-worktree-enrollment-state/v1");
        reveal_strlit("chrono-worktree-enrollment-state/v2");
        reveal_strlit("unknown");
        assert("chrono-worktree-enrollment-state/v1"@[34] != "chrono-worktree-enrollment-state/v2"@[34]);
        assert("unknown"@.len() != "chrono-worktree-enrollment-state/v2"@.len());
    }
    assert(v1 is Unleased);
    assert(v2 is Kernel);
    assert(extra is Invalid);
    assert(missing is Invalid);
    assert(unknown is Invalid);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_owner_and_original_bytes_must_all_match() {
    let valid = policy::snapshot_owned(&policy::SnapshotProtocol::Kernel, true, true, true, true, true);
    let marker = policy::snapshot_owned(&policy::SnapshotProtocol::Kernel, false, true, true, true, true);
    let coordinator = policy::snapshot_owned(&policy::SnapshotProtocol::Kernel, true, false, true, true, true);
    let common = policy::snapshot_owned(&policy::SnapshotProtocol::Kernel, true, true, false, true, true);
    let address = policy::snapshot_owned(&policy::SnapshotProtocol::Kernel, true, true, true, false, true);
    let admission = policy::snapshot_owned(&policy::SnapshotProtocol::Kernel, true, true, true, true, false);
    let invalid = policy::snapshot_owned(&policy::SnapshotProtocol::Invalid, true, true, true, true, true);
    let unleased = policy::snapshot_owned(&policy::SnapshotProtocol::Unleased, true, true, true, true, false);
    assert(valid && unleased && !marker && !coordinator && !common && !address && !admission && !invalid);
    let stable = policy::snapshot_stable(true, true, true);
    let moved = policy::snapshot_stable(false, true, true);
    let changed_owner = policy::snapshot_stable(true, false, true);
    let changed_ledger = policy::snapshot_stable(true, true, false);
    assert(stable && !moved && !changed_owner && !changed_ledger);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn active_and_retained_work_still_need_attention() {
    let active = policy::classify("active", false, true, true, true, true, true, false);
    let retained = policy::classify("retained", false, true, true, true, true, true, true);
    let pending = policy::classify("terminal", false, true, true, true, true, true, true);
    proof {
        reveal_strlit("active"); reveal_strlit("retained");
        reveal_strlit("terminal"); reveal_strlit("disposed");
        assert("terminal"@[0] != "retained"@[0]);
    }
    assert(active is Active);
    assert(retained is Retained);
    assert(pending is TerminalPending);
    let a = policy::needs_attention(&active);
    let r = policy::needs_attention(&retained);
    let p = policy::needs_attention(&pending);
    assert(a && r && p);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn removal_requires_both_absences_and_a_terminal_handoff() {
    let removed = policy::classify("disposed", false, true, true, false, false, false, true);
    let physical = policy::classify("disposed", false, true, true, true, false, false, true);
    let git = policy::classify("disposed", false, true, true, false, true, false, true);
    let unfinished = policy::classify("disposed", false, true, true, false, false, false, false);
    assert(removed is Disposed);
    assert(physical is Unknown);
    assert(git is Unknown);
    assert(unfinished is Unknown);
    let quiet = policy::needs_attention(&removed);
    let alert = policy::needs_attention(&physical);
    assert(!quiet && alert);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn unknown_unregistered_and_coordinator_are_distinct() {
    let unknown = policy::classify("active", false, false, true, true, true, true, false);
    let unattached = policy::classify("active", false, true, true, true, true, false, false);
    let unregistered = policy::classify("", false, true, false, true, true, false, false);
    let main = policy::classify("active", true, true, true, true, true, true, false);
    assert(unknown is Unknown);
    assert(unattached is Unknown);
    assert(unregistered is Unregistered);
    assert(main is Coordinator);
    let a = policy::needs_attention(&unknown);
    let b = policy::needs_attention(&unregistered);
    let c = policy::needs_attention(&main);
    assert(a && b && !c);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn pending_agent_reminders_require_the_same_nonempty_creator_and_unfinished_cleanup() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("agent-A"); reveal_strlit("agent-B"); reveal_strlit("");
        assert("agent-A"@.len() == 7 && "agent-B"@.len() == 7 && ""@.len() == 0);
        assert("agent-A"@[6] != "agent-B"@[6]);
    }
    let own = policy::pending_for_agent("agent-A", "agent-A", true);
    let other = policy::pending_for_agent("agent-B", "agent-A", true);
    let disposed = policy::pending_for_agent("agent-A", "agent-A", false);
    let absent = policy::pending_for_agent("", "", true);
    assert(own && !other && !disposed && !absent);
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn host_pending_requires_a_current_claim_and_a_matching_release_marker() {
    let allocation = policy::agent_pending::current_allocation("agent:x","agent:x","refs/heads/a","refs/heads/a");
    let other = policy::agent_pending::current_allocation("agent:x","agent:x","refs/heads/b","refs/heads/a");
    let detached = policy::agent_pending::host_released(true,"","a","a");
    let stale = policy::agent_pending::host_released(true,"refs/heads/a","a","b");
    let released = policy::agent_pending::host_released(true,"refs/heads/a","a","a");
    let changed = policy::agent_pending::host_released(false,"refs/heads/a","a","a");
    let unknown = policy::agent_pending::complete_pending_view(true,1);
    proof { reveal_strlit("refs/heads/a"); reveal_strlit("refs/heads/b"); reveal_strlit("agent:x"); reveal_strlit("a"); reveal_strlit("b"); reveal_strlit(""); }
    assert(allocation && !other && !detached && !stale && released && !changed && !unknown);
    let command_line = policy::agent_pending::accept_identity_options(false);
    let double_declaration = policy::agent_pending::accept_identity_options(true);
    assert(command_line && !double_declaration);
    let fresh=policy::agent_pending::assign_creator(true,false,true);
    let historical=policy::agent_pending::assign_creator(false,false,true);
    let already=policy::agent_pending::assign_creator(true,true,true);
    let preserve=policy::agent_pending::replace_allocation(false,true);
    let claim=policy::agent_pending::replace_allocation(true,true);
    assert(fresh && !historical && !already && !preserve && claim);

}

}

#[cfg(not(verus_keep_ghost))]
#[test]
fn closing_the_maintenance_notice_reader_preserves_the_handoff() {
    use std::{env, fs, io, path::Path, process::Command};

    const CHILD_ROOT: &str = "CHRONO_TEST_MAINTENANCE_NOTICE_ROOT";
    if let Some(root) = env::var_os(CHILD_ROOT) {
        chrono_worktree::announce_maintenance(Path::new(&root), "published-handoff");
        return;
    }

    let host = tempfile::tempdir().unwrap();
    let config = host.path().join(".chrono-harness");
    fs::create_dir_all(config.join("state")).unwrap();
    fs::write(
        config.join("maintenance.json"),
        br#"{"schema":"chrono-unified-maintenance/v2","state_directory":".chrono-harness/state/automatic-cleanup-v2/","socket":".chrono-harness/state/maintenance.sock"}"#,
    )
    .unwrap();
    let mut child = Command::new(env::current_exe().unwrap());
    child
        .args([
            "--exact",
            "closing_the_maintenance_notice_reader_preserves_the_handoff",
            "--nocapture",
        ])
        .env_remove("CHRONO_MAINTENANCE_CONTEXT")
        .env(CHILD_ROOT, host.path());
    let visible = child.output().unwrap();
    assert!(visible.status.success());
    assert!(
        String::from_utf8(visible.stderr)
            .unwrap()
            .contains("wake-failed")
    );
    let (reader, writer) = io::pipe().unwrap();
    drop(reader);
    let closed = child.stderr(writer).output().unwrap();
    assert!(closed.status.success(), "child returned {}", closed.status);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn pending_view_reads_existing_records_and_preserves_branch_attribution() {
    use serde_json::{Value, json};
    use std::{
        env, fs,
        os::unix::fs::{MetadataExt, symlink},
        path::Path,
        process::Command,
        time::{Duration, Instant},
    };
    const ROOT: &str = "CHRONO_TEST_PENDING_CHECKOUT";
    if let Some(root) = env::var_os(ROOT) {
        let args = [
            "agent-pending",
            "--host-root",
            root.to_str().unwrap(),
            "--stale-key",
            "worktreeStaleHead",
            "--identity-env",
            "CHRONO_TEST_PENDING_EXPLICIT",
            "--identity-env",
            "CHRONO_TEST_PENDING_SESSION=codex",
            "--hint",
            "Maintain the selected checkout.",
        ]
        .map(String::from);
        let report = chrono_worktree::run(&args);
        assert_eq!(report.exit_code, 0, "{}", report.stderr);
        assert_eq!(report.stderr.matches("WORKTREE_AGENT_PENDING ").count(), 1);
        fs::write(
            env::var_os("CHRONO_TEST_PENDING_REPORT").unwrap(),
            report.stdout,
        )
        .unwrap();
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let base = temp.path().canonicalize().unwrap();
    let root = base.join("main");
    let topic = base.join("working tree");
    let report = base.join("report.json");
    let common = root.join(".git");
    let admin = common.join("worktrees/topic");
    let bin = base.join("bin");
    fs::create_dir_all(&admin).unwrap();
    fs::create_dir(&topic).unwrap();
    fs::create_dir(&bin).unwrap();
    symlink(env!("CARGO_BIN_EXE_mock-worktree-child"), bin.join("git")).unwrap();
    fs::write(topic.join(".git"), format!("gitdir: {}\n", admin.display())).unwrap();
    fs::write(
        admin.join("gitdir"),
        format!("{}\n", topic.join(".git").display()),
    )
    .unwrap();

    let head = "a".repeat(40);
    let configure_git = |marker: &str, branch: Option<&str>| {
        let detached = branch.is_none();
        let topic_branch = branch
            .map(|name| format!("branch {name}"))
            .unwrap_or_else(|| "detached".into());
        let inventory = format!(
            "worktree {}\0HEAD {head}\0branch refs/heads/main\0\0worktree {}\0HEAD {head}\0{topic_branch}\0\0",
            root.display(),
            topic.display()
        );
        let reply = |cwd: &Path, args: &[&str], code: i32, stdout: &str| json!({"cwd":cwd,"args":args,"code":code,"stdout":stdout});
        let marker_value = format!("branch.topic.worktreestalehead\n{marker}\0");
        let responses = [
            reply(
                &root,
                &["worktree", "list", "--porcelain", "-z"],
                0,
                &inventory,
            ),
            reply(
                &root,
                &["rev-parse", "--path-format=absolute", "--git-common-dir"],
                0,
                common.to_str().unwrap(),
            ),
            reply(
                &root,
                &[
                    "config",
                    "--local",
                    "--null",
                    "--get-regexp",
                    "^branch\\..*\\.worktreestalehead$",
                ],
                i32::from(marker.is_empty()),
                if marker.is_empty() { "" } else { &marker_value },
            ),
            reply(
                &topic,
                &["symbolic-ref", "--quiet", "HEAD"],
                i32::from(detached),
                branch.unwrap_or(""),
            ),
            reply(
                &topic,
                &["rev-parse", "--verify", "HEAD^{commit}"],
                0,
                &head,
            ),
        ];
        fs::write(
            bin.join("replies.json"),
            serde_json::to_vec(&responses).unwrap(),
        )
        .unwrap();
    };
    let view = |explicit: Option<&str>, session: Option<&str>| -> Value {
        let mut child = Command::new(env::current_exe().unwrap());
        child
            .args([
                "--exact",
                "pending_view_reads_existing_records_and_preserves_branch_attribution",
                "--nocapture",
            ])
            .env(ROOT, &root)
            .env("PATH", &bin)
            .env("HOME", &base)
            .env("CHRONO_TEST_PENDING_REPORT", &report)
            .env_remove("CHRONO_TEST_PENDING_EXPLICIT")
            .env_remove("CHRONO_TEST_PENDING_SESSION");
        if let Some(id) = explicit {
            child.env("CHRONO_TEST_PENDING_EXPLICIT", id);
        }
        if let Some(id) = session {
            child.env("CHRONO_TEST_PENDING_SESSION", id);
        }
        let out = child.output().unwrap();
        assert!(
            out.status.success(),
            "{} {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            !bin.join("unexpected").exists(),
            "unexpected Git invocation: {:?}",
            fs::read_to_string(bin.join("unexpected"))
        );
        serde_json::from_slice(&fs::read(&report).unwrap()).unwrap()
    };
    let meta = fs::metadata(&admin).unwrap();
    let record = admin.join("agent-state.json");
    let state = json!({"version":1,"registration":[meta.dev(),meta.ino()],"creator":"codex:creator","allocation":{"agent":"codex:claimant","branch":"refs/heads/topic"}});
    let attached = Some("refs/heads/topic");
    configure_git("", attached);
    let missing = view(None, Some("creator"));
    assert_eq!(missing["complete"], false);
    assert_eq!(missing["unknown"].as_array().unwrap().len(), 1);
    assert_eq!(missing["unknown"][0]["reason"], "creator_unknown");
    fs::write(&record, serde_json::to_vec(&state).unwrap()).unwrap();
    let creator = view(None, Some("creator"));
    assert_eq!(creator["complete"], true);
    assert_eq!(creator["pending"][0]["matched_by"], json!(["creator"]));
    assert_eq!(creator["pending"][0]["reason"], "no_stale_marker");
    assert_eq!(
        view(Some("codex:claimant"), Some("creator"))["pending"][0]["matched_by"],
        json!(["allocation"])
    );
    assert_eq!(
        view(Some("bad"), Some("creator"))["identity_reason"],
        "malformed:CHRONO_TEST_PENDING_EXPLICIT"
    );
    assert_eq!(view(None, None)["identity_reason"], "identity_absent");
    configure_git(&head, attached);
    assert_eq!(view(None, Some("creator"))["pending"], json!([]));
    configure_git("bad", attached);
    assert_eq!(
        view(None, Some("creator"))["pending"][0]["reason"],
        "stale_head_mismatch"
    );
    configure_git("bad", None);
    assert_eq!(
        view(None, Some("creator"))["pending"][0]["reason"],
        "detached_head"
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&fs::read(&record).unwrap()).unwrap()["allocation"],
        Value::Null
    );
    configure_git("bad", attached);
    assert_eq!(view(None, Some("claimant"))["pending"], json!([]));
    let lock = fs::File::open(&admin).unwrap();
    lock.try_lock().unwrap();
    assert_eq!(view(None, Some("creator"))["complete"], false);
    drop(lock);
    fs::write(&record, b"invalid").unwrap();
    assert_eq!(view(None, Some("creator"))["complete"], false);
    fs::remove_dir_all(&topic).unwrap();
    assert_eq!(view(None, Some("creator"))["complete"], false);
    fs::write(bin.join("timeout"), b"").unwrap();
    let start = Instant::now();
    let timed = view(None, Some("creator"));
    assert_eq!(timed["complete"], false);
    assert_eq!(
        timed["unknown"][0]["reason"],
        "agent_state_budget_exhausted"
    );
    assert!(start.elapsed() < Duration::from_secs(8));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn allocation_records_birth_claim_and_recovery_at_the_native_attachment() {
    use serde_json::{Value, json};
    use std::{
        env, fs,
        os::unix::fs::PermissionsExt,
        path::{Path, PathBuf},
        process::Command,
    };
    const ROOT: &str = "CHRONO_TEST_ATTRIBUTION_ROOT";
    if let Some(root) = env::var_os(ROOT) {
        let root = PathBuf::from(root);
        let path = env::var("CHRONO_TEST_ATTRIBUTION_PATH").unwrap();
        let name = env::var("CHRONO_TEST_ATTRIBUTION_NAME").unwrap();
        let mut args = [
            "allocate",
            "--host-root",
            root.to_str().unwrap(),
            "--kind",
            "math",
            "--name",
            &name,
            "--path",
            &path,
            "--base",
            "dev",
            "--selection",
            "exact",
            "--allow-low-disk",
            "1",
        ]
        .map(str::to_owned)
        .to_vec();
        if let Ok(options) = env::var("CHRONO_TEST_ATTRIBUTION_OPTIONS") {
            args.extend(options.split_whitespace().map(str::to_owned));
        }
        let result = chrono_worktree::run(&args);
        let response =
            json!({"exit":result.exit_code,"stdout":result.stdout,"stderr":result.stderr});
        fs::write(
            root.parent().unwrap().join("result.json"),
            serde_json::to_vec(&response).unwrap(),
        )
        .unwrap();
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let main = base.join("source");
    let topic = base.join("topic");
    fs::create_dir_all(main.join(".chrono-harness")).unwrap();
    let git = |dir: &Path, args: &[&str]| {
        let out = Command::new("git")
            .current_dir(dir)
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{args:?} {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap().trim_end().to_owned()
    };
    git(&main, &["init", "-b", "dev"]);
    git(&main, &["config", "user.name", "Fixture"]);
    git(&main, &["config", "user.email", "fixture@example.invalid"]);
    fs::write(main.join(".gitignore"), ".chrono-harness/state/\n").unwrap();
    fs::write(main.join("pin"), "one").unwrap();
    let mut config = json!({"schema":"chrono-worktree-config/v3","host_config":".chrono-harness/config.json","remote":"origin","git":{"program":"git"},"environment":{"inherit":["PATH","HOME"],"values":{"GIT_TERMINAL_PROMPT":"0"}},"timeout_seconds":30,"output_limit_bytes":1048576,"report_directory":".chrono-harness/state/worktrees/","allocation":{"namespace":"lane","kinds":["math"],"pins":["pin"],"stale_config_key":"worktreeStaleHead","reuse_after_seconds":14400,"maximum_age_seconds":21600,"minimum_available_percent":0,"maintenance_lock":"worktree-maintenance/lock","initialization_locks":"worktree-initialization","attribution_identity_env":["CHRONO_TEST_ATTRIBUTION_ID"]}});
    fs::write(
        main.join(".chrono-harness/worktree.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    git(&main, &["add", "."]);
    git(&main, &["commit", "-m", "source"]);
    let call = |dest: &Path, name: &str, id: Option<&str>, code: u8, options: &str| -> Value {
        let mut cmd = Command::new(env::current_exe().unwrap());
        cmd.args([
            "--exact",
            "allocation_records_birth_claim_and_recovery_at_the_native_attachment",
            "--nocapture",
        ])
        .env(ROOT, &main)
        .env("CHRONO_TEST_ATTRIBUTION_OPTIONS", options)
        .env("CHRONO_TEST_ATTRIBUTION_PATH", dest)
        .env("CHRONO_TEST_ATTRIBUTION_NAME", name)
        .env_remove("CHRONO_TEST_ATTRIBUTION_ID");
        if let Some(id) = id {
            cmd.env("CHRONO_TEST_ATTRIBUTION_ID", id);
        }
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let r: Value =
            serde_json::from_slice(&fs::read(base.join("result.json")).unwrap()).unwrap();
        assert_eq!(r["exit"], code, "{r}");
        if r["stdout"] == "" {
            return r["stderr"].clone();
        }
        serde_json::from_str(r["stdout"].as_str().unwrap()).unwrap()
    };
    let invoke =
        |dest: &Path, name: &str, id: Option<&str>, code: u8| call(dest, name, id, code, "");
    let record = |dir: &Path| {
        PathBuf::from(git(dir, &["rev-parse", "--absolute-git-dir"])).join("agent-state.json")
    };
    let read =
        |dir: &Path| -> Value { serde_json::from_slice(&fs::read(record(dir)).unwrap()).unwrap() };
    let hook = main.join(".git/hooks/post-checkout");
    fs::write(&hook,"#!/bin/sh\nstate=$(git rev-parse --absolute-git-dir)/agent-state.json\ntest -f \"$state\" || exit 79\n").unwrap();
    fs::set_permissions(&hook, fs::Permissions::from_mode(0o755)).unwrap();
    let born = invoke(&topic, "first", Some("codex:creator"), 0);
    assert_eq!(born["attribution"]["recorded"], true);
    assert_eq!(read(&topic)["creator"], "codex:creator");
    invoke(&topic, "first", Some("codex:resume"), 0);
    assert_eq!(read(&topic)["allocation"]["agent"], "codex:resume");
    invoke(&topic, "first", None, 0);
    assert_eq!(read(&topic)["allocation"]["agent"], "codex:resume");
    let head = git(&topic, &["rev-parse", "HEAD"]);
    git(
        &main,
        &["config", "branch.lane/math/first.worktreeStaleHead", &head],
    );
    invoke(&topic, "next", Some("codex:next"), 0);
    assert_eq!(
        read(&topic)["allocation"],
        json!({"agent":"codex:next","branch":"refs/heads/lane/math/next"})
    );
    assert_eq!(read(&topic)["creator"], "codex:creator");
    fs::remove_file(record(&topic)).unwrap();
    invoke(&topic, "next", Some("codex:now"), 0);
    assert!(read(&topic)["creator"].is_null());
    let state = record(&topic);
    let lock = fs::File::open(state.parent().unwrap()).unwrap();
    lock.try_lock().unwrap();
    assert_eq!(
        invoke(&topic, "next", Some("codex:busy"), 0)["attribution"]["recorded"],
        false
    );
    assert_eq!(read(&topic)["allocation"]["agent"], "codex:now");
    drop(lock);
    fs::write(&state, b"{").unwrap();
    assert_eq!(
        invoke(&topic, "next", Some("codex:now"), 0)["attribution"]["recorded"],
        false
    );
    assert_eq!(fs::read(&state).unwrap(), b"{");
    fs::write(hook, "#!/bin/sh\nexit 78\n").unwrap();
    let broken = base.join("broken");
    invoke(&broken, "broken", Some("codex:early"), 2);
    assert_eq!(read(&broken)["creator"], "codex:early");
    fs::remove_file(main.join(".git/hooks/post-checkout")).unwrap();
    let independent = base.join("independent");
    let options =
        "--identity-env CHRONO_TEST_ATTRIBUTION_ID --identity-env CHRONO_TEST_ATTRIBUTION_ID=other";
    let conflict = call(&independent, "independent", Some("codex:cli"), 2, options);
    assert!(
        conflict
            .as_str()
            .unwrap()
            .contains("both policy and arguments")
    );
    assert!(!independent.exists());
    config["allocation"]
        .as_object_mut()
        .unwrap()
        .remove("attribution_identity_env");
    fs::write(
        main.join(".chrono-harness/worktree.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    git(&main, &["commit", "-am", "Shared worktree policy"]);
    for invalid in [
        "--identity-env",
        "--bad ENV",
        "--identity-env BAD-NAME",
        "--identity-env ID=invalid:scope",
    ] {
        let failure = call(&independent, "independent", Some("codex:cli"), 2, invalid);
        assert!(failure.as_str().unwrap().contains("identity selector"));
        assert!(!independent.exists());
        assert!(git(&main, &["branch", "--list", "lane/math/independent"]).is_empty());
    }
    call(&independent, "independent", Some("codex:cli"), 0, options);
    assert_eq!(read(&independent)["creator"], "codex:cli");
    let plain = base.join("plain");
    let report = invoke(&plain, "plain", Some("codex:plain"), 0);
    assert!(report.get("attribution").is_none());
    assert!(!record(&plain).exists());
}
