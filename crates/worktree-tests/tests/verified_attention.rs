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

#[cfg(not(verus_keep_ghost))]
#[test]
fn recorded_agents_and_environment_share_exact_limits() {
    use policy::agent_pending::agent_record;
    let id = "é".repeat(128);
    let name = "_".repeat(128);
    assert!(agent_record(id.as_bytes(), name.as_bytes()));
    assert!(!agent_record(format!("{id}x").as_bytes(), b"ID"));
    assert!(!agent_record(b"x", format!("{name}0").as_bytes()));
    for code in 0..=0x100 {
        let c = char::from_u32(code).unwrap();
        assert_eq!(
            agent_record(format!("a{c}").as_bytes(), b"USER_1"),
            !c.is_control()
        );
    }
    for name in ["", "a-b", "x y", "VAR=1"] {
        assert!(!agent_record(b"session", name.as_bytes()));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn attribution_keeps_the_original_scope_and_token_grammar() {
    use policy::agent_pending::{valid_id, valid_selector};
    let longest = format!("{}:{}", "a".repeat(32), "B".repeat(160));
    assert!(valid_id(longest.as_bytes()));
    assert!(!valid_id(format!("a{longest}").as_bytes()));
    assert!(!valid_id(format!("{longest}x").as_bytes()));
    assert!(valid_id(b"session-2:7._-Z"));
    for invalid in [
        "", "a", ":b", "a:", "A:b", "0a:b", "a:b:c", "a:_b", "a:/", "a:b\0",
    ] {
        assert!(!valid_id(invalid.as_bytes()), "{invalid:?}");
    }
    assert!(!valid_id(&[b'a', b':', 0xff]));
    assert!(valid_selector(b"CODEX_THREAD_ID"));
    assert!(valid_selector(b"9_NAME=agent-7"));
    for invalid in ["", "=a", "ID=", "ID=Ab", "ID=0a", "ID=x=y", "ID=x:z", "A-B"] {
        assert!(!valid_selector(invalid.as_bytes()), "{invalid:?}");
    }
}

verus! {
#[cfg(verus_keep_ghost)]
fn unknown_agent_never_reads_a_claimed_identity() {
    use policy::agent_pending::{reported_agent, agent_input};
    let unknown = reported_agent(Some("unknown"), || -> (r:Result<(u8,bool),u8>)
        requires false { Err(7) }, 1);
    let invalid = reported_agent(Some("known"), || -> (r:Result<(u8,bool),u8>)
        ensures r == Ok((3u8,false)) { Ok((3,false)) }, 1);
    let accepted = reported_agent(Some("known"), || -> (r:Result<(u8,bool),u8>)
        ensures r == Ok((3u8,true)) { Ok((3,true)) }, 1);
    assert(unknown == Ok(None) && invalid == Err(1u8) && accepted == Ok(Some(3u8)));
    let missing = agent_input(None);
    assert(missing is Unconfigured);
}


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
    let retain = policy::agent_pending::clear_changed_allocation(true,"refs/heads/a","refs/heads/a");
    let renamed = policy::agent_pending::clear_changed_allocation(true,"refs/heads/b","refs/heads/a");
    let detached_clear = policy::agent_pending::clear_changed_allocation(true,"","refs/heads/a");
    let missing = policy::agent_pending::clear_changed_allocation(false,"","refs/heads/a");
    assert(!retain && renamed && detached_clear && !missing);
    let unavailable = policy::agent_pending::include_pending(1,false,true);
    let own = policy::agent_pending::include_pending(2,true,false);
    let released_view = policy::agent_pending::include_pending(1,true,true);
    let foreign = policy::agent_pending::include_pending(0,false,false);
    assert(unavailable && own && !released_view && !foreign);
    let done = policy::agent_pending::summary_hints(true,0);
    let owned = policy::agent_pending::summary_hints(true,1);
    let unknown = policy::agent_pending::summary_hints(false,0);
    assert(!done.0 && !done.1 && owned.0 && !owned.1 && unknown.0 && unknown.1);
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
fn maintenance_notices_follow_only_a_checked_matching_source() {
    use serde_json::{Value, json};
    use std::{env, fs, os::unix::net::UnixDatagram, path::Path, process::Command};

    const CHILD_ROOT: &str = "CHRONO_TEST_WAKE_SOURCE";
    const CONTEXT: &str = "CHRONO_MAINTENANCE_CONTEXT";
    if let Some(root) = env::var_os(CHILD_ROOT) {
        chrono_worktree::announce_maintenance(Path::new(&root), "producer-release");
        return;
    }
    // Both kernels bound the length of the Unix socket address.
    let host = tempfile::tempdir_in("/tmp").unwrap();
    let root = host.path().canonicalize().unwrap();
    let source = root.join("src");
    fs::create_dir(&source).unwrap();
    let notice = |context: Value| {
        let result = Command::new(env::current_exe().unwrap())
            .args([
                "--exact",
                "maintenance_notices_follow_only_a_checked_matching_source",
                "--nocapture",
            ])
            .env(CHILD_ROOT, &source)
            .env(CONTEXT, context.to_string())
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        let stderr = String::from_utf8(result.stderr).unwrap();
        stderr
            .strip_prefix("W_MAINTENANCE_ACTIVATION: ")
            .map(|body| serde_json::from_str::<Value>(body).unwrap())
            .or_else(|| {
                assert!(stderr.is_empty(), "{stderr}");
                None
            })
    };
    let route = json!({"source_root":source,"owner_root":root});
    assert_eq!(notice(route.clone()), None);
    let config = root.join(".chrono-harness");
    fs::create_dir_all(config.join("state")).unwrap();
    let policy = config.join("maintenance.json");
    let mut data = json!({"schema":"chrono-unified-maintenance/v2",
        "state_directory":".chrono-harness/state/cleanup/","socket":".chrono-harness/state/s"});
    fs::write(&policy, data.to_string()).unwrap();

    // A nonmatching context still needs valid syntax, but no physical lookup.
    let other = root.join("absent");
    assert_eq!(notice(json!({"source_root":other,"owner_root":root})), None);
    let invalid = notice(json!({"source_root":other,"owner_root":"relative"})).unwrap();
    assert_eq!(
        invalid["error"],
        "maintenance context requires physical absolute roots"
    );
    assert!(invalid.get("activation_root").is_none());
    let missing = notice(json!({"source_root":source,"owner_root":other})).unwrap();
    assert_eq!(
        missing["error"],
        other.canonicalize().unwrap_err().to_string()
    );
    assert_eq!(missing["accepted"], false);
    let socket = config.join("state/s");
    let failed = notice(route.clone()).unwrap();
    assert_eq!(failed["status"], "wake-failed");
    assert_eq!(failed["socket"], json!(socket));
    assert_eq!(failed["activation_root"], json!(root));
    assert!(failed["error"].is_string());

    let reader = UnixDatagram::bind(&socket).unwrap();
    reader.set_nonblocking(true).unwrap();
    let delivered = notice(route.clone()).unwrap();
    assert_eq!(delivered["status"], "requested");
    assert_eq!(delivered["accepted"], true);
    assert_eq!(delivered["round_completion"], "not-established");
    assert_eq!(delivered["disposal"], "not-attempted");
    assert_eq!(delivered["policy_sha256"], failed["policy_sha256"]);
    let mut bytes = [0; 64];
    let len = reader.recv(&mut bytes).unwrap();
    assert_eq!(&bytes[..len], b"producer-release");

    data["socket"] = json!(".chrono-harness/state/s/");
    fs::write(&policy, data.to_string()).unwrap();
    let rejected = notice(route).unwrap();
    assert_eq!(rejected["error"], "invalid unified maintenance policy");
    assert!(rejected.get("policy_sha256").is_none());
    assert_eq!(
        reader.recv(&mut bytes).unwrap_err().kind(),
        std::io::ErrorKind::WouldBlock
    );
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
fn pending_publication_rechecks_branch_before_replacement() {
    use policy::agent_pending::{publish_state, registration_stable};
    use std::cell::RefCell;
    let trace = RefCell::new(Vec::new());
    let step = |name| {
        trace.borrow_mut().push(name);
        Ok::<_, &str>(())
    };
    let cleanup = || trace.borrow_mut().push("unlink");
    let fail = publish_state(
        || step("sync"),
        || step("verify"),
        || Err("changed"),
        || panic!(),
        cleanup,
    );
    assert_eq!(fail, Err("changed"));
    assert_eq!(trace.take(), ["sync", "verify", "unlink"]);
    let failed = publish_state(
        || Err("write"),
        || panic!(),
        || panic!(),
        || panic!(),
        cleanup,
    );
    assert_eq!(failed, Err("write"));
    assert_eq!(trace.take(), ["unlink"]);
    publish_state(
        || step("sync"),
        || step("verify"),
        || step("branch"),
        || step("rename"),
        || panic!(),
    )
    .unwrap();
    assert_eq!(trace.take(), ["sync", "verify", "branch", "rename"]);
    assert_eq!(
        registration_stable::<(), _, _>(false, || panic!(), || panic!()),
        Ok(false)
    );
    assert_eq!(
        registration_stable(true, || Err("target"), || panic!()),
        Err("target")
    );
    assert_eq!(
        registration_stable::<(), _, _>(true, || Ok(true), || Ok(false)),
        Ok(false)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scan_skips_primary_and_stops_at_budget_error() {
    use policy::agent_pending::scan_linked;
    let mut visited = Vec::new();
    scan_linked((), 1, |_, _| -> Result<(), ()> { panic!() }).unwrap();
    let res = scan_linked(&mut visited, 4, |rows, i| {
        rows.push(i);
        if i == 2 {
            return Err("budget");
        }
        Ok(rows)
    });
    assert_eq!(res, Err("budget"));
    assert_eq!(visited, [1, 2]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn pending_command_rejects_duplicates_and_invalid_keys_before_scanning() {
    let run = |suffix: &[&str]| {
        let mut args = vec!["agent-pending", "--host-root", ".", "--stale-key", "Key"];
        args.extend_from_slice(suffix);
        chrono_worktree::run(&args.into_iter().map(String::from).collect::<Vec<_>>())
    };
    let repeated = run(&["--host-root", "other"]);
    assert_eq!(repeated.exit_code, 2);
    assert!(
        repeated
            .stderr
            .contains("invalid agent-pending option --host-root")
    );
    assert_eq!(run(&["--identity-env"]).exit_code, 2);
    for option in ["--tree-hint", "--incomplete-hint", "--hint"] {
        let error = run(&[option, "first", option, "again", "--identity-env"]);
        assert_eq!(error.exit_code, 2);
        assert!(
            error
                .stderr
                .contains(&format!("invalid agent-pending option {option}"))
        );
    }
    let invalid_name = run(&["--identity-env", "PATH", "--identity-env", "BAD-NAME"]);
    assert_eq!(invalid_name.exit_code, 2);
    assert!(
        invalid_name
            .stderr
            .contains("invalid identity environment name")
    );
    for (args, missing) in [
        (vec!["agent-pending"], "missing --host-root"),
        (
            vec!["agent-pending", "--host-root", "."],
            "missing --stale-key",
        ),
    ] {
        let error = chrono_worktree::run(&args.into_iter().map(String::from).collect::<Vec<_>>());
        assert_eq!(error.exit_code, 2);
        assert!(error.stderr.contains(missing));
    }
    let invalid = chrono_worktree::run(
        &[
            "agent-pending",
            "--host-root",
            ".",
            "--stale-key",
            "unsafe.key",
        ]
        .map(String::from),
    );
    assert_eq!(invalid.exit_code, 2);
    assert!(
        invalid
            .stderr
            .contains("invalid agent-pending option --stale-key")
    );
}

#[cfg(verus_keep_ghost)]
verus! {
fn pending_reply_keeps_capture_failures() {
    use policy::agent_pending::{git_observation,Observation};
    let failed=git_observation(true,true,Some(1),true,true,true);
    let absent=git_observation(false,true,Some(1),true,true,true);
    let error=git_observation(false,false,Some(1),true,true,true);
    let partial=git_observation(false,true,Some(0),false,true,true);
    let complete=git_observation(false,true,Some(0),true,true,true);
    assert(failed is Failed && absent is Missing && error is Stderr);
    assert(partial is Incomplete && complete is Decode);
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn agent_context_preserves_unknown_and_rejects_invalid_known_reports() {
    use chrono_worktree::{AgentIdentity, Config};
    use serde_json::json;
    use std::{env, process::Command};
    const NAME: &str = "CHRONO_TEST_AGENT";
    if env::var_os("CHRONO_TEST_OBSERVE_CHILD").is_none() {
        let child = Command::new(env::current_exe().unwrap())
            .args([
                "--exact",
                "agent_context_preserves_unknown_and_rejects_invalid_known_reports",
            ])
            .env_clear()
            .env("CHRONO_TEST_OBSERVE_CHILD", "1")
            .env(NAME, "é".repeat(128))
            .env("BAD", "bad\u{85}id")
            .env("LARGE", "x".repeat(257))
            .env("EMPTY", "")
            .output()
            .unwrap();
        assert!(child.status.success(), "{child:?}");
        assert!(String::from_utf8_lossy(&child.stdout).contains("1 passed"));
        return;
    }
    let mut config: Config = serde_json::from_value(json!({
        "schema":"chrono-worktree-config/v1","host_config":".chrono-harness/config.json",
        "remote":"origin","git":{"program":"git"},"environment":{"inherit":[],"values":{}},
        "timeout_seconds":1,"output_limit_bytes":10,"report_directory":".chrono-harness/state/"
    }))
    .unwrap();
    assert_eq!(
        AgentIdentity::context(&config),
        json!({"status":"unknown","reason":"agent identity input is not configured"})
    );
    config.agent_identity_env = Some("BAD-NAME".into());
    assert_eq!(
        AgentIdentity::context(&config),
        json!({"status":"unknown","reason":"configured agent environment name is invalid"})
    );
    for key in ["MISSING", "BAD", "LARGE", "EMPTY"] {
        config.agent_identity_env = Some(key.into());
        let mut unknown = AgentIdentity::context(&config);
        assert_eq!(
            unknown,
            json!({"status":"unknown","environment":key,"reason":"configured agent identity is missing or invalid"})
        );
        unknown["identity"] = json!({"id":"forged","environment":NAME});
        assert!(
            AgentIdentity::from_report(&json!({"agent":unknown}))
                .unwrap()
                .is_none()
        );
    }
    config.agent_identity_env = Some(NAME.into());
    let mut report = json!({"agent":AgentIdentity::context(&config)});
    let identity = json!({"id":"é".repeat(128),"environment":NAME});
    assert_eq!(
        report["agent"],
        json!({"status":"known","identity":identity})
    );
    assert_eq!(
        json!(AgentIdentity::from_report(&report).unwrap().unwrap()),
        identity
    );
    for malformed in [
        json!({"id":"a\nb","environment":NAME}),
        json!({"id":"ok","environment":"A-B"}),
    ] {
        report["agent"]["identity"] = malformed;
        assert_eq!(
            AgentIdentity::from_report(&report).err().as_deref(),
            Some("current agent identity is invalid")
        );
    }
    report["agent"]["identity"] = json!({"id":"x","environment":NAME,"extra":1});
    assert!(
        AgentIdentity::from_report(&report)
            .err()
            .unwrap()
            .contains("unknown field")
    );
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
    const TEMPLATE: &str = "CHRONO_TEST_PENDING_TEMPLATE";
    if let Some(root) = env::var_os(ROOT) {
        let template = env::var(TEMPLATE).unwrap();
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
            "--tree-hint",
            &template,
            "--incomplete-hint",
            "Inspect incomplete registrations.",
        ]
        .map(String::from);
        let report = chrono_worktree::run(&args);
        assert_eq!(report.exit_code, 0, "{}", report.stderr);
        assert_eq!(report.stderr.matches("WORKTREE_AGENT_PENDING ").count(), 1);
        fs::write(Path::new(&root).join("advisory"), &report.stderr).unwrap();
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
    let topic = base.join("working tree's {name}");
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
    let render = |explicit: Option<&str>, session: Option<&str>, template: &str| -> Value {
        let mut child = Command::new(env::current_exe().unwrap());
        child
            .args([
                "--exact",
                "pending_view_reads_existing_records_and_preserves_branch_attribution",
                "--nocapture",
            ])
            .env_clear()
            .env(ROOT, &root)
            .env(TEMPLATE, template)
            .env("TMPDIR", &base)
            .env("PATH", &bin)
            .env("HOME", &base)
            .env("CHRONO_TEST_PENDING_REPORT", &report);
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
    let view = |explicit, session| render(explicit, session, "cd {path} or select {name}.");
    let meta = fs::metadata(&admin).unwrap();
    let record = admin.join("agent-state.json");
    let state = json!({"version":1,"registration":[meta.dev(),meta.ino()],"creator":"codex:creator","allocation":{"agent":"codex:claimant","branch":"refs/heads/topic"}});
    let attached = Some("refs/heads/topic");
    configure_git("", attached);
    let script = bin.join("replies.json");
    let replies: Vec<Value> = serde_json::from_slice(&fs::read(&script).unwrap()).unwrap();
    for (exit, stdout, reason) in [
        (1, "worktree /wrong\0\0", ""),
        (0, "", "empty_worktree_inventory"),
        (0, "HEAD invalid\0\0", "missing Git worktree inventory path"),
    ] {
        let mut list = replies[0].clone();
        list["code"] = json!(exit);
        list["stdout"] = json!(stdout);
        fs::write(&script, serde_json::to_vec(&[list]).unwrap()).unwrap();
        let failure = view(None, Some("creator"));
        assert_eq!(failure["complete"], false);
        assert_eq!(failure["unknown"][0]["reason"], reason);
        assert!(failure["pending"].as_array().unwrap().is_empty());
    }
    configure_git("", attached);
    let missing = view(None, Some("creator"));
    assert_eq!(missing["complete"], false);
    let advisory = || fs::read_to_string(root.join("advisory")).unwrap();
    assert!(advisory().contains("  Inspect incomplete registrations.\n"));
    assert!(!advisory().contains("  cd "));
    assert_eq!(missing["unknown"].as_array().unwrap().len(), 1);
    assert_eq!(missing["unknown"][0]["reason"], "creator_unknown");
    let pointer = topic.join(".git");
    let backlink = admin.join("gitdir");
    let reject = |reason: &str| {
        let rejected = view(None, Some("creator"));
        assert_eq!(rejected["complete"], false);
        assert_eq!(rejected["pending"], json!([]));
        assert_eq!(rejected["unknown"][0]["reason"], reason);
    };
    let original = fs::read(&pointer).unwrap();
    fs::write(&pointer, b"not a git pointer\n").unwrap();
    reject("git_pointer_identity");
    fs::write(&pointer, format!("gitdir: {}\n", common.display())).unwrap();
    reject("repository_identity");
    fs::write(&pointer, original).unwrap();
    let original = fs::read(&backlink).unwrap();
    fs::write(&backlink, root.to_str().unwrap()).unwrap();
    reject("registration_changed");
    fs::write(&backlink, original).unwrap();
    assert!(!record.exists());
    for (field, value, reason) in [
        ("creator", json!("invalid"), "malformed_agent_state"),
        ("registration", json!([0, 0]), "malformed_agent_state"),
        (
            "allocation",
            json!({"agent":"invalid","branch":"refs/heads/topic"}),
            "malformed_agent_allocation",
        ),
        (
            "allocation",
            json!({"agent":null,"branch":"topic"}),
            "malformed_agent_allocation",
        ),
    ] {
        let mut invalid = state.clone();
        invalid["allocation"] = json!({});
        invalid[field] = value;
        let bytes = serde_json::to_vec(&invalid).unwrap();
        fs::write(&record, &bytes).unwrap();
        reject(reason);
        assert_eq!(fs::read(&record).unwrap(), bytes);
    }
    fs::write(&record, vec![b'x'; 16385]).unwrap();
    assert_eq!(
        view(None, Some("creator"))["unknown"][0]["reason"],
        "agent_state_too_large"
    );
    let allocated_only = json!({"version":1,"registration":[meta.dev(),meta.ino()],"creator":null,"allocation":{"agent":"codex:claimant","branch":"refs/heads/topic"}});
    fs::write(&record, serde_json::to_vec(&allocated_only).unwrap()).unwrap();
    let partial = view(Some("codex:claimant"), None);
    assert_eq!(partial["complete"], false);
    assert_eq!(partial["pending"][0]["matched_by"], json!(["allocation"]));
    let lines = advisory();
    assert!(
        lines.find("  cd ").unwrap() < lines.find("  Inspect incomplete registrations.").unwrap()
    );
    fs::write(&record, serde_json::to_vec(&state).unwrap()).unwrap();
    let creator = view(None, Some("creator"));
    assert_eq!(creator["complete"], true);
    let quoted = r#"'working tree'"'"'s {name}'"#;
    let expected = format!(
        "  cd '{}/working tree'\"'\"'s {{name}}' or select {quoted}.\n",
        base.display()
    );
    assert!(advisory().contains(&expected), "{}", advisory());
    assert!(!advisory().contains("Inspect incomplete registrations"));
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
    // Invalid markers stop the scan before any branch query or registration write.
    for invalid in [
        "no separator",
        "other.topic.worktreestalehead\nx",
        "branch.topic.bad\nx",
    ] {
        let mut script_rows = replies[..3].to_vec();
        script_rows[2]["code"] = json!(0);
        script_rows[2]["stdout"] =
            json!(format!("branch.topic.worktreestalehead\nold\0{invalid}\0"));
        fs::write(&script, serde_json::to_vec(&script_rows).unwrap()).unwrap();
        let before = fs::read(&record).unwrap();
        reject("invalid_stale_marker");
        assert_eq!(fs::read(&record).unwrap(), before);
    }
    let mut duplicate = replies.clone();
    duplicate[2]["code"] = json!(0);
    duplicate[2]["stdout"] = json!(format!(
        "branch.topic.worktreestalehead\nold\0branch.topic.worktreestalehead\n{head}\0"
    ));
    fs::write(&script, serde_json::to_vec(&duplicate).unwrap()).unwrap();
    let released = view(None, Some("creator"));
    assert_eq!(released["complete"], true);
    assert_eq!(released["pending"], json!([]));
    assert_eq!(advisory().lines().count(), 1);

    // A row without a registration cannot hide either of its valid neighbours.
    let plain = base.join("plain-2");
    let second = common.join("worktrees/plain-2");
    fs::create_dir(&plain).unwrap();
    fs::create_dir(&second).unwrap();
    fs::write(
        plain.join(".git"),
        format!("gitdir: {}\n", second.display()),
    )
    .unwrap();
    fs::write(
        second.join("gitdir"),
        format!("{}\n", plain.join(".git").display()),
    )
    .unwrap();
    let stamp = fs::metadata(&second).unwrap();
    let mut next = state.clone();
    next["registration"] = json!([stamp.dev(), stamp.ino()]);
    next["allocation"] = Value::Null;
    fs::write(
        second.join("agent-state.json"),
        serde_json::to_vec(&next).unwrap(),
    )
    .unwrap();
    let mut multi = replies.clone();
    multi[0]["stdout"] = json!(format!(
        "{}worktree {}\0HEAD {head}\0detached\0\0worktree {}\0HEAD {head}\0branch refs/heads/plain\0\0",
        replies[0]["stdout"].as_str().unwrap(),
        base.join("missing").display(),
        plain.display()
    ));
    for mut response in replies[3..].iter().cloned() {
        response["cwd"] = json!(plain);
        if response["args"][0] == "symbolic-ref" {
            response["stdout"] = json!("refs/heads/plain");
        }
        multi.push(response);
    }
    fs::write(&script, serde_json::to_vec(&multi).unwrap()).unwrap();
    let combined = render(None, Some("creator"), "{name}/{name} {{other} {");
    assert_eq!(combined["complete"], false);
    assert_eq!(combined["unknown"].as_array().unwrap().len(), 1);
    assert_eq!(combined["pending"][0]["path"], json!(topic));
    assert_eq!(combined["pending"][1]["path"], json!(plain));
    let text = advisory();
    let lines = text.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 7, "{text}");
    for (i, at) in [(0, 1), (1, 3)] {
        assert_eq!(
            lines[at],
            format!("WORKTREE_AGENT_TREE {}", combined["pending"][i])
        );
    }
    assert_eq!(lines[2], format!("  {quoted}/{quoted} {{{{other}} {{"));
    assert_eq!(lines[4], "  plain-2/plain-2 {{other} {");
    assert_eq!(lines[5], "  Inspect incomplete registrations.");
    assert_eq!(lines[6], "  Maintain the selected checkout.");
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
#[path = "fixtures/allocation.rs"]
mod allocation_fixture;

#[cfg(not(verus_keep_ghost))]
#[test]
fn allocation_records_birth_claim_and_recovery_at_the_native_attachment() {
    use allocation_fixture::{Host, run_child};
    use serde_json::{Value, json};
    use std::{fs, path::Path};

    if run_child() {
        return;
    }
    let host = Host::new(
        "allocation_records_birth_claim_and_recovery_at_the_native_attachment",
        json!({"attribution_identity_env":["CHRONO_TEST_ATTRIBUTION_ID"]}),
    );
    let topic = host.base.join("topic");
    let call = |dest: &Path, name, identity, code, options: &[&str]| {
        let mut args = vec![
            "--base",
            "dev",
            "--selection",
            "exact",
            "--allow-low-disk",
            "1",
        ];
        args.extend_from_slice(options);
        host.invoke(dest, name, &args, identity, code)
    };
    let invoke = |dest: &Path, name, identity, code| call(dest, name, identity, code, &[]);
    let record = |dir: &Path| {
        host.common
            .join("worktrees")
            .join(dir.file_name().unwrap())
            .join("agent-state.json")
    };
    let read =
        |dir: &Path| -> Value { serde_json::from_slice(&fs::read(record(dir)).unwrap()).unwrap() };
    let hook = host.common.join("hooks/post-checkout");
    fs::create_dir(hook.parent().unwrap()).unwrap();
    fs::write(&hook, "require-attribution").unwrap();
    let born = invoke(&topic, "first", Some("codex:creator"), 0);
    assert_eq!(born["attribution"]["recorded"], true);
    assert_eq!(read(&topic)["creator"], "codex:creator");
    let head = fs::read_to_string(host.common.join("refs/heads/lane/math/first")).unwrap();
    assert_eq!(
        fs::read_to_string(host.common.join("worktrees/topic/fixture-post-checkout")).unwrap(),
        format!(
            "{}\n{}\n1\n",
            "0".repeat(head.trim_end().len()),
            head.trim_end()
        )
    );
    invoke(&topic, "first", Some("codex:resume"), 0);
    assert_eq!(read(&topic)["allocation"]["agent"], "codex:resume");
    invoke(&topic, "first", None, 0);
    assert_eq!(read(&topic)["allocation"]["agent"], "codex:resume");
    host.mark_stale("lane/math/first", head.trim_end());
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
    fs::write(&hook, "fail").unwrap();
    let broken = host.base.join("broken");
    let failure = invoke(&broken, "broken", Some("codex:early"), 2);
    assert!(
        failure["error"]
            .as_str()
            .unwrap()
            .contains("Git hook exited 78")
    );
    assert_eq!(read(&broken)["creator"], "codex:early");
    fs::remove_file(hook).unwrap();

    let independent = host.base.join("independent");
    let independent_ref = host.common.join("refs/heads/lane/math/independent");
    let options = [
        "--identity-env",
        "CHRONO_TEST_ATTRIBUTION_ID",
        "--identity-env",
        "CHRONO_TEST_ATTRIBUTION_ID=other",
    ];
    let conflict = call(&independent, "independent", Some("codex:cli"), 2, &options);
    assert!(
        conflict
            .as_str()
            .unwrap()
            .contains("both policy and arguments")
    );
    assert!(!independent.exists());
    host.commit_policy("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", json!({}));
    for invalid in [
        ["--identity-env"].as_slice(),
        &["--bad", "ENV"],
        &["--identity-env", "BAD-NAME"],
        &["--identity-env", "ID=invalid:scope"],
    ] {
        let failure = call(&independent, "independent", Some("codex:cli"), 2, invalid);
        assert!(failure.as_str().unwrap().contains("identity selector"));
        assert!(!independent.exists());
        assert!(!independent_ref.exists());
    }
    call(&independent, "independent", Some("codex:cli"), 0, &options);
    assert_eq!(read(&independent)["creator"], "codex:cli");
    let plain = host.base.join("plain");
    let report = invoke(&plain, "plain", Some("codex:plain"), 0);
    assert!(report.get("attribution").is_none());
    assert!(!record(&plain).exists());
}
