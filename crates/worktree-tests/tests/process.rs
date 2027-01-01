#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::policy;
#[cfg(not(verus_keep_ghost))]
use chrono_worktree::verified_lifecycle as policy;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(not(verus_keep_ghost))]
use chrono_worktree::process::{CommandSpec, run_process_observed_data};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    path::Path,
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
fn digest(raw: &[u8]) -> String {
    hex::encode(Sha256::digest(raw))
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn git_configuration_cannot_prescribe_a_build_or_exact_version() {
    for key in ["sha256", "expected_version", "size"] {
        let mut git = json!({"program":"git"});
        git[key] = if key == "sha256" {
            json!("a".repeat(64))
        } else {
            json!("git version 2.47")
        };
        let result = serde_json::from_value::<chrono_worktree::Git>(git);
        assert!(
            result.err().is_some_and(|e| e.to_string().contains(key)),
            "{key}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn git_selection_reads_platform_data_only() {
    use chrono_worktree::{identity_reads, selected_policy};
    let entry = ".chrono-harness/config.json";
    let target = ".chrono-harness/native.json";
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let program = env!("CARGO_BIN_EXE_mock-worktree-child");
    let mut selector =
        json!({"schema":"chrono-git-configs/v1","platforms":{(platform.clone()):target}});
    let select = |selector: &Value| {
        selected_policy(entry, false, |path| {
            if path == entry {
                return Ok(selector.to_string().into_bytes());
            }
            assert_eq!(path, target);
            Ok(br#"{"schema_version":5}"#.to_vec())
        })
    };
    identity_reads();
    for version in [2, 3] {
        let mut row = json!({"path":target,"sha256":"a".repeat(64)});
        if version == 3 {
            row["registry_path"] = json!(target);
        }
        let old = json!({"schema":format!("chrono-git-configs/v{version}"),"platforms":{(platform.clone()):{"program":program,"configurations":[row]}}});
        let error = select(&old).unwrap_err();
        let reads = identity_reads();
        eprintln!("v{version} {error} reads={reads:?}");
        assert!(reads.is_empty() && error.contains("chrono-git-configs/v1"));
    }
    assert_eq!(select(&selector).unwrap(), target);
    assert!(identity_reads().is_empty());
    for historical in [false, true] {
        let mut reads = Vec::new();
        let result = selected_policy(entry, historical, |path| {
            reads.push(path.to_owned());
            match path {
                p if p == entry => Ok(selector.to_string().into_bytes()),
                p if p == target => Ok(br#"{"schema_version":4}"#.to_vec()),
                _ => panic!("unexpected registration read"),
            }
        });
        assert_eq!(reads, [entry, target]);
        assert_eq!(result.is_ok(), historical);
        assert!(identity_reads().is_empty());
    }
    for (schema, active, history) in [
        (3, false, true),
        (4, false, true),
        (5, true, true),
        (6, false, false),
    ] {
        for (historical, expected) in [(false, active), (true, history)] {
            let result = selected_policy(entry, historical, |_| {
                Ok(json!({"schema_version":schema}).to_string().into_bytes())
            });
            assert_eq!(result.is_ok(), expected, "{schema} {historical}");
            if let Err(error) = result {
                assert_eq!(
                    error.contains("#migrate-git-configuration-for-020"),
                    matches!(schema, 3 | 4),
                    "{error}"
                );
            }
        }
    }
    selector["platforms"]["other"] = json!("../escape");
    assert!(select(&selector).is_err());
    assert!(
        selected_policy(entry, false, |_| Ok(
            br#"{"schema_version":5,"schema_version":5}"#.to_vec()
        ))
        .unwrap_err()
        .contains("duplicate")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn start_reports_the_selected_legacy_policy_before_creating_a_worktree() {
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let destination = root.join("topic");
    let config = ".chrono-harness/worktree.json";
    let entry = ".chrono-harness/config.json";
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let selected = format!(".chrono-harness/config-{platform}.json");
    let selector = json!({"schema":"chrono-git-configs/v1","platforms":{(platform):selected}});
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":entry,
        "git":{"program":env!("CARGO_BIN_EXE_mock-publication-git")},"remote":"origin",
        "environment":{"inherit":[],"values":{"HOME":root}},"timeout_seconds":30,
        "output_limit_bytes":1048576,"report_directory":".chrono-harness/state/worktrees/"});
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(config), settings.to_string()).unwrap();
    let head = "a".repeat(40);
    let step = |argv: &[&str], stdout: &str| json!({"call":{"cwd":root,"argv":argv,"stdin":""},"stdout":stdout,"stderr":"","exit":0});
    let show = |path: &str, data: Value| {
        step(
            &["--no-replace-objects", "show", &format!("{head}:{path}")],
            &data.to_string(),
        )
    };
    let plan = [
        step(&["--version"], "git version 2.49.0\n"),
        step(
            &[
                "--no-replace-objects",
                "rev-parse",
                "--show-toplevel",
                "--git-common-dir",
                "--absolute-git-dir",
                "HEAD",
                "--symbolic-full-name",
                "HEAD",
            ],
            &format!("{}\n.git\n.git\n{head}\nHEAD\n", root.display()),
        ),
        show(config, settings),
        show(entry, selector),
        show(&selected, json!({"schema_version":4})),
    ];
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    let args = [
        "start",
        "--host-root",
        root.to_str().unwrap(),
        "--config",
        config,
        "--kind",
        "feature",
        "--name",
        "topic",
        "--path",
        destination.to_str().unwrap(),
    ];
    let result = chrono_worktree::run(&args.map(str::to_owned));
    assert_eq!(result.exit_code, 2);
    assert!(result.stderr.is_empty(), "{}", result.stderr);
    let report: Value = serde_json::from_str(&result.stdout).unwrap();
    assert_eq!(report["status"], "failed");
    let error = report["error"].as_str().unwrap();
    assert!(
        error.starts_with(&format!(
            "{selected}: expected direct host schema_version 5"
        )),
        "{error}"
    );
    assert!(error.contains("got 4"), "{error}");
    assert!(
        error.contains("#migrate-git-configuration-for-020"),
        "{error}"
    );
    assert!(!destination.try_exists().unwrap());
    assert_eq!(
        fs::read_to_string(root.join("git-trace"))
            .unwrap()
            .lines()
            .count(),
        plan.len()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_closes_the_diagnostic_pipe_before_returning_the_observed_exit() {
    use std::{
        ffi::OsStr,
        fs,
        os::unix::{ffi::OsStrExt, fs::symlink},
        process::{Command, Stdio},
    };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    symlink(
        env!("CARGO_BIN_EXE_mock-worktree-child"),
        root.join("chrono-diagnostics"),
    )
    .unwrap();
    let receipt = root.join("observed.json");
    let invoke = |mode: &str, args: &[&OsStr]| {
        if receipt.exists() {
            fs::remove_file(&receipt).unwrap();
        }
        let child = Command::new(env!("CARGO_BIN_EXE_worktree-cli-under-test"))
            .args(args)
            .current_dir(&root)
            .env_clear()
            .env("PATH", &root)
            .env("WORKTREE_TEST_LOGGER", mode)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let pid = child.id();
        let result = child.wait_with_output().unwrap();
        let observed = if receipt.exists() {
            let observed: Value = serde_json::from_slice(&fs::read(&receipt).unwrap()).unwrap();
            assert_eq!(observed["pid"], pid);
            observed
        } else {
            Value::Null
        };
        (result, observed)
    };
    let version = OsStr::new("--version");
    let bad = OsStr::from_bytes(&[0xff, 0xfe]);
    let (out, seen) = invoke("normal", &[bad]);
    assert_eq!(out.status.code(), Some(2));
    assert!(seen.is_null());
    let error: Value = serde_json::from_slice(&out.stderr).unwrap();
    assert_eq!(
        error["error"]["context"]["argument_bytes"],
        json!([255, 254])
    );
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/logging.json"), b"{}").unwrap();
    for (mode, code) in [("normal", 0), ("2", 2), ("7", 2)] {
        let (out, seen) = invoke(mode, &[version]);
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        assert!(out.stdout.starts_with(b"chrono-worktree "));
        assert_eq!(seen["operation"], "--version");
        assert_eq!(seen["frames"], json!([{"exit_code":0}]));
        assert_eq!(
            String::from_utf8_lossy(&out.stderr).contains("after worktree exit 0"),
            mode == "7"
        );
    }
    for mode in ["extra", "bad"] {
        let (out, seen) = invoke(mode, &[version]);
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty() && !out.stderr.is_empty());
        assert_eq!(seen["frames"], json!([]));
    }
    let (out, seen) = invoke("normal", &[OsStr::new("start"), bad, bad]);
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stderr.is_empty());
    assert_eq!(
        seen["frames"],
        json!([{"invalid_argument":{"argv_index":2,"bytes":[255,254]}},{"exit_code":2}])
    );
    let (out, seen) = invoke(
        "normal",
        &[
            OsStr::new("start"),
            OsStr::new("--host-root"),
            &root.as_os_str(),
            OsStr::new("--host-root"),
            OsStr::new("other"),
        ],
    );
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("usage:"));
    let frames = seen["frames"].as_array().unwrap();
    assert!(
        frames[..frames.len() - 1]
            .iter()
            .any(|x| x.get("event").is_some())
    );
    assert_eq!(frames.last(), Some(&json!({"exit_code":2})));
    let (out, seen) = invoke("normal", &[OsStr::new("require-common-dir"), bad]);
    assert_eq!(out.status.code(), Some(2));
    assert!(seen.is_null());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn creation_checks_argument_pairs_and_immutable_inputs_in_order() {
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let dir = root.join(".chrono-harness");
    fs::create_dir(&dir).unwrap();
    let mut args = [
        "start",
        "--path",
        "target",
        "--name",
        "task",
        "--host-root",
        root.to_str().unwrap(),
        "--kind",
        "invalid",
        "--config",
        ".chrono-harness/test.json",
    ]
    .map(str::to_owned)
    .to_vec();
    let check = |args: &[String], expected: &str| {
        let result = chrono_worktree::run(args);
        assert_eq!(result.exit_code, 2);
        assert!(result.stderr.contains(expected), "{}", result.stderr);
        assert!(!root.join("target").exists());
    };
    for (at, bad) in [(9, "--name"), (9, "--plan"), (10, "")] {
        let mut invalid = args.clone();
        invalid[at] = bad.into();
        check(&invalid, "E_WORKTREE_ARGUMENT");
    }
    check(&args, "invalid worktree branch kind/name");
    let mut chosen = args.clone();
    chosen[8] = "feature".into();
    chosen.extend(["--base".into(), "integration/team/one".into()]);
    for (at, bad) in [(9, "--base"), (8, "integration"), (12, "")] {
        let mut invalid = chosen.clone();
        invalid[at] = bad.into();
        check(&invalid, "E_WORKTREE_ARGUMENT");
    }
    let mut missing = chosen.clone();
    missing.drain(5..7);
    check(&missing, "E_WORKTREE_ARGUMENT");
    let mut reconstruct = chosen.clone();
    reconstruct[0] = "reconstruct".into();
    check(&reconstruct, "E_WORKTREE_ARGUMENT");
    reconstruct.extend(["--plan".into(), "missing".into()]);
    args[0] = "reconstruct".into();
    args.extend(["--plan".into(), "missing".into()]);
    check(&args, "invalid worktree branch kind/name");
    args[8] = "feature".into();
    let config = |limits: Value| {
        json!({"schema":"chrono-worktree-config/v1","host_config":".chrono-harness/config.json",
        "remote":"origin","git":{"program":"git"},"environment":{"inherit":[],"values":{}},
        "timeout_seconds":1,"output_limit_bytes":10,"immutable_input_limits":limits,
        "report_directory":".chrono-harness/state/../bad/"})
    };
    for (limits, error) in [
        (
            json!({"../bad":0,"b":67108865}),
            "invalid relative path: \"../bad\"",
        ),
        (
            json!({"a":0,"z/../bad":1}),
            "invalid declared immutable input limit",
        ),
        (
            json!({"a":1,"z":67108865}),
            "invalid declared immutable input limit",
        ),
        (
            json!({"a":1,"z":67108864}),
            "invalid relative path: \".chrono-harness/state/../bad\"",
        ),
    ] {
        fs::write(
            dir.join("test.json"),
            serde_json::to_vec(&config(limits)).unwrap(),
        )
        .unwrap();
        check(&args, error);
        check(&chosen, error);
        check(&reconstruct, error);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn git_execution_binds_each_probe_and_rejects_in_flight_replacement() {
    use chrono_worktree::{identity_reads, observe_git};
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("source");
    fs::create_dir(&root).unwrap();
    let program = root.join("probe");
    let other = root.join("other");
    let fixture = env!("CARGO_BIN_EXE_mock-worktree-child");
    let mut env = BTreeMap::from([("PATH".into(), base.join("bin").to_str().unwrap().into())]);
    let mut last = String::new();
    for version in [
        "git version 2.47.0",
        "git version 2.47.0",
        "git version 2.50 (vendor)",
    ] {
        let source = if last.is_empty() {
            env!("CARGO_BIN_EXE_mock-allocation-git")
        } else {
            fixture
        };
        fs::copy(source, &other).unwrap();
        fs::rename(&other, &program).unwrap();
        env.insert("VERSION".into(), version.into());
        identity_reads();
        let start = Instant::now();
        let result = observe_git(&root, program.to_str().unwrap(), &env).unwrap();
        let reads = identity_reads();
        eprintln!("probe elapsed={:?} reads={reads:?}", start.elapsed());
        let hash = digest(&fs::read(&program).unwrap());
        if !last.is_empty() && version == "git version 2.47.0" {
            assert_ne!(last, hash);
        }
        assert_eq!(result["sha256"], hash);
        assert_eq!(result["version"]["exit_code"], 0);
        assert_eq!(result["version"]["stdout"], format!("{version}\n"));
        assert_eq!(
            reads,
            vec![(program.clone(), fs::metadata(&program).unwrap().len()); 2]
        );
        last = hash;
    }
    assert!(
        observe_git(&root, "git", &BTreeMap::new())
            .unwrap_err()
            .contains("declared PATH")
    );
    env.remove("VERSION");
    let failure = observe_git(&root, program.to_str().unwrap(), &env).unwrap();
    assert_eq!(failure["version"]["exit_code"], 23);
    assert_eq!(failure["version"]["stderr"], "probe failed\n");
    env.insert("VERSION".into(), "git version 2.50".into());
    fs::create_dir_all(root.join("skip/probe")).unwrap();
    fs::create_dir(root.join("later")).unwrap();
    fs::write(root.join("later/probe"), b"wrong choice").unwrap();
    env.insert("PATH".into(), "skip::later".into());
    let selected = observe_git(&root, "probe", &env).unwrap();
    assert_eq!(selected["path"], json!(program));
    assert_eq!(selected["basename"], "probe");
    assert_eq!(selected["version"]["stdout"], "git version 2.50\n");
    assert_eq!(
        observe_git(&root, "absent", &env).unwrap_err(),
        "executable not found: absent"
    );
    assert_eq!(
        observe_git(&root, "missing/probe", &env).unwrap_err(),
        "executable not found: missing/probe"
    );
    fs::write(&other, b"replacement").unwrap();
    env.insert("REPLACE_WITH".into(), other.to_str().unwrap().into());
    let result = observe_git(&root, program.to_str().unwrap(), &env).unwrap();
    assert!(
        result["version"]["failure"]
            .as_str()
            .unwrap()
            .contains("changed")
    );
    fs::copy(fixture, &other).unwrap();
    fs::rename(&other, &program).unwrap();
    fs::write(&other, b"replacement").unwrap();
    env.insert("VERSION".into(), "x".repeat(1025));
    let combined = observe_git(&root, "probe", &env).unwrap();
    let errors = combined["version"]["failure"].as_str().unwrap();
    assert!(
        errors.starts_with("worktree command exceeded its stdout bound (1024 B)"),
        "{errors}"
    );
    assert!(
        errors.ends_with("; Git executable changed during execution"),
        "{errors}"
    );
}
#[cfg(not(verus_keep_ghost))]
#[test]
fn rejected_finish_leaves_no_address_for_the_next_round() {
    use chrono_worktree::prepare_enrollment_directory;
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let target = base.join("another checkout");
    fs::create_dir(&target).unwrap();
    let open = |op| prepare_enrollment_directory(&base, &target, &policy::enrollment_access(op));
    assert!(open("finish").unwrap_err().contains("not enrolled"));
    assert!(!base.join("enrollments").try_exists().unwrap());

    let record = open("import").unwrap();
    assert_eq!(
        record,
        base.join("enrollments")
            .join(digest(target.as_os_str().as_encoded_bytes()))
    );
    assert!(record.is_dir());
    let unknown = record.join("unknown");
    fs::write(&unknown, b"preserve").unwrap();
    assert_eq!(open("finish").unwrap(), record);
    assert_eq!(fs::read(unknown).unwrap(), b"preserve");
    assert_eq!(fs::read_dir(record).unwrap().count(), 1);
    use std::os::unix::ffi::OsStrExt;
    let bad = Path::new(std::ffi::OsStr::from_bytes(b"bad\xff"));
    assert_eq!(
        prepare_enrollment_directory(&base, bad, &policy::enrollment_access("import")).unwrap_err(),
        "worktree address is not UTF-8"
    );
    let other = base.join("other");
    let foreign = base.join("foreign");
    fs::create_dir(&other).unwrap();
    fs::create_dir(&foreign).unwrap();
    std::os::unix::fs::symlink(&foreign, other.join("enrollments")).unwrap();
    assert!(
        prepare_enrollment_directory(&other, &target, &policy::enrollment_access("import"))
            .unwrap_err()
            .starts_with("symlink path is not allowed:")
    );
    assert_eq!(fs::read_dir(foreign).unwrap().count(), 0);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn enrollment_keeps_probe_errors_and_never_replaces_a_file() {
    use chrono_worktree::prepare_enrollment_directory;
    use policy::{enrollment_access, enrollment_initialization};
    use std::fs;
    let finish = enrollment_access("finish");
    assert_eq!(
        enrollment_initialization(&finish, || Err("read failure".into()), "missing"),
        Err("read failure".into())
    );
    assert_eq!(
        enrollment_initialization(&finish, || Ok(false), "owner missing"),
        Err("owner missing".into())
    );
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let target = base.join("checkout");
    fs::create_dir(&target).unwrap();
    let import = enrollment_access("import");
    let record = prepare_enrollment_directory(&base, &target, &import).unwrap();
    fs::remove_dir(&record).unwrap();
    fs::write(&record, b"preserve").unwrap();
    for op in ["import", "deploy-owner"] {
        let access = enrollment_access(op);
        assert!(enrollment_initialization(&access, || panic!("unexpected probe"), "").unwrap());
        assert!(prepare_enrollment_directory(&base, &target, &access).is_err());
        assert_eq!(fs::read(&record).unwrap(), b"preserve");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn overlapping_roots_partition_paths_and_preserve_replaced_entries() {
    use std::{fs, os::unix::fs::MetadataExt};
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("root");
    let deep = root.join("one/two/three");
    let sibling = root.join("safe");
    let source = deep.join("bytes");
    let alias = deep.join("other");
    let scope = base.join("scope");
    fs::create_dir_all(&deep).unwrap();
    fs::create_dir(&sibling).unwrap();
    fs::write(&source, [7u8; 16384]).unwrap();
    fs::hard_link(&source, &alias).unwrap();
    let observe = |roots: Value| {
        fs::write(
            &scope,
            json!({"schema":"chrono-worktree-scope/v1","roots":roots,"owners":[]}).to_string(),
        )
        .unwrap();
        chrono_worktree::exercise_scope(&scope, None, &root, |_, _| panic!("discovery ran owner"))
            .unwrap()
    };
    let single = observe(json!([root]));
    let repeated = observe(json!([root, deep, root, deep]));
    assert_eq!(single["entries_examined"], repeated["entries_examined"]);
    let rows = repeated["members"].as_array().unwrap();
    assert_eq!(
        rows.iter().filter(|r| r["path"] == json!(deep)).count(),
        1,
        "{repeated}"
    );
    let total = |v: &Value| {
        v["members"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r["allocated_bytes"].as_u64().unwrap())
            .sum::<u64>()
    };
    assert_eq!(total(&single), total(&repeated));
    let here = rows.iter().find(|r| r["path"] == json!(deep)).unwrap();
    assert_eq!(
        here["allocated_bytes"],
        (deep.metadata().unwrap().blocks() + source.metadata().unwrap().blocks() * 2) * 512
    );
    assert!(
        repeated["method"]
            .as_str()
            .unwrap()
            .contains("hard-links-per-path")
    );
    assert!(repeated["physical_release_bytes"].is_null());
    let file = source.clone();
    let dir = sibling.clone();
    let changed = chrono_worktree::with_maintenance_observer(
        move |kind, p| {
            if kind == "scope-entry" && p == file {
                fs::rename(p, p.with_extension("old")).unwrap();
                fs::write(p, b"new").unwrap();
            }
            if kind == "scope-entry" && p == dir {
                fs::rename(p, p.with_extension("old")).unwrap();
                fs::create_dir(p).unwrap();
            }
        },
        || observe(json!([root, deep])),
    );
    assert_eq!(changed["complete"], false);
    for path in [source, sibling] {
        assert!(
            changed["errors"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["path"] == json!(path)),
            "{changed}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn maintenance_round_uses_the_frozen_scope_or_the_explicit_disk_input() {
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let config = ".chrono-harness/worktree.json";
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(config), b"{}").unwrap();
    let owner: policy::ScopeOwner = serde_json::from_value(json!({
        "root":root,"root_id":"1","common_id":"2","config_sha256":"frozen","cleanup_sha256":"policy"
    }))
    .unwrap();
    let disk = policy::maintain(&root, config, "explicit", Some("reader")).unwrap_err();
    assert!(disk.contains("missing field"), "{disk}");
    let frozen = policy::scoped_round(
        &root,
        config,
        b"[]".to_vec(),
        &owner,
        &policy::ScopeScan::default(),
    )
    .unwrap_err();
    assert_ne!(frozen, disk);
    fs::write(root.join(config), b"[]").unwrap();
    assert_eq!(
        policy::maintain(&root, config, "explicit", None).unwrap_err(),
        frozen
    );
    assert!(!root.join(".chrono-harness/state").exists());
    let raw = vec![0, 0xff];
    assert_eq!(
        policy::round_configuration(Some(&raw), |bytes| Ok::<_, ()>(bytes.clone()), || panic!()),
        Ok(raw.clone())
    );
    assert_eq!(
        policy::round_configuration(None, |_| panic!(), || Err::<(), _>("disk")),
        Err("disk")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scope_requires_physical_roots_and_retains_each_failed_address() {
    use std::{fs, os::unix::fs::symlink};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let file = root.join("scope");
    let observe = |path: &Path| {
        fs::write(
            &file,
            json!({"schema":"chrono-worktree-scope/v1","roots":[path],"owners":[]}).to_string(),
        )
        .unwrap();
        chrono_worktree::exercise_scope(&file, None, &root, |_, _| panic!())
    };
    for path in [Path::new("relative"), Path::new("/"), &root.join("..")] {
        assert_eq!(
            observe(path).unwrap_err(),
            "invalid maintenance scope or root"
        );
    }
    let physical = root.join("physical");
    fs::create_dir(&physical).unwrap();
    let item = physical.join("evidence");
    fs::write(&item, b"protected").unwrap();
    let alias = root.join("alias");
    symlink(&physical, &alias).unwrap();
    for path in [&alias, &item, &root.join("missing")] {
        let report = observe(path).unwrap();
        assert_eq!(report["complete"], false);
        let errors = report["errors"].as_array().unwrap();
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0]["path"], json!(path));
        assert_eq!(errors[0]["action"], "preserved");
        assert!(!errors[0]["error"].as_str().unwrap().is_empty());
    }
    assert_eq!(fs::read(&item).unwrap(), b"protected");
    assert_eq!(fs::read_link(&alias).unwrap(), physical);
    for identity in [None, Some(false)] {
        assert_eq!(
            policy::observed_identity(identity, || "changed"),
            Err("changed")
        );
    }
    assert_eq!(
        policy::observed_identity(Some(true), || panic!()),
        Ok::<_, String>(())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_round_observes_foreign_and_missing_trees_without_running_them() {
    use std::{
        fs,
        os::unix::fs::{MetadataExt, symlink},
    };
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let roots = base.join("roots");
    let scope = base.join("scope");
    let a = roots.join("a");
    let b = roots.join("b");
    let linked = roots.join("external");
    let ghost = roots.join("absent");
    let outside = base.join("outside");
    let id = |p: &Path| {
        let m = p.metadata().unwrap();
        format!("{}:{}", m.dev(), m.ino())
    };
    let primary = |p: &Path| {
        fs::create_dir_all(p.join(".git")).unwrap();
        fs::create_dir_all(p.join(".chrono-harness")).unwrap();
        let cfg = include_bytes!("../../../.chrono-harness/worktree.json");
        let policy = include_bytes!("../../../.chrono-harness/cleanup.json");
        fs::write(p.join(".chrono-harness/worktree.json"), cfg).unwrap();
        fs::write(p.join(".chrono-harness/cleanup.json"), policy).unwrap();
        json!({"root":p,"root_id":id(p),"common_id":id(&p.join(".git")),
            "config_sha256":digest(cfg),"cleanup_sha256":digest(policy)})
    };
    let first = primary(&a);
    let mut second = primary(&b);
    let other = primary(&outside);
    let slot = ".chrono-harness/state/collection/check.json";
    second["expire_local_check_slots"] = json!([slot]);
    second["expire_collection_baselines"] = json!(true);
    for path in [&linked, &ghost] {
        let meta = b.join(".git/worktrees").join(path.file_name().unwrap());
        fs::create_dir_all(&meta).unwrap();
        fs::write(meta.join("commondir"), "../..\n").unwrap();
        fs::write(meta.join("gitdir"), format!("{}/.git\n", path.display())).unwrap();
        if path == &linked {
            fs::create_dir(path).unwrap();
            fs::write(path.join(".git"), format!("gitdir: {}\n", meta.display())).unwrap();
            fs::create_dir_all(path.join(".chrono-harness")).unwrap();
            fs::write(
                path.join(".chrono-harness/worktree.json"),
                b"invalid foreign config",
            )
            .unwrap();
        }
    }
    fs::create_dir_all(a.join("nested/.git")).unwrap();
    fs::write(roots.join("loose"), b"no owner").unwrap();
    symlink(&outside, roots.join("alias")).unwrap();
    let write = |owners: Value| {
        let content =
            json!({"schema":"chrono-worktree-scope/v1","roots":[roots,roots,&a],"owners":owners})
                .to_string();
        fs::write(&scope, &content).unwrap();
        digest(content.as_bytes())
    };
    let pin = write(json!([]));
    let observe =
        |pin| chrono_worktree::exercise_scope(&scope, pin, &a, |_, _| panic!("unauthorized owner"));
    let seen = observe(Some(&pin)).unwrap();
    let members = seen["members"].as_array().unwrap();
    assert_eq!(
        members.iter().filter(|v| v["kind"] == "primary").count(),
        3,
        "{seen}"
    );
    assert!(
        members
            .iter()
            .any(|v| v["path"] == json!(linked) && v["coordinator"] == json!(b))
    );
    assert!(
        members
            .iter()
            .any(|v| v["kind"] == "missing" && v["path"] == json!(ghost))
    );
    assert!(
        members
            .iter()
            .any(|v| v["kind"] == "loose" && v["allocated_bytes"].is_number())
    );
    assert!(!members.iter().any(|v| v["path"] == json!(outside)));
    write(json!([other, first, second]));
    assert!(observe(Some(&pin)).unwrap_err().contains("digest"));
    let mut runs = Vec::new();
    let outcome=chrono_worktree::exercise_scope(&scope,None,&a,|p,request|{
        runs.push(p.to_owned());
        if p==a{
            assert_eq!(request,json!({"operation":"observe-maintenance"}));
            return Err("owner offline".into())
        }
        assert_eq!(request,json!({"operation":"observe-maintenance","expire_local_check_slots":[slot],"expire_collection_baselines":true}));
        Ok(json!({"status":"maintained","owned_work_joined":true,"round_started":true,
            "receipt":{"path":"result"},"complete_inventory":{"status":"observed","publication_complete":true},
            "output_retention":{"local_check_slots":{(slot):{"status":"retained"}},"collection_baselines":{"removed":0,"retained":1,"failed":0}}}))
    }).unwrap();
    assert_eq!(runs, [a.clone(), b.clone()], "{outcome}");
    assert_eq!(outcome["complete"], false);
    assert_eq!(outcome["owners"][2]["complete"], true);
    assert!(outcome["remaining"]["members"].is_array());
    write(json!([second]));
    let short = chrono_worktree::exercise_scope(&scope, None, &a, |_, _| Ok(json!({}))).unwrap();
    assert!(
        short["owners"][0]["error"]
            .as_str()
            .unwrap()
            .contains("slot")
    );
    fs::rename(b.join(".git"), b.join("old")).unwrap();
    fs::create_dir(b.join(".git")).unwrap();
    assert_eq!(observe(None).unwrap()["complete"], false);
    fs::remove_dir(b.join(".git")).unwrap();
    symlink(outside.join(".git"), b.join(".git")).unwrap();
    assert_eq!(observe(None).unwrap()["complete"], false);
    assert!(linked.exists() && outside.exists());
}
#[cfg(not(verus_keep_ghost))]
fn run(
    root: &Path,
    argv: Vec<String>,
    input: &[u8],
    out: usize,
    err: usize,
    timeout: u64,
    drift: bool,
) -> Result<(Value, Value), String> {
    let program = env!("CARGO_BIN_EXE_mock-worktree-child");
    let hash = if drift {
        "0".repeat(64)
    } else {
        digest(&std::fs::read(program).unwrap())
    };
    let cmd = CommandSpec {
        program: program.into(),
        args: argv,
        env: BTreeMap::from([("SAMPLE".into(), "declared".into())]),
        timeout_seconds: timeout,
        output_limit_bytes: err,
    };
    let receipt = run_process_observed_data(root, &cmd, input, &hash, out)?;
    Ok((serde_json::to_value(&receipt).unwrap(), receipt.compact()?))
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn bounded_process_records_raw_streams_actual_pid_and_checked_compaction() {
    let dir = tempfile::tempdir().unwrap();
    let input = [0, 1, 0xff, 0, 10];
    let (p, compact) = run(
        dir.path(),
        vec!["streams".into()],
        &input,
        input.len(),
        2,
        5,
        false,
    )
    .unwrap();
    assert!(p["failure"].is_null());
    assert_eq!(p["stdout_bytes"], json!(input));
    assert_eq!(p["stderr_bytes"], json!([255, 254]));
    assert_eq!(p["exit_code"], 7);
    assert_eq!(p["owned_work_joined"], true);
    assert_eq!(p["stdout_complete"], true);
    assert_eq!(p["stderr_complete"], true);
    assert_eq!(p["launcher_pid"], std::process::id());
    assert_ne!(p["child_pid"], p["launcher_pid"]);
    assert!(p["child_pid"].as_u64().unwrap() > 0);
    assert_eq!(p["stdin_sha256"], digest(&input));
    assert_eq!(p["environment"], json!({"SAMPLE":"declared"}));
    assert!(compact.get("stdout_bytes").is_none());
    assert_eq!(compact["stdout_length"], input.len());
    assert_eq!(compact["encoding"], "chrono-retained-process/v2");
    for (name, bytes) in [("stdout", input.as_slice()), ("stderr", &[255u8, 254][..])] {
        assert_eq!(compact[format!("{name}_length")], bytes.len());
        let encoded = hex::decode(compact[format!("{name}_zlib_hex")].as_str().unwrap()).unwrap();
        assert_eq!(
            policy::decompress_to_vec_zlib_with_limit(&encoded, bytes.len()).unwrap(),
            bytes
        );
        assert_eq!(compact[format!("{name}_sha256")], digest(bytes));
        for key in [name.to_string(), format!("{name}_sha256")] {
            let mut broken = p.clone();
            broken[key] = json!("different");
            let original: chrono_worktree::process::ProcessResult =
                serde_json::from_value(broken).unwrap();
            let mut records = Vec::new();
            let failure = policy::process_record(
                &mut records,
                Ok(original),
                |records, receipt| {
                    records.push(receipt.compact()?);
                    Ok(None)
                },
                |_, _| panic!("successful capture"),
            );
            assert_eq!(failure.unwrap_err(), "inconsistent original process stream");
            assert!(records.is_empty());
        }
    }
    assert!(run(dir.path(), vec!["streams".into()], &input, 8, 2, 5, true).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn process_limits_reject_bad_inputs_and_preserve_exact_prefixes() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let bad = run(dir, vec!["bad\0arg".into()], b"", 8, 8, 5, false).unwrap_err();
    assert_eq!(bad, "invalid command or resource bounds");
    assert_eq!(
        run(dir, vec![], b"", 8, 8, 0, false).unwrap_err(),
        "invalid command or resource bounds"
    );
    assert_eq!(
        run(dir, vec![], b"", 0, 8, 5, false).unwrap_err(),
        "invalid output transport limit"
    );
    let (p, compact) = run(dir, vec!["streams".into()], b"abcdef", 5, 2, 5, false).unwrap();
    assert_eq!(p["stdout_bytes"], json!(b"abcde"));
    assert_eq!(p["stdout_complete"], false);
    assert_eq!(p["stdout_sha256"], digest(b"abcde"));
    assert_eq!(compact["stdout_length"], 5);
    assert!(
        p["failure"]
            .as_str()
            .unwrap()
            .contains("stdout bound (5 B)")
    );
    assert_eq!(p["owned_work_joined"], true);
}

#[cfg(verus_keep_ghost)]
verus! {
fn capture_decisions(stored:usize,limit:usize,read:usize) {
    use policy::child_io::{stream_chunk,after_wait,Deadline,first_bound,finish_capture};
    let (taken,exceeded)=stream_chunk(limit,stored,read,false);
    if stored<=limit {
        assert(taken<=read && stored+taken<=limit);
        assert(exceeded==(taken<read));
    }
    let full=stream_chunk(8,7,1,false);
    let partial=stream_chunk(8,7,2,false);
    let sticky=stream_chunk(8,8,0,true);
    assert(full==(1usize,false) && partial==(1usize,true) && sticky==(0usize,true));
    let first=after_wait(false,false);
    let again=after_wait(false,true);
    assert(first is Timeout && again is Stop);
    let kept=first_bound(true,true,true);
    let output=first_bound(false,true,true);
    assert(kept.is_none() && output==Some("stdout"));
    let incomplete=finish_capture::<u8,u8>(Ok(7),Ok(()),Ok(()),true);
    let transfer=finish_capture::<u8,u8>(Ok(7),Err(1),Err(2),false);
    let reaping=finish_capture::<u8,u8>(Err(3),Err(1),Err(2),false);
    assert(incomplete==Ok::<(u8,bool),u8>((7u8,false)));
    assert(transfer==Err::<(u8,bool),u8>(1u8) && reaping==Err::<(u8,bool),u8>(3u8));
}

fn both_originals_fit() {
    let ok=policy::process::packed_streams(67108864,0);
    let too_large=policy::process::packed_streams(0,67108865);
    assert(ok && !too_large);
}
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn timeout_and_output_limit_leave_partial_results_and_reap_the_child() {
    let dir = tempfile::tempdir().unwrap();
    let (p, _) = run(dir.path(), vec!["burst".into()], b"", 8, 8, 4, false).unwrap();
    assert_eq!(p["stdout_bytes"], json!([171; 8].to_vec()));
    assert_eq!(p["stdout_complete"], false);
    let reason = p["failure"].as_str().unwrap();
    assert!(reason.contains("stdout bound (8 B)"), "{reason}");
    assert!(
        reason.contains(&format!("child {},", p["child_pid"])),
        "{reason}"
    );
    assert!(reason.contains(&p["argv"].to_string()), "{reason}");
    let (p, _) = run(dir.path(), vec!["streams".into()], b"", 8, 1, 4, false).unwrap();
    let reason = p["failure"].as_str().unwrap();
    assert!(reason.contains("stderr bound (1 B)"), "{reason}");
    assert_eq!(p["stderr_bytes"], json!([255]));
    assert_eq!(p["stderr_complete"], false);
    let t = Instant::now();
    let (p, _) = run(dir.path(), vec!["wait".into()], b"", 10, 10, 1, false).unwrap();
    let reason = p["failure"].as_str().unwrap();
    assert!(reason.contains("timeout (1s)"), "{reason}");
    assert!(reason.contains(&p["argv"].to_string()), "{reason}");
    assert!(p["exit_signal"].as_i64().is_some());
    assert!(t.elapsed() < Duration::from_secs(8));
    assert_eq!(p["owned_work_joined"], true);
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn child_reaping_alone_never_marks_inherited_native_work_joined() {
    let dir = tempfile::tempdir().unwrap();
    let marker = dir.path().join("child-did-finish");
    let (p, _) = run(
        dir.path(),
        vec!["leave-child".into(), marker.to_str().unwrap().into()],
        b"",
        10,
        10,
        5,
        false,
    )
    .unwrap();
    assert_eq!(p["exit_code"], 0);
    assert!(p["failure"].is_null());
    assert_eq!(p["owned_work_joined"], true);
    assert_eq!(std::fs::read(marker).unwrap(), b"finished");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registration_receives_only_the_selected_nested_tool_path() {
    let root = tempfile::tempdir().unwrap();
    let program = env!("CARGO_BIN_EXE_mock-worktree-child");
    let config: chrono_worktree::Config = serde_json::from_value(json!({
        "schema":"chrono-worktree-config/v2", "registration_program":program,
        "host_config":".chrono-harness/config.json", "remote":"origin",
        "git":{"program":"git","expected_version":null,"sha256":null},
        "environment":{"inherit":[],"values":{}}, "timeout_seconds":17,
        "output_limit_bytes":2048, "report_directory":".chrono-harness/state/"
    }))
    .unwrap();
    for path in [None, Some(""), Some("/first install/bin:/second/bin")] {
        let mut host_env = BTreeMap::from([("SSH_AUTH_SOCK".into(), "/host/socket".into())]);
        if let Some(value) = path {
            host_env.insert("PATH".into(), value.into());
        }
        let command = config.registration_command(root.path(), &host_env).unwrap();
        assert_eq!(command.program, program);
        assert_eq!(command.args, ["worktree-inputs-v1"]);
        assert_eq!(
            (command.timeout_seconds, command.output_limit_bytes),
            (17, 2048)
        );
        assert_eq!(command.env.get("PATH").map(String::as_str), path);
        assert_eq!(command.env.len(), usize::from(path.is_some()));
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn git_compaction_is_daily_per_coordinator_and_only_records_clean_exits() {
    use chrono_worktree::compact_git;
    use std::fs;

    let first = tempfile::tempdir().unwrap();
    let second = tempfile::tempdir().unwrap();
    let common = first.path().join(".git");
    fs::create_dir_all(common.join("objects")).unwrap();
    let git = |args: &[&str]| {
        assert!(
            matches!(
                args,
                [
                    "maintenance",
                    "run",
                    "--quiet",
                    "--task=loose-objects" | "--task=incremental-repack"
                ]
            ),
            "{args:?}"
        );
        Ok(())
    };
    let never = |_: &[&str]| panic!("unexpected git maintenance");
    let run = |now, command: fn(&[&str]) -> Result<(), String>| {
        compact_git(first.path(), &common, now, command)
    };
    let stamp = first.path().join("git-compaction.json");
    // Model a repository with loose objects and no packs. Git versions differ
    // in how they order multiple --task options in one invocation.
    let tasks = ["--task=loose-objects", "--task=incremental-repack"];
    let mut calls = 0;
    let result = compact_git(first.path(), &common, 100, |args| {
        assert_eq!(args, ["maintenance", "run", "--quiet", tasks[calls]]);
        assert!(!stamp.exists());
        calls += 1;
        Ok(())
    });
    assert_eq!(calls, 2);
    assert_eq!(result.unwrap()["status"], "git-exited-zero");
    for wake in 1..12 {
        assert_eq!(
            run(100 + wake * 7_200_000, never).unwrap()["status"],
            "not-due"
        );
    }
    assert_eq!(run(100, never).unwrap()["status"], "not-due");
    assert_eq!(run(86_400_099, never).unwrap()["status"], "not-due");
    assert!(run(99, never).is_err());
    assert_eq!(
        compact_git(second.path(), second.path(), 101, git).unwrap()["status"],
        "git-exited-zero"
    );

    let lock = common.join("objects/maintenance.lock");
    fs::write(&lock, "").unwrap();
    assert_eq!(run(86_400_100, never).unwrap()["status"], "busy");
    fs::remove_file(lock).unwrap();
    for error in ["git exited 7", "timed out"] {
        for fail_at in 0..tasks.len() {
            let mut calls = 0;
            let failed = compact_git(first.path(), &common, 86_400_100, |args| {
                assert_eq!(args, ["maintenance", "run", "--quiet", tasks[calls]]);
                calls += 1;
                if calls == fail_at + 1 {
                    Err(error.into())
                } else {
                    Ok(())
                }
            });
            assert_eq!(failed.unwrap_err(), error);
            assert_eq!(calls, fail_at + 1);
        }
    }
    let report = run(86_400_100, git).unwrap();
    assert_eq!(report["previous_ms"], 100);
    assert_eq!(report["status"], "git-exited-zero");
    assert_eq!(run(86_400_101, never).unwrap()["previous_ms"], 86_400_100);

    assert!(stamp.metadata().unwrap().len() <= 20);
    assert_eq!(run(604_800_000, git).unwrap()["status"], "git-exited-zero");
    assert_eq!(run(604_800_001, never).unwrap()["status"], "not-due");
    fs::remove_file(&stamp).unwrap();
    let publication = compact_git(first.path(), &common, 604_800_002, |args| {
        if args.last() == Some(&"--task=incremental-repack") {
            fs::create_dir(&stamp).unwrap();
        }
        git(args)
    });
    assert!(publication.is_err());
    assert!(stamp.is_dir());
    fs::remove_dir(&stamp).unwrap();
    assert_eq!(run(604_800_003, git).unwrap()["status"], "git-exited-zero");
    fs::write(&stamp, b"broken").unwrap();
    assert!(run(u64::MAX, never).is_err());
    assert_eq!(fs::read(&stamp).unwrap(), b"broken");
    fs::remove_file(&stamp).unwrap();
    std::os::unix::fs::symlink(second.path().join("git-compaction.json"), &stamp).unwrap();
    assert!(run(u64::MAX, never).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn linked_scratch_does_not_confer_report_or_checkout_disposal() {
    use policy::{linked_scratch_lease, linked_slot_lease};
    for (state, same, cache, uses, pending, handoff) in [
        ("active", true, false, 0, false, true),
        ("unknown", true, false, 0, false, true),
        ("retained", false, false, 0, false, true),
        ("terminal", true, true, 0, false, true),
        ("terminal", true, false, 1, false, true),
        ("retained", true, false, 0, true, true),
        ("retained", true, false, 0, false, false),
    ] {
        let denied = linked_scratch_lease(state, same, cache, uses, pending, handoff, || {
            panic!("ineligible checkout tried to acquire an execution lease")
        });
        assert_eq!(denied, Ok(None::<()>));
    }
    for state in ["terminal", "retained"] {
        for outcome in [Ok(Some(7)), Ok(None), Err("lease replaced".to_owned())] {
            assert_eq!(
                linked_scratch_lease(state, true, false, 0, false, true, || outcome.clone()),
                outcome
            );
        }
        let only_artifacts = policy::explicit_generation(true, false, true, true, 0, false);
        assert_eq!(
            linked_slot_lease(true, state, only_artifacts, true, || panic!(
                "report expiry"
            )),
            Ok(None::<()>)
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn linked_scratch_preserves_failures_and_rechecks_before_reporting_success() {
    use policy::checked_scratch;
    let drift = || Err("changed".to_owned());
    let failed = || Err("command failed".to_owned());
    assert_eq!(
        checked_scratch(drift(), || panic!("launched"), || panic!("postcheck")),
        drift()
    );
    for process in [Ok(()), failed()] {
        let mut trace = Vec::new();
        let result = checked_scratch(
            Ok(()),
            || {
                trace.push(process.clone());
                process.clone()
            },
            drift,
        );
        assert_eq!(trace, [process.clone()]);
        assert_eq!(result, drift());
        assert_eq!(
            checked_scratch(Ok(()), || process.clone(), || Ok(())),
            process
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn linked_scratch_uses_only_the_bound_coordinator_command() {
    use std::fs;
    let mock = Path::new(env!("CARGO_BIN_EXE_mock-worktree-child"));
    let root = mock.parent().unwrap();
    let name = mock.file_name().unwrap().to_str().unwrap();
    let target = tempfile::Builder::new()
        .prefix("linked target ")
        .tempdir()
        .unwrap();
    let marker = target.path().join("called");
    let lock = target.path().join("lease");
    let holder = fs::File::create(&lock).unwrap();
    holder.try_lock().unwrap();
    fs::write(target.path().join(name), b"not a program").unwrap();
    let config: chrono_worktree::Config = serde_json::from_value(json!({
        "schema":"chrono-worktree-config/v3", "host_config":"config.json",
        "remote":"origin", "git":{"program":"git"},
        "environment":{"inherit":[],"values":{"CHRONO_TEST_CHILD_VALUE":"owner"}},
        "timeout_seconds":5, "output_limit_bytes":1024, "report_directory":"reports/",
        "linked_scratch_maintenance":{
            "directory":"scratch","program":name,
            "args":["initialization",lock,marker,"maintain","86400"]
        }
    }))
    .unwrap();
    let command = config.linked_scratch_maintenance.as_ref().unwrap();
    let call = |pin: &str| policy::run_linked_scratch(root, target.path(), &config, command, pin);
    assert!(call(&digest(b"replaced")).is_err());
    assert!(!marker.exists());
    let (receipt, failure) = call(&digest(&fs::read(mock).unwrap())).unwrap();
    let observed: Value = serde_json::from_slice(&fs::read(marker).unwrap()).unwrap();
    assert_eq!(observed["cwd"], json!(root.canonicalize().unwrap()));
    assert_eq!(
        observed["args"],
        json!(["maintain", "86400", target.path()])
    );
    assert_eq!(observed["value"], "owner");
    assert_eq!(receipt["owned_work_joined"], true);
    assert_eq!(receipt["exit_code"], 37);
    assert!(failure.unwrap().contains("exit 37"));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn maintenance_records_failure_and_still_runs_later_host_operations() {
    let dir = tempfile::tempdir().unwrap();
    std::os::unix::fs::symlink(
        env!("CARGO_BIN_EXE_mock-worktree-child"),
        dir.path().join("fixture"),
    )
    .unwrap();
    let config = serde_json::from_value(json!({
        "schema":"chrono-worktree-config/v1", "host_config":".chrono-harness/config.json",
        "remote":"origin", "git":{"program":"git"}, "environment":{"inherit":[],"values":{}},
        "timeout_seconds":5, "output_limit_bytes":1024, "report_directory":".chrono-harness/state/worktree/",
        "maintenance_operations":{
            "absent":{"program":"missing","args":[]},
            "bounded":{"program":"fixture","args":["burst"]},
            "failed":{"program":"fixture","args":["streams"]},
            "joined":{"program":"fixture","args":["leave-child", "child-result"]}
        }
    })).unwrap();
    let mut report = json!({});
    let mut failures = Vec::new();
    chrono_worktree::maintain_host_operations(dir.path(), &config, &mut report, &mut failures);
    assert_eq!(failures.len(), 3);
    let result = &report["maintenance_operations"];
    let bounded = &result["bounded"];
    assert_eq!(bounded["stdout_length"], 1024);
    assert_eq!(bounded["stdout_sha256"], digest(&[0xab; 1024]));
    assert_eq!(bounded["stdout_complete"], false);
    let reason = bounded["failure"].as_str().unwrap();
    assert!(reason.contains("stdout bound (1024 B)"));
    assert_eq!(failures[1], format!("host operation bounded: {reason}"));
    assert!(
        result["absent"]["error"]
            .as_str()
            .unwrap()
            .contains("missing")
    );
    assert_eq!(result["failed"]["exit_code"], 7);
    assert_eq!(
        result["failed"]["sha256"],
        digest(&std::fs::read(dir.path().join("fixture")).unwrap())
    );
    assert_eq!(result["failed"]["stderr_sha256"], digest(&[255, 254]));
    assert_eq!(result["joined"]["exit_code"], 0);
    assert_eq!(result["joined"]["owned_work_joined"], true);
    assert_eq!(
        std::fs::read(dir.path().join("child-result")).unwrap(),
        b"finished"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn capture_rejects_sentinel_payload_and_propagates_original_write_failure() {
    use std::{
        io::Write,
        os::unix::{net::UnixStream, process::CommandExt},
        process::{Command, Stdio},
    };
    let dir = tempfile::tempdir().unwrap();
    let (captured, _) = run(
        dir.path(),
        vec!["sentinel-payload".into()],
        b"",
        8,
        8,
        4,
        false,
    )
    .unwrap();
    assert!(
        captured["failure"]
            .as_str()
            .unwrap()
            .starts_with("unexpected bytes on ownership descriptor;")
    );
    assert_eq!(captured["owned_work_joined"], true);
    let path = dir.path().join("original");
    std::fs::write(&path, b"keep").unwrap();
    let mut readonly = std::fs::File::open(&path).unwrap();
    let expected = readonly.write_all(b"x").unwrap_err().raw_os_error();
    let (read, send) = UnixStream::pair().unwrap();
    drop(send);
    let failure = policy::capture(
        Command::new(env!("CARGO_BIN_EXE_mock-worktree-child"))
            .arg("burst")
            .stdout(Stdio::piped())
            .process_group(0)
            .spawn()
            .unwrap(),
        read,
        &[],
        Duration::from_secs(4),
        [8, 8],
        [Some(readonly), None],
    )
    .err()
    .unwrap();
    assert!(expected.is_some());
    assert_eq!(failure.raw_os_error(), expected);
    assert_eq!(std::fs::read(path).unwrap(), b"keep");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn early_capture_error_cancels_and_reaps_only_a_held_child() {
    use std::{
        cell::RefCell,
        os::unix::{net::UnixStream, process::CommandExt},
        process::Command,
    };
    let steps = RefCell::new(Vec::new());
    for handle in [None, Some(37)] {
        policy::release_on_drop(
            handle,
            |pid| steps.borrow_mut().push(("cancel", *pid)),
            |pid| steps.borrow_mut().push(("wait", pid)),
        );
    }
    assert_eq!(steps.into_inner(), [("cancel", 37), ("wait", 37)]);
    let (read, _write) = UnixStream::pair().unwrap();
    let child = Command::new(env!("CARGO_BIN_EXE_mock-worktree-child"))
        .arg("wait")
        .process_group(0)
        .spawn()
        .unwrap();
    let pid = child.id() as i32;
    let start = Instant::now();
    let err = policy::capture(child, read, &[], Duration::MAX, [8, 8], [None, None])
        .err()
        .unwrap();
    assert_eq!(err.to_string(), "timeout cannot be represented");
    // Query only this mock, and never wait for a still-running process.
    let result = unsafe { policy::waitpid(pid, std::ptr::null_mut(), policy::WNOHANG) };
    let errno = std::io::Error::last_os_error().raw_os_error();
    assert_eq!((result, errno), (-1, Some(policy::ECHILD)));
    assert!(start.elapsed() < Duration::from_secs(8));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unpinned_command_preserves_input_environment_and_bound_error() {
    let root = tempfile::tempdir().unwrap();
    let mut cmd = CommandSpec {
        program: env!("CARGO_BIN_EXE_mock-worktree-child").into(),
        args: vec!["streams".into()],
        env: BTreeMap::from([("SAMPLE".into(), "declared".into())]),
        timeout_seconds: 5,
        output_limit_bytes: 4,
    };
    let data = [0, 255, 1, 10];
    let result = policy::RUN_PROCESS(root.path(), &cmd, &data).unwrap();
    let value = serde_json::to_value(result).unwrap();
    assert_eq!(value["stdout_bytes"], json!(data));
    assert_eq!(value["stderr_bytes"], json!([255, 254]));
    assert_eq!(value["exit_code"], 7);
    assert_eq!(value["environment"]["SAMPLE"], "declared");
    assert_eq!(
        value["environment"]["PATH"].as_str(),
        std::env::var("PATH").ok().as_deref()
    );
    assert!(value.get("launch_original").is_none());
    cmd.output_limit_bytes = 3;
    let err = policy::RUN_PROCESS(root.path(), &cmd, &data).err().unwrap();
    assert!(err.contains("stdout bound (3 B)"), "{err}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn report_json_preserves_the_exact_bytes_and_no_replace_policy() {
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("record.json");
    let first = policy::write_json(&file, &json!({"joined":false}), true).unwrap();
    assert_eq!(first, b"{\n  \"joined\": false\n}\n");
    assert_eq!(fs::read(&file).unwrap(), first);
    assert!(policy::write_json(&file, &json!(true), true).is_err());
    assert_eq!(fs::read(&file).unwrap(), first);
    assert_eq!(
        policy::write_json(&file, &json!(true), false).unwrap(),
        b"true\n"
    );
    assert_eq!(fs::read(&file).unwrap(), b"true\n");
    assert!(policy::write_json(&tmp.path().join("missing/report"), &json!(0), false).is_err());
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 1);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn installed_tool_uses_path_before_the_adjacent_binary() {
    use std::{env, fs, process::Command};
    let name = "chrono-test-tool";
    if let Some(expected) = env::var_os("WORKTREE_TEST_TOOL_PATH") {
        assert_eq!(chrono_worktree::installed_tool(name), Path::new(&expected));
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join(name);
    let exe = env::current_exe().unwrap();
    for found in [false, true] {
        if found {
            fs::write(&path, b"present").unwrap();
        }
        let expected = if found {
            Path::new(name).to_owned()
        } else {
            exe.parent().unwrap().join(name)
        };
        let output = Command::new(&exe)
            .args([
                "--exact",
                "installed_tool_uses_path_before_the_adjacent_binary",
            ])
            .env("PATH", dir.path())
            .env("WORKTREE_TEST_TOOL_PATH", expected)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stdout).contains("1 passed"),
            "{output:?}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_compile_binds_the_pair_only_for_the_complete_request() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let program = env!("CARGO_BIN_EXE_mock-worktree-child");
    for case in [
        "valid",
        "nested",
        "different",
        "flags",
        "suffix",
        "prefix",
        "short",
    ] {
        let mut report = json!({"source_root":root,"report_path":case});
        let originals = policy::ManagedProcessOriginals::begin(&mut report).unwrap();
        let original = root.join(format!("{case}.process"));
        let output = match case {
            "nested" => "{operation_state}/sub/a.rlib",
            "suffix" => "{operation_state}/a.o",
            "prefix" => "other/a.rlib",
            _ => "{operation_state}/a.rlib",
        };
        let emit = format!("--emit=link={output},dep-info={output}.d");
        let mut args = [
            "--crate-type=lib",
            "--no-cheating",
            "--no-external-by-default",
            "--num-threads",
            "2",
            "--output-json",
            "--compile",
            &emit,
            "root.rs",
            "-o",
            output,
            "-Zchecksum-hash-algorithm=sha256",
        ]
        .map(str::to_owned)
        .to_vec();
        match case {
            "different" => args[7].push_str(".wrong"),
            "flags" => args[4] = "1".into(),
            "short" => args.truncate(2),
            _ => (),
        }
        let mut expected = args.clone();
        if case == "valid" {
            let base = original.display();
            expected[7] = format!("--emit=link={base}/a.rlib,dep-info={base}/a.rlib.d");
            expected[10] = format!("{base}/a.rlib");
        }
        let cmd = CommandSpec {
            program: program.into(),
            args,
            env: BTreeMap::new(),
            timeout_seconds: 5,
            output_limit_bytes: 8192,
        };
        originals.run(&root, cmd, &mut report).unwrap();
        let read = |name: &str| {
            serde_json::from_slice::<Value>(&fs::read(original.join(name)).unwrap()).unwrap()
        };
        assert_eq!(read("intent.json")["argv"], json!(expected), "{case}");
        assert_eq!(read("stdout"), json!(expected), "{case}");
        expected.insert(0, program.into());
        assert_eq!(read("launch.json")["argv"], json!(expected), "{case}");
        assert_eq!(read("result.json")["argv"], json!(expected), "{case}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_process_originals_bind_the_report_and_preserve_existing_results() {
    use std::fs;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let target = root.join("other");
    fs::create_dir(&target).unwrap();
    let program = env!("CARGO_BIN_EXE_mock-worktree-child");
    let hash = digest(&fs::read(program).unwrap());
    for (name, mode, conflict) in [
        ("exit", "streams", false),
        ("prefix", "burst", false),
        ("occupied", "streams", true),
    ] {
        let fresh = || json!({"source_root":root,"report_path":name});
        let mut report = fresh();
        let originals = policy::ManagedProcessOriginals::begin(&mut report).unwrap();
        let relative = format!("{name}.process");
        let original = root.join(&relative);
        assert_eq!(
            report["managed_process_original"],
            json!({"path":relative,"joined":false})
        );
        let mut second = fresh();
        assert!(policy::ManagedProcessOriginals::begin(&mut second).is_err());
        assert_eq!(second, fresh());
        let result = original.join("result.json");
        if conflict {
            fs::write(&result, b"prior").unwrap();
        }
        let cmd = CommandSpec {
            program: program.into(),
            args: vec![mode.into()],
            env: BTreeMap::from([("SAMPLE".into(), "declared".into())]),
            timeout_seconds: 5,
            output_limit_bytes: 8,
        };
        let outcome = originals.run(&target, cmd, &mut report);
        let read = |name: &str| fs::read(original.join(name)).unwrap();
        let json_file = |name: &str| serde_json::from_slice::<Value>(&read(name)).unwrap();
        let intent = json_file("intent.json");
        let launch = json_file("launch.json");
        let compact = &report["managed_process"];
        assert_eq!(intent["executable_sha256"], hash);
        assert_eq!(intent["report_path"], name);
        assert_eq!(intent["argv"], json!([mode]));
        assert_eq!(launch["sha256"], hash);
        assert_eq!(launch["cwd"], json!(target));
        assert_eq!(launch["child_pid"], compact["child_pid"]);
        assert_eq!(
            launch["environment_digest"],
            digest(br#"{"SAMPLE":"declared"}"#)
        );
        assert_eq!(intent["environment_sha256"], launch["environment_digest"]);
        assert_eq!(
            compact["environment"],
            json!({"SAMPLE":digest(b"declared")})
        );
        assert!(!target.join(&relative).exists());
        let (stdout, stderr) = if mode == "streams" {
            assert_eq!(compact["exit_code"], 7);
            (vec![], vec![255, 254])
        } else {
            assert!(
                compact["failure"]
                    .as_str()
                    .unwrap()
                    .contains("stdout bound (8 B)")
            );
            assert_eq!(compact["stdout_complete"], false);
            (vec![0xab; 8], vec![])
        };
        assert_eq!(read("stdout"), stdout);
        assert_eq!(read("stderr"), stderr);
        if conflict {
            assert!(outcome.is_err());
            assert_eq!(read("result.json"), b"prior");
            assert_eq!(report["managed_process_original"]["joined"], false);
            continue;
        }
        let returned = serde_json::to_value(outcome.unwrap()).unwrap();
        let receipt = json_file("result.json");
        assert_eq!(receipt["owned_work_joined"], true);
        assert_eq!(report["managed_process_original"]["joined"], true);
        assert_eq!(receipt["environment"], compact["environment"]);
        assert_eq!(
            receipt["launch_original"],
            json!({"path":format!("{relative}/launch.json"),"sha256":digest(&read("launch.json"))})
        );
        for (stream, bytes) in [("stdout", stdout), ("stderr", stderr)] {
            let field = format!("{stream}_bytes");
            assert_eq!(returned[&field], json!(bytes));
            assert!(receipt.get(&field).is_none() && receipt.get(stream).is_none());
            assert_eq!(
                receipt[format!("{stream}_original")],
                json!({"path":format!("{relative}/{stream}"),"sha256":digest(&bytes),"length":bytes.len()})
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn process_binding_and_completion_preserve_the_first_failure() {
    use std::cell::RefCell;
    assert_eq!(
        policy::bind_process::<u8, _>(Err("reserve".into()), |_| panic!("bound")),
        Err("reserve".into())
    );
    assert_eq!(
        policy::bind_process(Ok(3), |joined| {
            assert!(!joined);
            Err("bind".into())
        }),
        Err("bind".into())
    );
    for joined in [false, true] {
        for fail in 0..=5 {
            let seen = RefCell::new(Vec::new());
            let step = |index: usize| {
                seen.borrow_mut().push(index);
                if index == fail {
                    Err(format!("failed {index}"))
                } else {
                    Ok(())
                }
            };
            let result = policy::finish_process(
                step(0),
                joined,
                || step(1),
                |i| step(i + 2),
                |actual| {
                    assert_eq!(actual, joined);
                    step(4)
                },
            );
            assert_eq!(
                result,
                if fail < 5 {
                    Err(format!("failed {fail}"))
                } else {
                    Ok(joined)
                }
            );
            assert_eq!(seen.into_inner(), (0..=fail.min(4)).collect::<Vec<_>>());
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn maintenance_probe_resets_even_when_the_observed_operation_unwinds() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let file = root.join("scope");
    std::fs::write(
        &file,
        json!({"schema":"chrono-worktree-scope/v1","roots":[root],"owners":[]}).to_string(),
    )
    .unwrap();
    let run = || chrono_worktree::exercise_scope(&file, None, &root, |_, _| panic!()).unwrap();
    let observed = std::panic::catch_unwind(|| {
        chrono_worktree::with_maintenance_observer(
            |kind, _| {
                if kind == "scope-entry" {
                    std::panic::panic_any(71u32);
                }
            },
            run,
        )
    });
    assert_eq!(observed.unwrap_err().downcast_ref::<u32>(), Some(&71));
    assert_eq!(run()["complete"], true);
    let expected = file.clone();
    let second = chrono_worktree::with_maintenance_observer(
        move |kind, path| {
            assert_eq!(kind, "scope-entry");
            assert_eq!(path, expected);
        },
        run,
    );
    assert_eq!(second["complete"], true);
    assert_eq!(run()["complete"], true);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn socket_batches_events_and_retains_new_events_after_owner_failure() {
    use std::os::unix::net::UnixDatagram;
    let (executor, sender) = UnixDatagram::pair().unwrap();
    let mut rounds = 0;
    chrono_worktree::serve_maintenance_socket(&executor, || panic!("empty queue ran a round"))
        .unwrap();
    sender.send(b"first").unwrap();
    sender.send(b"second").unwrap();
    let result = chrono_worktree::serve_maintenance_socket(&executor, || {
        rounds += 1;
        sender.send(b"during-round").unwrap();
        Err("owner failed".into())
    });
    assert_eq!(result.unwrap_err(), "owner failed");
    chrono_worktree::serve_maintenance_socket(&executor, || {
        rounds += 1;
        if rounds == 2 {
            sender.send(b"new-batch").unwrap();
        }
        Ok(())
    })
    .unwrap();
    assert_eq!(rounds, 3);
    sender.send(b"").unwrap();
    chrono_worktree::serve_maintenance_socket(&executor, || {
        rounds += 1;
        Ok(())
    })
    .unwrap();
    assert_eq!(rounds, 4);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn activated_service_preserves_queue_while_competing_for_the_same_lease() {
    use std::{fs, os::unix::net::UnixDatagram, sync::mpsc, thread};
    // Unix socket names must fit sockaddr_un on both supported kernels.
    let dir = tempfile::tempdir_in("/tmp").unwrap();
    let root = fs::canonicalize(dir.path()).unwrap();
    let state = root.join(".chrono-harness/state");
    fs::create_dir_all(&state).unwrap();
    fs::write(root.join(".chrono-harness/maintenance.json"), serde_json::to_vec(&json!({
        "schema":"chrono-unified-maintenance/v2","state_directory":".chrono-harness/state/owner/",
        "socket":".chrono-harness/state/socket"
    })).unwrap()).unwrap();
    let socket = UnixDatagram::bind(state.join("socket")).unwrap();
    let service = || socket.try_clone().unwrap();
    let result =
        chrono_worktree::run_maintenance_service_socket(&root, "missing", service()).unwrap();
    assert_eq!(result["status"], "maintenance-queue-empty");
    assert!(!state.join("owner").exists());

    fs::create_dir(state.join("owner")).unwrap();
    let lease = fs::File::create(state.join("owner/maintenance.lease")).unwrap();
    lease.lock().unwrap();
    UnixDatagram::unbound()
        .unwrap()
        .send_to(b"work", state.join("socket"))
        .unwrap();
    let (arrived, before_lease) = mpsc::channel();
    let (resume, finish) = mpsc::channel();
    let worker_root = root.clone();
    let worker_lease = state.join("owner/maintenance.lease");
    let inherited = service();
    let worker = thread::spawn(move || {
        chrono_worktree::with_maintenance_observer(
            move |kind, path| {
                if kind == "service-before-lease" {
                    assert_eq!(path, worker_lease);
                    let contender = fs::File::open("/").unwrap();
                    let excluded =
                        matches!(contender.try_lock(), Err(fs::TryLockError::WouldBlock));
                    drop(contender);
                    for command in ["maintain", "remove-exact", "cleanup", "host-maintenance"] {
                        let nested = chrono_worktree::run(&[command.into()]);
                        assert_eq!(nested.exit_code, 2);
                        assert!(
                            nested.stderr.contains("nested machine cleanup"),
                            "{command}"
                        );
                    }
                    let manifest = tempfile::NamedTempFile::new().unwrap();
                    let mut args = vec![
                        "clean-manifest".into(),
                        "--root".into(),
                        "/tmp".into(),
                        "--manifest".into(),
                        manifest.path().to_str().unwrap().into(),
                    ];
                    // Invalid JSON stops before repository access. Only deletion requires the lease.
                    assert_eq!(chrono_worktree::run(&args).exit_code, 64);
                    args.push("--delete".into());
                    assert!(
                        chrono_worktree::run(&args)
                            .stderr
                            .contains("nested machine cleanup")
                    );
                    arrived.send(excluded).unwrap();
                    finish.recv().unwrap();
                }
            },
            || {
                chrono_worktree::run_maintenance_service_socket(
                    &worker_root,
                    ".chrono-harness/missing",
                    inherited,
                )
            },
        )
    });
    let excluded = before_lease.recv_timeout(Duration::from_secs(10)).unwrap();
    resume.send(()).unwrap();
    // The lock owner's successor can still take the queued hint; a crashed
    // waiter must not consume it before ownership is obtained.
    socket.set_nonblocking(true).unwrap();
    let mut original = [0u8; 4];
    assert_eq!(socket.recv(&mut original).unwrap(), 4);
    assert_eq!(&original, b"work");
    drop(lease);
    assert_eq!(
        worker.join().unwrap().unwrap()["status"],
        "maintenance-queue-empty"
    );
    assert!(
        excluded,
        "service must exclude cleanup in independent clones"
    );

    UnixDatagram::unbound()
        .unwrap()
        .send_to(b"next", state.join("socket"))
        .unwrap();
    let error = chrono_worktree::run_maintenance_service_socket(
        &root,
        ".chrono-harness/missing",
        service(),
    )
    .unwrap_err();
    assert!(error.contains("No such file"), "{error}");
    assert!(
        matches!(socket.recv(&mut original),Err(e) if e.kind()==std::io::ErrorKind::WouldBlock)
    );
    fs::rename(state.join("owner"), state.join("kept")).unwrap();
    std::os::unix::fs::symlink(state.join("kept"), state.join("owner")).unwrap();
    UnixDatagram::unbound()
        .unwrap()
        .send_to(b"held", state.join("socket"))
        .unwrap();
    let error = chrono_worktree::run_maintenance_service_socket(
        &root,
        ".chrono-harness/missing",
        service(),
    )
    .unwrap_err();
    assert!(error.contains("symlink"), "{error}");
    assert_eq!(socket.recv(&mut original).unwrap(), 4);
    assert_eq!(&original, b"held");
    assert!(state.join("kept/maintenance.lease").is_file());
    let root_lock = fs::File::open("/").unwrap();
    root_lock.lock().unwrap();
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn socket_starts_a_second_round_for_the_sixty_fifth_queued_hint() {
    use std::os::unix::net::UnixDatagram;
    let (executor, sender) = UnixDatagram::pair().unwrap();
    rustix::net::sockopt::set_socket_recv_buffer_size(&executor, 262_144).unwrap();
    sender.set_nonblocking(true).unwrap();
    for _ in 0..65 {
        sender.send(b"x").unwrap();
    }
    let mut rounds = 0;
    chrono_worktree::serve_maintenance_socket(&executor, || {
        rounds += 1;
        Ok(())
    })
    .unwrap();
    assert_eq!(rounds, 2);
}

verus! {
fn expect(value: bool) requires value { if !value { panic!(); } }

#[cfg_attr(not(verus_keep_ghost), test)]
fn maintenance_selects_a_round_only_for_received_events() {
    expect(!policy::maintenance_has_events(0));
    expect(policy::maintenance_has_events(1));
    expect(policy::maintenance_has_events(64));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cleanup_excludes_writers_without_serializing_business_or_preview() {
    expect(policy::direct_cleanup("maintain", false));
    expect(policy::direct_cleanup("host-maintenance", false));
    expect(policy::direct_cleanup("cleanup", false));
    expect(policy::direct_cleanup("cleanup-remote", false));
    expect(policy::direct_cleanup("cleanup-fetch", false));
    expect(policy::direct_cleanup("cleanup-fetch-interrupted", false));
    expect(policy::direct_cleanup("retire-evidence", false));
    expect(policy::direct_cleanup("remove-named", false));
    expect(policy::direct_cleanup("remove-exact", false));
    expect(policy::direct_cleanup("sweep-expired", false));
    expect(policy::direct_cleanup("clean-lanes", true));
    expect(!policy::direct_cleanup("clean-lanes", false));
    expect(!policy::direct_cleanup("preview-expired", true));
    expect(!policy::direct_cleanup("host-maintenance-notify", false));
    expect(!policy::direct_cleanup("maintenance-service", false));
    expect(!policy::direct_cleanup("use", true));
    expect(!policy::direct_cleanup("check", false));
    expect(!policy::direct_cleanup("start", false));
}
}

#[cfg(verus_keep_ghost)]
verus! {
fn kernel_wait_boundaries(nanos: u128, interrupted: bool) {
    use policy::child_io::{poll_millis, poll_reply, PollReply};
    let delay = poll_millis(nanos);
    assert((delay == 0) == (nanos == 0));
    if nanos > 0 && nanos <= 2147483647000000u128 {
        assert(delay as int == (nanos as int - 1) / 1000000 + 1);
        assert((delay as int - 1) * 1000000 < nanos && nanos <= delay as int * 1000000);
    }
    if nanos > 2147483647000000u128 { assert(delay == i32::MAX); }
    let one = poll_millis(1);
    let exact = poll_millis(1000000);
    let partial = poll_millis(1000001);
    assert(one == 1 && exact == 1 && partial == 2);
    let zero = poll_reply(0, interrupted);
    let error = poll_reply(-1, false);
    let signal = poll_reply(-1, true);
    let event = poll_reply(1, interrupted);
    assert(zero is Again && error is Failed && signal is Again && event is Ready);
}
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registered_path_reply_belongs_to_the_exact_query() {
    use chrono_worktree::registered_nonartifact_paths;
    let paths = ["说明.txt", "cache/a", "message.py", "说明.txt"].map(String::from);
    let artifacts = serde_json::json!([{"path":"cache/","tracked":false}]);
    let outside = "registration returned paths outside the queried batch";
    for (reply, accepted) in [
        (vec![], true),
        (vec!["说明.txt", "message.py", "说明.txt"], true),
        (vec!["说明.txt", "说明.txt"], true),
        (vec!["说明.txt", "说明.txt", "说明.txt"], false),
        (vec!["message.py", "cache/a"], false),
        (vec!["unqueried.txt"], false),
    ] {
        let reply: Vec<String> = reply.into_iter().map(String::from).collect();
        let result = registered_nonartifact_paths(&artifacts, &paths, |request| {
            assert_eq!(
                *request,
                serde_json::json!({
                    "operation":"nonartifact-paths", "config":{"artifacts":artifacts}, "paths":paths,
                })
            );
            Ok(reply.clone())
        });
        assert_eq!(
            result,
            if accepted {
                Ok(reply)
            } else {
                Err(outside.into())
            }
        );
    }
    assert_eq!(
        registered_nonartifact_paths(&artifacts, &paths, |_| Err("query failed".into())),
        Err("query failed".into()),
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn fixed_filemap_siblings_are_direct_regular_blobs_in_git_order() {
    use chrono_worktree::facts::{filemap_siblings, parse_tree};
    let oid = "1".repeat(40);
    let tree = |entries: &[(&str, &str)]| {
        let mut raw = String::new();
        for (mode, path) in entries {
            raw.push_str(&format!("{mode} {oid}\t{path}\0"));
        }
        parse_tree(raw.as_bytes()).unwrap()
    };
    let root = "config/filemap.root.json";
    let entries = tree(&[
        ("100644 blob", root),
        ("100755 blob", "config/filemap.z.json"),
        ("100644 blob", "config/filemap.a.b.json"),
        ("100644 blob", "config/filemap..json"),
        ("100644 blob", "config/filemap.json"),
        ("100644 blob", "config/FILEMAP.x.json"),
        ("100644 blob", "config/filemap.x.json.bak"),
        ("120000 blob", "config/nested/filemap.x.json"),
        ("100644 blob", "filemap.other.json"),
    ]);
    assert_eq!(
        filemap_siblings(root, &entries).unwrap(),
        [
            "config/filemap..json",
            "config/filemap.a.b.json",
            "config/filemap.z.json"
        ]
    );
    assert_eq!(
        filemap_siblings("FILEMAP.json", &entries).unwrap(),
        ["filemap.other.json"]
    );
    let mut documents = std::collections::BTreeMap::from([
        (
            "cfg".into(),
            serde_json::json!({"registries":{"filemap":root}}),
        ),
        (root.into(), serde_json::json!({"files":[]})),
    ]);
    for name in filemap_siblings(root, &entries).unwrap() {
        documents.insert(name, serde_json::json!({"files":[{"path":"owned"}]}));
    }
    let request = chrono_worktree::registered_snapshot_request("cfg", "cfg", &documents, || {
        panic!("fragments without reservations require no mode projection")
    })
    .unwrap();
    assert_eq!(request["documents"], serde_json::json!(documents));
    assert!(request.get("tree").is_none());
    for mode in ["120000 blob", "160000 commit"] {
        let path = "config/filemap.bad.json";
        let error = filemap_siblings(root, &tree(&[(mode, path)])).unwrap_err();
        assert!(error.contains(path));
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registration_snapshot_uses_fixed_modes_only_for_the_selected_reservations() {
    use chrono_worktree::{facts::parse_tree, registered_snapshot_request};
    use serde_json::json;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    let mut documents = BTreeMap::from([
        ("cfg".into(), json!({"registries": {"filemap": "selected"}})),
        ("selected".into(), json!({"files": []})),
        ("other".into(), json!({"files": [], "reserved_files": []})),
    ]);
    let plain = registered_snapshot_request("entry", "cfg", &documents, || {
        panic!("plain FILEMAP requested a Git tree")
    })
    .unwrap();
    assert_eq!(
        plain,
        json!({"operation":"snapshot", "entry":"entry", "documents":documents})
    );

    documents.get_mut("selected").unwrap()["reserved_files"] = json!([{
        "selector":{"directory":"proof","suffix":".lean"}, "owner":"verification",
        "surface":"product", "verification":{"role":"data","roots":[]},
        "cost":"unmeasured","edges":[]
    }]);
    let oid = "1".repeat(40);
    let tree = [
        format!("100644 blob {oid}\tproof/a.lean\0"),
        format!("100755 blob {oid}\tproof/script\0"),
        format!("120000 blob {oid}\tproof/link\0"),
        format!("160000 commit {oid}\tmodule\0"),
    ]
    .concat();
    for (raw, expected) in [
        (
            tree.as_bytes(),
            json!({"proof/a.lean":"100644","proof/script":"100755","proof/link":"120000","module":"160000"}),
        ),
        (&b""[..], json!({})),
    ] {
        let snapshot = registered_snapshot_request("entry", "cfg", &documents, || {
            Ok(Arc::new(parse_tree(raw)?))
        })
        .unwrap();
        assert_eq!(
            snapshot,
            json!({"operation":"snapshot", "entry":"entry", "documents":documents, "tree":expected})
        );
    }
    assert_eq!(
        registered_snapshot_request("entry", "cfg", &documents, || Err(
            "fixed tree unavailable".into()
        )),
        Err("fixed tree unavailable".into())
    );
}
