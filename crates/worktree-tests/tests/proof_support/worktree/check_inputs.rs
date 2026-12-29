#[cfg(verus_keep_ghost)]
use super::policy as input_policy;
#[cfg(not(verus_keep_ghost))]
use chrono_worktree::verified_lifecycle as input_policy;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

// A child launch can temporarily retain another thread's open descriptions.
// Allow the lease tests to run together, excluding only the spawn itself.
#[cfg(not(verus_keep_ghost))]
static WORKSPACE_LEASES: std::sync::RwLock<()> = std::sync::RwLock::new(());

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_pair_capture_checks_both_endpoints_and_keeps_failed_workspaces() {
    use input_policy::{CaptureScope, capture_local, digest, output_arguments, with_report};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{env, fs, path::Path, process::Command};

    // Only synthetic variables cross this child boundary. In particular the
    // two masks are deliberately declared on the opposite side from inherit.
    let Some(home) = env::var_os("PAIR_TEST_ROOT") else {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let mut command = Command::new(env::current_exe().unwrap());
        command
            .args([
                "--exact",
                "local_pair_capture_checks_both_endpoints_and_keeps_failed_workspaces",
                "--nocapture",
            ])
            .env_clear()
            .env("PAIR_TEST_ROOT", &root)
            .env("HOME", &root)
            .env("PAIR_OLD", "old")
            .env("PAIR_NEW", "new")
            .env("MASK_OLD", "private-old")
            .env("MASK_NEW", "private-new")
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped());
        let process = {
            let _launch = WORKSPACE_LEASES.write().unwrap();
            command.spawn().unwrap()
        };
        let child = process.wait_with_output().unwrap();
        assert!(
            child.status.success() && String::from_utf8_lossy(&child.stdout).contains("1 passed;"),
            "{child:?}"
        );
        return;
    };
    assert_eq!(
        output_arguments(vec!["pair".into()], "p", true, "reader"),
        ["pair", "--output", "p", "--report-consumer", "reader"]
    );
    let home = Path::new(&home);
    let mock = env!("CARGO_BIN_EXE_mock-publication-git");
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":".chrono-harness/config.json",
        "remote":"origin","git":{"program":mock},"environment":{"inherit":[],"values":{"HOME":home,"PATH":"fallback"}},
        "timeout_seconds":10,"output_limit_bytes":1048576,"report_directory":".chrono-harness/state/worktrees/"});
    let profile = ".chrono-harness/local.json";
    let context_path = ".chrono-harness/state/context.json";
    let prior_pair = ".chrono-harness/state/prior.json";
    let base = "a".repeat(40);
    let candidate = "b".repeat(40);
    let stage = ".chrono-harness/state/input-workspaces/$STAGE";
    let hash = |raw: &str| hex::encode(Sha256::digest(raw.as_bytes()));
    let environment = json!({"PAIR_OLD":"old","PAIR_NEW":"new","MASK_OLD":null,"MASK_NEW":null,
        "PAIR_TEST_ROOT":null,"PATH":"fallback"});

    for case in [
        "preferred",
        "base-only",
        "not-full",
        "conflict",
        "unit",
        "collection",
        "pair-over-budget",
        "missing",
        "short",
        "changed",
        "conflict-file",
        "nonzero-file",
        "file",
        "delta-file",
        "wrong-commit",
        "different-reply",
        "capture-failed",
        "bad-inherit",
        "bad-mask",
    ] {
        let root = home.join(case);
        fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
        let mut old = json!({"schema_version":5,"environment":{
            "inherit":["HOME","PAIR_OLD","MASK_NEW"],"credential_environment":["MASK_OLD"],
            "inputs":[{"relative_to_tool":"old-package"}]}});
        let mut new = json!({"schema_version":5,"environment":{
            "inherit":["PAIR_NEW","MASK_OLD"],"credential_environment":["MASK_NEW"],"inputs":[]}});
        if case == "bad-inherit" {
            new["environment"]["inherit"][1] = Value::Null;
        }
        if matches!(case, "bad-inherit" | "bad-mask") {
            old["environment"]["credential_environment"][0] = json!(7);
        }
        let retained = json!({"commit":base,"config_path":profile,"config_digest":digest(&old).unwrap(),
            "selection":{"platform":"test"},"effective_config_path":profile,"kind":"retained"});
        let mut pair = json!({"base":retained,"candidate":retained});
        let side = if case == "base-only" {
            pair["candidate"]["config_digest"] = json!("another config");
            "base"
        } else {
            pair["base"]["kind"] = json!("secondary");
            "candidate"
        };
        let context = json!({"retained_inputs":prior_pair});
        let mut previous = json!({"context_digest":digest(&context).unwrap(),(side):base,
            "status":"warn","scope":"configured-judges","preparation":{"result":{"source":"local","scope":null}},
            "request":{"config_path":profile,"observations":{"retained":pair}}});
        if matches!(case, "not-full" | "pair-over-budget") {
            previous["preparation"]["result"]["scope"] = json!({"kind":"unit","unit":"old"});
        }
        if matches!(case, "conflict" | "not-full" | "unit" | "collection") {
            previous["request"]["observations"]["retained"][side]["kind"] = json!("wrong");
        }
        fs::write(root.join(context_path), context.to_string()).unwrap();
        fs::write(root.join(prior_pair), pair.to_string()).unwrap();
        fs::write(
            root.join(".chrono-harness/state/report.json"),
            previous.to_string(),
        )
        .unwrap();

        let step = |cwd: &Path, argv: &[&str], stdout: &str| json!({"call":{"cwd":cwd,"argv":argv,"stdin":""},"stdout":stdout,"exit":0});
        let mut plan = vec![
            step(&root, &["--version"], "git version 2.49.0\n"),
            step(
                &root,
                &["--no-replace-objects", "show", &format!("{base}:{profile}")],
                &old.to_string(),
            ),
        ];
        let scope = match case {
            "unit" => Some(CaptureScope::Unit {
                unit: "book".into(),
            }),
            "collection" | "delta-file" => Some(CaptureScope::Collect {
                manifest: "manifest".into(),
            }),
            _ => None,
        };
        let mut current = json!({"commit":if case=="wrong-commit"{&base}else{&candidate},
            "config_path":profile,"selection":{"platform":"test"}});
        let fresh = matches!(
            case,
            "unit" | "collection" | "not-full" | "pair-over-budget" | "delta-file"
        );
        let mut baseline = if fresh {
            json!({"commit":base,"config_path":profile,"kind":"fresh"})
        } else {
            retained
        };
        if case == "pair-over-budget" {
            let digest = hash("artifact");
            let entry = json!({"sha256":digest,"blob":format!("inputs/{digest}"),"length":8});
            let files: serde_json::Map<_, _> = (0..3072)
                .map(|i| (format!("input-{i}"), entry.clone()))
                .collect();
            current["files"] = Value::Object(files);
            baseline["files"] = current["files"].clone();
            assert!(current.to_string().len() < 1_048_576);
            assert!(baseline.to_string().len() < 1_048_576);
            assert!(current.to_string().len() + baseline.to_string().len() > 1_048_576);
        }
        let pair_key = hash(&(hash(&baseline.to_string()) + &hash(&current.to_string())));
        let target = format!(".chrono-harness/state/inputs/local/{pair_key}.json");
        let snapshot = format!("{stage}/candidate.json");
        let checkout = root.join(stage).join("base");
        let old_file = if fresh {
            ".chrono-harness/state/local-base.json".to_owned()
        } else {
            format!("{stage}/baseline.json")
        };
        let old_root = if fresh { &checkout } else { &root };
        let output = json!({"base":baseline,"candidate":current});
        let capture = |historical: bool| {
            let (cwd, file, commit, bytes) = if historical {
                (old_root, &old_file, &base, baseline.to_string())
            } else {
                (&root, &snapshot, &candidate, current.to_string())
            };
            let mut args = vec![
                if scope.is_some() {
                    "capture-delta"
                } else {
                    "capture"
                },
                "--host-root",
                ".",
                "--config",
                profile,
                "--commit",
                commit.as_str(),
            ];
            if historical || scope.is_some() {
                args.extend(["--base", &base, "--candidate", &candidate]);
            }
            if historical {
                args.extend(["--candidate-root", root.to_str().unwrap()]);
            }
            match case {
                "unit" => args.extend(["--unit", "book"]),
                "collection" | "delta-file" => args.extend(["--scope", "collection"]),
                _ => (),
            }
            args.extend(["--output", file]);
            let mut row = step(cwd, &args, &bytes);
            row["write"] = json!({"path":cwd.join(file),"bytes":bytes});
            row["environment"] = environment.clone();
            if matches!(
                case,
                "missing"
                    | "short"
                    | "changed"
                    | "conflict-file"
                    | "nonzero-file"
                    | "file"
                    | "delta-file"
            ) {
                row["bulk"] = json!(match case {
                    "conflict-file" => "conflict",
                    "nonzero-file" => "missing",
                    "delta-file" => "file",
                    _ => case,
                });
                row["stdout"] = json!(format!("{bytes:2048}"));
            }
            row
        };
        let failure = match case {
            "bad-inherit" => Some("invalid input environment name"),
            "bad-mask" => Some("invalid input credential name"),
            "capture-failed" => Some("capture exited 23: refused"),
            "different-reply" => Some("capture reply differs from"),
            "wrong-commit" => Some("wrong endpoint or profile"),
            "conflict" => Some("E_INPUT_IDENTITY:"),
            "missing" => Some("bulk channel or receipt mismatch"),
            "changed" | "short" | "conflict-file" => {
                Some("bulk response length or receipt mismatch")
            }
            "nonzero-file" => Some("capture exited 23: refused"),
            _ => None,
        };
        if !case.starts_with("bad-") {
            let mut row = capture(false);
            if case == "different-reply" {
                row["stdout"] = json!("{}");
            }
            if matches!(case, "capture-failed" | "nonzero-file") {
                row["exit"] = json!(23);
                row["stderr"] = json!("refused\n");
                if case == "capture-failed" {
                    row["stdout"] = json!("not JSON");
                }
            }
            plan.push(row);
        }
        if fresh {
            let mut clone = step(
                &root,
                &[
                    "--no-replace-objects",
                    "-c",
                    "core.hooksPath=/dev/null",
                    "clone",
                    "--shared",
                    "--no-checkout",
                    "--template=",
                    "--",
                    root.to_str().unwrap(),
                    checkout.to_str().unwrap(),
                ],
                "",
            );
            clone["mkdir"] = json!(checkout.join(".chrono-harness/state"));
            plan.push(clone);
            plan.push(step(
                &checkout,
                &[
                    "--no-replace-objects",
                    "-c",
                    "core.hooksPath=/dev/null",
                    "checkout",
                    "--detach",
                    &base,
                ],
                "",
            ));
            plan.push(capture(true));
        }
        if failure.is_none() {
            let mut row = step(
                &root,
                &[
                    "pair",
                    "--host-root",
                    ".",
                    "--base-root",
                    old_root.to_str().unwrap(),
                    "--base-snapshot",
                    &old_file,
                    "--candidate-snapshot",
                    &snapshot,
                    "--output",
                    &target,
                ],
                &output.to_string(),
            );
            row["write"] = json!({"path":root.join(&target),"bytes":output.to_string()});
            row["environment"] = environment.clone();
            if case == "pair-over-budget" {
                row["bulk"] = json!("file");
            }
            plan.push(row);
        }
        for row in &mut plan[2..] {
            row["capture_workspace"] = json!(root.join(".chrono-harness/state/input-workspaces"));
        }
        fs::write(home.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
        fs::write(home.join("git-trace"), []).unwrap();
        fs::write(home.join("transfers"), []).unwrap();
        let mut settings = settings.clone();
        if plan.get(2).is_some_and(|step| step["bulk"].is_string()) {
            settings["output_limit_bytes"] = json!(1024);
        }
        let report = with_report(
            &root,
            ".chrono-harness/worktree.json",
            serde_json::from_value(settings.clone()).unwrap(),
            &serde_json::to_vec(&settings).unwrap(),
            "inspect",
            "observed",
            |runner, token, report| {
                let (path, guard) = capture_local(
                    runner,
                    &root,
                    profile,
                    context_path,
                    &base,
                    &candidate,
                    &new,
                    scope.as_ref(),
                    mock,
                    token,
                    report,
                )?;
                assert_eq!(path, target);
                assert!(guard.is_none());
                Ok(())
            },
        )
        .unwrap();
        let trace = fs::read_to_string(home.join("git-trace")).unwrap();
        let transfers = fs::read_to_string(home.join("transfers")).unwrap();
        assert_eq!(
            transfers.lines().count(),
            plan.iter().filter(|s| s["bulk"].is_string()).count(),
            "{case}: {report}"
        );
        assert!(transfers.lines().all(|dir| !Path::new(dir).exists()));
        assert_eq!(
            trace.lines().count(),
            plan.len(),
            "{case}: {report}\n{trace}"
        );
        assert_eq!(
            fs::read_to_string(root.join(prior_pair)).unwrap(),
            pair.to_string()
        );
        if let Some(reason) = failure {
            assert_eq!(report["status"], "failed", "{case}: {report}");
            assert!(
                report["error"].as_str().unwrap().starts_with(reason),
                "{case}: {report}"
            );
            assert!(!root.join(&target).exists());
            if case.starts_with("bad-") {
                assert!(!root.join(".chrono-harness/state/input-workspaces").exists());
                continue;
            }
        } else {
            assert_eq!(
                report["status"],
                "observed",
                "{case} (pair {} bytes) failed: {}",
                output.to_string().len(),
                report["error"]
            );
            assert_eq!(
                fs::read_to_string(root.join(&target)).unwrap(),
                output.to_string()
            );
            assert_eq!(report.get("retained_base_context_digest").is_some(), !fresh);
        }
        let stage = root.join(report["input_workspace"].as_str().unwrap());
        assert_eq!(
            report["input_workspace_disposal"]["removed"],
            failure.is_none()
        );
        assert_eq!(stage.exists(), failure.is_some());
        if failure.is_some() {
            assert_eq!(
                fs::read_to_string(stage.join("candidate.json")).unwrap(),
                current.to_string()
            );
        }
        let processes = report["input_processes"].as_array().unwrap();
        assert_eq!(
            processes.len(),
            if fresh {
                3
            } else if failure.is_some() {
                1
            } else {
                2
            }
        );
        assert_eq!(
            processes[0]["exit_code"],
            if matches!(case, "capture-failed" | "nonzero-file") {
                23
            } else {
                0
            }
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn only_the_historical_checkout_needs_a_separate_candidate_root() {
    for scope in [
        None,
        Some(("--unit", "book")),
        Some(("--scope", "collection")),
    ] {
        let cmd = if scope.is_some() {
            "capture-delta"
        } else {
            "capture"
        };
        let mut current = vec![
            cmd,
            "--host-root",
            ".",
            "--config",
            "cfg",
            "--commit",
            "new",
        ];
        let mut prior = vec![
            cmd,
            "--host-root",
            ".",
            "--config",
            "cfg",
            "--commit",
            "old",
            "--base",
            "old",
            "--candidate",
            "new",
            "--candidate-root",
            "/host tree",
        ];
        if let Some((option, value)) = scope {
            current.extend(["--base", "old", "--candidate", "new", option, value]);
            prior.extend([option, value]);
        }
        let args =
            |old| input_policy::capture_arguments(old, "/host tree", "cfg", "old", "new", scope);
        assert_eq!(args(false), current);
        assert_eq!(args(true), prior);
    }
}

#[cfg(not(verus_keep_ghost))]
fn age_workspace(path: &std::path::Path) {
    use std::{fs, time::SystemTime};
    for entry in fs::read_dir(path).unwrap() {
        let entry = entry.unwrap();
        fs::File::open(entry.path())
            .unwrap()
            .set_modified(SystemTime::UNIX_EPOCH)
            .unwrap();
    }
    fs::File::open(path)
        .unwrap()
        .set_modified(SystemTime::UNIX_EPOCH)
        .unwrap();
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn expiry_reports_each_refusal_in_visit_order_and_counts_only_completed_removals() {
    let _leases = WORKSPACE_LEASES.read().unwrap();
    use chrono_worktree::{InputWorkspace, expire_input_workspaces};
    use std::fs;
    let checkout = tempfile::tempdir().unwrap();
    let root = checkout.path();
    assert_eq!(expire_input_workspaces(root, 0, |_| panic!()), Ok(0));
    let make = || {
        let path = InputWorkspace::allocate(root).unwrap().path().to_owned();
        age_workspace(&path);
        path
    };
    let [a, b, removed, gone] = [make(), make(), make(), make()];
    let mut calls = vec![];
    let mut refused = vec![];
    let result = expire_input_workspaces(root, 0, |name| {
        let path = root.join(name);
        calls.push(path.clone());
        if path == removed {
            return Ok(());
        }
        if path == gone {
            fs::remove_dir_all(&path).unwrap();
            return Err("concurrent removal".into());
        }
        let error = if path == a {
            "first source"
        } else {
            "second source"
        };
        refused.push(format!("{}: {error}", path.display()));
        Err(error.into())
    });
    assert_eq!(calls.len(), 4);
    assert_eq!(refused.len(), 2);
    assert_eq!(
        result,
        Err(format!("removed 1, preserved: {}", refused.join("; ")))
    );
    assert!(a.exists() && b.exists() && !removed.exists() && !gone.exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn a_recent_member_or_nested_checkout_blocks_only_its_own_directory() {
    let _leases = WORKSPACE_LEASES.read().unwrap();
    use chrono_worktree::{InputWorkspace, expire_input_workspaces};
    use std::fs;
    let checkout = tempfile::tempdir().unwrap();
    let root = checkout.path();
    let make = || InputWorkspace::allocate(root).unwrap().path().to_owned();
    let large = make();
    let protected = make();
    let sibling = make();
    for n in 0..512 {
        fs::write(large.join(n.to_string()), "old").unwrap();
    }
    fs::write(protected.join(".git"), "gitdir: ../external").unwrap();
    for path in [&large, &protected, &sibling] {
        age_workspace(path);
    }
    let start = std::time::Instant::now();
    fs::write(large.join("511"), "new").unwrap();
    assert_eq!(expire_input_workspaces(root, 0, |_| Ok(())).unwrap(), 1);
    assert!(protected.exists() && large.exists() && !sibling.exists());
    eprintln!(
        "512 members, three directories, mock source check {:?}",
        start.elapsed()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn maintenance_checks_nested_writes_again_after_source_validation() {
    let _leases = WORKSPACE_LEASES.read().unwrap();
    use chrono_worktree::{InputWorkspace, expire_input_workspaces};
    use std::{fs, time::SystemTime};
    let checkout = tempfile::tempdir().unwrap();
    let root = checkout.path();
    let stage = InputWorkspace::allocate(root).unwrap();
    let path = stage.path().to_owned();
    let nested = path.join("nested");
    let output = nested.join("object");
    fs::create_dir(&nested).unwrap();
    fs::write(&output, "old").unwrap();
    drop(stage);
    let age = |p| {
        fs::File::open(p)
            .unwrap()
            .set_modified(SystemTime::UNIX_EPOCH)
            .unwrap()
    };
    for p in [&path, &nested, &output, &path.join("owner")] {
        age(p);
    }
    let count = expire_input_workspaces(root, 21600, |_| {
        fs::write(&output, "new").unwrap();
        Ok(())
    })
    .unwrap();
    assert_eq!(count, 0);
    assert_eq!(fs::read(&output).unwrap(), b"new");
    assert_eq!(expire_input_workspaces(root, 1, |_| Ok(())).unwrap(), 0);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn changed_owner_after_source_check_blocks_only_its_own_removal() {
    let _leases = WORKSPACE_LEASES.read().unwrap();
    use chrono_worktree::{InputWorkspace, expire_input_workspaces};
    use std::fs;
    let checkout = tempfile::tempdir().unwrap();
    let root = checkout.path();
    let make = || InputWorkspace::allocate(root).unwrap().path().to_owned();
    let changed = make();
    let sibling = make();
    let marker = changed.join("owner");
    let mut bytes = fs::read(&marker).unwrap();
    bytes[0] ^= 1;
    age_workspace(&changed);
    age_workspace(&sibling);
    let removed = expire_input_workspaces(root, 0, |name| {
        if root.join(name) == changed {
            fs::write(&marker, &bytes).unwrap();
            // Preserve age and length so only the binding can reject this directory.
            age_workspace(&changed);
        }
        Ok(())
    })
    .unwrap();
    assert_eq!(removed, 1);
    assert_eq!(fs::read(&marker).unwrap(), bytes);
    assert!(!sibling.exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_capture_requires_a_released_directory_and_protects_other_roots() {
    let _leases = WORKSPACE_LEASES.read().unwrap();
    use chrono_worktree::{InputWorkspace, expire_input_workspaces};
    use std::{fs, os::unix::fs::symlink};
    let checkout = tempfile::tempdir().unwrap();
    let root = checkout.path();
    let stage = InputWorkspace::allocate(root).unwrap();
    let path = stage.path().to_owned();
    let state = root.join(".chrono-harness/state");
    assert_eq!(path.parent().unwrap(), state.join("input-workspaces"));
    let historical = state.join("local-inputs-unknown");
    fs::create_dir(&historical).unwrap();
    let pair = state.join("pair.json");
    fs::write(&pair, b"retained").unwrap();
    symlink(&pair, path.join("tool")).unwrap();
    let second = InputWorkspace::allocate(root).unwrap();
    assert_ne!(stage.path(), second.path());
    let reader = fs::File::open(second.path()).unwrap();
    let delayed = second.path().to_owned();
    reader.lock_shared().unwrap();
    assert!(!second.finish(true).unwrap());
    let expire = |keep| expire_input_workspaces(root, keep, |_| Ok(())).unwrap();
    assert_eq!(expire(0), 0);
    drop(reader);
    assert_eq!(expire(0), 0);
    age_workspace(&delayed);
    assert_eq!(expire(0), 1);
    assert!(stage.finish(true).unwrap());
    assert!(!path.exists());
    assert!(historical.exists());
    assert_eq!(fs::read(pair).unwrap(), b"retained");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn input_recheck_preserves_read_errors_and_rejects_changed_presence_hash_or_size() {
    use input_policy::verify_input_identity;
    let original = Some(("original".to_owned(), 7));
    assert_eq!(verify_input_identity(&None, Ok(None)), Ok(()));
    assert_eq!(
        verify_input_identity(&original, Ok(original.clone())),
        Ok(())
    );
    assert_eq!(
        verify_input_identity(&original, Err("unreadable".into())),
        Err("unreadable".into())
    );
    for (before, after) in [
        (None, original.clone()),
        (original.clone(), None),
        (original.clone(), Some(("changed".into(), 7))),
        (original.clone(), Some(("original".into(), 8))),
    ] {
        assert_eq!(
            verify_input_identity(&before, Ok(after)).unwrap_err(),
            "declared input changed during local preparation"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn workspace_markers_bind_both_directories_and_the_leaf_before_removal() {
    let _leases = WORKSPACE_LEASES.read().unwrap();
    use chrono_worktree::InputWorkspace;
    use sha2::{Digest, Sha256};
    use std::{fs, os::unix::fs::MetadataExt, path::Path};
    let checkout = tempfile::tempdir().unwrap();
    let root = checkout.path();
    let identity = |path: &Path| {
        let meta = fs::symlink_metadata(path).unwrap();
        format!("{}:{}", meta.dev(), meta.ino())
    };
    let a = InputWorkspace::allocate(root).unwrap();
    let b = InputWorkspace::allocate(root).unwrap();
    let original = |path: &Path| {
        let label = path.file_name().unwrap().to_str().unwrap();
        let fields = [
            "chrono-input-workspace/v1",
            &identity(root),
            label,
            &identity(path),
        ];
        let expected = hex::encode(Sha256::digest(serde_json::to_vec(&fields).unwrap()));
        let bytes = fs::read(path.join("owner")).unwrap();
        assert_eq!(bytes, expected.as_bytes());
        bytes
    };
    let left = a.path().to_owned();
    let right = b.path().to_owned();
    let (first, second) = (original(&left), original(&right));
    fs::write(left.join("owner"), &second).unwrap();
    fs::write(right.join("owner"), &first).unwrap();
    assert!(!a.finish(true).unwrap());
    assert!(!b.finish(true).unwrap());
    assert_eq!(fs::read(left.join("owner")).unwrap(), second);
    assert_eq!(fs::read(right.join("owner")).unwrap(), first);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_capture_keeps_diagnostics_and_rejects_replaced_or_unowned_directories() {
    let _leases = WORKSPACE_LEASES.read().unwrap();
    use chrono_worktree::{InputWorkspace, expire_input_workspaces};
    use std::{fs, os::unix::fs::symlink};
    let checkout = tempfile::tempdir().unwrap();
    let root = checkout.path();
    let failed = InputWorkspace::allocate(root).unwrap();
    let failed_path = failed.path().to_owned();
    fs::write(failed_path.join("original"), b"failure").unwrap();
    assert!(!failed.finish(false).unwrap());
    let interrupted = InputWorkspace::allocate(root).unwrap();
    let path = interrupted.path().to_owned();
    drop(interrupted);
    let replaced = InputWorkspace::allocate(root).unwrap();
    let target = replaced.path().to_owned();
    drop(replaced);
    let old = root.join("original");
    fs::rename(&target, &old).unwrap();
    fs::create_dir(&target).unwrap();
    fs::copy(old.join("owner"), target.join("owner")).unwrap();
    let state = target.parent().unwrap();
    let unknown = state.join("capture-unknown");
    fs::create_dir(&unknown).unwrap();
    symlink(&old, state.join("capture-link")).unwrap();
    let expire = |keep| expire_input_workspaces(root, keep, |_| Ok(())).unwrap();
    assert_eq!(expire(86400), 0);
    assert!(path.exists());
    assert_eq!(fs::read(failed_path.join("original")).unwrap(), b"failure");
    age_workspace(&failed_path);
    age_workspace(&path);
    assert!(expire_input_workspaces(root, 0, |_| Err("source".into())).is_err());
    assert!(path.exists() && failed_path.exists());
    assert!(
        expire_input_workspaces(root, 0, |name| {
            if root.join(name) == path {
                Err("source".into())
            } else {
                Ok(())
            }
        })
        .is_err()
    );
    assert!(path.exists() && !failed_path.exists());
    assert_eq!(expire(0), 1);
    assert!(!path.exists() && !failed_path.exists());
    assert!(target.exists() && unknown.exists() && old.exists());

    // A duplicate keeps the exclusive lock alive after the first handle closes.
    let held = InputWorkspace::allocate(root).unwrap().path().to_owned();
    age_workspace(&held);
    let lease = fs::File::open(&held).unwrap();
    lease.try_lock().unwrap();
    let duplicate = lease.try_clone().unwrap();
    drop(lease);
    assert_eq!(expire(0), 0);
    assert!(held.exists());
    drop(duplicate);
    assert_eq!(expire(0), 1);
    assert!(!held.exists());
}

verus! {
#[cfg(verus_keep_ghost)]
fn report_claim_uses_the_protected_original(caller:&str, original:u64) {
    let result = input_policy::protect_consumer(Some(caller),Some(original),
        |handle:u64, reader:&str| -> (r:Result<u64,String>)
            requires reader == caller, handle == original,
            ensures r == Ok::<u64,String>(handle),
        { Ok(handle) });
    let Ok(Some((reader, binding))) = result else { assert(false); return; };
    let claim = input_policy::report_consumer(reader,binding);
    assert(claim.consumer == caller);
    assert(claim.originals.len() == 1 && claim.originals[0] == original);
    assert(claim.schema@ == "chrono-retention-consumer/v1"@);
    assert(claim.purpose@ == "Lifecycle caller consumes producer original and declared receipt closure"@);
}

#[cfg(verus_keep_ghost)]
fn absent_or_denied_report_claim(caller:&str, failure:String) {
    let absent = input_policy::protect_consumer(None,Some(7u64),
        |_:u64, _:&str| -> Result<u64,String> requires false, { Ok(1) });
    assert(absent == Ok::<_,String>(None));
    let missing = input_policy::protect_consumer(Some(caller),None,
        |_:u64, _:&str| -> Result<u64,String> requires false, { Ok(1) });
    assert(missing matches Err(e) && e@ == "report consumer requires adopted lifecycle retention"@);
    let denied = input_policy::protect_consumer(Some(caller),Some(7u64),
        |_:u64, _:&str| -> (r:Result<u64,String>) ensures r == Err::<u64,_>(failure), { Err(failure) });
    assert(denied == Err::<_,_>(failure));
}

#[cfg(verus_keep_ghost)]
fn report_caller_keeps_the_exact_limit(name:&str, blank:bool) {
    let absent = input_policy::report_caller(None,
        |_:&str| -> bool requires false, { true });
    assert(absent == Ok::<_,&str>(None));
    let result = input_policy::report_caller(Some(name),
        |text:&str| -> (b:bool) requires text == name, ensures b == blank, { blank });
    if !blank && name.len() <= 247 {
        assert(result == Ok::<_,&str>(Some(name)));
    } else {
        assert(result matches Err(reason) && reason@ == "invalid bounded report consumer identity"@);
    }
}

#[cfg(verus_keep_ghost)]
fn replay_binds_the_original_start_fields(i:usize,receipt:bool,source:bool)
    requires i < 8,
{
    use input_policy::check_inputs::{resumption_fields,same_resumption};
    let fields = resumption_fields();
    let names = ["base","base_tree","branch_ref","branch_started_at",
        "context","creation_kind","destination","target_ref"];
    assert(fields@ =~= names@);
    let op = Some("resume-start");
    let status = Some("created");
    let equal = |_j:usize| -> (ok:bool) ensures ok { true };
    let success = same_resumption(op,status,receipt,source,equal);
    assert(success == (receipt && source));
    let missing = same_resumption(None,status,true,true,equal);
    let failed = same_resumption(op,None,true,true,equal);
    assert(!missing && !failed);
    let conflict = |j:usize| -> (ok:bool) ensures ok == (j != i) { j != i };
    let accepted = same_resumption(op,status,true,true,conflict);
    proof {
        if accepted { assert(conflict.ensures((i,),true)); }
    }
    assert(!accepted);
}

#[cfg(verus_keep_ghost)]
fn origin_fields_keep_the_first_missing_binding(step:u8) {
    use input_policy::check_inputs::publish_fields;
    let result = publish_fields(
        if step == 0 { None } else { Some("target") },
        if step <= 1 { None } else { Some("feature") },
        None,
        |_kind:&str| -> (r:Option<&'static str>)
            ensures if step <= 2 { r.is_none() } else { r == Some("delivery") },
            { if step <= 2 { None } else { Some("delivery") } },
        |_dst:&str,_role:&str,_path:&str| -> (r:Result<(),String>)
            ensures r.is_ok(), { Ok(()) },
    );
    match step {
        0 => assert(result matches Err(e) && e@ == "origin destination missing"@),
        1 => assert(result matches Err(e) && e@ == "origin creation kind missing"@),
        2 => assert(result matches Err(e)
            && e@ == "creation kind lacks explicit run-role mapping"@),
        _ => assert(result matches Err(e) && e@ == "origin original report missing"@),
    }
}

#[cfg(verus_keep_ghost)]
fn origin_fields_preserve_the_exact_request_and_write_failure<'a>(
    dst:&'a str, kind:&'a str, path:&'a str, role:&'a str, fails:bool,
) {
    use input_policy::check_inputs::publish_fields;
    let lookup = |key:&'a str| -> (r:Option<&'a str>)
        ensures key == kind ==> r == Some(role),
        { Some(role) };
    let write = |dest:&str, selected:&str, original:&str| -> (r:Result<(),String>)
        ensures dest == dst && selected == role && original == path ==>
            if fails { r matches Err(e) && e@ == "write"@ } else { r.is_ok() },
        { if fails { Err("write".to_string()) } else { Ok(()) } };
    let answer = publish_fields(Some(dst),Some(kind),Some(path),lookup,write);
    if fails { assert(answer matches Err(e) && e@ == "write"@); }
    else { assert(answer.is_ok()); }
}

#[cfg(verus_keep_ghost)]
fn replay_never_substitutes_a_new_report_on_failure() {
    use input_policy::check_inputs::publish_resumption;
    let write = |id:u8| -> (out:Result<(),String>)
        ensures if id == 1 { out matches Err(e) && e@ == "first"@ } else { out is Ok },
    {
        if id == 1 { Err("first".to_string()) } else { Ok(()) }
    };
    let fresh = publish_resumption(2u8,None,write);
    let prior = publish_resumption(2u8,Some((1u8,true)),write);
    let conflict = publish_resumption(2u8,Some((1u8,false)),write);
    assert(fresh is Ok);
    assert(prior matches Err(e) && e@ == "first"@);
    assert(conflict matches Err(e) && e@ == "existing origin belongs to a different start"@);
}

#[cfg(verus_keep_ghost)]
fn fetched_identity_is_checked_before_deleting_a_temporary_ref(
    base:&str, other:&str, fail:bool, deny:bool,
)
    requires base@ != other@,
{
    use input_policy::check_inputs::release_fetch;
    let same = |s:u8,id:&str| -> (r:Result<(u8,String),String>)
        ensures s == 1 && id == base ==> if fail { r matches Err(e) && e@ == "read"@ }
            else { r matches Ok((n,p)) && n == 2 && p@ == base@ },
    { if fail { Err("read".to_string()) } else { Ok((2,id.to_string())) } };
    let changed = |s:u8,id:&str| -> (r:Result<(u8,String),String>)
        ensures s == 1 && id == base ==> (r matches Ok((n,p)) && n == 2 && p@ == other@),
    { Ok((2,other.to_string())) };
    let remove = |s:u8,id:&str| -> (r:Result<(),String>)
        ensures s == 2 && id == base ==> if deny { r matches Err(e) && e@ == "delete"@ }
            else { r is Ok },
    { if deny { Err("delete".to_string()) } else { Ok(()) } };
    let result = release_fetch(1u8,base,same,remove);
    let mismatch = release_fetch(1u8,base,changed,remove);
    assert(mismatch matches Err(e) && e@ == "fetched target is not a commit"@);
    if fail { assert(result matches Err(e) && e@ == "read"@); }
    else if deny { assert(result matches Err(e) && e@ == "delete"@); }
    else { assert(result is Ok); }
}

#[cfg(verus_keep_ghost)]
fn birth_keeps_the_original_time_and_exact_fork<'a>(
    fork:&'a str, other:&'a str, name:&str, started:u64,
)
    requires input_policy::facts::git_oid(fork.spec_bytes()), fork@ != other@,
{
    use input_policy::check_inputs::birth_context;
    let read = |id:&str| -> (r:Result<String,String>)
        ensures id == fork ==> (r matches Ok(s) && s@ == fork@), { Ok(id.to_string()) };
    let changed = |id:&str| -> (r:Result<String,String>)
        ensures id == fork ==> (r matches Ok(s) && s@ == other@), { Ok(other.to_string()) };
    let failed = |id:&str| -> (r:Result<String,String>)
        ensures id == fork ==> (r matches Err(e) && e@ == "read"@), { Err("read".to_string()) };
    let good = birth_context(Some(name),Ok(name.to_string()),Some(fork),started,read);
    assert(good matches Ok((n,f,t)) && n@ == name@ && f == fork && t == started);
    let bad = birth_context(Some(name),Ok(name.to_string()),Some(fork),started,changed);
    assert(bad matches Err(e) && e@ == "origin fork point is not a commit"@);
    let missing = birth_context(Some(name),Ok(name.to_string()),None,started,failed);
    assert(missing matches Err(e) && e@ == "origin fork point missing"@);
    let read_error = birth_context(Some(name),Ok(name.to_string()),Some(fork),started,failed);
    assert(read_error matches Err(e) && e@ == "read"@);
    let wrong_branch = birth_context(None,Ok(name.to_string()),None,started,failed);
    assert(wrong_branch matches Err(e)
        && e@ == "full check branch differs from original birth association"@);
    let first = birth_context(None,Err("branch".to_string()),None,started,failed);
    assert(first matches Err(e) && e@ == "branch"@);
}

#[cfg(verus_keep_ghost)]
fn context_stops_at_the_first_failed_io(retained:String,target:&str,raw:Vec<u8>,missing:bool) {
    use input_policy::check_inputs::project_context;
    let result = project_context(retained,target,&37u8,
        |p:&String| -> (r:Result<Vec<u8>,String>)
            requires *p == retained,
            ensures if missing { r matches Err(e) && e@ == "read"@ } else { r == Ok::<Vec<u8>,String>(raw) },
        { if missing { Err("read".to_string()) } else { Ok(raw) } },
        |p:&str,bytes:&Vec<u8>| -> (r:Result<(),String>)
            requires !missing, p == target, *bytes == raw,
            ensures r matches Err(e) && e@ == "publish"@,
        { Err("publish".to_string()) },
        |_v:&u8| -> Result<String,String> requires false, { Ok(String::new()) },
        |_b:&Vec<u8>| -> String requires false, { String::new() });
    assert(result matches Err(e) && e@ == if missing { "read"@ } else { "publish"@ });
}

#[cfg(verus_keep_ghost)]
fn context_keeps_file_and_document_digests_separate(
    retained:String,target:&str,raw:Vec<u8>,valid:bool,
) {
    use input_policy::check_inputs::project_context;
    let result = project_context(retained,target,&37u8,
        |p:&String| -> (r:Result<Vec<u8>,String>)
            requires *p == retained, ensures r == Ok::<Vec<u8>,String>(raw),
        { Ok(raw) },
        |p:&str,bytes:&Vec<u8>| -> (r:Result<(),String>)
            requires p == target, *bytes == raw, ensures r == Ok::<(),String>(()),
        { Ok(()) },
        |v:&u8| -> (r:Result<String,String>)
            requires *v == 37,
            ensures if valid { r matches Ok(id) && id@ == "canonical"@ }
                else { r matches Err(e) && e@ == "digest"@ },
        { if valid { Ok("canonical".to_string()) } else { Err("digest".to_string()) } },
        |bytes:&Vec<u8>| -> (h:String)
            requires valid, *bytes == raw, ensures h@ == "file"@,
        { "file".to_string() });
    assert(if valid { result matches Ok(c) && c.path == retained && c.raw == raw
        && c.sha256@ == "file"@ && c.semantic_digest@ == "canonical"@ }
        else { result matches Err(e) && e@ == "digest"@ });
}

#[cfg(verus_keep_ghost)]
fn scoped_projection_keeps_the_first_failure(missing:bool,error:String) {
    use input_policy::check_inputs::cached_context;
    let no_read = |_p:u8| -> Result<Vec<u8>,(bool,String)> requires false, { Ok(Vec::new()) };
    let no_decode = |_raw:Vec<u8>| -> Result<u8,String> requires false, { Ok(0) };
    let no_choice = |_a:u8,_b:u8| -> Result<u8,String> requires false, { Ok(0) };
    let bare = cached_context(None::<u8>,23u8,
        || -> Result<u8,String> requires false, { Ok(3) }, no_read,no_decode,no_choice);
    assert(bare == Ok::<u8,String>(23));
    let bad_path = cached_context(Some(1u8),23u8,
        || -> (r:Result<u8,String>) ensures r matches Err(e) && e@ == "path"@,
        { Err("path".to_string()) }, no_read,no_decode,no_choice);
    assert(bad_path matches Err(e) && e@ == "path"@);
    let failed_read = cached_context(Some(1u8),23u8,
        || -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(3), { Ok(3) },
        |p:u8| -> (r:Result<Vec<u8>,(bool,String)>)
            requires p == 3,
            ensures r == Err::<Vec<u8>,(bool,String)>((missing,error)),
        { Err((missing,error)) }, no_decode,no_choice);
    assert(failed_read == if missing { Ok::<u8,String>(23) } else { Err(error) });
}

#[cfg(verus_keep_ghost)]
fn scoped_projection_uses_the_exact_bytes_and_both_contexts(raw:Vec<u8>, valid:bool, reply:Result<u8,String>) {
    use input_policy::check_inputs::cached_context;
    let result = cached_context(Some(1u8),23u8,
        || -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(3), { Ok(3) },
        |p:u8| -> (r:Result<Vec<u8>,(bool,String)>)
            requires p == 3, ensures r == Ok::<Vec<u8>,(bool,String)>(raw),
        { Ok(raw) },
        |bytes:Vec<u8>| -> (r:Result<u8,String>)
            requires bytes == raw,
            ensures if valid { r == Ok::<u8,String>(17) } else { r matches Err(e) && e@ == "decode"@ },
        { if valid { Ok(17) } else { Err("decode".to_string()) } },
        |old:u8,new:u8| -> (r:Result<u8,String>)
            requires valid, old == 17, new == 23, ensures r == reply,
        { reply });
    assert(if valid { result == reply } else { result matches Err(e) && e@ == "decode"@ });
}

#[cfg(verus_keep_ghost)]
fn publication_checks_the_old_value_then_the_matching_new_value(
    object:bool, version:bool, same:bool, old:bool, new:bool, first:bool, second:bool,
) {
    use input_policy::check_inputs::check_freshness;
    let cached = |v:&u8| -> (r:Result<bool,String>)
        ensures if *v != 17 || first { r matches Err(e) && e@ == "cached"@ }
            else { r == Ok::<bool,String>(old) },
    { if *v != 17 || first { Err("cached".to_string()) } else { Ok(old) } };
    let compare = |a:&u8,b:&u8| -> (r:bool)
        ensures r == (*a == 17 && *b == 23 && same),
    { *a == 17 && *b == 23 && same };
    let current = |v:&u8| -> (r:Result<bool,String>)
        ensures if *v != 23 || second { r matches Err(e) && e@ == "current"@ }
            else { r == Ok::<bool,String>(new) },
    { if *v != 23 || second { Err("current".to_string()) } else { Ok(new) } };
    let chosen = check_freshness(17u8,23u8,object,version,cached,compare,current);
    if !object || !version {
        assert(chosen matches Err(e) && e@ == "E_LOCAL_CONTEXT: cached context must be a schema2 object"@);
    } else if first {
        assert(chosen matches Err(e) && e@ == "cached"@);
    } else if !same {
        assert(chosen == Ok::<u8,String>(23));
    } else if second {
        assert(chosen matches Err(e) && e@ == "current"@);
    } else if old && new {
        assert(chosen == Ok::<u8,String>(17));
    } else {
        assert(chosen == Ok::<u8,String>(23));
    }
}

#[cfg(verus_keep_ghost)]
fn birth_reads_are_bound_to_the_path_bytes_and_digest(path:&str, raw:Vec<u8>, hash:&str, wrong:&str)
    requires hash@ != wrong@,
{
    use input_policy::check_inputs::read_birth;
    let never = |_bytes:Vec<u8>| -> Result<Vec<u8>,String>
        requires false, { Err(String::new()) };
    let invalid = read_birth(path,Err("path".to_string()),None,
        |_p:&str| -> Result<(Vec<u8>,String),String>
            requires false, { Err(String::new()) }, never);
    assert(invalid matches Err(e) && e@ == "path"@);
    let unreadable = read_birth(path,Ok(()),None,
        |p:&str| -> (r:Result<(Vec<u8>,String),String>)
            requires p == path,
            ensures r matches Err(e) && e@ == "read"@,
        { Err("read".to_string()) }, never);
    assert(unreadable matches Err(e) && e@ == "read"@);
    let read = |p:&str| -> (r:Result<(Vec<u8>,String),String>)
        requires p == path,
        ensures r matches Ok((b,h)) && b@ == raw@ && h@ == hash@,
    { Ok((raw.clone(),hash.to_string())) };
    let drift = read_birth(path,Ok(()),Some(wrong),read,never);
    assert(drift matches Err(e) && e@ == "full check origin birth report drift"@);
    let missing = read_birth(path,Ok(()),None,read,never);
    assert(missing matches Err(e) && e@ == "full check origin birth report drift"@);
    let malformed = read_birth(path,Ok(()),Some(hash),read,
        |bytes:Vec<u8>| -> (r:Result<Vec<u8>,String>)
            requires bytes@ == raw@,
            ensures r matches Err(e) && e@ == "decode"@,
        { Err("decode".to_string()) });
    assert(malformed matches Err(e) && e@ == "decode"@);
    let good = read_birth(path,Ok(()),Some(hash),read,
        |bytes:Vec<u8>| -> (r:Result<Vec<u8>,String>)
            requires bytes@ == raw@,
            ensures r == Ok::<Vec<u8>,String>(bytes),
        { Ok(bytes) });
    assert(good matches Ok((data,digest)) && data@ == raw@ && digest@ == hash@);
}

#[cfg(verus_keep_ghost)]
fn collection_wins_over_the_origin(program:&str, pair:&str, lease:Option<u32>, failed:bool) {
    use input_policy::check_inputs::context_pair;
    let never = |_p:&str| -> Result<(),String> requires false, { Ok(()) };
    let chosen = context_pair(Some(program),Some("outside"),
        |p:&str| -> (r:Result<(String,Option<u32>),String>)
            requires p == program,
            ensures if failed { r matches Err(e) && e@ == "capture"@ }
                else { r matches Ok((s,g)) && s@ == pair@ && g == lease },
        { if failed { Err("capture".to_string()) } else { Ok((pair.to_string(),lease)) } },
        never,never);
    if failed { assert(chosen matches Err(e) && e@ == "capture"@); }
    else { assert(chosen matches Ok(Some((s,g))) && s@ == pair@ && g == lease); }
}

#[cfg(verus_keep_ghost)]
fn the_origin_is_optional_and_the_path_error_precedes_the_file(path:&str, valid:bool, regular:bool) {
    use input_policy::check_inputs::context_pair;
    let never = |_p:&str| -> Result<(String,Option<u8>),String>
        requires false, { Err(String::new()) };
    let skip = |_p:&str| -> Result<(),String> requires false, { Ok(()) };
    let absent = context_pair(None,None,never,skip,skip);
    assert(absent matches Ok(None));
    let reused = context_pair(None,Some(path),never,
        |p:&str| -> (r:Result<(),String>)
            requires p == path,
            ensures if valid { r.is_ok() } else { r matches Err(e) && e@ == "path"@ },
        { if valid { Ok(()) } else { Err("path".to_string()) } },
        |p:&str| -> (r:Result<(),String>)
            requires valid && p == path,
            ensures if regular { r.is_ok() } else { r matches Err(e) && e@ == "file"@ },
        { if regular { Ok(()) } else { Err("file".to_string()) } });
    if !valid { assert(reused matches Err(e) && e@ == "path"@); }
    else if !regular { assert(reused matches Err(e) && e@ == "file"@); }
    else { assert(reused matches Ok(Some((p,None))) && p@ == path@); }
}

#[cfg(verus_keep_ghost)]
fn registration_needs_both_inputs_and_returns_the_same_lease(
    lease:u32, owner:Option<u8>, context:&str, pair:Option<&str>, failed:bool,
) {
    use input_policy::check_inputs::bind_pair;
    let result = bind_pair(lease,owner,context,pair,
        |o:u8,c:&str,p:&str| -> (r:Result<(),String>)
            requires owner == Some(o) && c == context && pair == Some(p),
            ensures if failed { r matches Err(e) && e@ == "register"@ } else { r.is_ok() },
        { if failed { Err("register".to_string()) } else { Ok(()) } });
    if owner.is_some() && pair.is_some() && failed {
        assert(result matches Err(e) && e@ == "register"@);
    } else {
        assert(result == Ok::<u32,String>(lease));
    }
}

#[cfg(verus_keep_ghost)]
fn the_profile_and_birth_must_authorize_full_context() {
    use super::expect;
    use input_policy::check_inputs::{context_originals, full_check_birth, full_check_origin, scoped_check_profile};
    broadcast use vstd::array::group_array_axioms;
    proof {
        reveal_strlit("full");
        reveal_strlit("chrono-ci-check/v1");
        reveal_strlit("chrono-ci-check/v2");
        reveal_strlit("chrono-ci-check/v3");
        reveal_strlit("feature");
        reveal_strlit("integration");
        reveal_strlit("delivery");
        assert("full"@.len() != "chrono-ci-check/v1"@.len()
            && "full"@.len() != "chrono-ci-check/v2"@.len()
            && "full"@.len() != "chrono-ci-check/v3"@.len());
        assert("feature"@.len() != "integration"@.len() && "feature"@.len() != "delivery"@.len());
    }
    expect(scoped_check_profile(Some("chrono-ci-check/v1")));
    expect(scoped_check_profile(Some("chrono-ci-check/v2")));
    expect(scoped_check_profile(Some("chrono-ci-check/v3")));
    expect(!scoped_check_profile(Some("full")));
    expect(!scoped_check_profile(None));
    let origin_schema = Some("chrono-worktree-origin/v1");
    let path = "birth";
    let integration = full_check_origin(origin_schema,true,Some("integration"),Some(path));
    let delivery = full_check_origin(origin_schema,true,Some("delivery"),Some(path));
    assert(integration == Ok::<&str,String>(path) && delivery == integration);
    let role = full_check_origin(origin_schema,true,Some("feature"),None);
    assert(role matches Err(e) && e@ == "invalid full check origin identity/role"@);
    let absent = full_check_origin(origin_schema,true,Some("delivery"),None);
    assert(absent matches Err(e) && e@ == "origin birth report reference missing"@);
    expect(full_check_origin(origin_schema,false,Some("delivery"),Some(path)).is_err());
    expect(full_check_origin(None,true,Some("delivery"),Some(path)).is_err());
    expect(full_check_birth(Some("created"), true, true, true).is_ok());
    expect(full_check_birth(Some("reconstructed"), true, true, true).is_ok());
    expect(full_check_birth(None, true, true, true).is_err());
    expect(full_check_birth(Some("created"), false, true, true).is_err());
    expect(full_check_birth(Some("created"), true, false, true).is_err());
    let incomplete = full_check_birth(Some("created"), true, true, false);
    assert(incomplete matches Err(e)
        && e@ == "full check origin does not reference successful creation"@);
    let paths = context_originals(Some("context"), None, Some("birth"));
    let context = paths[0];
    expect(matches!(context, Some(path) if path == "context"));
    expect(paths[1].is_none());
    let birth = paths[2];
    expect(matches!(birth, Some(path) if path == "birth"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn restore_only_a_complete_successful_local_acquisition() {
    use input_policy::full_local_baseline as eligible;
    proof {
        reveal_strlit("pass");
        reveal_strlit("warn");
        reveal_strlit("error");
        assert("error"@.len() != "pass"@.len() && "error"@.len() != "warn"@.len());
    }
    if !eligible(true, true, Some("pass"), true, true, true)
        || !eligible(true, true, Some("warn"), true, true, true)
        || eligible(false, true, Some("pass"), true, true, true)
        || eligible(true, false, Some("pass"), true, true, true)
        || eligible(true, true, Some("error"), true, true, true)
        || eligible(true, true, None, true, true, true)
        || eligible(true, true, Some("pass"), false, true, true)
        || eligible(true, true, Some("pass"), true, false, true)
        || eligible(true, true, Some("pass"), true, true, false) { panic!(); }
}

#[cfg(verus_keep_ghost)]
fn policy_rejects_the_first_bad_field(step:u8) {
    use input_policy::check_inputs::{InputPolicy,FullInputs,admit_policy};
    proof {
        reveal_strlit("m");
        reveal_strlit("i");
        reveal_strlit("a");
        reveal_strlit("b");
        assert("m"@ != "i"@ && "i"@ != "a"@ && "m"@ != "a"@
            && "m"@ != "b"@ && "i"@ != "b"@ && "a"@ != "b"@);
    }
    let check = |s:&String| -> (out:Result<(),String>)
        ensures if s@ == "m"@ && step == 0 { out matches Err(e) && e@ == "manifest"@ }
            else if s@ == "i"@ && step <= 1 { out matches Err(e) && e@ == "optional"@ }
            else if s@ == "a"@ && step <= 4 { out matches Err(e) && e@ == "origin"@ }
            else if s@ == "b"@ && step <= 5 { out matches Err(e) && e@ == "context"@ }
            else { out.is_ok() },
    {
        if s.as_str() == "m" && step == 0 { Err("manifest".to_string()) }
        else if s.as_str() == "i" && step <= 1 { Err("optional".to_string()) }
        else if s.as_str() == "a" && step <= 4 { Err("origin".to_string()) }
        else if s.as_str() == "b" && step <= 5 { Err("context".to_string()) }
        else { Ok(()) }
    };
    let policy = InputPolicy::Full(FullInputs {
        collection_manifest:"m".to_string(), optional_input_file:Some("i".to_string()),
        observation_age_program:String::new(), inputs_program:None, roles:step,
        origin_path:"a".to_string(), context_path:"b".to_string(),
    });
    let result = admit_policy(&policy,check,
        |s:&String| -> (ok:bool) ensures ok == (s@ == "i"@ && step > 2),
            { s.as_str() == "i" && step > 2 },
        |prog:&Option<String>| -> (ok:bool) ensures ok == (prog.is_none() && step > 3),
            { prog.is_none() && step > 3 },
        |n:&u8| -> (ok:bool) ensures ok == (*n > 6), { *n > 6 });
    match step {
        0 => assert(result matches Err(e) && e@ == "manifest"@),
        1 => assert(result matches Err(e) && e@ == "optional"@),
        2 => assert(result matches Err(e)
            && e@ == "single-file input must name a file in a dedicated state directory"@),
        3 => assert(result matches Err(e) && e@ == "full input capture requires a nonempty program"@),
        4 => assert(result matches Err(e) && e@ == "origin"@),
        5 => assert(result matches Err(e) && e@ == "context"@),
        6 => assert(result matches Err(e) && e@ == "invalid local check origin/context/role binding"@),
        _ => assert(result.is_ok()),
    }
}

#[cfg(verus_keep_ghost)]
fn policy_scope_and_distinct_paths(origin:String,context:String,manifest:String) {
    use input_policy::check_inputs::{InputPolicy,FullInputs,admit_policy};
    let check = |_arg:&String| -> (out:Result<(),String>) ensures out.is_ok(), { Ok(()) };
    let unused = |_arg:&String| -> (ok:bool) ensures !ok, { false };
    let scoped:InputPolicy<()> = InputPolicy::Scoped {
        collection_manifest:manifest.clone(),optional_input_file:None,
    };
    let bare = admit_policy(&scoped,check,unused,
        |_arg:&Option<String>| -> (ok:bool) ensures !ok, { false },
        |_arg:&()| -> (ok:bool) ensures !ok, { false });
    assert(bare.is_ok());
    let full = InputPolicy::Full(FullInputs {
        collection_manifest:manifest, optional_input_file:None,
        observation_age_program:String::new(), inputs_program:Some("tool".to_string()), roles:(),
        origin_path:origin, context_path:context,
    });
    let result = admit_policy(&full,check,unused,
        |p:&Option<String>| -> (ok:bool) ensures ok == p.is_some(), { p.is_some() },
        |_arg:&()| -> (ok:bool) ensures ok, { true });
    proof {
        if origin@ == context@ || manifest@ == origin@ || manifest@ == context@ {
            assert(result matches Err(e) && e@ == "invalid local check origin/context/role binding"@);
        } else {
            assert(result.is_ok());
        }
    }
}


#[cfg(verus_keep_ghost)]
fn local_selection_keeps_unit_names_and_uses_the_registered_manifest(
    name:String, path:String, policy:Option<&input_policy::check_inputs::InputPolicy<()>>,
) {
    use input_policy::check_inputs::{InputPolicy,requested_scope};
    use input_policy::prepared::{Selection,Scope};
    use input_policy::local_pair::capture_selector;
    let full = requested_scope(&Selection::All,policy).unwrap();
    assert(full.is_none());
    let bare = capture_selector(full.as_ref());
    assert(bare.is_none());
    let selected = Selection::Unit { unit: name };
    let one = requested_scope(&selected,policy).unwrap();
    let args = capture_selector(one.as_ref());
    assert(args matches Some((flag,value)) && flag@ == "--unit"@ && value@ == name@);
    let missing = requested_scope::<()>(&Selection::Collect,None);
    assert(missing matches Err(e) && e@ == "local collection manifest binding missing"@);
    let inputs:InputPolicy<()> = InputPolicy::Scoped {
        collection_manifest: path, optional_input_file: None,
    };
    let collection = requested_scope(&Selection::Collect,Some(&inputs)).unwrap();
    assert(collection matches Some(Scope::Collect { manifest }) && manifest@ == path@);
    let flags = capture_selector(collection.as_ref());
    assert(flags == Some(("--scope","collection")));
}

#[cfg(verus_keep_ghost)]
fn profile_keeps_collection_priority_and_distinguishes_both_missing_origins(name:String, path:String) {
    use input_policy::check_inputs::{InputPolicy,profile_scope};
    use input_policy::prepared::{Scope,Selection};
    proof { reveal_strlit("chrono-ci-check/v3"); }
    let collect = Selection::Collect;
    let first = profile_scope::<()>(None,&collect,None);
    assert(first matches Err(e) && e@ == "local collection manifest binding missing"@);
    let unit = Selection::Unit { unit:name };
    let missing = profile_scope::<()>(None,&unit,None);
    assert(missing matches Err(e) && e@ == "full local check context/origin binding missing"@);
    let scoped:InputPolicy<()> = InputPolicy::Scoped {
        collection_manifest:path, optional_input_file:None,
    };
    let wrong = profile_scope(None,&collect,Some(&scoped));
    assert(wrong matches Err(e) && e@ == "full local check requires a registered branch origin and context"@);
    let light = profile_scope(Some("chrono-ci-check/v3"),&collect,Some(&scoped)).unwrap();
    assert(light.0 matches Some(Scope::Collect { manifest }) && manifest@ == path@);
    assert(light.1.is_none());
    let selected = profile_scope::<()>(Some("chrono-ci-check/v3"),&unit,None).unwrap();
    assert(selected.0 matches Some(Scope::Unit { unit: u }) && u@ == name@);
    assert(selected.1.is_none());
}

#[cfg(verus_keep_ghost)]
fn full_profile_retains_the_registered_origin_and_requested_scope(
    policy:&input_policy::check_inputs::InputPolicy<()>,
)
    requires policy is Full,
{
    use input_policy::check_inputs::{InputPolicy,profile_scope};
    use input_policy::prepared::{Scope,Selection};
    let all = profile_scope(None,&Selection::All,Some(policy)).unwrap();
    let collect = profile_scope(None,&Selection::Collect,Some(policy)).unwrap();
    assert(all.0.is_none());
    if let InputPolicy::Full(p) = policy {
        assert(all.1 == Some(p) && collect.1 == Some(p));
        assert(collect.0 matches Some(Scope::Collect { manifest })
            && manifest@ == p.collection_manifest@);
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn requested_capture_preserves_unit_and_collection_scopes() {
    let full = input_policy::input_capture_scope(false, None);
    let unit = input_policy::input_capture_scope(true, Some("book"));
    let collection = input_policy::input_capture_scope(true, None);
    if !full.is_none() || unit != Some(("--unit", "book"))
       || collection != Some(("--scope", "collection")) { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn pair_binds_each_snapshot_to_its_requested_commit_and_configuration() {
    proof {
        reveal_strlit("a"); reveal_strlit("bbb");
        assert("a"@.len() == 1 && "bbb"@.len() == 3);
    }
    if !input_policy::endpoint_matches(Some("a"), Some("bbb"), "a", "bbb")
        || input_policy::endpoint_matches(Some("bbb"), Some("bbb"), "a", "bbb")
        || input_policy::endpoint_matches(Some("a"), Some("a"), "a", "bbb")
        || input_policy::endpoint_matches(None, Some("bbb"), "a", "bbb")
        || input_policy::endpoint_matches(Some("a"), None, "a", "bbb") { panic!(); }
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn presence_hash_and_length_must_stay_together() {
    proof {
        reveal_strlit("a"); reveal_strlit("bb");
        assert("a"@.len() != "bb"@.len());
    }
    let before = Some(("a", 7u64));
    if !input_policy::unchanged_input(None, None)
        || !input_policy::unchanged_input(before, Some(("a", 7)))
        || input_policy::unchanged_input(None, before)
        || input_policy::unchanged_input(before, None)
        || input_policy::unchanged_input(before, Some(("bb", 7)))
        || input_policy::unchanged_input(before, Some(("a", 8))) { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn policy_requires_a_dedicated_state_directory() {
    broadcast use vstd::array::group_array_axioms;
    proof {
        reveal_strlit("versions"); reveal_strlit("install"); reveal_strlit(".git");
        reveal_strlit(""); reveal_strlit("."); reveal_strlit("..");
        reveal_strlit(".chrono-harness"); reveal_strlit("state"); reveal_strlit("other");
        assert("state"@[0] != "other"@[0]);
        assert("install"@.len() == 7 && "versions"@.len() == 8);
        assert(""@.len() == 0 && "."@.len() == 1 && ".."@.len() == 2 && ".git"@.len() == 4);
        assert(input_policy::usable_input_component("install"));
        assert(input_policy::usable_input_component("versions"));
    }
    let valid = [".chrono-harness", "state", "install", "versions"];
    let root = [".chrono-harness", "state", "versions"];
    let reserved = [".chrono-harness", "state", ".git", "versions"];
    let empty = [".chrono-harness", "state", "", "versions"];
    let outside = [".chrono-harness", "other", "install", "versions"];
    let good = input_policy::dedicated_input_path(&valid);
    let at_root = input_policy::dedicated_input_path(&root);
    let git = input_policy::dedicated_input_path(&reserved);
    let blank = input_policy::dedicated_input_path(&empty);
    let elsewhere = input_policy::dedicated_input_path(&outside);
    proof {
        assert forall|i: int| 2 <= i < valid@.len() implies
            input_policy::usable_input_component(#[trigger] valid@[i]) by {
            if i == 2 { assert(valid@[i] == "install"); }
            else { assert(valid@[i] == "versions"); }
        }
        assert(reserved@[2] == ".git");
        assert(empty@[2] == "");
        assert(good);
        assert(!at_root);
        assert(!git);
        assert(!blank);
        assert(!elsewhere);
    }
    if !good || at_root || git || blank || elsewhere { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_the_named_regular_input_is_accepted() {
    proof {
        reveal_strlit("versions"); reveal_strlit("versions.copy");
        assert("versions"@.len() != "versions.copy"@.len());
    }
    if !input_policy::accepts_input_entry("versions", "versions", true)
        || input_policy::accepts_input_entry("versions", "versions", false)
        || input_policy::accepts_input_entry("versions", "versions.copy", true) { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn full_check_artifacts_have_separate_paths() {
    proof {
        reveal_strlit("a"); reveal_strlit("bb"); reveal_strlit("ccc");
        assert("a"@.len() != "bb"@.len());
        assert("a"@.len() != "ccc"@.len());
        assert("bb"@.len() != "ccc"@.len());
    }
    let ok = input_policy::full_paths_distinct("a", "bb", "ccc");
    let origin_context = input_policy::full_paths_distinct("a", "a", "ccc");
    let origin_manifest = input_policy::full_paths_distinct("a", "bb", "a");
    let context_manifest = input_policy::full_paths_distinct("a", "bb", "bb");
    if !ok || origin_context || origin_manifest || context_manifest { panic!(); }
}

#[cfg(verus_keep_ghost)]
fn committed_policy_stops_before_any_profile(a:u8,b:u8)
    requires a != b,
{
    let check = input_policy::check_inputs::committed_inputs(
        (), "head", &[a], &[b], ("ordinary","hash"), None,
        |_:(),_:&str,_:&str| -> (r:Result<((),String),String>)
            requires false, { Err(String::new()) });
    assert(check matches Err(e) && e@ == "local input policy/profile differs from committed HEAD"@);
}

#[cfg(verus_keep_ghost)]
fn committed_profile_reads_keep_the_revision_keys_and_first_error(stage:u8) {
    use input_policy::check_inputs::committed_inputs;
    proof {
        reveal_strlit("A"); reveal_strlit("B"); reveal_strlit("X");
        reveal_strlit("normal"); reveal_strlit("first");
    }
    let read = |n:u8,head:&str,key:&str| -> (r:Result<(u8,String),String>)
        ensures head == "rev" && n == 0 && key == "normal" ==>
            if stage == 0 { r matches Err(e) && e@ == "read ordinary"@ }
            else { r matches Ok((count,digest)) && count == 1
                && digest@ == if stage == 1 { "X"@ } else { "A"@ } },
            head == "rev" && n == 1 && key == "first" ==>
            if stage == 2 { r matches Err(e) && e@ == "read initial"@ }
            else { r matches Ok((count,digest)) && count == 2
                && digest@ == if stage == 3 { "X"@ } else { "B"@ } },
    {
        if n == 0 {
            if stage == 0 { Err("read ordinary".to_string()) }
            else { Ok((1,if stage == 1 { "X" } else { "A" }.to_string())) }
        } else if stage == 2 { Err("read initial".to_string()) }
        else { Ok((2,if stage == 3 { "X" } else { "B" }.to_string())) }
    };
    let first = if stage == 4 { None } else { Some(("first","B")) };
    let answer = committed_inputs(0,"rev",&[7u8],&[7u8],("normal","A"),first,read);
    match stage {
        0 => assert(answer matches Err(e) && e@ == "read ordinary"@),
        1 => assert(answer matches Err(e)
            && e@ == "local input policy/profile differs from committed HEAD"@),
        2 => assert(answer matches Err(e) && e@ == "read initial"@),
        3 => assert(answer matches Err(e)
            && e@ == "local initial profile differs from committed HEAD"@),
        4 => assert(answer == Ok::<u8,String>(1)),
        _ => assert(answer == Ok::<u8,String>(2)),
    }
}

#[cfg(verus_keep_ghost)]
fn local_target_keeps_the_selected_ref_and_stops_on_error(branch:&str, token:&str, stage:u8) {
    use input_policy::check_inputs::local_fetch;
    let check = |s:u8,h:&str| -> (r:Result<u8,String>)
        ensures s == 0 && h@ == "refs/heads/"@ + branch@ ==>
            if stage == 1 { r matches Err(e) && e@ == "check"@ } else { r == Ok::<u8,String>(1) },
    {
        if stage == 1 { Err("check".to_string()) } else { Ok(1) }
    };
    let fetch = |s:u8,h:&str,t:&str,p:&str| -> (r:Result<u8,String>)
        ensures s == 1 && h@ == "refs/heads/"@ + branch@
            && t@ == "refs/chrono-harness/check/"@ + token@ && p@ == h@ + ":"@ + t@ ==>
            if stage == 2 { r matches Err(e) && e@ == "fetch"@ } else { r == Ok::<u8,String>(2) },
    {
        if stage == 2 { Err("fetch".to_string()) } else { Ok(2) }
    };
    let read = |s:u8,t:&str| -> (r:Result<(u8,String),String>)
        ensures s == 2 && t@ == "refs/chrono-harness/check/"@ + token@ ==>
            if stage == 3 { r matches Err(e) && e@ == "read"@ }
            else { r matches Ok((n,oid)) && n == 3 && oid@ == "base"@ },
    {
        if stage == 3 { Err("read".to_string()) } else { Ok((3,"base".to_string())) }
    };
    let target = if stage == 0 { None } else { Some(branch) };
    let result = local_fetch(0u8,target,token,check,fetch,read);
    match stage {
        0 => assert(result matches Err(e) && e@ == "local input target branch missing"@),
        1 => assert(result matches Err(e) && e@ == "check"@),
        2 => assert(result matches Err(e) && e@ == "fetch"@),
        3 => assert(result matches Err(e) && e@ == "read"@),
        _ => assert(result matches Ok((s,path,oid)) && s == 3
            && path@ == "refs/chrono-harness/check/"@ + token@ && oid@ == "base"@),
    }
}

#[cfg(verus_keep_ghost)]
fn response_keeps_request_and_report(
    bytes:Vec<u8>, source:&str, profile:&str, base:&str, head:&str, digest:String,
    ctx:Option<input_policy::prepared::Context>, scope:Option<input_policy::prepared::Scope>,
    rows:Vec<input_policy::prepared::Original>, evidence:u64, initial:bool,
) {
    use input_policy::check_inputs::prepared_response;
    let out = prepared_response(Ok(bytes),
        |v:&Vec<u8>| -> (r:String) requires *v == bytes, ensures r == digest, { digest },
        source,Some(profile),if initial { None } else { Some(base) },Some(head),Some(initial),
        || -> (r:Result<Option<input_policy::prepared::Context>,String>) ensures r == Ok::<_,String>(ctx), { Ok(ctx) },
        || -> (r:Result<Option<input_policy::prepared::Scope>,String>) ensures r == Ok::<_,String>(scope), { Ok(scope) },
        rows,evidence);
    assert(out matches Ok(p) && p.schema@ == "chrono-check-inputs/v1"@
        && p.request_sha256 == digest && p.source@ == source@ && p.profile@ == profile@
        && p.initial == initial && p.candidate@ == head@
        && (if initial { p.base is None } else { p.base matches Some(b) && b@ == base@ })
        && p.context == ctx && p.scope == scope && p.evidence == evidence && p.originals == rows);
}

#[cfg(verus_keep_ghost)]
fn response_encoding_precedes_missing_fields(error:String) {
    use input_policy::check_inputs::prepared_response;
    use input_policy::prepared::{Context,Scope};
    let no_context = || -> Result<Option<Context>,String> requires false, { Ok(None) };
    let no_scope = || -> Result<Option<Scope>,String> requires false, { Ok(None) };
    let out = prepared_response(Err(error),
        |_:&Vec<u8>| -> String requires false, { String::new() },
        "",None,None,None,None,no_context,no_scope,Vec::new(),());
    assert(out matches Err(e) && e == error);
    let hash = |_:&Vec<u8>| -> String { String::new() };
    let profile = prepared_response(Ok(Vec::new()),hash,
        "",None,None,None,None,no_context,no_scope,Vec::new(),());
    assert(profile matches Err(e) && e@ == "profile missing"@);
    let candidate = prepared_response(Ok(Vec::new()),hash,
        "",Some("p"),None,None,None,no_context,no_scope,Vec::new(),());
    assert(candidate matches Err(e) && e@ == "candidate missing"@);
    let initial = prepared_response(Ok(Vec::new()),hash,
        "",Some("p"),None,Some("h"),None,no_context,no_scope,Vec::new(),());
    assert(initial matches Err(e) && e@ == "initial missing"@);
}

#[cfg(verus_keep_ghost)]
fn response_stops_on_first_decode(error:String,scope_error:String) {
    use input_policy::check_inputs::prepared_response;
    use input_policy::prepared::{Context,Scope};
    let hash = |_:&Vec<u8>| -> String { String::new() };
    let first = prepared_response(Ok(Vec::new()),hash,
        "",Some("p"),None,Some("h"),Some(true),
        || -> (r:Result<Option<Context>,String>) ensures r matches Err(e) && e == error, { Err(error) },
        || -> Result<Option<Scope>,String> requires false, { Ok(None) },
        Vec::new(),());
    assert(first matches Err(e) && e == error);
    let second = prepared_response(Ok(Vec::new()),hash,
        "",Some("p"),None,Some("h"),Some(true),
        || -> (r:Result<Option<Context>,String>) ensures r is Ok, { Ok(None) },
        || -> (r:Result<Option<Scope>,String>) ensures r matches Err(e) && e == scope_error, { Err(scope_error) },
        Vec::new(),());
    assert(second matches Err(e) && e == scope_error);
}
}
