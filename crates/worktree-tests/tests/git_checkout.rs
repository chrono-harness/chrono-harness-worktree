#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::policy;
#[cfg(not(verus_keep_ghost))]
use chrono_worktree::verified_lifecycle as policy;
use vstd::prelude::*;
#[path = "fixtures/pool_claim.rs"]
mod pool_claim_tests;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(not(verus_keep_ghost))]
use chrono_worktree::facts::{
    acquire_immutable_input, acquire_registry_blobs, checkout_changes,
    checkout_changes_with_gitlinks, gitlink_checkout_matches, parse_tree,
};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    os::unix::fs::{PermissionsExt, symlink},
};
#[cfg(not(verus_keep_ghost))]
const COMMIT: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_use_requires_one_exact_action_across_projects_and_scripts() {
    use policy::registered_action;
    use serde_json::json;
    let mut doc = json!({
        "projects":[{"actions":{"prefix":{"operation":"verify.more"}}},{"actions":{}}],
        "scripts":[{"actions":{"absent":{}, "invalid":{"operation":7}}},
                   {"actions":{"selected":{"operation":"verify","tool":"check","argv":["--exact"]}}}]
    });
    let missing = Err("managed use requires one exact registered project/script operation");
    assert_eq!(registered_action(&doc, "Verify"), missing);
    assert_eq!(registered_action(&doc, "7"), missing);
    let exact = &doc["scripts"][1]["actions"]["selected"];
    assert!(std::ptr::eq(
        registered_action(&doc, "verify").unwrap(),
        exact
    ));
    for name in ["verify", "bootstrap.build", "validate.delta"] {
        let (request, scope) = policy::managed_request("use", None, Some(name)).unwrap();
        assert_eq!(scope, name);
        for main in [true, false] {
            assert_eq!(
                policy::managed_entry(&request, None, main),
                Err("managed use requires an enrolled worktree")
            );
            assert_eq!(policy::managed_entry(&request, Some(7), main), Ok(Some(7)));
        }
        let actual = policy::managed_command(
            &request,
            || panic!("unexpected check"),
            |_| panic!("unexpected bootstrap"),
            |id| {
                assert_eq!(id, name);
                registered_action(&doc, id)
            },
        );
        if name == "verify" {
            assert_eq!(actual.unwrap()["tool"], "check");
        } else {
            assert_eq!(actual, missing);
        }
    }
    assert!(policy::managed_request("use", None, None).is_none());
    assert!(policy::managed_request("bootstrap", None, None).is_none());
    assert!(policy::managed_request("unknown", None, Some("verify")).is_none());
    doc["projects"][1]["actions"]["other"] = json!({"operation":"verify","tool":"other"});
    assert_eq!(registered_action(&doc, "verify"), missing);
    doc["scripts"] = json!([]);
    let project = &doc["projects"][1]["actions"]["other"];
    assert!(std::ptr::eq(
        registered_action(&doc, "verify").unwrap(),
        project
    ));
    doc["projects"][1]["actions"]["again"] = project.clone();
    assert_eq!(registered_action(&doc, "verify"), missing);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_use_keeps_structure_errors_before_match_count() {
    use policy::registered_action;
    use serde_json::json;
    let mut doc =
        json!({"projects":[{"actions":{"a":{"operation":"x"},"b":{"operation":"x"}}},{}]});
    let no_group = Err("missing consuming command registrations");
    let no_actions = Err("missing registered actions");
    assert_eq!(registered_action(&doc, "x"), no_actions);
    doc["projects"][1]["actions"] = json!({});
    assert_eq!(registered_action(&doc, "x"), no_group);
    doc["scripts"] = json!([{"actions":[]}]);
    assert_eq!(registered_action(&doc, "x"), no_actions);
    doc["projects"] = json!(false);
    assert_eq!(registered_action(&doc, "x"), no_group);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_action_selects_the_first_program_before_decoding_arguments() {
    use policy::action_command;
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let mut action = json!({"tool":"unit λ","argv":[7]});
    let mut config = json!({
        "environment":{"inherit":[],"values":{"MODE":"run"}},
        "protocol":{"timeout_seconds":17,"stdout_limit_bytes":8192}
    });
    let failure = |cfg: &serde_json::Value, request: &serde_json::Value| {
        action_command(root, cfg, request).unwrap_err()
    };
    assert_eq!(failure(&config, &action), "missing registered tools");
    config["tools"] = json!([{"id":"unit","program":"fixture/other"}]);
    assert_eq!(
        failure(&config, &action),
        "consuming tool is not registered"
    );
    config["tools"] = json!([
        {"id":"unit","program":"fixture/other"},
        {"id":"unit λ"},
        {"id":"unit λ","program":"fixture/other"}
    ]);
    assert_eq!(failure(&config, &action), "registered program");
    config["tools"][1]["program"] = json!("fixture/first");
    assert_eq!(
        failure(&config, &action),
        "invalid type: integer `7`, expected a string"
    );
    fs::create_dir(root.join("fixture")).unwrap();
    fs::write(root.join("fixture/first"), b"mock tool").unwrap();
    action["argv"] = json!(["--item", "", "two words", "λ", "--item"]);
    let command = action_command(root, &config, &action).unwrap();
    assert_eq!(
        command.program,
        root.join("fixture/first").to_str().unwrap()
    );
    assert_eq!(command.args, ["--item", "", "two words", "λ", "--item"]);
    assert_eq!(command.env["MODE"], "run");
    assert_eq!(
        (command.timeout_seconds, command.output_limit_bytes),
        (17, 8192)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_command_reads_inheritance_before_explicit_overrides_and_bounds() {
    use policy::action_command;
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let action = json!({"tool":"unit","argv":["one","two"]});
    let mut config = json!({
        "tools":[{"id":"unit","program":"fixture-env-411"}],
        "environment":{"inherit":["PATH",7]}
    });
    let failure = |cfg: &serde_json::Value| action_command(root, cfg, &action).unwrap_err();
    assert_eq!(failure(&config), "environment name");
    config["environment"]["inherit"] = json!(false);
    assert_eq!(failure(&config), "missing command environment");
    config["environment"]["inherit"] = json!(["PATH", "PATH", "CHRONO_TEST_MISSING_λ"]);
    assert_eq!(failure(&config), "missing command environment values");
    config["environment"]["values"] = json!({"PATH":"mock-bin","LABEL":false});
    assert_eq!(failure(&config), "environment value");
    config["environment"]["values"]["LABEL"] = json!("λ");
    assert_eq!(failure(&config), "executable not found: fixture-env-411");
    fs::create_dir(root.join("mock-bin")).unwrap();
    let fixture = root.join("mock-bin/fixture-env-411");
    fs::write(&fixture, b"mock tool").unwrap();
    assert_eq!(failure(&config), "registered command timeout");
    config["protocol"] = json!({"timeout_seconds":7});
    assert_eq!(failure(&config), "registered output limit");
    config["protocol"]["stdout_limit_bytes"] = json!(0);
    assert_eq!(failure(&config), "invalid command or resource bounds");
    config["protocol"]["stdout_limit_bytes"] = json!(8192);
    let command = action_command(root, &config, &action).unwrap();
    assert_eq!(command.program, fixture.to_str().unwrap());
    assert_eq!(command.args, ["one", "two"]);
    assert_eq!(command.env["PATH"], "mock-bin");
    assert_eq!(command.env["LABEL"], "λ");
    assert!(!command.env.contains_key("CHRONO_TEST_MISSING_λ"));
    assert_eq!(
        (command.timeout_seconds, command.output_limit_bytes),
        (7, 8192)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reminder_limit_counts_matches_and_preserves_their_order() {
    use serde_json::json;
    let mut rows = vec![json!({"path":"other","attention_required":true})];
    for i in 0..65 {
        rows.push(json!({"path":i,"agent_attention_required":true}));
    }
    let report = json!({"worktree_status":{
        "agent":{"status":"known"},"worktrees":rows,"agent_observation_complete":true
    }});
    let text = policy::attention_reminder(&report);
    let mut lines = text.lines();
    for i in 0..64 {
        assert_eq!(
            lines.next(),
            Some(format!("W_WORKTREE_ATTENTION: creator=null path={i} branch=null work_state=null cleanup_state=null detail=\"\" next_action=null; inspect chrono-worktree status and maintain unfinished work.").as_str())
        );
    }
    assert_eq!(
        lines.next(),
        Some(
            "W_WORKTREE_ATTENTION: 65 pending objects; showing 64; inspect chrono-worktree status for all rows."
        )
    );
    assert_eq!(lines.next(), None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reminder_incomplete_scope_follows_the_last_visible_row() {
    use serde_json::json;
    let scope = "W_WORKTREE_AGENT_SCOPE: agent=null unknown_creator_records=2 unreadable_records=1 namespace_error=\"bad\"; observation is incomplete; unknown ownership is preserved.\n";
    let mut report = json!({"worktree_status":{
        "unknown_creator_records":2,"unreadable_records":1,"namespace_error":"bad"
    }});
    assert_eq!(policy::attention_reminder(&report), "");
    report["worktree_status"]["worktrees"] = json!([]);
    assert_eq!(policy::attention_reminder(&report), scope);
    let detail = "界".repeat(512);
    let selected = json!({"attention_required":true,"path":"visible",
        "cleanup_progress":{"detail":format!("{detail}!") }});
    let mut rows = vec![json!({"agent_attention_required":true,"path":"hidden"})];
    rows.extend(vec![selected; 64]);
    report["worktree_status"]["agent_observation_complete"] = json!(false);
    report["worktree_status"]["worktrees"] = json!(rows);
    let row = format!(
        "W_WORKTREE_ATTENTION: creator=null path=\"visible\" branch=null work_state=null cleanup_state=null detail=\"{detail}\" next_action=null; inspect chrono-worktree status and maintain unfinished work.\n"
    );
    assert_eq!(policy::attention_reminder(&report), row.repeat(64) + scope);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn stream_writes_retry_only_the_original_suffix_and_stop_on_first_error() {
    use chrono_worktree::write_stream;
    use std::io::{ErrorKind, Write};
    write_stream(b"", |_| panic!("unexpected write")).unwrap();
    let mut emitted = Vec::new();
    let mut calls = Vec::new();
    write_stream(b"abcdef", |tail| {
        calls.push(tail.to_vec());
        match calls.len() {
            1 | 3 | 4 => Err(ErrorKind::Interrupted.into()),
            2 => emitted.write(&tail[..2]),
            5 => emitted.write(&tail[..1]),
            6 => emitted.write(tail),
            _ => panic!("write after completion"),
        }
    })
    .unwrap();
    assert_eq!(emitted, b"abcdef");
    assert_eq!(
        calls,
        [
            b"abcdef".as_slice(),
            b"abcdef",
            b"cdef",
            b"cdef",
            b"cdef",
            b"def"
        ]
    );
    for value in [0, 3, usize::MAX] {
        let mut count = 0;
        let err = write_stream(b"abc", |tail| {
            count += 1;
            match count {
                1 => Ok(1),
                2 => {
                    assert_eq!(tail, b"bc");
                    Ok(value)
                }
                _ => panic!("retried invalid progress"),
            }
        })
        .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::WriteZero);
        assert_eq!(count, 2);
    }
    let mut count = 0;
    let err = write_stream(b"abc", |_| {
        count += 1;
        match count {
            1 => Ok(1),
            2 => Err(ErrorKind::Interrupted.into()),
            3 => Err(std::io::Error::from_raw_os_error(32)),
            _ => panic!("retried terminal error"),
        }
    })
    .unwrap_err();
    assert_eq!(err.raw_os_error(), Some(32));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn stream_waits_recompute_deadlines_and_preserve_the_first_terminal_result() {
    use policy::{NativeAttempts, exit_observation, first_reply, poll_observation};
    let mut attempts = 0;
    let outcome = first_reply(&mut NativeAttempts(|()| {
        attempts += 1;
        exit_observation(-1, || (attempts < 3, attempts))
    }));
    assert_eq!(outcome, Err(3));
    assert_eq!(attempts, 3);
    assert_eq!(
        exit_observation::<u8, _>(0, || panic!("read errno on success")),
        Some(Ok(()))
    );
    let mut deadlines = [u128::MAX, 1_000_001, 1, 0].into_iter();
    let mut polls = Vec::new();
    let outcome = first_reply(&mut NativeAttempts(|()| {
        poll_observation(deadlines.next().unwrap(), |ms| {
            polls.push(ms);
            match polls.len() {
                1 | 3 => (0, false, "unused"),
                2 => (-1, true, "interrupted"),
                _ => panic!("polled past deadline"),
            }
        })
    }));
    assert_eq!(polls, [i32::MAX, 2, 1]);
    assert_eq!(outcome, Ok(false));
    for (count, result) in [(2, Ok(true)), (-1, Err("poll"))] {
        let mut calls = 0;
        let reply = first_reply(&mut NativeAttempts(|()| {
            poll_observation(1, |_| {
                calls += 1;
                assert_eq!(calls, 1);
                (count, false, "poll")
            })
        }));
        assert_eq!(reply, result);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn stream_blob_checks_eof_after_interrupts_and_preserves_late_read_failure() {
    use chrono_worktree::facts::matches_blob;
    use std::io::{self, Read};
    struct Source(usize, bool);
    impl Read for Source {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            self.0 += 1;
            match self.0 {
                1 | 2 | 4 => Err(io::ErrorKind::Interrupted.into()),
                3 => (&b"he"[..]).read(buf),
                5 => (&b"llo\n"[..]).read(buf),
                6 if self.1 => Err(io::Error::other("late read")),
                6 => Ok(0),
                _ => panic!("read after terminal result"),
            }
        }
    }
    let oid = hex::encode(Sha256::digest(b"blob 6\0hello\n"));
    for id in [CONTENT, oid.as_str()] {
        assert_eq!(matches_blob(id, 6, Source(0, false)), Ok(true));
        assert_eq!(
            matches_blob(id, 6, Source(0, true)),
            Err("late read".into())
        );
        for declared in [5, 7] {
            assert_eq!(
                matches_blob(id, declared, Source(0, false)),
                Err("checkout file changed while hashing".into())
            );
        }
    }
    assert_eq!(matches_blob(EMPTY, 6, Source(0, false)), Ok(false));
    let mut bytes = Vec::new();
    assert_eq!(
        policy::copy_hashed(Source(0, true), &mut bytes),
        Err("late read".into())
    );
    assert_eq!(bytes, b"hello\n");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn diagnostic_frames_stop_on_the_first_error_and_close_before_wait() {
    use std::io::{self, Write};
    use std::os::unix::net::UnixStream;
    // EOF here must depend only on the writer passed to close_diagnostic.
    if run_lease_test_in_child("diagnostic_frames_stop_on_the_first_error_and_close_before_wait") {
        return;
    }
    struct Sink {
        fail: &'static str,
        bytes: Vec<u8>,
        calls: Vec<&'static str>,
    }
    impl Write for Sink {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            let step = if buf == b"\n" { "newline" } else { "json" };
            self.calls.push(step);
            if step == self.fail {
                return Err(io::Error::other(step));
            }
            self.bytes.extend_from_slice(buf);
            Ok(buf.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            self.calls.push("flush");
            if self.fail == "flush" {
                return Err(io::Error::other("flush"));
            }
            Ok(())
        }
    }
    for (failure, expected) in [
        ("json", &["json"][..]),
        ("newline", &["json", "newline"]),
        ("flush", &["json", "newline", "flush"]),
        ("", &["json", "newline", "flush"]),
    ] {
        let mut sink = Sink {
            fail: failure,
            bytes: vec![],
            calls: vec![],
        };
        let result = chrono_worktree::diagnostic_line(&mut sink, &serde_json::json!(37));
        if failure.is_empty() {
            result.unwrap();
            assert_eq!(sink.bytes, b"37\n");
        } else {
            assert!(result.unwrap_err().to_string().contains(failure));
        }
        assert_eq!(sink.calls, expected);
    }
    // Control: another open writer prevents EOF even after our own writer is gone.
    let (pipe, mut reader) = UnixStream::pair().unwrap();
    reader.set_nonblocking(true).unwrap();
    let extra = pipe.try_clone().unwrap();
    let mut writer = Some(pipe);
    chrono_worktree::diagnostic_line(
        writer.as_mut().unwrap(),
        &serde_json::json!({"exit_code":37}),
    )
    .unwrap();
    policy::close_diagnostic(&mut writer, &mut reader, |input| {
        let mut bytes = Vec::new();
        assert_eq!(
            std::io::Read::read_to_end(input, &mut bytes)
                .unwrap_err()
                .kind(),
            io::ErrorKind::WouldBlock
        );
        assert_eq!(bytes, b"{\"exit_code\":37}\n");
        drop(extra);
        assert_eq!(std::io::Read::read_to_end(input, &mut bytes).unwrap(), 0);
    });
    assert!(writer.is_none());

    let (pipe, mut reader) = UnixStream::pair().unwrap();
    reader.set_nonblocking(true).unwrap();
    let mut writer = Some(pipe);
    chrono_worktree::diagnostic_line(
        writer.as_mut().unwrap(),
        &serde_json::json!({"exit_code":37}),
    )
    .unwrap();
    for code in [Err("wait"), Ok(37)] {
        let observed = policy::close_diagnostic(&mut writer, &mut reader, |input| {
            let mut bytes = Vec::new();
            std::io::Read::read_to_end(input, &mut bytes).unwrap();
            assert_eq!(
                bytes,
                if code.is_err() {
                    &b"{\"exit_code\":37}\n"[..]
                } else {
                    &[]
                }
            );
            code
        });
        assert_eq!(observed, code);
        assert!(writer.is_none());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn disk_reports_commit_both_paths_only_after_the_second_sample() {
    use serde_json::json;
    use std::path::Path;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let target = root.join("new checkout");
    let previous = json!({"disk":"preserved","other":7});
    let mut report = previous.clone();
    let missing = Path::new("");
    policy::record_disk(missing, missing, 100, false, &mut report).unwrap();
    assert_eq!(report, previous);
    for (first, second) in [(missing, target.as_path()), (root.as_path(), missing)] {
        let error = policy::record_disk(first, second, 100, true, &mut report).unwrap_err();
        assert!(error.contains("no existing ancestor"), "{error}");
        assert_eq!(report, previous);
    }
    policy::record_disk(&root, &target, 100, true, &mut report).unwrap();
    assert_eq!(report["disk"].as_array().unwrap().len(), 2);
    for (i, path) in [&root, &target].into_iter().enumerate() {
        assert_eq!(report["disk"][i]["event"], "worktree_disk");
        assert_eq!(report["disk"][i]["path"], json!(path));
        assert_eq!(report["disk"][i]["measured_path"], json!(root));
    }
    let label = Path::new("requested");
    policy::record_disk_for_target(&root, (&target, label), 100, true, &mut report).unwrap();
    assert_eq!(report["disk"][0]["path"], json!(root));
    assert_eq!(report["disk"][1]["path"], json!(label));
    assert_eq!(report["disk"][1]["measured_path"], json!(root));
    assert_eq!(report["other"], 7);
    assert!(!target.exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn prepared_originals_preserve_paths_digests_and_first_error() {
    use serde_json::json;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let state = ".chrono-harness/state";
    fs::create_dir_all(root.join(state)).unwrap();
    let [report, context, origin, birth] =
        ["report", "context", "origin", "birth"].map(|name| format!("{state}/{name}"));
    let mut expected = vec![];
    for path in [&report, &context, &origin, &birth] {
        let bytes = [path.as_bytes(), &[0, 255]].concat();
        fs::write(root.join(path), &bytes).unwrap();
        expected.push(json!({"path":path,"sha256":hex::encode(Sha256::digest(&bytes))}));
    }
    let read = |doc| {
        policy::prepared_originals(root, &doc).map(|rows| serde_json::to_value(rows).unwrap())
    };
    let full = json!({"report_path":report,"check_context":{"path":context},
        "origin":{"path":origin,"birth_report":birth}});
    assert_eq!(read(full.clone()).unwrap(), json!(expected));
    assert_eq!(
        read(json!({"report_path":report,"origin":{"birth_report":birth}})).unwrap(),
        json!([expected[0], expected[3]])
    );
    assert_eq!(
        read(json!({"origin":{"path":origin}})).unwrap_err(),
        "report path"
    );
    fs::remove_file(root.join(&context)).unwrap();
    symlink(root.join(&report), root.join(&context)).unwrap();
    let first = read(full.clone()).unwrap_err();
    assert!(first.contains("symlink"), "{first}");
    fs::remove_file(root.join(&origin)).unwrap();
    assert_eq!(read(full.clone()).unwrap_err(), first);
    let mut outside = full;
    outside["report_path"] = json!("outside");
    let error = read(outside).unwrap_err();
    assert_eq!(error, "check artifact must be in .chrono-harness/state/");
    assert!(root.join(report).is_file());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn input_observation_stops_at_the_first_error_and_requires_the_declared_file() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let path = ".chrono-harness/state/data/selection";
    let file = root.join(path);
    let read = || policy::observe_input_directory(root, path);
    assert_eq!(read().unwrap(), None);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    assert_eq!(read().unwrap(), None);
    fs::write(&file, [0, 255]).unwrap();
    let original = read().unwrap();
    assert_eq!(original, Some((hex::encode(Sha256::digest([0, 255])), 2)));
    let extra = file.with_file_name("other");
    fs::write(&extra, []).unwrap();
    assert_eq!(
        read().unwrap_err(),
        format!("unexpected installation data entry: {}", extra.display())
    );
    fs::remove_file(&extra).unwrap();
    fs::remove_file(&file).unwrap();
    fs::create_dir(&file).unwrap();
    assert_eq!(
        read().unwrap_err(),
        format!("unexpected installation data entry: {}", file.display())
    );
    fs::remove_dir(&file).unwrap();
    symlink(&extra, &file).unwrap();
    assert!(read().unwrap_err().contains("symlink"));

    let mut stream = [Ok(1), Ok(2), Err("metadata"), Err("unread")].into_iter();
    let result = policy::observe_entries(&mut policy::NativeAttempts(|()| stream.next()));
    assert_eq!(result, Err("metadata"));
    assert_eq!(stream.next(), Some(Err("unread")));
    let mut complete = [Ok::<_, ()>(1), Ok(2)].into_iter();
    assert_eq!(
        policy::observe_entries(&mut policy::NativeAttempts(|()| complete.next())),
        Ok(Some(2))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn origin_publication_preserves_first_birth_and_refuses_conflicting_replays() {
    use serde_json::{Value, json};
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path();
    let root = source.join("target");
    let state = ".chrono-harness/state";
    let origin = format!("{state}/origin");
    let report = format!("{state}/report");
    let settings: policy::FullPolicy = serde_json::from_value(json!({
        "origin_path":origin,"context_path":format!("{state}/context"),
        "collection_manifest":format!("{state}/collection"),"roles":{"integration":"delivery"}
    }))
    .unwrap();
    let mut first = json!({"operation":"resume-start","status":"created",
        "destination":root,"source_root":source,"report_path":report,
        "creation_kind":"integration","context":{"fork_point":COMMIT},
        "prior_report":{"receipt":"first"}});
    let raw = format!("{first}\n");
    let hash = hex::encode(Sha256::digest(raw.as_bytes()));
    let birth = format!("{state}/origins/{hash}.json");
    fs::create_dir_all(source.join(state)).unwrap();
    fs::write(source.join(&report), &raw).unwrap();
    let resume = |doc: &Value| policy::publish_resumed_origin(source, doc, &settings);
    let publish = |doc: &Value| policy::publish_origin(source, doc, &settings);
    let mut changed = first.clone();
    changed["status"] = json!("failed");
    assert!(publish(&changed).unwrap_err().contains("differs"));
    assert!(!root.exists());
    policy::publish(&root, &birth, b"other", false).unwrap();
    assert_eq!(
        publish(&first).unwrap_err(),
        format!("producer output collision: {birth}")
    );
    assert!(!root.join(&origin).exists());
    assert_eq!(fs::read(root.join(&birth)).unwrap(), b"other");
    policy::publish(&root, &birth, raw.as_bytes(), true).unwrap();
    policy::publish(&root, &origin, b"occupied", false).unwrap();
    fs::remove_file(root.join(&birth)).unwrap();
    assert_eq!(
        publish(&first).unwrap_err(),
        format!("producer output collision: {origin}")
    );
    assert_eq!(fs::read_to_string(root.join(&birth)).unwrap(), raw);
    assert_eq!(fs::read(root.join(&origin)).unwrap(), b"occupied");
    fs::remove_file(root.join(&origin)).unwrap();
    resume(&first).unwrap();
    let association = fs::read(root.join(&origin)).unwrap();
    assert_eq!(
        serde_json::from_slice::<Value>(&association).unwrap(),
        json!({"schema":"chrono-worktree-origin/v1","destination":root,"birth_report":birth,
            "birth_sha256":hash,"run_kind":"delivery","integration_evidence":null,"retained_inputs":null})
    );
    first["report_path"] = json!("not-the-original");
    resume(&first).unwrap();
    for key in ["prior_report", "source_root", "context"] {
        let mut conflict = first.clone();
        conflict[key] = Value::Null;
        assert_eq!(
            resume(&conflict).unwrap_err(),
            "existing origin belongs to a different start"
        );
    }
    fs::write(source.join(&report), changed.to_string()).unwrap();
    assert!(resume(&first).unwrap_err().contains("differs"));
    assert_eq!(fs::read(root.join(&origin)).unwrap(), association);
    assert_eq!(fs::read_to_string(root.join(&birth)).unwrap(), raw);
    fs::remove_file(root.join(&birth)).unwrap();
    symlink(source.join(&report), root.join(&birth)).unwrap();
    assert!(resume(&first).unwrap_err().contains("symlink"));
    assert_eq!(fs::read(root.join(&origin)).unwrap(), association);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn resumed_origin_checks_the_first_producers_outer_birth_fields() {
    use serde_json::{Value, json};
    let mut accepted = Vec::new();
    for (field, other) in [
        ("base", json!("b".repeat(40))),
        ("base_tree", json!("d".repeat(40))),
        ("branch_ref", json!("integration/other")),
        ("branch_started_at", json!("2026-01-02T00:00:00Z")),
        ("creation_kind", json!("feature")),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let source = dir.path();
        let root = source.join("target");
        let state = ".chrono-harness/state";
        let origin = format!("{state}/origin");
        let report = format!("{state}/first");
        let settings: policy::FullPolicy = serde_json::from_value(json!({
            "origin_path":origin,"context_path":format!("{state}/context"),
            "collection_manifest":format!("{state}/collection"),
            "roles":{"integration":"integration","feature":"delivery"}
        }))
        .unwrap();
        let started = "2026-01-01T00:00:00Z";
        let branch = "integration/repair";
        let current = json!({"operation":"resume-start","status":"created",
            "destination":root,"source_root":source,"report_path":format!("{state}/retry"),
            "creation_kind":"integration","branch_ref":branch,"branch_started_at":started,
            "base":COMMIT,"base_tree":"c".repeat(40),
            "context":{"fork_point":COMMIT,"base":COMMIT,"candidate":COMMIT,
                       "dev_tip":COMMIT,"branch_ref":branch,"branch_started_at":started},
            "prior_report":{"receipt":{"path":format!("{state}/start"),"sha256":"a".repeat(64)}}});
        let mut first = current.clone();
        first["report_path"] = json!(report);
        first[field] = other;
        fs::create_dir_all(source.join(state)).unwrap();
        let raw = first.to_string();
        fs::write(source.join(&report), &raw).unwrap();
        policy::publish_origin(source, &first, &settings).unwrap();
        let association = fs::read(root.join(&origin)).unwrap();
        let saved: Value = serde_json::from_slice(&association).unwrap();
        assert_eq!(
            saved["birth_sha256"],
            hex::encode(Sha256::digest(raw.as_bytes()))
        );
        let birth = root.join(saved["birth_report"].as_str().unwrap());
        let retry = |doc: &Value| policy::publish_resumed_origin(source, doc, &settings);
        match retry(&current) {
            Ok(()) => accepted.push(field),
            Err(error) => assert_eq!(error, "existing origin belongs to a different start"),
        }
        assert_eq!(fs::read(root.join(&origin)).unwrap(), association);
        assert_eq!(fs::read_to_string(birth).unwrap(), raw);
    }
    assert!(
        accepted.is_empty(),
        "conflicting first records accepted: {accepted:?}"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn prepared_handoff_rereads_before_registering_only_the_other_originals() {
    let dir = tempfile::tempdir().unwrap();
    let report = dir.path().join("report");
    let rows = ["report", "context", "birth"];
    let digest = || {
        fs::read(&report)
            .map(|raw| hex::encode(Sha256::digest(raw)))
            .map_err(|e| e.to_string())
    };
    fs::write(&report, "original").unwrap();
    let first = digest().unwrap();
    let mut calls = vec![];
    let mut send = |result| {
        policy::bind_report(
            &rows,
            &first,
            digest(),
            Some(|tail: &[&str]| {
                calls.push(tail.join(","));
                result
            }),
        )
    };
    assert_eq!(send(Ok(())).unwrap(), first);
    assert_eq!(send(Err("owner".into())).unwrap_err(), "owner");
    fs::write(&report, "replaced").unwrap();
    assert_eq!(
        send(Ok(())).unwrap_err(),
        "prepared report changed during handoff"
    );
    fs::remove_file(&report).unwrap();
    assert_eq!(send(Ok(())).unwrap_err(), digest().unwrap_err());
    assert_eq!(calls, ["context,birth", "context,birth"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn check_inputs_cli_binds_the_initial_report_and_rejects_a_changed_input_before_handoff() {
    check_inputs_cli_cases(&[
        "ordinary", "drift", "initial", "unit", "collect", "mismatch",
    ]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cached_check_inputs_leaves_an_unscoped_request_without_a_manifest() {
    check_inputs_cli_cases(&["cached-all"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cached_check_inputs_keeps_git_overrides_out_of_the_workflow_age_check() {
    check_inputs_cli_cases(&["cached-unit", "cached-collect"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cached_check_inputs_requires_schema_two_before_checking_age() {
    check_inputs_cli_cases(&["cached-schema"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cached_check_inputs_replaces_a_fresh_observation_for_a_different_endpoint() {
    check_inputs_cli_cases(&["cached-changed-unit"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cached_check_inputs_reuses_only_two_fresh_observations_and_keeps_age_errors() {
    check_inputs_cli_cases(&[
        "cached-match",
        "cached-stale-unit",
        "cached-late",
        "cached-error",
    ]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn check_inputs_rejects_a_peeled_tag_before_releasing_the_fetched_ref() {
    check_inputs_cli_cases(&["cached-base"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn check_inputs_rejects_a_peeled_tag_before_publishing_a_fork_point() {
    check_inputs_cli_cases(&["cached-fork"]);
}

#[cfg(not(verus_keep_ghost))]
fn check_inputs_cli_cases(cases: &[&str]) {
    use serde_json::{Value, json};
    use std::process::Command;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let config = ".chrono-harness/worktree.json";
    let host = ".chrono-harness/config.json";
    let profile = ".chrono-harness/local.json";
    let optional = ".chrono-harness/state/input/one";
    let reports = ".chrono-harness/state/worktrees/";
    let mock = env!("CARGO_BIN_EXE_mock-publication-git");
    fs::copy(mock, root.join("chrono-harness")).unwrap();
    fs::create_dir_all(root.join(optional).parent().unwrap()).unwrap();
    let args = ["check-inputs", "--config", config].map(String::from);
    let bad = chrono_worktree::run(&args[..2]);
    assert_eq!(bad.exit_code, 2);
    assert!(
        bad.stderr
            .contains("requires its registered worktree --config")
    );
    assert_eq!(
        policy::request_bytes(&args, |_| Err("stdin".into())).unwrap_err(),
        "stdin"
    );
    let limit = 64 * 1024 * 1024;
    assert_eq!(
        policy::request_bytes(&args, |n| {
            assert_eq!(n, limit as u64 + 1);
            Ok(vec![0; limit])
        })
        .unwrap()
        .len(),
        limit
    );
    assert_eq!(
        policy::request_bytes(&args, |n| Ok(vec![0; n as usize])).unwrap_err(),
        "check input request exceeds bound"
    );
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":host,
        "remote":"origin","git":{"program":mock},"environment":{"inherit":[],"values":{"HOME":root}},
        "timeout_seconds":10,"output_limit_bytes":1048576,"report_directory":reports,
        "check_inputs":{"collection_manifest":".chrono-harness/state/collection",
            "optional_input_file":optional}});
    fs::write(root.join(config), settings.to_string()).unwrap();
    let cfg = json!({"schema_version":5,
        "registries":{"judges":"judges","projects":"projects","filemap":"files","workflow":"workflow"},
        "artifacts":[{"path":".chrono-harness/state/","tracked":false}]});
    let hash = |bytes: &[u8]| hex::encode(Sha256::digest(bytes));
    let request = json!({"schema":"chrono-check-input-request/v1","host_root":root,"source":"local",
        "host_config":host,"host_config_sha256":hash(cfg.to_string().as_bytes()),
        "effective_config":host,"effective_config_sha256":hash(cfg.to_string().as_bytes()),
        "profile":profile,"profile_sha256":hash(b"{}"),"selection":{"kind":"all"},
        "native_artifacts":null,"prepared":null});
    let initial = ".chrono-harness/initial.json";
    let head = "a".repeat(64);
    let step = |argv: &[&str], stdin: &str, stdout: &str| json!({"call":{"cwd":root,"argv":argv,"stdin":stdin},"stdout":stdout,"exit":0});
    let runner = |request: &Value| {
        let mut validation = step(
            &["check-invocation-v1"],
            &json!({"mode":"local-preparation","request":request}).to_string(),
            "null",
        );
        validation["environment"] = json!({"GIT_CONFIG_PARAMETERS":null});
        validation
    };
    let git = |args: &[&str], stdout: &str| {
        step(&[&["--no-replace-objects"][..], args].concat(), "", stdout)
    };
    let show = |path: &str, bytes: &str| git(&["show", &format!("{head}:{path}")], bytes);
    let mut plan = vec![
        runner(&request),
        step(&["--version"], "", "git version 2.49.0\n"),
        git(
            &[
                "rev-parse",
                "--show-toplevel",
                "--git-common-dir",
                "--absolute-git-dir",
                "HEAD",
                "--symbolic-full-name",
                "HEAD",
            ],
            &format!("{}\n.git\n.git\n{head}\nrefs/heads/dev\n", root.display()),
        ),
        show(config, &settings.to_string()),
        show(profile, "{}"),
        show(host, &cfg.to_string()),
    ];
    let (mut names, mut headers, mut keys, mut blobs) =
        (String::new(), String::new(), String::new(), String::new());
    for (name, doc) in [
        ("judges", json!({})),
        ("projects", json!({"projects":[]})),
        ("files", json!({"files":[{"path":config}]})),
        ("workflow", json!({"target_branch":"dev"})),
    ] {
        let bytes = doc.to_string();
        let oid = hash(format!("blob {}\0{bytes}", bytes.len()).as_bytes());
        let header = format!("{oid} blob {}\n", bytes.len());
        names.push_str(&format!("{head}:{name}\n"));
        headers.push_str(&header);
        keys.push_str(&format!("{oid}\n"));
        blobs.push_str(&format!("{header}{bytes}\n"));
    }
    let mut clean = [
        git(&["ls-files", "--stage", "-z"], ""),
        git(
            &[
                "ls-files",
                "--others",
                "--directory",
                "--no-empty-directory",
                "-z",
                "--",
                ".",
                ":(top,exclude,literal).chrono-harness/state/",
            ],
            "",
        ),
    ];
    for command in &mut clean {
        command["environment"] = json!({"GIT_CONFIG_PARAMETERS":"'core.fsmonitor'='false'"});
    }
    plan.extend([
        step(
            &["--no-replace-objects", "cat-file", "--batch-check"],
            &names,
            &headers,
        ),
        step(
            &["--no-replace-objects", "cat-file", "--batch"],
            &keys,
            &blobs,
        ),
        git(&["ls-tree", "-rz", "--full-tree", &head], ""),
    ]);
    plan.extend(clean.clone());
    plan.push(git(
        &["cat-file", "commit", &head],
        &format!("tree {head}\n\nroot\n"),
    ));
    let resolve = plan.len();
    plan.push(git(
        &["rev-parse", "--verify", "--end-of-options", "HEAD"],
        &head,
    ));
    plan.extend(clean);
    for &case in cases {
        fs::write(root.join(optional), "old").unwrap();
        let mut request = request.clone();
        let mut steps = plan.clone();
        let mut previous = Value::Null;
        let mut expected = Value::Null;
        let error = match case {
            "drift" => {
                steps[resolve]["write"] = json!({"path":root.join(optional),"bytes":"new"});
                Some("declared input changed during local preparation")
            }
            "unit"
            | "collect"
            | "cached-all"
            | "cached-unit"
            | "cached-collect"
            | "cached-base"
            | "cached-fork"
            | "cached-schema"
            | "cached-changed-unit"
            | "cached-match"
            | "cached-stale-unit"
            | "cached-late"
            | "cached-error" => {
                request["selection"] = if case == "cached-all" {
                    json!({"kind":"all"})
                } else if case.ends_with("unit") {
                    json!({"kind":"unit","unit":"worktree"})
                } else {
                    json!({"kind":"collect"})
                };
                steps.truncate(resolve);
                if case.starts_with("cached-") {
                    let mut full = settings.clone();
                    let reports = format!(".chrono-harness/state/{case}/");
                    full["report_directory"] = json!(reports);
                    full["check_inputs"]["origin_path"] = json!(".chrono-harness/state/origin");
                    full["check_inputs"]["context_path"] = json!(".chrono-harness/state/context");
                    full["check_inputs"]["roles"] = json!({"feature":"delivery"});
                    full["check_inputs"]["observation_age_program"] = json!(mock);
                    let value = (case == "cached-unit").then_some("'core.fsmonitor'='true'");
                    if let Some(original) = value {
                        full["environment"]["values"]["GIT_CONFIG_PARAMETERS"] = json!(original);
                    }
                    let mut invoke = runner(&request);
                    invoke["environment"] = json!({"GIT_CONFIG_PARAMETERS":value});
                    steps[0] = invoke;
                    fs::write(root.join(config), full.to_string()).unwrap();
                    steps[3] = show(config, &full.to_string());
                    fs::write(root.join(profile), "{}").unwrap();
                    let base = "b".repeat(64);
                    let birth = json!({"status":"created","destination":root,"context":{"fork_point":base},
                        "base":base,"branch_ref":"dev","processes":[],"branch_started_at":"start"});
                    let state = root.join(".chrono-harness/state");
                    fs::write(state.join("birth"), birth.to_string()).unwrap();
                    let origin = json!({"schema":"chrono-worktree-origin/v1","destination":root,
                        "run_kind":"delivery","birth_report":".chrono-harness/state/birth",
                        "birth_sha256":hash(birth.to_string().as_bytes())});
                    fs::write(state.join("origin"), origin.to_string()).unwrap();
                    expected = json!({"schema_version":2,"base":base,"candidate":head,
                        "dev_tip":base,"branch_ref":"dev","fork_point":base,"branch_started_at":"start",
                        "observed_at":"end","operation":"validate.delta","run_kind":"delivery",
                        "integration_evidence":null});
                    previous = expected.clone();
                    match case {
                        "cached-schema" => previous["schema_version"] = json!(3),
                        "cached-changed-unit" => previous["candidate"] = json!("e".repeat(64)),
                        "cached-unit" | "cached-collect" => {
                            previous = json!({"schema_version":2,"observed_at":"end","branch_started_at":"start"});
                        }
                        _ => {}
                    }
                    fs::write(state.join("context"), previous.to_string()).unwrap();
                    steps[resolve - 1]["stdout"] =
                        json!(format!("tree {head}\nparent {base}\n\nchild\n"));
                    let fetched = "refs/chrono-harness/check/$REPORT";
                    let oid =
                        |rev: &str| git(&["rev-parse", "--verify", "--end-of-options", rev], &base);
                    steps.push(git(&["check-ref-format", "refs/heads/dev"], ""));
                    for mut call in [
                        git(
                            &[
                                "fetch",
                                "--no-tags",
                                "--no-write-fetch-head",
                                "--refmap=",
                                "--",
                                "origin",
                                &format!("refs/heads/dev:{fetched}"),
                            ],
                            "",
                        ),
                        oid(fetched),
                        oid(&format!("{base}^{{commit}}")),
                        git(&["update-ref", "-d", fetched, &base], ""),
                    ] {
                        call["check_reports"] = json!(root.join(&reports));
                        steps.push(call);
                    }
                    steps.push(git(&["symbolic-ref", "--short", "HEAD"], "dev"));
                    steps.push(oid(&format!("{base}^{{commit}}")));
                    let input = json!({"context":{"observed_at":"end","branch_started_at":"start"},
                        "workflow":{"staleness":{"max_age_hours":null}}});
                    let mut age = step(&["check-observation-age"], &input.to_string(), "");
                    age["environment"] = json!({"GIT_CONFIG_PARAMETERS":value});
                    age["exit"] = json!(2);
                    age["stderr"] = json!("age diagnostic\n");
                    steps.push(age);
                    let guarded = match value {
                        Some(_) => "'core.fsmonitor'='true' 'core.fsmonitor'='false'",
                        None => "'core.fsmonitor'='false'",
                    };
                    for call in &mut steps {
                        if call["call"]["argv"][0] == "--no-replace-objects" {
                            call["environment"] = json!({"GIT_CONFIG_PARAMETERS":guarded});
                        }
                    }
                    // Git can peel a tag to a commit with another full OID.
                    // Stop at the failing query, without allowing a later
                    // successful call to hide which identity was checked.
                    match case {
                        "cached-all" => {
                            // An unscoped check never asks the age of a cached contribution.
                            steps.pop();
                            steps.extend_from_slice(&plan[resolve..]);
                            None
                        }
                        "cached-base" => {
                            steps.truncate(steps.len() - 4);
                            steps.last_mut().unwrap()["stdout"] = json!("c".repeat(64));
                            Some("fetched target is not a commit")
                        }
                        "cached-fork" => {
                            steps.pop();
                            steps.last_mut().unwrap()["stdout"] = json!("d".repeat(64));
                            Some("origin fork point is not a commit")
                        }
                        "cached-schema" => {
                            steps.pop();
                            Some("E_LOCAL_CONTEXT: cached context must be a schema2 object")
                        }
                        "cached-changed-unit"
                        | "cached-match"
                        | "cached-stale-unit"
                        | "cached-late"
                        | "cached-error" => {
                            let mut age = steps.pop().unwrap();
                            age["exit"] = json!(0);
                            age["stderr"] = json!("");
                            let mut current = age.clone();
                            if case == "cached-stale-unit" {
                                age["exit"] = json!(1);
                                age["stderr"] = json!("E_BRANCH_STALE: old\n");
                            }
                            steps.push(age);
                            if case != "cached-changed-unit" {
                                let mut input = input;
                                input["context"]["observed_at"] = json!("$NOW");
                                current["call"]["stdin"] = json!(input.to_string());
                                if case == "cached-late" {
                                    current["exit"] = json!(1);
                                    current["stderr"] = json!("E_BRANCH_STALE: new\n");
                                } else if case == "cached-error" {
                                    current["exit"] = json!(2);
                                    current["stderr"] = json!("current age failed\n");
                                }
                                steps.push(current);
                            }
                            if case == "cached-error" {
                                Some("current age failed")
                            } else {
                                steps.extend_from_slice(&plan[resolve..]);
                                None
                            }
                        }
                        _ => Some("E_LOCAL_CONTEXT: age diagnostic"),
                    }
                } else {
                    Some("initial inventory requires a bare check")
                }
            }
            "mismatch" => {
                steps.truncate(5);
                Some("local initial profile differs from committed HEAD")
            }
            _ => None,
        };
        if matches!(case, "initial" | "unit" | "collect" | "mismatch") {
            request["initial_profile"] = json!({"path":initial,"sha256":hash(b"[]")});
            steps.insert(
                5,
                show(initial, if case == "mismatch" { "{}" } else { "[]" }),
            );
        }
        if !case.starts_with("cached-") {
            steps[0] = runner(&request);
        }
        if error.is_none() {
            steps.push(runner(&request));
        }
        fs::write(root.join("request"), request.to_string()).unwrap();
        fs::write(root.join("git-plan"), serde_json::to_vec(&steps).unwrap()).unwrap();
        fs::write(root.join("git-trace"), []).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_worktree-cli-under-test"))
            .args(&args)
            .current_dir(&root)
            .env_clear()
            .env("PATH", &root)
            .stdin(fs::File::open(root.join("request")).unwrap())
            .output()
            .unwrap();
        let err = String::from_utf8(out.stderr).unwrap();
        let calls = fs::read_to_string(root.join("git-trace")).unwrap();
        assert_eq!(
            out.status.code(),
            Some(if error.is_some() { 2 } else { 0 }),
            "{case}: {err}\n{calls}"
        );
        let mut now = None;
        let calls = if case.starts_with("cached-") {
            let report: Value = if error.is_some() {
                serde_json::from_str(err.strip_prefix("E_WORKTREE_INPUTS: ").unwrap()).unwrap()
            } else {
                let result: Value = serde_json::from_slice(&out.stdout).unwrap();
                let path = result["evidence"]["report_path"].as_str().unwrap();
                serde_json::from_slice(&fs::read(root.join(path)).unwrap()).unwrap()
            };
            let token = report["lock_reason"].as_str().unwrap();
            assert!(token.starts_with("check-inputs-"));
            calls.replace(token, "$REPORT")
        } else {
            calls
        };
        let seen: Vec<Value> = calls
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        for (expected, actual) in steps.iter_mut().zip(&seen) {
            let stdin = expected["call"]["stdin"].as_str().unwrap();
            if stdin.contains("$NOW") {
                let input: Value = serde_json::from_str(actual["stdin"].as_str().unwrap()).unwrap();
                let observed = input["context"]["observed_at"].as_str().unwrap();
                assert!(observed.ends_with('Z') && observed.contains('T'));
                expected["call"]["stdin"] = json!(stdin.replace("$NOW", observed));
                now = Some(observed.to_owned());
            }
        }
        assert_eq!(
            seen,
            steps
                .iter()
                .map(|row| row["call"].clone())
                .collect::<Vec<_>>()
        );
        if let Some(reason) = error {
            assert!(out.stdout.is_empty());
            let failed: Value =
                serde_json::from_str(err.strip_prefix("E_WORKTREE_INPUTS: ").unwrap()).unwrap();
            assert_eq!(failed["status"], "failed");
            assert_eq!(failed["error"], reason);
            if case.starts_with("cached-") {
                assert_eq!(
                    fs::read(root.join(".chrono-harness/state/context")).unwrap(),
                    previous.to_string().as_bytes()
                );
            }
            let raw = fs::read(root.join(failed["report_path"].as_str().unwrap())).unwrap();
            assert_eq!(serde_json::from_slice::<Value>(&raw).unwrap(), failed);
        } else {
            assert!(err.is_empty());
            let result: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(result["schema"], "chrono-check-inputs/v1");
            assert_eq!(result["candidate"], head);
            if case.starts_with("cached-") {
                assert_eq!(result["initial"], false);
                assert_eq!(result["base"], expected["base"]);
                let wanted = match case {
                    "cached-all" => Value::Null,
                    "cached-changed-unit" | "cached-stale-unit" => {
                        json!({"kind":"unit","unit":"worktree"})
                    }
                    _ => json!({"kind":"collect","manifest":".chrono-harness/state/collection"}),
                };
                if case != "cached-all" {
                    assert_eq!(result["scope"]["kind"], request["selection"]["kind"]);
                }
                let path = result["evidence"]["report_path"].as_str().unwrap();
                let bytes = fs::read(root.join(path)).unwrap();
                let report: Value = serde_json::from_slice(&bytes).unwrap();
                assert_eq!(result["evidence"]["report_sha256"], hash(&bytes));
                assert_eq!(report.get("scope"), Some(&wanted), "{case}");
                assert_eq!(result.get("scope"), Some(&wanted), "{case}");
                let bound = &result["context"];
                let raw = fs::read(root.join(bound["path"].as_str().unwrap())).unwrap();
                assert_eq!(
                    fs::read(root.join(".chrono-harness/state/context")).unwrap(),
                    raw
                );
                assert_eq!(bound["sha256"], hash(&raw));
                assert_eq!(bound["raw"], json!(raw));
                assert_eq!(
                    result["originals"][1],
                    json!({"path":bound["path"],"sha256":hash(&raw)})
                );
                let actual: Value = serde_json::from_slice(&raw).unwrap();
                if case != "cached-match" {
                    let stamp = actual["observed_at"].as_str().unwrap();
                    assert!(stamp.contains('T') && stamp.ends_with('Z'));
                    if !matches!(case, "cached-changed-unit" | "cached-all") {
                        assert_eq!(now.as_deref(), Some(stamp));
                    }
                    expected["observed_at"] = json!(stamp);
                }
                assert_eq!(actual, expected);
                continue;
            }
            assert_eq!(result["initial"], true);
            assert!(result["base"].is_null() && result["context"].is_null());
            let path = result["evidence"]["report_path"].as_str().unwrap();
            let raw = fs::read(root.join(path)).unwrap();
            let report: Value = serde_json::from_slice(&raw).unwrap();
            assert_eq!(report["status"], "prepared");
            let selected = if case == "initial" { initial } else { profile };
            assert_eq!(result["profile"], selected);
            assert_eq!(report["profile"], selected);
            assert_eq!(
                report["optional_input_file"],
                json!({"path":optional,"identity":[hash(b"old"),3]})
            );
            assert_eq!(result["evidence"]["report_sha256"], hash(&raw));
            assert_eq!(
                result["originals"],
                json!([{"path":path,"sha256":hash(&raw)}])
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn manifest_and_participation_use_the_observed_root_and_preserve_failures() {
    use chrono_worktree::process::CommandSpec;
    use serde_json::{Value, json};
    use std::{env, path::Path, process::Command};
    let Some(dir) = env::var_os("WORKTREE_NATIVE_HANDOFF_TEST") else {
        let tmp = tempfile::tempdir_in("/tmp").unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let mock = env!("CARGO_BIN_EXE_mock-publication-git");
        symlink(mock, root.join("git")).unwrap();
        fs::copy(mock, root.join("chrono-harness")).unwrap();
        let child = Command::new(env::current_exe().unwrap())
            .args([
                "--exact",
                "manifest_and_participation_use_the_observed_root_and_preserve_failures",
                "--nocapture",
            ])
            .env_clear()
            .env("PATH", &root)
            .env("WORKTREE_NATIVE_HANDOFF_TEST", &root)
            .output()
            .unwrap();
        assert!(
            child.status.success() && String::from_utf8_lossy(&child.stdout).contains("1 passed;"),
            "{child:?}"
        );
        return;
    };
    let root = Path::new(&dir);
    let source = root.join("linked");
    let main = root.join("primary");
    let common = main.join(".git");
    let manifest = root.join("manifest");
    fs::create_dir(&source).unwrap();
    fs::create_dir_all(&common).unwrap();
    fs::write(&manifest, json!({"paths":[main]}).to_string()).unwrap();
    let plan = |cwd: &Path, steps: Value| {
        fs::write(cwd.join("git-plan"), steps.to_string()).unwrap();
        fs::write(cwd.join("git-trace"), "").unwrap();
    };
    let count = |cwd: &Path| {
        fs::read_to_string(cwd.join("git-trace"))
            .unwrap()
            .lines()
            .count()
    };
    let list = [
        "--no-replace-objects",
        "worktree",
        "list",
        "--porcelain",
        "-z",
    ];
    let lookup = [
        "--no-replace-objects",
        "rev-parse",
        "--path-format=absolute",
        "--git-common-dir",
    ];
    let step = |cwd: &Path, args: &[&str], output: String, error: &str| {
        json!({"call":{"cwd":cwd,"argv":args,"stdin":""},"stdout":output,
            "stderr":error,"exit":if error.is_empty() {0} else {23}})
    };
    let escape = root.join("outside");
    symlink("/", &escape).unwrap();
    let outside = escape.join("missing-worktree-root");
    for (tail, reason) in [
        (vec!["--root"], "missing value for --root"),
        (vec!["--root", "/"], "root must be /tmp or under it"),
        (
            vec!["--root", outside.to_str().unwrap()],
            "resolved root must be /tmp or under it",
        ),
        (
            vec!["--root", root.to_str().unwrap(), "--manifest", "."],
            "--manifest FILE required",
        ),
        (vec!["--min-age-min", "NaN"], "invalid minimum age"),
    ] {
        let mut args = vec!["clean-manifest", "--source", source.to_str().unwrap()];
        args.extend(tail);
        let result = chrono_worktree::run(&args.into_iter().map(String::from).collect::<Vec<_>>());
        assert_eq!(result.exit_code, 64);
        assert_eq!(result.stderr, format!("clean-manifest: {reason}\n"));
        assert!(result.stdout.is_empty());
        assert!(!source.join("git-trace").exists());
    }
    let rows = format!("worktree {}\0\0", main.display());
    for (first, second, expected, reads) in [
        ("no primary", "", "no primary", 0),
        ("", "no common", "no common", 1),
        ("", "", "main_worktree", 2),
    ] {
        plan(&source, json!([step(&source, &list, rows.clone(), first)]));
        plan(
            &main,
            json!([
                step(&main, &lookup, format!("{}\n", common.display()), second),
                step(&main, &list, rows.clone(), "")
            ]),
        );
        let out = chrono_worktree::run(
            &[
                "clean-manifest",
                "--source",
                source.to_str().unwrap(),
                "--manifest",
                manifest.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
            ]
            .map(String::from),
        );
        assert_eq!(out.exit_code, if reads == 2 { 0 } else { 74 }, "{out:?}");
        let receipt: Value = serde_json::from_str(&out.stdout).unwrap();
        assert_eq!(receipt["entries"][0]["reason"], expected);
        assert_eq!(receipt["removed"], json!([]));
        assert_eq!((count(&source), count(&main)), (1, reads));
        assert!(common.is_dir());
    }

    let config = json!({"runner":{"path":"selected"},"input":"two words"});
    let request = json!({"mode":"participation","config":config}).to_string();
    let reply = json!({"operation":"worktree.check","tool":"runner","argv":["check"]});
    let mut cmd = CommandSpec {
        program: "selected".into(),
        args: vec!["check".into()],
        env: [("HOME".into(), root.to_str().unwrap().into())].into(),
        timeout_seconds: 10,
        output_limit_bytes: 1024,
    };
    let invocation = |stdout: String, exit| {
        json!({
            "call":{"cwd":source,"argv":["check-invocation-v1"],"stdin":request},
            "stdout":stdout,"stderr":if exit == 0 {""} else {"runner refused\n"},"exit":exit
        })
    };
    plan(
        root,
        json!([
            invocation(reply.to_string(), 0),
            invocation("null".into(), 0),
            invocation("invalid".into(), 27),
            invocation(reply.to_string(), 0)
        ]),
    );
    let query = |cmd: &CommandSpec| policy::participation(&source, &config, cmd);
    let action = query(&cmd).unwrap().unwrap();
    assert_eq!(action.operation, "worktree.check");
    assert_eq!(action.argv, ["check"]);
    assert!(query(&cmd).unwrap().is_none());
    assert_eq!(
        query(&cmd).err().unwrap(),
        "check-invocation-v1 exited 27: runner refused"
    );
    cmd.output_limit_bytes = 16;
    let failure = query(&cmd).err().unwrap();
    assert!(failure.contains("stdout bound (16 B)"), "{failure}");
    assert_eq!(count(root), 4);
    // A valid participation reply authorizes the base command. It cannot
    // replace the caller's selection or the actual target directory.
    let config = json!({
        "runner":{"path":"chrono-harness"},
        "environment":{"inherit":[],"values":{"PATH":root,"HOME":root,"CHRONO_WORKTREE_CHECK":"stale"}},
        "protocol":{"timeout_seconds":10,"stdout_limit_bytes":1024}
    });
    let request = json!({"mode":"participation","config":config}).to_string();
    let prepare = |response: Value, exit| {
        plan(
            root,
            json!([{
                "call":{"cwd":source,"argv":["check-invocation-v1"],"stdin":request},
                "environment":{"HOME":root,"PATH":root,"CHRONO_WORKTREE_CHECK":"stale"},
                "stdout":response.to_string(),"stderr":if exit == 0 {""} else {"refused\n"},"exit":exit
            }]),
        );
    };
    for (collect, unit, expected) in [
        (false, Some("a b"), vec!["check", "--unit", "a b"]),
        (true, None, vec!["check", "--collect"]),
        (false, None, vec!["check"]),
    ] {
        prepare(reply.clone(), 0);
        let (request, scope) = policy::managed_request("check", None, None).unwrap();
        assert_eq!(scope, "validate.delta");
        assert_eq!(policy::managed_entry(&request, None, true), Ok(None));
        assert!(policy::managed_entry(&request, None, false).is_err());
        assert_eq!(policy::managed_entry(&request, Some(0), false), Ok(Some(0)));
        let actual = policy::managed_command(
            &request,
            || policy::canonical_command(&source, &config, collect, unit),
            |_| panic!("unexpected bootstrap"),
            |_| panic!("unexpected registered operation"),
        )
        .unwrap();
        assert_eq!(actual.args, expected);
        assert_eq!(Path::new(&actual.program), root.join("chrono-harness"));
        assert_eq!(
            actual.env["CHRONO_WORKTREE_CHECK"],
            source.to_str().unwrap()
        );
        assert_eq!(actual.env["PATH"], root.to_str().unwrap());
        assert_eq!(
            (actual.timeout_seconds, actual.output_limit_bytes),
            (10, 1024)
        );
        assert_eq!(count(root), 1);
    }
    let mismatch = "canonical participation must declare worktree.check with check argv";
    for (response, exit, reason) in [
        (
            Value::Null,
            0,
            "canonical check has not adopted worktree participation",
        ),
        (
            json!({"operation":"other","tool":"runner","argv":["check"]}),
            0,
            mismatch,
        ),
        (
            json!({"operation":"worktree.check","tool":"runner","argv":[]}),
            0,
            mismatch,
        ),
        (
            json!({"operation":"worktree.check","tool":"runner","argv":["build"]}),
            0,
            mismatch,
        ),
        (
            json!({"operation":"worktree.check","tool":"runner","argv":["check","--collect"]}),
            0,
            mismatch,
        ),
        (reply.clone(), 27, "check-invocation-v1 exited 27: refused"),
    ] {
        prepare(response, exit);
        assert_eq!(
            policy::canonical_command(&source, &config, false, None).unwrap_err(),
            reason
        );
        assert_eq!(count(root), 1);
    }
    prepare(reply, 0);
    let mut broken = config;
    broken["runner"]["path"] = Value::Null;
    assert_eq!(
        policy::canonical_command(&source, &broken, false, None).unwrap_err(),
        "canonical runner path"
    );
    broken["runner"]["path"] = json!("missing-runner");
    assert_eq!(
        policy::canonical_command(&source, &broken, false, None).unwrap_err(),
        "executable not found: missing-runner"
    );
    assert_eq!(count(root), 0);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reflog_preserves_each_unreachable_tip_and_stops_at_the_first_failure() {
    use policy::preserve_history;
    use std::cell::RefCell;

    for (fault, expected, calls) in [
        ("none", None, "VaVbQbVcQcRcVdQdRdVeQeRe"),
        ("validate", Some("invalid"), "VaVbQbVcQcRcVd"),
        ("query", Some("git"), "VaVbQbVcQcRcVdQd"),
        (
            "unknown",
            Some("could not verify reflog retention"),
            "VaVbQbVcQcRcVdQd",
        ),
        ("save", Some("write"), "VaVbQbVcQcRcVdQdRd"),
    ] {
        let log = RefCell::new(String::new());
        let out = preserve_history(
            Vec::new(),
            &["a", "b", "c", "d", "e"],
            "a",
            |oid| {
                log.borrow_mut().push_str(&format!("V{oid}"));
                if fault == "validate" && oid == "d" {
                    return Err("invalid".into());
                }
                Ok(())
            },
            |saved, oid, head| {
                assert_eq!(head, "a");
                log.borrow_mut().push_str(&format!("Q{oid}"));
                let code = match (fault, oid) {
                    ("query", "d") => return Err("git".into()),
                    ("unknown", "d") => 128,
                    (_, "b") => 0,
                    _ => 1,
                };
                Ok((saved, code))
            },
            |mut saved, oid| {
                log.borrow_mut().push_str(&format!("R{oid}"));
                if fault == "save" && oid == "d" {
                    assert_eq!(saved, ["c"]);
                    return Err("write".into());
                }
                saved.push(oid);
                Ok(saved)
            },
        );
        assert_eq!(
            out,
            expected.map_or_else(|| Ok(vec!["c", "d", "e"]), |e| Err(e.into()))
        );
        assert_eq!(log.into_inner(), calls);
    }
    let empty = preserve_history(
        7,
        &[],
        "h",
        |_| panic!(),
        |_, _, _| panic!(),
        |_, _| panic!(),
    );
    assert_eq!(empty, Ok(7));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reconstruction_source_checks_head_and_endpoints_before_ancestry() {
    use chrono_worktree::reconstruction_source;
    let drift = "reconstruction candidate differs from source HEAD";
    let invalid = "reconstruction endpoint is not a commit";
    for (fault, expected, trace) in [
        ("none", Ok(()), "HBCA"),
        ("drift", Err(drift), "H"),
        ("base", Err(invalid), "HB"),
        ("candidate", Err(invalid), "HBC"),
        ("read", Err("read"), "HBC"),
        ("command", Err("git"), "HBCA"),
        ("unrelated", Err("exit 1"), "HBCA"),
        ("fatal", Err("exit 128"), "HBCA"),
    ] {
        let mut events = String::new();
        let out = reconstruction_source(
            &mut events,
            "base",
            "candidate",
            |log, revision| {
                log.push(match revision {
                    None => 'H',
                    Some("base") => 'B',
                    Some("candidate") => 'C',
                    _ => panic!(),
                });
                if fault == "read" && revision == Some("candidate") {
                    return Err("read".into());
                }
                let value = if revision.unwrap_or("drift") == fault {
                    "other"
                } else {
                    revision.unwrap_or("candidate")
                };
                Ok((log, value.to_owned()))
            },
            |log, base, candidate| {
                assert_eq!((base, candidate), ("base", "candidate"));
                log.push('A');
                let exit = match fault {
                    "command" => return Err("git".into()),
                    "unrelated" => 1,
                    "fatal" => 128,
                    _ => 0,
                };
                Ok((log, exit))
            },
            |code| format!("exit {code}"),
        );
        assert_eq!(out.map(|_| ()), expected.map_err(str::to_owned));
        assert_eq!(events, trace);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reconstruction_requires_the_entire_delta_and_only_stages_carried_paths() {
    use chrono_worktree::{ReconstructionAction as Action, reconstruction_paths, staged_subset};
    use std::cell::RefCell;

    let choices = [
        ("a", &Action::Carry),
        ("b", &Action::Retire),
        ("c", &Action::Carry),
    ];
    assert_eq!(reconstruction_paths(&[], &[]), Ok(vec![]));
    assert_eq!(reconstruction_paths(&["b"], &choices[1..2]), Ok(vec![]));
    assert_eq!(reconstruction_paths(&["a", "c", "d"], &choices), Err(1));
    assert_eq!(reconstruction_paths(&["a", "b"], &choices), Err(2));
    assert_eq!(
        reconstruction_paths(&["a", "b", "c"], &choices[..2]),
        Err(2)
    );
    let kept = reconstruction_paths(&["a", "b", "c"], &choices).unwrap();
    assert_eq!(kept, ["a", "c"]);
    assert!(staged_subset(&[], |_| panic!()));
    assert!(staged_subset(&["c"], |p| kept.binary_search(&p).is_ok()));
    let seen = RefCell::new(Vec::new());
    assert!(!staged_subset(&["a", "b", "c"], |p| {
        seen.borrow_mut().push(p);
        kept.binary_search(&p).is_ok()
    }));
    assert_eq!(seen.into_inner(), ["a", "b"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reconstruction_unlock_requires_all_three_checks() {
    use chrono_worktree::{apply_reconstruction_patch, complete_reconstruction};
    let mut called = false;
    assert_eq!(
        apply_reconstruction_patch(
            0,
            || {
                called = true;
                Ok(1)
            },
            |n| n
        ),
        Ok(())
    );
    assert!(!called);
    assert_eq!(apply_reconstruction_patch(1, || Ok(9), |n| n), Err(9));
    assert_eq!(apply_reconstruction_patch(1, || Err(7), |_| 8), Err(7));
    for (subset, same, clean, expected, trace) in [
        (false, Ok(true), Ok(()), Err("extra"), ""),
        (true, Err("read"), Ok(()), Err("read"), "H"),
        (true, Ok(false), Ok(()), Err("drift"), "H"),
        (true, Ok(true), Err("dirty"), Err("dirty"), "HC"),
        (true, Ok(true), Ok(()), Ok(()), "HCU"),
    ] {
        let mut log = String::new();
        let out = complete_reconstruction(
            &mut log,
            subset,
            "extra",
            "drift",
            |s| {
                s.push('H');
                Ok((s, same?))
            },
            |s| {
                s.push('C');
                clean?;
                Ok(s)
            },
            |s| {
                s.push('U');
                Ok(())
            },
        );
        assert_eq!(out, expected);
        assert_eq!(log, trace);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn dispatch_preserves_command_specific_slices_and_lease_failures() {
    use chrono_worktree::{Entry, Special, command_entry, machine_lease, special_entry};
    let words = |s: &str| s.split_whitespace().map(str::to_owned).collect::<Vec<_>>();
    for (command, entry, offset) in [
        ("acquire-maintenance-lease", Entry::Acquire, 1),
        ("with-initialization-lease", Entry::Initialize, 1),
        ("require-common-dir", Entry::Common, 1),
        ("allocate-contributor", Entry::Contributor, 1),
        ("resume-registered", Entry::Prepared, 0),
        ("create-prepared", Entry::Prepared, 0),
        ("resume-prepared", Entry::Prepared, 0),
        ("check-disk", Entry::Disk, 1),
        ("allocation-admission", Entry::Admission, 1),
        ("agent-pending", Entry::Pending, 1),
        ("host-maintenance-notify", Entry::Notify, 1),
        ("host-maintenance-status", Entry::Status, 1),
        ("host-maintenance-install", Entry::Install, 1),
        ("host-maintenance-uninstall", Entry::Uninstall, 1),
        ("adopted-owner-v1", Entry::Adopt, 0),
        ("check-inputs", Entry::Inputs, 0),
        ("clean-manifest", Entry::Manifest, 1),
        ("clean-lanes", Entry::Lanes, 1),
        ("--version", Entry::Report, 0),
        ("--help", Entry::Report, 0),
        ("--help=zh-CN", Entry::Report, 0),
    ] {
        let args = words(&format!("{command} --host-root x"));
        assert_eq!(command_entry(&args), (entry, &args[offset..]));
    }
    assert_eq!(command_entry(&[]), (Entry::Report, &[][..]));
    for (input, route, rest) in [
        ("", Special::Report, ""),
        (
            "remove-named x --summary",
            Special::Receipt,
            "remove-named x",
        ),
        (
            "preview-expired --summary",
            Special::Receipt,
            "preview-expired",
        ),
        ("sweep-expired --summary", Special::Receipt, "sweep-expired"),
        (
            "checkpoint --host-root x --message-file m --summary",
            Special::Publication,
            "checkpoint --host-root x --message-file m",
        ),
        (
            "publish x --summary",
            Special::Report,
            "publish x --summary",
        ),
        (
            "host-maintenance --host-root h --legacy",
            Special::Legacy,
            "h",
        ),
        (
            "host-maintenance --summary",
            Special::Round,
            "host-maintenance",
        ),
        (
            "host-maintenance x --legacy",
            Special::Report,
            "host-maintenance x --legacy",
        ),
    ] {
        assert_eq!(
            special_entry(&words(input)),
            (route, words(rest).as_slice())
        );
    }
    let busy = || Err::<(), _>("busy");
    assert_eq!(
        machine_lease(&words("clean-lanes --force"), busy),
        Err("busy")
    );
    assert_eq!(
        machine_lease(&words("clean-lanes --force x"), busy),
        Ok(None)
    );
    assert_eq!(
        machine_lease(&words("remove-exact"), || Ok::<_, ()>(7)),
        Ok(Some(7))
    );
    assert_eq!(machine_lease(&[], busy), Ok(None));
    for (command, text) in [
        ("--help", "Lifecycle commands default to"),
        ("--help=zh-CN", "生命周期命令默认使用"),
    ] {
        let result = chrono_worktree::run(&words(command));
        assert_eq!(result.exit_code, 0);
        assert!(result.stdout.contains(text));
    }
    assert!(
        chrono_worktree::run(&words("--version"))
            .stdout
            .starts_with("chrono-worktree ")
    );
    assert_eq!(chrono_worktree::run(&words("--version extra")).exit_code, 2);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn plan_admission_preserves_order_and_stops_before_later_insertions() {
    use chrono_worktree::{
        ReconstructionAction::{Carry, Retire},
        plan_choices,
    };
    use std::cell::RefCell;
    let rows = [
        ("a", &Carry, None),
        ("b", &Retire, Some("reason")),
        ("c", &Carry, None),
    ];
    let invalid = "duplicate reconstruction path or retirement without a reason";
    for (failure, expected, trace) in [
        ("ok", Ok(vec!["a", "b", "c"]), "aAbBcC"),
        ("path", Err("unsafe"), "aAb"),
        ("duplicate", Err(invalid), "aAbB"),
    ] {
        let events = RefCell::new(String::new());
        let result = plan_choices(
            Vec::new(),
            &rows,
            |path| {
                events.borrow_mut().push_str(path);
                if path == "b" && failure == "path" {
                    return Err("unsafe".into());
                }
                Ok(())
            },
            |mut accepted, path, action| {
                assert_eq!(matches!(action, Retire), path == "b");
                events.borrow_mut().push_str(&path.to_uppercase());
                accepted.push(path);
                (accepted, path != "b" || failure != "duplicate")
            },
        );
        assert_eq!(result, expected.map_err(str::to_owned));
        assert_eq!(events.into_inner(), trace);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reconstruction_rejects_bad_inputs_before_creation() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let policy = ".chrono-harness/worktree.json";
    let plan = ".chrono-harness/state/plan.json";
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    let args = [
        "reconstruct",
        "--host-root",
        root.to_str().unwrap(),
        "--config",
        policy,
        "--kind",
        "integration",
        "--name",
        "test",
        "--path",
        "destination",
        "--plan",
        plan,
    ]
    .map(str::to_owned);
    let reject = |args: &[String], expected: &str| {
        let out = chrono_worktree::run(args);
        assert_eq!(out.exit_code, 2);
        assert!(out.stderr.contains(expected), "{}", out.stderr);
        assert!(!root.join("destination").exists());
        assert!(!root.join(".chrono-harness/state/worktrees").exists());
    };
    let mut outside = args.clone();
    outside[4] = ".chrono-harness-other/file".into();
    reject(&outside, "configuration must be under");
    outside[4] = "../not-a-policy".into();
    reject(&outside, "invalid relative path");
    outside[4] = ".chrono-harness/absent.json".into();
    let read_error = fs::read(root.join(&outside[4])).unwrap_err().to_string();
    reject(&outside, &read_error);
    let link = root.join(".chrono-harness/link");
    symlink(root, &link).unwrap();
    for name in [".chrono-harness/link", ".chrono-harness/link/missing"] {
        outside[4] = name.into();
        reject(&outside, "symlink path is not allowed");
    }
    let mut duplicate = args.clone();
    duplicate[11] = "--name".into();
    reject(&duplicate, "E_WORKTREE_ARGUMENT");
    let mut config = json!({"schema":"chrono-worktree-config/v1","host_config":".chrono-harness/config.json",
        "remote":"origin","git":{"program":"git","expected_version":null,"sha256":null},
        "environment":{"inherit":[],"values":{}},"timeout_seconds":10,"output_limit_bytes":1024,
        "report_directory":".chrono-harness/state/worktrees/","check_inputs":null});
    let parse = |value| serde_json::from_value::<chrono_worktree::Config>(value).unwrap();
    assert!(parse(config.clone()).sync_default_branch);
    config["sync_default_branch"] = json!(false);
    assert!(!parse(config.clone()).sync_default_branch);
    let save = |value: &serde_json::Value| fs::write(root.join(policy), value.to_string()).unwrap();
    save(&config);
    reject(&args, "v1 does not accept");
    config.as_object_mut().unwrap().remove("check_inputs");
    config["schema"] = json!("chrono-worktree-config/v2");
    save(&config);
    reject(&args, "v2 requires");
    config["schema"] = json!("chrono-worktree-config/v3");
    for (field, error) in [
        ("expected_version", "remove git.expected_version"),
        ("sha256", "remove git.sha256"),
    ] {
        config["git"][field] = json!("not allowed");
        save(&config);
        reject(&args, error);
        config["git"][field] = json!(null);
    }
    for limit in [0, 67108865] {
        config["immutable_input_limits"] = json!({"source":limit});
        save(&config);
        reject(&args, "immutable input limit");
    }
    config["immutable_input_limits"] = json!({"source":67108864});
    save(&config);
    outside = args.clone();
    outside[12] = ".chrono-harness/stateful/plan.json".into();
    reject(&outside, "plan must be under");
    let manifest = ".chrono-harness/state/collection.json";
    let input = ".chrono-harness/state/inputs/one.json";
    for full in [false, true] {
        let mut check = json!({"collection_manifest":manifest});
        if full {
            check["origin_path"] = json!(".chrono-harness/state/origin.json");
            check["context_path"] = json!(".chrono-harness/state/context.json");
            check["roles"] = json!({"feature":"integration"});
        }
        let mut host = config.clone();
        host["check_inputs"] = check;
        let decoded = parse(host.clone()).check_inputs.unwrap();
        assert_eq!(decoded.collection_manifest(), manifest);
        assert_eq!(decoded.optional_input_file(), None);
        let wire = serde_json::to_value(&decoded).unwrap();
        assert_eq!(
            wire.get("observation_age_program").and_then(|v| v.as_str()),
            full.then_some("chrono-judge-workflow")
        );
        assert!(wire.get("optional_input_file").is_none());
        if full {
            host["check_inputs"]["observation_age_program"] = json!("explicit");
        }
        host["check_inputs"]["optional_input_file"] = json!(input);
        let decoded = parse(host.clone()).check_inputs.unwrap();
        assert_eq!(decoded.optional_input_file(), Some(input));
        assert_eq!(
            serde_json::to_value(&decoded).unwrap(),
            host["check_inputs"]
        );
        save(&host);
        reject(&outside, "plan must be under");
        if full {
            // Use an invalid plan to stop before any external command even if
            // configuration admission accidentally lets a bad binding through.
            let origin = ".chrono-harness/state/origin.json";
            for (changes, expected) in [
                (
                    json!({"context_path":"elsewhere/context.json"}),
                    "check artifact must be in .chrono-harness/state/",
                ),
                (
                    json!({"inputs_program":"","origin_path":"elsewhere/origin.json"}),
                    "full input capture requires a nonempty program",
                ),
                (
                    json!({"context_path":origin}),
                    "invalid local check origin/context/role binding",
                ),
                (
                    json!({"origin_path":"../origin.json","context_path":"../context.json"}),
                    "invalid relative path: \"../origin.json\"",
                ),
            ] {
                let mut invalid = host.clone();
                for (field, value) in changes.as_object().unwrap() {
                    invalid["check_inputs"][field] = value.clone();
                }
                save(&invalid);
                let out = chrono_worktree::run(&outside);
                assert_eq!(out.exit_code, 2);
                assert_eq!(out.stderr, format!("E_WORKTREE: {expected}\n"));
                assert!(!root.join("destination").exists());
                assert!(!root.join(".chrono-harness/state/worktrees").exists());
            }
            for (field, value, diagnostic) in [
                ("inputs_program", json!(""), "nonempty program"),
                ("inputs_program", json!("a\0b"), "nonempty program"),
                ("origin_path", json!(manifest), "origin/context/role"),
                ("context_path", json!(manifest), "origin/context/role"),
                ("roles", json!({}), "origin/context/role"),
                (
                    "roles",
                    json!({"feature":"delivery","other":"integration"}),
                    "origin/context/role",
                ),
                (
                    "roles",
                    json!({"integration":"other"}),
                    "origin/context/role",
                ),
            ] {
                let mut invalid = host.clone();
                invalid["check_inputs"][field] = value;
                save(&invalid);
                reject(&outside, diagnostic);
            }
        }
        host["check_inputs"]["optional_input_file"] = json!(".chrono-harness/state/one.json");
        host["check_inputs"]["collection_manifest"] = json!("other/manifest");
        save(&host);
        reject(&outside, "check artifact must be in");
        host["check_inputs"]["collection_manifest"] = json!(manifest);
        save(&host);
        reject(&outside, "single-file input must name a file");
    }
    save(&config);
    for changes in [
        json!([{"path":"source","action":"retire","reason":"  "}]),
        json!([{"path":"source","action":"carry"},{"path":"source","action":"carry"}]),
    ] {
        let bytes = json!({"schema":"chrono-worktree-reconstruction/v1","base":"a".repeat(40),
            "candidate":"b".repeat(40),"changes":changes})
        .to_string();
        fs::write(root.join(plan), &bytes).unwrap();
        reject(
            &args,
            "duplicate reconstruction path or retirement without a reason",
        );
        assert_eq!(fs::read_to_string(root.join(plan)).unwrap(), bytes);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn initialization_resolves_aliases_even_after_a_checkout_disappears() {
    use std::path::Path;
    assert_eq!(
        policy::physical_path(Path::new(".")).unwrap(),
        std::env::current_dir().unwrap().canonicalize().unwrap()
    );
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let checkout = root.join("checkout");
    let alias = root.join("alias");
    fs::create_dir(&checkout).unwrap();
    symlink("checkout", &alias).unwrap();
    assert_eq!(policy::physical_path(&alias).unwrap(), checkout);
    fs::remove_dir(&checkout).unwrap();
    assert_eq!(policy::physical_path(&alias).unwrap(), checkout);
    assert_eq!(
        policy::physical_path(&alias.join("leaf")).unwrap(),
        checkout.join("leaf")
    );
    let nested = root.join("nested");
    fs::create_dir(&nested).unwrap();
    symlink("./../absent/../planned", nested.join("relative")).unwrap();
    symlink(root.join("missing"), nested.join("absolute")).unwrap();
    for (name, expected) in [("relative", "planned"), ("absolute", "missing")] {
        assert_eq!(
            policy::physical_path(&nested.join(name).join("next/../leaf")).unwrap(),
            root.join(expected).join("leaf")
        );
    }
    fs::write(root.join("plain"), b"original").unwrap();
    assert_eq!(
        policy::physical_path(&root.join("plain/missing")).unwrap(),
        root.join("plain/missing")
    );
    symlink("cycle", root.join("cycle")).unwrap();
    let cycle = root.join("cycle");
    // A later parent must not hide the first non-missing error.
    assert_eq!(
        policy::physical_path(&cycle.join("../planned"))
            .unwrap_err()
            .raw_os_error(),
        cycle.canonicalize().unwrap_err().raw_os_error()
    );
    assert_eq!(
        policy::physical_path(&cycle).unwrap_err().raw_os_error(),
        cycle.canonicalize().unwrap_err().raw_os_error()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn document_stream_retries_interrupts_and_stops_at_the_first_error() {
    use std::io::{self, Read, Write};

    struct Source<'a> {
        rest: &'a [u8],
        calls: usize,
        fail: bool,
    }
    impl Read for Source<'_> {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            self.calls += 1;
            if self.calls == 2 {
                return Err(io::ErrorKind::Interrupted.into());
            }
            if self.rest.is_empty() && self.fail {
                return Err(io::Error::other("read failure"));
            }
            self.rest.read(buf)
        }
    }

    struct Destination(Vec<u8>, Option<usize>);
    impl Write for Destination {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            if self.1 == Some(self.0.len()) {
                return Err(io::Error::other("write failure"));
            }
            let n = buf.len().min(13);
            self.0.extend_from_slice(&buf[..n]);
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            panic!("copy does not flush the caller's sink")
        }
    }

    let bytes: Vec<_> = (0..65539).map(|n| n as u8).collect();
    let source = |fail| Source {
        rest: &bytes,
        calls: 0,
        fail,
    };
    let mut output = Destination(Vec::new(), None);
    assert_eq!(
        policy::copy_hashed(source(false), &mut output),
        Ok((hex::encode(Sha256::digest(&bytes)), 65539))
    );
    assert_eq!(output.0, bytes);
    assert_eq!(
        policy::copy_hashed(&[][..], io::sink()),
        Ok((hex::encode(Sha256::digest([])), 0))
    );
    let mut partial = Vec::new();
    assert_eq!(
        policy::copy_hashed(source(true), &mut partial),
        Err("read failure".into())
    );
    assert_eq!(partial, bytes);
    let mut input = source(true);
    let mut failed = Destination(Vec::new(), Some(13));
    assert_eq!(
        policy::copy_hashed(&mut input, &mut failed),
        Err("write failure".into())
    );
    assert_eq!(failed.0, bytes[..13]);
    assert_eq!(input.calls, 1);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn document_keys_and_canonical_bytes_bind_one_complete_value() {
    use serde_json::Value;
    let value = policy::decode::<Value>(br#"{"z":0,"a":[true]}  "#).unwrap();
    assert_eq!(
        policy::digest(&value).unwrap(),
        hex::encode(Sha256::digest(br#"{"a":[true],"z":0}"#))
    );
    assert!(
        policy::decode::<Value>(br#"{"x":{"a":0,"a":1}}"#)
            .unwrap_err()
            .starts_with("duplicate JSON member a at line 1")
    );
    assert!(
        policy::decode::<Value>(b"[]{}")
            .unwrap_err()
            .contains("trailing")
    );
    assert!(
        policy::decode::<u64>(b"false")
            .unwrap_err()
            .contains("invalid type")
    );
    assert!(policy::decode::<Value>(b"{").unwrap_err().contains("EOF"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn registration_reads_the_held_directory_and_refuses_replacement_evidence() {
    use chrono_worktree::verified_attention::agent_pending::{read_at, stamp};
    use std::os::unix::fs::MetadataExt;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let admin = root.join("admin");
    fs::create_dir(&admin).unwrap();
    let dir = fs::File::open(&admin).unwrap();
    let metadata = dir.metadata().unwrap();
    let old = stamp(&metadata);
    assert_eq!(old, [metadata.dev(), metadata.ino()]);
    let read = || read_at(&dir, "record");
    assert_eq!(read().unwrap(), None);
    fs::write(admin.join("record"), "original").unwrap();
    let retained = root.join("retained");
    fs::rename(&admin, &retained).unwrap();
    fs::create_dir(&admin).unwrap();
    fs::write(admin.join("record"), "new").unwrap();
    assert_ne!(old, stamp(&admin.metadata().unwrap()));
    assert_eq!(read().unwrap().as_deref(), Some("original"));
    let record = retained.join("record");
    fs::write(&record, vec![b'a'; 16384]).unwrap();
    assert_eq!(read().unwrap().unwrap().len(), 16384);
    fs::write(&record, vec![b'a'; 16385]).unwrap();
    assert_eq!(read().unwrap_err().to_string(), "agent_state_too_large");
    fs::remove_file(&record).unwrap();
    symlink(admin.join("record"), &record).unwrap();
    assert!(read().is_err());
    assert_eq!(fs::read(admin.join("record")).unwrap(), b"new");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn opened_input_must_match_the_observed_file_before_streaming() {
    let bind = |regular, opened| {
        policy::bound_file(
            regular,
            2,
            3,
            || {
                assert!(regular);
                opened
            },
            || "not regular".into(),
            || "identity changed".into(),
        )
    };
    assert_eq!(bind(false, Ok((1, true, 2, 3))), Err("not regular".into()));
    assert_eq!(bind(true, Err("open".into())), Err("open".into()));
    for (regular, device, inode) in [(false, 2, 3), (true, 1, 3), (true, 2, 4)] {
        assert_eq!(
            bind(true, Ok((1, regular, device, inode))),
            Err("identity changed".into())
        );
    }
    assert_eq!(bind(true, Ok((1, true, 2, 3))), Ok(1));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("boundary");
    assert!(
        policy::file_identity(&file)
            .unwrap_err()
            .contains("boundary")
    );
    let bytes = vec![0xc3; 65537];
    fs::write(&file, &bytes).unwrap();
    assert_eq!(
        policy::file_identity(&file),
        Ok((hex::encode(Sha256::digest(&bytes)), 65537))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rebind_snapshot_keeps_raw_link_targets_and_skips_only_root_gitfile() {
    use serde_json::json;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let nested = root.join("a");
    fs::create_dir(&nested).unwrap();
    fs::write(root.join(".git"), b"ignore").unwrap();
    fs::write(nested.join(".git"), b"a\0b").unwrap();
    symlink("a/.git", root.join("b")).unwrap();
    let hash = hex::encode(Sha256::digest(b"a\0b"));
    assert_eq!(
        policy::file_identity(&root.join("b")),
        Ok((hash.clone(), 3))
    );
    assert!(
        policy::file_identity(root)
            .unwrap_err()
            .starts_with("not a regular input file")
    );
    let snapshot = policy::snapshot(root, true).unwrap();
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    assert_eq!(policy::rebind_text(root).unwrap(), root.to_str().unwrap());
    let raw = root.join(OsStr::from_bytes(b"\xff"));
    assert_eq!(
        policy::rebind_text(&raw).unwrap_err(),
        "rebind path is not UTF-8"
    );
    let rows = snapshot["entries"].as_array().unwrap();
    assert_eq!(rows.len(), 4);
    assert_eq!(rows[0]["path_bytes"], json!([]));
    assert_eq!(rows[1]["kind"], "directory");
    assert_eq!(rows[2]["path_bytes"], json!(b"a/.git"));
    assert_eq!(rows[2]["sha256"], hash);
    assert_eq!(rows[2]["size"], 3);
    assert_eq!(rows[3]["kind"], "symlink");
    assert_eq!(rows[3]["target_bytes"], json!(b"a/.git"));
    assert_eq!(snapshot["sha256"], policy::digest(rows).unwrap());
    assert_eq!(
        policy::snapshot(root, false).unwrap()["entries"][1]["path_bytes"],
        json!(b".git")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn worker_receipt_checks_all_digest_bytes_before_using_the_installation() {
    use serde_json::json;
    use std::{env, path::Path, process::Command};
    let Some(dir) = env::var_os("WORKTREE_RECEIPT_ROOT") else {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        fs::copy(
            env!("CARGO_BIN_EXE_mock-publication-git"),
            root.join("chrono-distribution"),
        )
        .unwrap();
        let child = Command::new(env::current_exe().unwrap())
            .args([
                "--exact",
                "worker_receipt_checks_all_digest_bytes_before_using_the_installation",
                "--nocapture",
            ])
            .env_clear()
            .env("PATH", &root)
            .env("WORKTREE_RECEIPT_ROOT", &root)
            .output()
            .unwrap();
        assert!(
            child.status.success() && String::from_utf8_lossy(&child.stdout).contains("1 passed;"),
            "{child:?}"
        );
        return;
    };
    let root = Path::new(&dir);
    let runtime = root.join("runtime");
    fs::create_dir(&runtime).unwrap();
    let worker = runtime.join("worker");
    let valid = "0af1".repeat(16);
    let hashes = [
        valid.clone(),
        "0".repeat(63),
        "0".repeat(65),
        format!("{}A", "0".repeat(63)),
        format!("{}g", "a".repeat(63)),
        "é".repeat(32),
    ];
    let plan = hashes
        .iter()
        .map(|digest| {
            let reply = json!({"installed":true,"program":"chrono-worktree","sha256":digest,
            "path":worker,"size":123});
            json!({"call":{"cwd":root,"argv":["install-http","--host-root",root,
            "--pin","mise.toml","--repository","chrono-harness/chrono-harness-worktree",
            "--program","chrono-worktree","--reserved","tools"],"stdin":""},
            "environment":{"MISE_CEILING_PATHS":runtime,"MISE_TRUSTED_CONFIG_PATHS":root},
            "stdout":reply.to_string(),"exit":0})
        })
        .collect::<Vec<_>>();
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    for (i, digest) in hashes.iter().enumerate() {
        let result = policy::enroll::released_worker(root, &runtime, b"[tools]\n");
        if i == 0 {
            assert_eq!(result, Ok((worker.clone(), (valid.clone(), 123))));
        } else {
            assert_eq!(result, Err("invalid worker digest".into()), "{digest}");
        }
    }
    assert_eq!(fs::read(root.join("mise.toml")).unwrap(), b"[tools]\n");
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
fn worker_identity_and_source_lock_precede_publication() {
    use policy::enroll::*;
    let tool = Some("chrono-worktree");
    assert_eq!(
        release_fields(false, tool, None, false, None, None),
        Err("no release for this worker platform".into())
    );
    assert_eq!(
        release_fields(true, tool, Some("bad"), false, None, None),
        Err("invalid worker digest".into())
    );
    assert_eq!(
        release_fields(true, tool, Some("hash"), true, Some("file"), Some(7)),
        Ok(("file", ("hash", 7)))
    );
    assert!(source_pin(Some("oid"), true, tool, tool, Some("false")).is_err());
    assert!(source_pin(Some("oid"), false, tool, tool, Some("true")).is_err());
    assert_eq!(
        source_pin(Some("oid"), true, tool, tool, Some("true")),
        Ok("oid")
    );
    assert_eq!(worker_input(true, || Ok(5), || panic!()), Ok((5, None)));
    assert_eq!(
        worker_input(false, || panic!(), || Ok((7, ("hash".into(), 3)))),
        Ok((7, Some(("hash".into(), 3))))
    );
    assert!(checked_worker::<(), _>(false, None, || panic!()).is_err());
    for (digest, size) in [("different", 3), ("hash", 2)] {
        assert!(
            checked_worker(true, Some(("hash".into(), 3)), || Ok((
                1,
                digest.into(),
                size
            )))
            .is_err()
        );
    }
    assert_eq!(
        checked_worker(true, None, || Ok((1, "hash".into(), 3))),
        Ok((1, "hash".into()))
    );
    assert_eq!(
        persist_unit::<(), _, _>(|| Err("write".into()), |_| panic!()),
        Err("write".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn service_manager_keeps_the_actual_exit_and_original_diagnostic() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::write(root.join("owner"), b"fixture").unwrap();
    let program = env!("CARGO_BIN_EXE_mock-worktree-child");
    let call = |code| policy::manager_call(root, program, &["manager", "unload", code]);
    assert_eq!(call("0"), Ok((0, "manager diagnostic\n".into())));
    assert_eq!(call("37"), Ok((37, "manager diagnostic\n".into())));
    let stop = |code| policy::stop_manager(root, program, &["manager", "unload", code]);
    assert_eq!(stop("0"), Ok(()));
    assert_eq!(
        stop("37").unwrap_err(),
        format!("{program} exited 37: manager diagnostic")
    );
    let absent = root.join("missing").to_str().unwrap().to_string();
    assert!(policy::manager_call(root, &absent, &[]).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn service_options_bind_registration_scope_and_unit_arguments() {
    use policy::enroll::*;
    assert_eq!(
        service_config("launchd", || Ok(1), || panic!()),
        Ok(vec![1])
    );
    assert_eq!(
        service_config("systemd", || panic!(), || vec![2, 3]),
        Ok(vec![2, 3])
    );
    assert_eq!(
        service_labels(false, "launchd"),
        ("chrono-worktree", "user-login")
    );
    assert_eq!(service_labels(true, "systemd"), ("legacy", "user-session"));
    assert_eq!(unit_suffix(true, None, |_, _| panic!()), " --legacy");
    assert_eq!(
        unit_suffix(false, Some(("plan", "digest")), |s, d| format!("{s} {d}")),
        "plan digest"
    );
    let args = ["root", "--scope", "plan", "--legacy"].map(str::to_owned);
    let (rest, legacy) = legacy_args(&args);
    let (rest, scope) = scope_args(rest);
    assert!(legacy);
    assert_eq!(rest, &args[..1]);
    assert_eq!(scope, Some("plan"));
    assert!(install_scope(true, true, scope, |_| panic!()).is_err());
    assert!(install_scope(false, false, scope, |_| panic!()).is_err());
    assert_eq!(
        install_scope(true, false, scope, |p| Ok(format!("{p}-digest"))),
        Ok(Some(("plan", "plan-digest".into())))
    );
    assert!(prior_binding(true, true, false, true).is_err());
    assert!(prior_binding(false, false, true, false).is_err());
    assert_eq!(service_search(false, true, ":"), Ok(None));
    assert!(service_search(true, true, "bad:name").is_err());
    assert_eq!(
        worker_args(
            "worker",
            worker_operation(true),
            "root",
            false,
            Some(("plan", "sha"))
        ),
        [
            "worker",
            "maintain",
            "--host-root",
            "root",
            "--scope",
            "plan",
            "--scope-sha256",
            "sha"
        ]
    );
    for (c, plain, quoted) in [
        ('x', None, None),
        ('\\', Some('\\'), Some('\\')),
        ('%', Some('%'), Some('%')),
        ('$', None, Some('$')),
        ('"', None, Some('\\')),
    ] {
        assert_eq!(unit_character(c, false), (plain, c));
        assert_eq!(unit_character(c, true), (quoted, c));
    }
    assert_eq!(
        service_path(Some("line\n"), true, || "control".into()),
        Err("control".into())
    );
    assert_eq!(service_path(Some("path"), false, || panic!()), Ok("path"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unit_install_stops_on_first_failure_and_reports_activation_attempts() {
    use policy::enroll::*;
    let trace = std::cell::RefCell::new(Vec::new());
    let observed = read_units(&[1, 2, 3], |n| {
        trace.borrow_mut().push(*n);
        if *n == 2 {
            Err("read".into())
        } else {
            Ok(None)
        }
    });
    assert_eq!(observed, Err((1, "read".into())));
    assert_eq!(*trace.borrow(), [1, 2]);
    assert!(occupied_units(&[], &[vec![1]]).is_err());
    assert_eq!(
        occupied_units(&[None, Some(vec![1])], &[vec![0], vec![1]]),
        Ok(false)
    );
    assert_eq!(occupied_units(&[Some(vec![2])], &[vec![1]]), Ok(true));
    assert!(service_refresh(false, true, true, true, || panic!()).is_err());
    for fail in 0..=6 {
        let calls = std::cell::RefCell::new(Vec::new());
        let step = |i| {
            calls.borrow_mut().push(i);
            if fail == i {
                Err(format!("step {i}"))
            } else {
                Ok(())
            }
        };
        let written = write_units(3, step);
        let outcome = update_units(written, || step(3), || step(4), || step(5));
        let expected = if fail == 6 {
            Ok(())
        } else {
            Err((format!("step {fail}"), fail >= 3))
        };
        assert_eq!(outcome, expected);
        assert_eq!(*calls.borrow(), (0..=fail.min(5)).collect::<Vec<_>>());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rollback_preserves_every_error_and_reactivates_only_the_previous_service() {
    use policy::enroll::*;
    let errors = rollback_start("initial".into(), true, || {
        rollback_stop("launchd", || Err("stop".into()), || panic!())
    });
    let restored = restore_units(errors, 3, |i| {
        let bytes = [Some(1), None, Some(3)][i];
        restore_unit(
            bytes,
            |x| Err(format!("write {x}")),
            || Err("remove".into()),
        )
    });
    let all = rollback_finish(restored, true, true, || Err("activate".into()), || panic!());
    assert_eq!(
        all,
        [
            "initial", "stop", "write 1", "remove", "write 3", "activate"
        ]
    );
    let errors = rollback_start("failed".into(), false, || panic!());
    assert_eq!(
        rollback_finish(errors, false, true, || panic!(), || Err("reload".into())),
        ["failed", "reload"]
    );
    assert_eq!(
        completed_install(
            Err(("write".into(), false)),
            false,
            |e, a| {
                assert!(!a);
                e
            },
            || panic!()
        ),
        Err("write".into())
    );
    assert_eq!(
        completed_install(Ok(()), true, |_, _| panic!(), || panic!()),
        Ok(None)
    );
    assert_eq!(
        completed_install(Ok(()), false, |_, _| panic!(), || Err("notify".into())),
        Err("notify".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn queue_ownership_and_exclusive_creation_preserve_the_original_result() {
    use policy::{allocation_queue, host_argument, request_id, submit_request};
    assert_eq!(
        host_argument(&["--host-root".into(), "path".into()]),
        Ok("path")
    );
    assert!(host_argument(&["--bad".into(), "path".into()]).is_err());
    assert!(allocation_queue::<_, (), _>(true, Some(1), |_| panic!()).is_err());
    assert!(allocation_queue::<(), (), _>(false, None, |_| panic!()).is_err());
    assert_eq!(allocation_queue(false, Some(7), Ok), Ok(7));
    let id = request_id([255; 16]);
    let mut expected = [255; 16];
    expected[6] = 0x4f;
    expected[8] = 0xbf;
    assert_eq!(id, expected);
    assert_eq!(
        submit_request(id, true, |actual| {
            assert_eq!(actual, id);
            Err("occupied".into())
        }),
        Err("occupied".into())
    );
    assert_eq!(submit_request(id, false, |_| Ok(())), Ok(false));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn host_service_arguments_and_trigger_sets_follow_the_committed_owner() {
    use policy::{service_arguments, service_platform, service_state, systemd_units, trigger_args};
    let valid = |prefix: &[u8]| service_arguments("--host-root", "--label-prefix", prefix);
    assert!(valid(b"9a.A_-") && valid(&[b'x'; 120]));
    for bad in [
        b"".as_slice(),
        b".a",
        b"-a",
        b"_a",
        b"x/",
        b"x\xff",
        &[b'a'; 121],
    ] {
        assert!(!valid(bad));
    }
    assert!(!service_arguments("--other", "--label-prefix", b"x"));
    assert!(!service_arguments("--host-root", "--other", b"x"));
    assert_eq!(
        service_platform(false, true, false),
        Err("user home is missing".into())
    );
    assert!(service_platform(true, false, false).is_err());
    assert_eq!(service_platform(true, true, false), Ok("launchd"));
    assert_eq!(service_platform(true, false, true), Ok("systemd"));
    assert_eq!(
        service_state(true, || Ok("timer"), || panic!()),
        Ok("timer")
    );
    assert_eq!(
        service_state(false, || panic!(), || Ok("queue")),
        Ok("queue")
    );
    assert_eq!(systemd_units(true), ["service", "timer"]);
    assert_eq!(systemd_units(false), ["service", "path", "timer"]);
    for op in ["enable", "disable"] {
        assert_eq!(
            trigger_args(true, op, "x.path", "x.timer"),
            ["--user", op, "--now", "x.timer"]
        );
        assert_eq!(
            trigger_args(false, op, "x.path", "x.timer"),
            ["--user", op, "--now", "x.path", "x.timer"]
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn manager_retry_requires_a_failed_lookup_for_the_same_absent_label() {
    use policy::{bootout_result, manage_service, service_process};
    assert_eq!(
        bootout_result(0, String::new(), || panic!(), |_, _| panic!()),
        Ok(())
    );
    for (printed, missing) in [(0, true), (0, false), (1, false), (1, true)] {
        let result = bootout_result(
            5,
            "cause".into(),
            || Ok((printed, missing)),
            |code, reason| format!("{code} {reason}"),
        );
        assert_eq!(
            result,
            if printed == 1 && missing {
                Ok(())
            } else {
                Err("5 cause".into())
            }
        );
    }
    assert_eq!(
        bootout_result(5, "cause".into(), || Err("lookup".into()), |_, _| panic!()),
        Err("lookup".into())
    );
    assert_eq!(service_process(0, 17, |_| panic!()), Ok(17));
    assert_eq!(
        service_process(1, 17, |code| code.to_string()),
        Err("1".into())
    );
    assert_eq!(
        manage_service("launchd", || Ok(()), || panic!(), || panic!()),
        Ok(())
    );
    assert_eq!(
        manage_service(
            "systemd",
            || panic!(),
            || Err("disable".into()),
            || panic!()
        ),
        Err("disable".into())
    );
    let ready = std::cell::Cell::new(false);
    assert_eq!(
        manage_service(
            "systemd",
            || panic!(),
            || {
                ready.set(true);
                Ok(())
            },
            || {
                assert!(ready.get());
                Err("stop".into())
            }
        ),
        Err("stop".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn uninstall_rechecks_the_locked_registration_before_the_first_delete() {
    use policy::retire_service;
    let original = b"original";
    assert!(
        retire_service(
            false,
            original,
            || panic!(),
            || panic!(),
            || panic!(),
            || panic!()
        )
        .is_err()
    );
    for fail in 0..=5 {
        let calls = std::cell::RefCell::new(Vec::new());
        let step = |i| {
            calls.borrow_mut().push(i);
            if fail == i {
                Err(format!("failed {i}"))
            } else {
                Ok(())
            }
        };
        let result = retire_service(
            true,
            original,
            || step(0),
            || step(1),
            || {
                step(2)?;
                Ok(if fail == 4 {
                    vec![1]
                } else {
                    original.to_vec()
                })
            },
            || step(3),
        );
        let last = if fail == 4 { 2 } else { fail.min(3) };
        assert_eq!(*calls.borrow(), (0..=last).collect::<Vec<_>>());
        match fail {
            4 => assert_eq!(
                result,
                Err("service registration changed during removal".into())
            ),
            5 => assert_eq!(result, Ok(())),
            _ => assert_eq!(result, Err(format!("failed {fail}"))),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn removal_preserves_the_record_until_every_unit_succeeds() {
    use policy::{remove_units, unlink_result};
    for fail in 0..=4 {
        let calls = std::cell::RefCell::new(Vec::new());
        let result = remove_units(&[0, 1, 2], &3, |unit| {
            calls.borrow_mut().push(*unit);
            unlink_result(if *unit == fail {
                Err((false, "denied".into()))
            } else if *unit == 1 {
                Err((true, "not found".into()))
            } else {
                Ok(())
            })
        });
        assert_eq!(*calls.borrow(), (0..=fail.min(3)).collect::<Vec<_>>());
        assert_eq!(
            result,
            if fail < 4 {
                Err("denied".into())
            } else {
                Ok(())
            }
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn wake_context_validates_both_shapes_before_physical_lookups() {
    use policy::context_owner;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let target = root.join("linked");
    fs::create_dir(&target).unwrap();
    let context = policy::RequestContext::new(&target, &root).unwrap();
    assert_eq!(
        serde_json::to_value(context).unwrap(),
        serde_json::json!({"source_root":target,"owner_root":root})
    );
    let alias = root.join("alias");
    symlink(&target, &alias).unwrap();
    for (a, b) in [(&root, &alias), (&alias, &root), (&root, &root.join(".."))] {
        assert_eq!(
            policy::RequestContext::new(a, b).err().unwrap(),
            "maintenance context requires physical absolute roots"
        );
    }
    let absent = root.join("absent");
    assert_eq!(
        policy::RequestContext::new(&target, &absent).err().unwrap(),
        fs::canonicalize(&absent).unwrap_err().to_string()
    );
    let shape = (true, false);
    let invalid = Err("maintenance context requires physical absolute roots".to_string());
    for bad in [(false, false), (true, true), (false, true)] {
        for (a, b) in [(shape, bad), (bad, shape)] {
            assert_eq!(
                context_owner(1, 2, false, a, b, || panic!(), || panic!()),
                invalid
            );
        }
    }
    assert_eq!(
        context_owner(1, 2, false, shape, shape, || panic!(), || panic!()),
        Ok(1)
    );
    for fail in [Ok(false), Err("source".to_string())] {
        let expected = match &fail {
            Ok(_) => invalid.clone(),
            Err(e) => Err(e.clone()),
        };
        assert_eq!(
            context_owner(1, 2, true, shape, shape, || fail, || panic!()),
            expected
        );
    }
    assert_eq!(
        context_owner(1, 2, true, shape, shape, || Ok(true), || Ok(false)),
        invalid
    );
    assert_eq!(
        context_owner(1, 2, true, shape, shape, || Ok(true), || Ok(true)),
        Ok(2)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn wake_policy_keeps_first_errors_and_the_exact_validated_bytes() {
    use policy::{adoption, signal_policy};
    let schema = "chrono-unified-maintenance/v2";
    assert_eq!(
        signal_policy(
            Err("state".into()),
            || panic!(),
            "",
            false,
            false,
            false,
            true
        ),
        Err("state".into())
    );
    assert_eq!(
        signal_policy(
            Ok(()),
            || Err("socket".into()),
            "",
            false,
            false,
            false,
            true
        ),
        Err("socket".into())
    );
    for (s, a, b, c, d) in [
        ("", true, true, true, false),
        (schema, false, true, true, false),
        (schema, true, false, true, false),
        (schema, true, true, false, false),
        (schema, true, true, true, true),
    ] {
        assert_eq!(
            signal_policy(Ok(()), || Ok(()), s, a, b, c, d),
            Err("invalid unified maintenance policy".into())
        );
    }
    let read =
        |absent| adoption::<u8, _, _>(Err((absent, "read".into())), |_| panic!(), |_| panic!());
    assert_eq!(read(true), Ok(None));
    assert_eq!(read(false), Err("read".into()));
    let bytes = vec![0, 255, 2];
    assert_eq!(
        adoption::<u8, _, _>(Ok(bytes.clone()), |_| Err("decode".into()), |_| panic!()),
        Err("decode".into())
    );
    assert_eq!(
        adoption(
            Ok(bytes.clone()),
            |v| Ok(v[1]),
            |p| {
                assert_eq!(*p, 255);
                Err("policy".into())
            }
        ),
        Err("policy".into())
    );
    assert_eq!(
        adoption(Ok(bytes.clone()), |v| Ok(v[2]), |_| Ok(())),
        Ok(Some((2, bytes)))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn activation_must_set_nonblocking_before_sending_a_complete_bounded_hint() {
    use policy::deliver_hint;
    for length in [0, 65, usize::MAX] {
        assert_eq!(
            deliver_hint::<(), _, _, _>(length, || panic!(), |_, _| panic!(), |_| panic!()),
            Err("invalid maintenance activation hint length".into())
        );
    }
    assert_eq!(
        deliver_hint::<(), _, _, _>(1, || Err("open".into()), |_, _| panic!(), |_| panic!()),
        Err("open".into())
    );
    assert_eq!(
        deliver_hint(
            1,
            || Ok(7),
            |s, flag| {
                assert_eq!((*s, flag), (7, true));
                Err("mode".into())
            },
            |_| panic!()
        ),
        Err("mode".into())
    );
    for (len, written, expected) in [
        (1, Ok(1), Ok(())),
        (64, Ok(64), Ok(())),
        (
            64,
            Ok(63),
            Err("incomplete maintenance activation hint".into()),
        ),
        (1, Err("send".into()), Err("send".into())),
    ] {
        let ready = std::cell::Cell::new(false);
        assert_eq!(
            deliver_hint(
                len,
                || Ok(9),
                |s, flag| {
                    assert_eq!(*s, 9);
                    ready.set(flag);
                    Ok(())
                },
                |s| {
                    assert_eq!(*s, 9);
                    assert!(ready.get());
                    written
                }
            ),
            expected
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn internal_rounds_suppress_wakes_and_external_notices_keep_the_first_error() {
    use policy::{in_round, round_depth, wake_notice, wake_socket};
    let depth = round_depth(0, true).unwrap();
    let nested = round_depth(depth, true).unwrap();
    assert_eq!(nested, 2);
    assert_eq!(round_depth(nested, false), Some(depth));
    assert_eq!(round_depth(depth, false), Some(0));
    assert_eq!(round_depth(0, false), None);
    assert_eq!(round_depth(usize::MAX, true), None);
    for d in [depth, nested] {
        assert_eq!(wake_notice(in_round(d), || panic!()), None);
    }
    let run = |policy| {
        wake_notice(in_round(0), || {
            wake_socket(
                policy,
                |p| match p {
                    1 => Err("path".into()),
                    _ => Ok(p + 1),
                },
                |socket| match socket {
                    3 => Err("send".into()),
                    4 => Ok(()),
                    _ => panic!(),
                },
            )
        })
    };
    assert_eq!(run(Ok(None)), None);
    for (p, e) in [
        (Err("policy".into()), "policy"),
        (Ok(Some(1)), "path"),
        (Ok(Some(2)), "send"),
    ] {
        assert_eq!(run(p), Some(("wake-failed", false, Some(e.into()))));
    }
    assert_eq!(run(Ok(Some(3))), Some(("requested", true, None)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retired_lease_removal_keeps_failures_in_place_and_saves_before_reporting() {
    use policy::{retired_pass, save_retirement};
    let (ledger, trace) = retired_pass(
        (vec![1, 2, 3, 4], Vec::new()),
        4,
        |(ledger, mut trace), i| {
            let id = ledger[i];
            trace.push((id, i, "visit"));
            let result = if id % 2 == 0 {
                Err("busy".into())
            } else {
                Ok("removed")
            };
            save_retirement(
                (ledger, trace),
                result,
                |(mut ledger, trace)| {
                    assert_eq!(ledger.remove(i), id);
                    (ledger, trace)
                },
                |(ledger, trace), e| {
                    assert_eq!(e, "busy");
                    (ledger, trace)
                },
                |(ledger, mut trace)| {
                    trace.push((id, i, "save"));
                    Ok((ledger, trace))
                },
                |(ledger, mut trace), out| {
                    assert_eq!(out.is_err(), id % 2 == 0);
                    trace.push((id, i, "note"));
                    (ledger, trace)
                },
            )
        },
    )
    .unwrap();
    assert_eq!(ledger, [2, 4]);
    for (chunk, (id, i)) in trace.chunks_exact(3).zip([(1, 0), (2, 0), (3, 1), (4, 1)]) {
        assert_eq!(chunk, [(id, i, "visit"), (id, i, "save"), (id, i, "note")]);
    }
    assert_eq!(trace.len(), 12);
    let failed = retired_pass((), 3, |(), i| {
        assert_eq!(i, 0);
        save_retirement(
            (),
            Err("live".into()),
            |_| panic!("removed"),
            |_, _| (),
            |_| Err("save".into()),
            |_, _| panic!("published"),
        )
    });
    assert_eq!(failed, Err("save".into()));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retired_capability_requires_exclusion_empty_content_and_confirmed_absence() {
    use policy::{remove_capability, retired_suffix};
    assert!(retired_suffix(&[b'0'; 64], false));
    assert!(!retired_suffix(&[b'f'; 64], true));
    assert!(!retired_suffix(&[b'F'; 64], false));
    assert!(!retired_suffix(&[b'f'; 63], false));
    assert_eq!(
        remove_capability(
            Ok(true),
            || -> Result<Option<i32>, _> { panic!("acquire") },
            || panic!("size"),
            |_| panic!("remove"),
            || panic!("confirm")
        ),
        Ok("already-absent")
    );
    assert_eq!(
        remove_capability(
            Ok(false),
            || Ok(None::<u8>),
            || panic!("size"),
            |_| panic!("remove"),
            || panic!("confirm")
        )
        .unwrap_err(),
        "retired capability still has live consumers"
    );
    assert_eq!(
        remove_capability(
            Ok(false),
            || Ok(Some(1)),
            || Ok(1),
            |_| panic!("remove"),
            || panic!("confirm")
        )
        .unwrap_err(),
        "retired capability contains unknown bytes"
    );
    for absent in [false, true] {
        let result = remove_capability(
            Ok(false),
            || Ok(Some(7)),
            || Ok(0),
            |l| {
                assert_eq!(*l, 7);
                Ok(())
            },
            || Ok(absent),
        );
        if absent {
            assert_eq!(result, Ok("removed"));
        } else {
            assert_eq!(
                result.unwrap_err(),
                "retired capability removal is unverified"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn directory_observation_preserves_first_error_and_never_reads_past_it() {
    use policy::{Entries, ObservedFile, Usage, child_batch, measure_node, observed_metadata};
    let paths = [Ok("z"), Ok("a"), Ok("b")];
    assert_eq!(
        child_batch(Entries(paths.into_iter())).unwrap(),
        ["z", "a", "b"]
    );
    let interrupted =
        [Ok("z"), Err("read failed".to_string())]
            .into_iter()
            .chain(std::iter::once_with(|| {
                panic!("read past first failed child")
            }));
    assert_eq!(child_batch(Entries(interrupted)), Err("read failed".into()));
    let state = || Usage {
        entries: 3,
        bytes: 7,
        blocks: 10,
        sockets: 1,
    };
    let forbidden = || -> Result<Vec<u8>, String> { panic!("unrequested descent") };
    let missing = observed_metadata(Err((true, "missing".to_string())));
    assert_eq!(
        measure_node(state(), false, missing, forbidden),
        Ok((state(), None))
    );
    let denied = observed_metadata(Err((false, "denied".to_string())));
    assert_eq!(
        measure_node(state(), true, denied, forbidden),
        Err("denied".into())
    );
    let node = |directory, blocks| {
        Ok(Some(ObservedFile {
            blocks,
            length: 40,
            directory,
            socket: false,
            file: false,
            link: false,
        }))
    };
    for directory in [true, false] {
        assert_eq!(
            measure_node(state(), false, node(directory, u64::MAX), forbidden),
            Err("artifact allocation overflow".into())
        );
    }
    assert_eq!(
        measure_node(state(), false, node(true, 2), || Err::<(), _>(
            "open".into()
        )),
        Err("open".into())
    );
    assert_eq!(
        measure_node(state(), false, node(true, 2), || Ok(vec![8, 3])),
        Ok((
            Usage {
                blocks: 12,
                ..state()
            },
            Some(vec![8, 3])
        ))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn generation_visits_last_sibling_then_its_children_before_resuming_parent() {
    use chrono_worktree::artifact_generation;
    let root = tempfile::tempdir().unwrap();
    let first = root.path().join("z/inner/.git");
    let later = root.path().join("a");
    fs::create_dir_all(&first).unwrap();
    symlink("missing", &later).unwrap();
    assert_eq!(
        artifact_generation(root.path()),
        Err(format!("unverified artifact member {}", first.display()))
    );
    fs::remove_dir(&first).unwrap();
    assert_eq!(
        artifact_generation(root.path()),
        Err(format!("unverified artifact member {}", later.display()))
    );
    assert!(later.is_symlink());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn disposal_footprint_counts_links_blocks_and_observes_sockets_only_on_request() {
    use chrono_worktree::artifact_footprint;
    use std::{
        fs,
        os::unix::{
            fs::{MetadataExt, symlink},
            net::UnixListener,
        },
    };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("data");
    assert_eq!(artifact_footprint(&root).unwrap().file_entries, 0);
    fs::create_dir_all(root.join("nested")).unwrap();
    fs::write(root.join("nested/file"), b"abc").unwrap();
    symlink("nested/file", root.join("alias")).unwrap();
    let expected: u64 = ["", "nested", "nested/file", "alias"]
        .iter()
        .map(|name| fs::symlink_metadata(root.join(name)).unwrap().blocks() * 512)
        .sum();
    let observed = artifact_footprint(&root).unwrap();
    assert_eq!(
        (
            observed.file_entries,
            observed.logical_bytes,
            observed.allocated_bytes
        ),
        (2, 14, Some(expected))
    );
    // Keep the Unix address below SUN_LEN even in deeply nested managed worktrees.
    let socket = tempfile::tempdir_in(".").unwrap();
    let address = std::path::Path::new(socket.path().file_name().unwrap()).join("s");
    let _listener = UnixListener::bind(address).unwrap();
    assert_eq!(
        artifact_footprint(socket.path()).err().unwrap(),
        "artifact contains a special file; preserve it"
    );
    let (measured, sockets) = policy::observed_artifact_footprint(socket.path()).unwrap();
    assert_eq!((measured.file_entries, sockets), (1, 1));
    assert_eq!(
        policy::allocation_bytes(u64::MAX / 512).unwrap(),
        u64::MAX - 511
    );
    assert!(policy::allocation_bytes(u64::MAX / 512 + 1).is_err());
    assert_eq!(
        policy::add_measure(u64::MAX, 1, "overflow"),
        Err("overflow")
    );
    assert_eq!(
        policy::measure_leaf(true, true, false, false, u64::MAX, 0, 0, 0),
        Err("artifact socket count overflow")
    );
    assert_eq!(
        policy::measure_leaf(false, false, true, false, 0, u64::MAX, 0, 1),
        Err("artifact count overflow")
    );
    assert_eq!(
        policy::measure_leaf(false, false, true, false, 0, 0, u64::MAX, 1),
        Err("artifact byte count overflow")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retirement_publication_keeps_both_originals_on_conflict_and_checks_identity_after_move() {
    use policy::{publish_entry, publish_retired, stage_retirement};
    use std::os::unix::fs::MetadataExt;
    let tmp = tempfile::tempdir().unwrap();
    let active = tmp.path().join("active");
    let metadata = tmp.path().join("metadata");
    let archived = metadata.join("retired-record.json");
    let trash = tmp.path().join("trash");
    fs::create_dir(&metadata).unwrap();
    fs::write(&active, b"active").unwrap();
    fs::write(&archived, b"previous").unwrap();
    let stage = || {
        stage_retirement(
            false,
            || Ok(true),
            || publish_entry(&active, &archived),
            || panic!(),
        )
    };
    assert!(stage().is_err());
    assert_eq!(fs::read(&active).unwrap(), b"active");
    assert_eq!(fs::read(&archived).unwrap(), b"previous");
    fs::rename(&archived, tmp.path().join("saved")).unwrap();
    stage().unwrap();
    assert!(!active.exists());
    let before = fs::metadata(&metadata).unwrap().ino();
    let publish = || publish_entry(&metadata, &trash);
    assert_eq!(
        publish_retired(Err("owner read".into()), b"id", || panic!(), || panic!()),
        Err("owner read".into())
    );
    assert_eq!(
        publish_retired(Ok(b"ix".to_vec()), b"id", || panic!(), || panic!()),
        Err("metadata disposal owner changed".into())
    );
    fs::create_dir(&trash).unwrap();
    assert!(publish_retired(Ok(b"id".to_vec()), b"id", publish, || panic!()).is_err());
    assert!(metadata.is_dir() && trash.is_dir());
    fs::remove_dir(&trash).unwrap();
    assert_eq!(
        publish_retired(Ok(b"id".to_vec()), b"id", publish, || Ok(fs::metadata(
            &trash
        )
        .unwrap()
        .ino()
            == before)),
        Ok(true)
    );
    assert!(!metadata.exists());
    assert_eq!(
        fs::read(trash.join("retired-record.json")).unwrap(),
        b"active"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn disposal_admission_preserves_refusals_and_aborts_on_lost_guards() {
    use policy::{DisposalAdmission::*, admit_disposal, dispose};
    use serde_json::json;
    let bound = Some(Some("handed"));
    assert_eq!(
        admit_disposal(false, bound, || panic!(), |_: &u8| panic!(), || panic!()),
        Ok(Absent)
    );
    assert_eq!(
        admit_disposal(
            true,
            bound,
            || Err("busy".into()),
            |_: &u8| panic!(),
            || panic!()
        ),
        Ok(Preserve("busy".into()))
    );
    assert_eq!(
        admit_disposal(
            true,
            bound,
            || Ok(Some(4)),
            |g| {
                assert_eq!(*g, 4);
                Err("lost".into())
            },
            || panic!()
        ),
        Err("lost".into())
    );
    assert_eq!(
        admit_disposal(
            true,
            bound,
            || Ok(None),
            |_: &u8| panic!(),
            || Err("path".into())
        ),
        Err("path".into())
    );
    assert_eq!(
        admit_disposal(true, None, || Ok(Some(4)), |_| Ok(()), || panic!()),
        Ok(Proceed(Some(4)))
    );

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let names = ["absent/", "remove/", "stop/", "last/"].map(String::from);
    let paths = names
        .each_ref()
        .map(|name| root.join(name.trim_end_matches('/')));
    for path in &paths[1..] {
        fs::create_dir(path).unwrap();
        fs::write(path.join("file"), b"keep").unwrap();
    }
    symlink("../last/file", paths[1].join("alias")).unwrap();
    let mut report = json!({"artifact_disposals":[]});
    let mut calls = 0;
    let result = dispose(root, &names, &paths, &mut report, || {
        calls += 1;
        if calls == 1 {
            Ok(())
        } else {
            Err("guard changed".into())
        }
    });
    assert_eq!(result, Err("guard changed".into()));
    assert_eq!(calls, 2);
    assert_eq!(
        report["artifact_disposals"],
        json!([
            {"path":"absent/","status":"already-absent"},
            {"path":"remove/","status":"verified-absent"}
        ])
    );
    assert!(!paths[1].exists());
    for path in &paths[2..] {
        assert_eq!(fs::read(path.join("file")).unwrap(), b"keep");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn disposal_skips_missing_paths_and_stops_at_the_first_callback_failure() {
    use chrono_worktree::dispose_generations;
    use serde_json::json;
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let names: Vec<String> = ["gone", "changed", "stop", "later"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let paths: Vec<_> = names.iter().map(|s| root.join(s)).collect();
    for p in &paths[1..] {
        fs::create_dir(p).unwrap();
    }
    let mut report = json!({"automatic_cleanup":true,"artifact_disposals":[]});
    let mut calls = 0;
    let outcome = dispose_generations(&root, &names, &paths, &mut report, None, || {
        calls += 1;
        match calls {
            1 => fs::remove_dir(&paths[1]).map_err(|e| e.to_string()),
            2 => Err("lease".into()),
            _ => panic!("continued past failure"),
        }
    });
    assert_eq!(outcome, Err("lease".into()));
    assert_eq!(calls, 2);
    assert_eq!(report["artifact_disposals"].as_array().unwrap().len(), 2);
    for i in [0usize, 1] {
        assert_eq!(report["artifact_disposals"][i]["status"], "already-absent");
        assert_eq!(report["artifact_disposals"][i]["bytes_after"], 0);
    }
    assert!(paths[2].is_dir() && paths[3].is_dir());
    assert_eq!(
        policy::remove_generation(Some(Some("old")), || Err("changed".into()), || panic!()),
        Ok(Some("changed".into()))
    );
    for binding in [None, Some("old")] {
        let preserved = policy::remove_generation(
            Some(binding),
            || {
                assert!(binding.is_some());
                Ok("new".to_string())
            },
            || panic!("removed without a matching generation"),
        );
        assert_eq!(
            preserved,
            Ok(Some(
                "artifact absent at handoff or generation changed".into()
            ))
        );
    }
    assert_eq!(
        policy::remove_generation(
            Some(Some("same")),
            || Ok("same".into()),
            || Err("unlink".into())
        ),
        Err("unlink".into())
    );
    assert_eq!(
        policy::verified_removal(Err("unlink"), || panic!(), || panic!()),
        Err("unlink")
    );
    assert_eq!(
        policy::verified_removal(Ok(()), || Ok(true), || "remains"),
        Err("remains")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn artifact_registration_requires_each_name_at_both_endpoints() {
    use serde_json::json;
    let both = json!({"artifacts":[{"path":"a","tracked":false},{"path":"b","tracked":false}]});
    let tracked = json!({"artifacts":[{"path":"a","tracked":false},{"path":"b","tracked":true}]});
    let names = ["a".to_owned(), "b".to_owned()];
    policy::registered_artifacts(&names, &[&both, &both]).unwrap();
    assert!(policy::registered_artifacts(&names, &[&both, &tracked]).is_err());
    assert_eq!(
        policy::registered_artifacts(&names, &[&json!({}), &tracked]).unwrap_err(),
        "missing artifact registrations"
    );
    assert_eq!(
        policy::recheck_effect(Ok(false), || panic!(), || panic!()),
        Ok(false)
    );
    assert_eq!(
        policy::recheck_effect(Ok(true), || Ok(()), || Err("metadata".into())),
        Err("metadata".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn expiry_keeps_shared_originals_across_cycles_and_restores_guard_on_error() {
    use std::{cell::RefCell, collections::BTreeSet};
    let graph: [Vec<String>; 3] = [
        vec!["a".into(), "b".into()],
        vec!["b".into()],
        vec!["root".into()],
    ];
    let visited = RefCell::new(Vec::new());
    let protected = policy::protect_dependencies(BTreeSet::from(["root".to_string()]), |path| {
        visited.borrow_mut().push(path.to_string());
        Some(
            &graph[match path {
                "root" => 0,
                "a" => 1,
                "b" => 2,
                _ => panic!(),
            }],
        )
    })
    .unwrap();
    assert_eq!(
        protected,
        BTreeSet::from(["root".into(), "a".into(), "b".into()])
    );
    assert_eq!(*visited.borrow(), ["root", "b", "a"]);
    let mut guard = None;
    assert_eq!(
        policy::restore_shared(Err::<(), _>("scan"), &mut guard, Ok(7)),
        Err("scan")
    );
    assert_eq!(guard, Some(7));
    assert_eq!(
        policy::restore_shared(Err::<(), _>("scan"), &mut guard, Err("restore")),
        Err("restore")
    );
    assert_eq!(guard, Some(7));
    assert_eq!(
        policy::directory_effect(Err("lease".into()), || panic!()),
        Err("lease".into())
    );
    assert!(policy::directory_effect(Ok(()), || Ok(false)).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_expiry_requires_all_fields_and_authenticates_before_decode() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    fs::create_dir(root.join("state")).unwrap();
    let report_path = "reports/use.json";
    let name = "state/use-intent-use.json";
    let result = "state/use-use.json";
    let mut intent = json!({"schema":"chrono-worktree-managed-use-intent/v2","path":"checkout",
        "operation":"compile","report_path":report_path,
        "managed_process_original":{"path":"reports/use.json.process","joined":false}});
    let mut completed = intent.clone();
    completed["schema"] = json!("chrono-worktree-managed-use-result/v1");
    completed["managed_process_original"]["joined"] = json!(true);
    let check = |request: &Value, bytes: &[u8], digest: &[u8]| {
        fs::write(root.join(name), request.to_string()).unwrap();
        fs::write(root.join(result), bytes).unwrap();
        let report = json!({"managed_use_receipt":{"path":result,"sha256":hex::encode(Sha256::digest(digest))},
            "managed_process_original":completed["managed_process_original"]});
        policy::related_file(&root, report_path, &report, "state/", name)
    };
    let bytes = serde_json::to_vec(&completed).unwrap();
    assert_eq!(check(&intent, &bytes, &bytes), Ok(true));
    for field in [
        "/schema",
        "/path",
        "/operation",
        "/report_path",
        "/managed_process_original/path",
        "/managed_process_original/joined",
    ] {
        let mut broken = intent.clone();
        *broken.pointer_mut(field).unwrap() = Value::Null;
        assert_eq!(check(&broken, &bytes, &bytes), Ok(false), "{field}");
        let mut other = completed.clone();
        *other.pointer_mut(field).unwrap() = Value::Null;
        let corrupt = serde_json::to_vec(&other).unwrap();
        assert_eq!(check(&intent, &corrupt, &corrupt), Ok(false), "{field}");
    }
    assert_eq!(check(&intent, b"{", &bytes), Ok(false));
    assert!(check(&intent, b"{", b"{").is_err());
    intent["operation"] = json!("changed");
    assert_eq!(check(&intent, &bytes, &bytes), Ok(false));
    assert_eq!(fs::read(root.join(result)).unwrap(), bytes);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn expiry_rejects_unbound_reports_and_changed_inventory_receipts() {
    use serde_json::json;
    use std::fs;
    assert_eq!(
        policy::name_token("my-op-1-2-3.json.process"),
        Some(("my-op-1-2-3", "my-op"))
    );
    for bad in ["-1-2-3.json", "op-x-2-3.json", "op-1--3.json", "op-1-2-3"] {
        assert!(policy::name_token(bad).is_none());
    }
    assert!(!policy::report_member(".json", true));
    assert!(!policy::report_member(".json.unrelated", false));
    assert!(policy::report_member(".json.process", false));
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let name = "op-1-2-3.json";
    let path = "op-1-2-3.json.inventory.jsonl";
    let digest = hex::encode(Sha256::digest(b"aaa"));
    let report =
        json!({"complete_inventory":{"path":path,"receipt":{"sha256":digest},"byte_length":3}});
    let check = || policy::related_file(&root, name, &report, "state/", path).unwrap();
    fs::write(root.join(path), b"aaa").unwrap();
    assert!(check());
    fs::write(root.join(path), b"bbb").unwrap();
    assert!(!check());
    let receipt = json!({"managed_use_receipt":{"path":"op-1-2-3.json.other","sha256":"bad"}});
    fs::write(
        root.join("op-1-2-3.json.other"),
        serde_json::to_vec(
            &json!({"schema":"chrono-worktree-report/v1","report_path":name,"source_root":root}),
        )
        .unwrap(),
    )
    .unwrap();
    assert!(!policy::related_file(&root, name, &receipt, "state/", "op-1-2-3.json.other").unwrap());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn paged_activation_rechecks_prepared_bytes_after_archiving() {
    if run_lease_test_in_child("paged_activation_rechecks_prepared_bytes_after_archiving") {
        return;
    }
    use chrono_worktree::TemporaryHost;
    use serde_json::{Value, json};
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    drop(TemporaryHost::allocate(&dir, "tests", &["target/".into()], "fixture-").unwrap());
    let owner_path = dir.join("objects.json");
    let mut owner: Value = serde_json::from_slice(&fs::read(&owner_path).unwrap()).unwrap();
    owner["record_layout"] = json!("sha256-nibble/v1");
    let bytes = serde_json::to_vec(&owner).unwrap();
    fs::write(&owner_path, &bytes).unwrap();
    let digest = hex::encode(Sha256::digest(&bytes));
    let records = dir.join("producer-records");
    let flat = fs::read_dir(&records)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let name = flat.file_name().unwrap().to_str().unwrap();
    let mut record: Value = serde_json::from_slice(&fs::read(&flat).unwrap()).unwrap();
    record["owner_sha256"] = json!(digest);
    let original = serde_json::to_vec(&record).unwrap();
    let bucket = records.join(&name[..1]);
    fs::create_dir(&bucket).unwrap();
    fs::rename(&flat, bucket.join(name)).unwrap();
    fs::write(bucket.join(name), &original).unwrap();
    let mut prepared = None;
    let err = chrono_worktree::RetainedArtifact::partition_with_observer(
        &dir,
        "tests",
        "candidate",
        |stage| {
            if stage == "paged-buckets-archived" {
                prepared = Some(fs::read(&flat).unwrap());
                fs::write(&flat, b"changed").unwrap();
            }
            Ok(())
        },
    )
    .unwrap_err();
    assert_eq!(err, "producer partition prepared registration changed");
    assert_eq!(fs::read(&owner_path).unwrap(), bytes);
    let archive = dir.join(format!("producer-partition-source-{digest}"));
    let archived = archive.join(&name[..1]).join(name);
    assert_eq!(fs::read(&archived).unwrap(), original);
    assert_eq!(fs::read(&flat).unwrap(), b"changed");
    fs::write(&flat, prepared.unwrap()).unwrap();
    let output = policy::ProducerStore::partition(&dir, "tests", "candidate").unwrap();
    assert_eq!(output["status"], "partitioned");
    assert_eq!(output["objects"], 1);
    assert_eq!(fs::read(&archived).unwrap(), original);
    assert_eq!(fs::read(archive.join("owner.json")).unwrap(), bytes);
    let current = fs::read(&owner_path).unwrap();
    assert_ne!(current, bytes);
    assert_eq!(
        policy::ProducerStore::partition(&dir, "tests", "candidate").unwrap(),
        json!({"status":"already-current","producer":"tests","disposal":"not-performed",
            "historical_outcomes":"unchanged"})
    );
    assert_eq!(
        policy::ProducerStore::partition(&dir, "other", "candidate").unwrap_err(),
        "producer owner identity differs; preserve objects"
    );
    assert_eq!(fs::read(&owner_path).unwrap(), current);
    assert_eq!(fs::read(&archived).unwrap(), original);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn copy_registration_binds_the_observed_source_even_with_an_existing_original() {
    use chrono_worktree::TemporaryHost;
    for change in ["grow", "rename", "link", "link-to-same-inode"] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().canonicalize().unwrap();
        let host = TemporaryHost::allocate(&dir, "tests", &["target/".into()], "run-").unwrap();
        let source = dir.join("input");
        let replacement = dir.join("replacement");
        let destination = host.path().join("candidate");
        let bytes: &[u8] = match change {
            "grow" => b"longer",
            "link-to-same-inode" => b"one",
            _ => b"two",
        };
        fs::write(&replacement, bytes).unwrap();
        let retained = TemporaryHost::register_copy(
            &dir,
            "tests",
            &replacement,
            &host.path().join("seed"),
            None,
            "fixture",
        )
        .unwrap();
        fs::write(&source, b"one").unwrap();
        let record = fs::read_dir(dir.join("producer-records"))
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        let before = fs::read(&record).unwrap();
        let files = || {
            fs::read_dir(&dir)
                .unwrap()
                .map(|e| e.unwrap().file_name())
                .filter(|name| name.as_encoded_bytes().starts_with(b"fixture-body-intent-"))
                .collect::<std::collections::BTreeSet<_>>()
        };
        let intents = files();
        let mut observed = 0;
        let result = TemporaryHost::register_copy_with_observer(
            &dir,
            "tests",
            &source,
            &destination,
            None,
            "fixture",
            |stage| {
                if stage != "copy-source-metadata" {
                    return;
                }
                observed += 1;
                match change {
                    "grow" => fs::write(&source, bytes).unwrap(),
                    "rename" => fs::rename(&replacement, &source).unwrap(),
                    "link" => {
                        fs::rename(&source, dir.join("saved")).unwrap();
                        symlink(&replacement, &source).unwrap();
                    }
                    "link-to-same-inode" => {
                        fs::rename(&source, dir.join("saved")).unwrap();
                        symlink(dir.join("saved"), &source).unwrap();
                    }
                    _ => unreachable!(),
                }
            },
        );
        assert_eq!(observed, 1);
        let error = result.unwrap_err();
        match change {
            "grow" => assert_eq!(error, "copied fixture input length changed; preserve it"),
            "rename" => assert_eq!(
                error,
                format!("input file changed before open: {}", source.display())
            ),
            _ => {
                assert!(
                    error.starts_with(&format!("{}: ", source.display())),
                    "{error}"
                );
                assert!(source.is_symlink());
                assert_eq!(fs::read(dir.join("saved")).unwrap(), b"one");
            }
        }
        assert_eq!(fs::read(&record).unwrap(), before);
        assert_eq!(files(), intents);
        assert_eq!(fs::read(&source).unwrap(), bytes);
        assert_eq!(fs::read(&retained).unwrap(), bytes);
        assert!(!destination.exists());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn copied_member_rechecks_winner_and_changed_original_before_registration() {
    use chrono_worktree::TemporaryHost;
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    let host = TemporaryHost::allocate(&dir, "tests", &["target/".into()], "run-").unwrap();
    let source = dir.join("input");
    let destination = host.path().join("nested/member");
    fs::write(&source, b"one").unwrap();
    let winner = dir.join(format!(
        "body-inputs/{}.bin",
        hex::encode(Sha256::digest(b"one"))
    ));
    let record = fs::read_dir(dir.join("producer-records"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let before = fs::read(&record).unwrap();
    let register =
        |recipe| TemporaryHost::register_copy(&dir, "tests", &source, &destination, None, recipe);
    assert_eq!(
        register(" \t\n").unwrap_err(),
        "copy producer recipe is required"
    );
    assert!(!winner.exists());
    assert_eq!(fs::read(&record).unwrap(), before);
    let run = |phase: &str, bytes: &[u8]| {
        TemporaryHost::register_copy_with_observer(
            &dir,
            "tests",
            &source,
            &destination,
            None,
            "fixture",
            |stage| {
                if stage == phase {
                    fs::write(&winner, bytes).unwrap();
                }
            },
        )
    };
    assert_eq!(
        run("copy-original-publish", b"two").unwrap_err(),
        "retained copied-input original differs; preserve bodies"
    );
    assert_eq!(fs::read(&winner).unwrap(), b"two");
    assert_eq!(fs::read(&record).unwrap(), before);
    fs::write(&winner, b"one").unwrap();
    assert_eq!(
        run("copy-original-prepared", b"two").unwrap_err(),
        "retained copied-input original changed before registration"
    );
    assert_eq!(fs::read(&record).unwrap(), before);
    fs::write(&winner, b"one").unwrap();
    assert_eq!(register("fixture").unwrap(), winner);
    let published = fs::read(&record).unwrap();
    assert_ne!(published, before);
    assert_eq!(register("fixture").unwrap(), winner);
    assert_eq!(fs::read(&record).unwrap(), published);
    assert_eq!(
        TemporaryHost::register_copy(
            &dir,
            "tests",
            &source,
            &destination,
            Some(host.path()),
            "fixture"
        )
        .unwrap_err(),
        "copied body registration changed; preserve member"
    );
    assert_eq!(
        TemporaryHost::register_copy(
            &dir,
            "tests",
            &source,
            &host.path().join(".git/index"),
            Some(host.path()),
            "fixture"
        )
        .unwrap_err(),
        "Git identity and unretained commits cannot be fixture bodies"
    );
    assert_eq!(fs::read(&record).unwrap(), published);
    fs::create_dir(destination.parent().unwrap()).unwrap();
    let relocate = || {
        TemporaryHost::relocate_copies(
            &dir,
            "tests",
            destination.parent().unwrap(),
            &host.path().join("new"),
        )
    };
    relocate().unwrap();
    assert_eq!(fs::read(&record).unwrap(), published);
    fs::write(&destination, b"two").unwrap();
    relocate().unwrap();
    assert_eq!(fs::read(&record).unwrap(), published);
    fs::write(&destination, b"one").unwrap();
    relocate().unwrap();
    let value: serde_json::Value = serde_json::from_slice(&fs::read(record).unwrap()).unwrap();
    assert!(value["object"]["bodies"]["new/member"].is_object());
    assert_eq!(fs::read(&winner).unwrap(), b"one");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn relocation_does_not_enroll_changed_content_after_the_source_check() {
    use chrono_worktree::TemporaryHost;
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    let host = TemporaryHost::allocate(&dir, "tests", &["target/".into()], "run-").unwrap();
    let source = dir.join("input");
    let old = host.path().join("old");
    let new = host.path().join("new");
    let member = old.join("member");
    fs::write(&source, b"one").unwrap();
    let retained =
        TemporaryHost::register_copy(&dir, "tests", &source, &member, None, "fixture").unwrap();
    fs::create_dir(&old).unwrap();
    fs::copy(&retained, &member).unwrap();
    let record = fs::read_dir(dir.join("producer-records"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let enrolled = fs::read(&record).unwrap();
    let result = TemporaryHost::relocate_copies_with_observer(&dir, "tests", &old, &new, |path| {
        assert_eq!(path, member);
        fs::write(path, b"two").unwrap();
    });
    let after = fs::read(&record).unwrap();
    let actual: serde_json::Value = serde_json::from_slice(&after).unwrap();
    assert_eq!(fs::read(&member).unwrap(), b"two");
    assert_eq!(fs::read(&retained).unwrap(), b"one");
    assert!(
        actual["object"]["bodies"].get("new/member").is_none(),
        "{result:?} {}",
        actual["object"]["bodies"]["new/member"]
    );
    assert_eq!(
        result.unwrap_err(),
        "copied input no longer matches the enrolled content"
    );
    assert_eq!(after, enrolled);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn directory_scan_rejects_nested_git_and_does_not_follow_links() {
    use std::{fs, os::unix::fs::symlink};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let tree = dir.join("owned");
    fs::create_dir_all(tree.join("a/b")).unwrap();
    fs::write(tree.join("a/b/file"), "original").unwrap();
    fs::create_dir_all(dir.join("outside/.git")).unwrap();
    symlink(dir.join("outside"), tree.join("a/link")).unwrap();
    assert!(policy::idle_seconds(&tree).unwrap().is_some());
    assert_eq!(policy::idle_seconds(&tree.join("a/link")).unwrap(), None);
    fs::create_dir(tree.join("a/b/.GiT")).unwrap();
    assert_eq!(policy::idle_seconds(&tree).unwrap(), None);
    assert_eq!(
        policy::idle_seconds(&dir.join("missing"))
            .unwrap_err()
            .kind(),
        std::io::ErrorKind::NotFound
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn disposal_rechecks_exact_identity_after_custody_callback() {
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let file = dir.join("body");
    fs::write(&file, b"old").unwrap();
    let identity = policy::disposal_identity(&file).unwrap();
    assert_eq!(
        policy::dispose_entry(dir, "body", &identity, || Err("live".into())),
        Err("live".into())
    );
    let previous = dir.join("retained");
    let err = policy::dispose_entry(dir, "body", &identity, || {
        fs::rename(&file, &previous).unwrap();
        fs::write(&file, b"new").unwrap();
        Ok(())
    })
    .unwrap_err();
    assert_eq!(err, "artifact identity changed before effect");
    assert_eq!(fs::read(&previous).unwrap(), b"old");
    assert_eq!(fs::read(&file).unwrap(), b"new");
    policy::dispose_entry(
        dir,
        "body",
        &policy::disposal_identity(&file).unwrap(),
        || Ok(()),
    )
    .unwrap();
    assert!(!file.exists());
    assert_eq!(fs::read(previous).unwrap(), b"old");

    // The same relative name now denotes a different physical type.
    use std::os::unix::fs::MetadataExt;
    let check_identity = |path: &std::path::Path, kind: &str| {
        let stat = fs::symlink_metadata(path).unwrap();
        let expected = format!("{}:{}:{kind}", stat.dev(), stat.ino());
        assert_eq!(policy::disposal_identity(path), Ok(expected.clone()));
        expected
    };
    fs::create_dir(&file).unwrap();
    let directory = check_identity(&file, "directory");
    let saved = dir.join("saved");
    assert_eq!(
        policy::dispose_entry(dir, "body", &directory, || {
            fs::rename(&file, &saved).unwrap();
            fs::write(&file, b"replacement").unwrap();
            Ok(())
        }),
        Err("artifact identity changed before effect".into())
    );
    assert_eq!(fs::read(&file).unwrap(), b"replacement");
    policy::dispose_entry(dir, "saved", &directory, || Ok(())).unwrap();
    assert!(!saved.exists());

    // A new parent link can resolve to the very same file. Recheck the path too.
    let parent = dir.join("parent");
    fs::create_dir(&parent).unwrap();
    let nested = parent.join("leaf");
    fs::write(&nested, b"keep").unwrap();
    let id = check_identity(&nested, "file");
    assert_eq!(
        policy::dispose_entry(dir, "parent/leaf", &id, || {
            fs::rename(&parent, &saved).unwrap();
            symlink(&saved, &parent).unwrap();
            assert_eq!(policy::disposal_identity(&nested).unwrap(), id);
            Ok(())
        }),
        Err(format!("symlink path is not allowed: {}", parent.display()))
    );
    assert_eq!(fs::read(saved.join("leaf")).unwrap(), b"keep");
    let link = check_identity(&parent, "link");
    policy::dispose_entry(dir, "parent", &link, || Ok(())).unwrap();
    assert!(fs::symlink_metadata(&parent).is_err());
    assert_eq!(fs::read(saved.join("leaf")).unwrap(), b"keep");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retirement_stops_before_rename_or_release_on_each_failed_binding() {
    assert!(!policy::disposal_intent(
        true,
        "chrono-rolling-directory-disposal/v1",
        true,
        true,
        true,
        false
    ));
    assert!(policy::physical_allocation(false, true, || panic!()).is_err());
    policy::physical_allocation(true, true, || panic!()).unwrap();
    assert_eq!(
        policy::allow_missing(true, false, "missing".into(), || panic!()),
        Err("missing".into())
    );
    assert_eq!(
        policy::allow_missing(true, true, "missing".into(), || false),
        Ok(false)
    );
    assert!(policy::before_unlink(false, || panic!(), || panic!()).is_err());
    assert_eq!(
        policy::before_unlink(true, || Err("source".into()), || panic!()),
        Err("source".into())
    );
    assert!(policy::before_unlink(true, || Ok(()), || Ok(false)).is_err());
    assert!(policy::trash_owner(false, || panic!(), || Ok(vec![1]), |_| Ok(false)).is_err());
    assert!(policy::trash_entry(false, false, false).is_err());
    assert_eq!(policy::trash_entry(false, false, true), Ok(false));
    assert!(!policy::retirement_ready(true, false, || panic!()));
    assert!(policy::retirement_ready(true, true, || false));
    assert!(policy::stage_retirement(true, || panic!(), || panic!(), || true).is_err());
    assert!(policy::stage_retirement(false, || Ok(false), || panic!(), || panic!()).is_err());
    policy::stage_retirement(false, || Ok(true), || Ok(()), || panic!()).unwrap();
    let mut guard = Some(42);
    assert!(policy::finish_retirement(false, &mut guard, || panic!(), || panic!()).is_err());
    assert_eq!(guard, Some(42));
    assert!(policy::finish_retirement(true, &mut guard, || Ok(()), || false).is_err());
    assert_eq!(guard, None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn drain_preserves_busy_objects_and_checks_late_errors_before_disposal() {
    use policy::{DrainRoute, SnapshotAdmission};
    assert!(matches!(
        policy::admit_snapshot(Ok(false)),
        SnapshotAdmission::Busy
    ));
    assert!(
        matches!(policy::admit_snapshot(Err("locked".into())),SnapshotAdmission::Failed(e) if e=="locked")
    );
    assert!(policy::drain_reads_current(false, false, false));
    assert!(!policy::drain_reads_current(false, true, false));
    assert!(!policy::drain_reads_current(true, true, true));
    for (identity, intent, lease) in [
        (false, true, true),
        (true, false, true),
        (true, true, false),
    ] {
        assert!(policy::snapshot_matches(identity, intent, lease).is_err());
    }
    assert!(matches!(
        policy::drain_route(true, false, true, false, false, true),
        DrainRoute::Rolling
    ));
    assert!(matches!(
        policy::drain_route(false, true, true, false, true, true),
        DrainRoute::Protected
    ));
    assert!(matches!(
        policy::drain_route(false, true, false, false, false, false),
        DrainRoute::Protected
    ));
    assert!(matches!(
        policy::drain_route(false, false, true, true, true, true),
        DrainRoute::Disposed
    ));
    assert!(matches!(
        policy::drain_route(false, false, true, true, true, false),
        DrainRoute::Cleanup
    ));
    assert_eq!(policy::body_exclusion(Some(&2), false), None);
    assert!(policy::temporary_outputs::<(), _>(false, || panic!()).is_err());
    assert_eq!(
        policy::outputs_absent(3, |i| match i {
            0 => Ok(true),
            1 => Err("IO"),
            _ => panic!(),
        }),
        Err("IO")
    );
    assert_eq!(policy::outputs_absent(0, |_| panic!()), Ok::<_, ()>(true));
    assert_eq!(
        policy::outputs_absent(2, |i| Ok(i == 1)),
        Ok::<_, ()>(false)
    );
    assert!(policy::generated_identity(Ok(true), || Ok(false)).is_err());
    policy::generated_identity(Ok(false), || panic!()).unwrap();
    assert!(policy::accept_attempt(false, true).is_err());
    assert_eq!(policy::accept_attempt(true, false), Ok(false));
    assert_eq!(policy::drain_result(0, || panic!()), Ok(()));
    assert_eq!(
        policy::drain_result(2, || "a; b".into()),
        Err("a; b".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rolling_terminal_requires_save_before_release_and_recovery_needs_both_guards() {
    assert_eq!(
        policy::rolling_deadline(u64::MAX, 1, None, "overflow"),
        Err("overflow")
    );
    assert_eq!(
        policy::rolling_deadline(u64::MAX, 1, Some(7), "overflow"),
        Ok(7)
    );
    assert_eq!(
        policy::allocation_report(false, Some("publish"), Some(1)),
        Err("publish".into())
    );
    assert!(policy::allocation_report::<u8>(true, None, None).is_err());
    let mut slot = None;
    assert!(policy::terminal_once(&mut slot, || Err("clock".into())).is_err());
    assert!(slot.is_none());
    policy::terminal_once(&mut slot, || Ok(3)).unwrap();
    assert!(policy::terminal_once(&mut slot, || panic!()).is_err());
    assert_eq!(slot, Some(3));
    let mut lease = Some(9);
    assert_eq!(
        policy::publish_terminal(slot, &mut lease, |_| Err("save")),
        Err("save")
    );
    assert_eq!(lease, Some(9));
    policy::publish_terminal(slot, &mut lease, |s| {
        assert_eq!(s, Some(3));
        Ok::<_, ()>(())
    })
    .unwrap();
    assert_eq!(lease, None);
    assert!(policy::staged_binding("chrono-retained-producer-object/v1", true, false).is_err());
    assert_eq!(
        policy::staged_rights(Ok(None), || panic!()),
        Ok::<Option<(u8, u8)>, ()>(None)
    );
    assert_eq!(
        policy::staged_rights(Ok(Some(4)), || Ok(None)),
        Ok::<Option<(u8, u8)>, ()>(None)
    );
    assert_eq!(
        policy::staged_rights(Ok(Some(4)), || Err("gate")),
        Err::<Option<(i32, i32)>, _>("gate")
    );
    assert_eq!(
        policy::staged_rights(Ok(Some(4)), || Ok(Some(5))),
        Ok::<_, ()>(Some((4, 5)))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn temporary_host_rejects_before_creation_and_keeps_originals_on_drop() {
    use chrono_worktree::TemporaryHost;
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap().join("fixtures");
    let allocate = |prefix| TemporaryHost::allocate(&root, "tests", &["target/".into()], prefix);
    for prefix in ["a/b", "a\\b", "a\0b"] {
        assert_eq!(
            allocate(prefix).err().unwrap(),
            "temporary allocation prefix must be one literal name"
        );
        assert!(!root.exists());
    }
    let mut host = allocate("run-").unwrap();
    let path = host.path().to_owned();
    let original = path.join("evidence");
    fs::write(&original, b"before").unwrap();
    assert_eq!(
        host.finish(false).unwrap_err(),
        "allocation has no whole-directory ownership"
    );
    drop(host.capability().unwrap());
    drop(host);
    assert_eq!(fs::read(&original).unwrap(), b"before");
    assert!(root.join("objects.json").is_file());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_registration_rejects_duplicate_before_decoding_the_second_value() {
    use chrono_worktree::RetainedArtifact;
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let allocation = root.join("run");
    fs::create_dir(&allocation).unwrap();
    let artifact = RetainedArtifact::begin(
        &root,
        "runs",
        &allocation,
        &["target/".into()],
        "read",
        "original",
    )
    .unwrap();
    drop(artifact);
    let file = fs::read_dir(root.join("producer-records"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let original = fs::read_to_string(&file).unwrap();
    let duplicate = "duplicate JSON member key";
    for (field, bad, expected) in [
        ("generated", r#"{"key":"ok","key":[]}"#, duplicate),
        (
            "evidence",
            r#"{"outer":{"key":false,"key":true}}"#,
            duplicate,
        ),
        (
            "generated",
            "[]",
            "expected a map without duplicate members",
        ),
    ] {
        let start = original.find(&format!("\"{field}\"")).unwrap();
        let offset = start + original[start..].find("{}").unwrap();
        let mut bytes = original.clone();
        bytes.replace_range(offset..offset + 2, bad);
        fs::write(&file, &bytes).unwrap();
        let error = RetainedArtifact::resume(&root, "runs", &allocation)
            .err()
            .unwrap();
        assert!(error.contains(expected), "{error}");
        assert_eq!(fs::read_to_string(&file).unwrap(), bytes);
    }
    fs::write(&file, original).unwrap();
    RetainedArtifact::resume(&root, "runs", &allocation).unwrap();
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_capture_retains_requests_streams_and_only_actual_joins() {
    use chrono_worktree::TemporaryHost;
    use serde_json::{Value, json};
    use std::process::Command;
    let mock = env!("CARGO_BIN_EXE_mock-worktree-child");
    for (bind, input, fail) in [
        (true, None, false),
        (false, None, false),
        (false, Some(&b""[..]), false),
        (false, Some(&b"\0\xffa"[..]), false),
        (false, Some(&b"keep"[..]), true),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().canonicalize().unwrap();
        let host = TemporaryHost::allocate(&dir, "tests", &["target/".into()], "run-").unwrap();
        let root = host.path();
        let program = if fail {
            dir.join("missing-mock")
        } else {
            mock.into()
        };
        let mut command = Command::new(&program);
        command.arg("streams");
        let out = match input {
            Some(bytes) => TemporaryHost::capture_bound_input(root, &mut command, bytes),
            None if bind => host.capture_output(&mut command),
            None => TemporaryHost::capture_bound_output(root, &mut command),
        };
        let mut entries =
            fs::read_dir(root.join(".chrono-harness/state/command-captures")).unwrap();
        let capture = entries.next().unwrap().unwrap().path();
        assert!(entries.next().is_none());
        let read = |name: &str| -> Value {
            serde_json::from_slice(&fs::read(capture.join(name)).unwrap()).unwrap()
        };
        let intent = read("intent.json");
        assert_eq!(intent["program"], json!(program));
        assert_eq!(intent["argv"], json!(["streams"]));
        assert_eq!(intent["task_completion"], "not-claimed");
        if bind {
            assert_eq!(
                intent["explicit_environment_sha256"]["TMPDIR"],
                hex::encode(Sha256::digest(root.as_os_str().as_encoded_bytes()))
            );
        }
        let stdin = capture.join("stdin.bytes");
        if let Some(bytes) = input {
            assert_eq!(fs::read(stdin).unwrap(), bytes);
            assert_eq!(
                intent["stdin"],
                json!({"path":"stdin.bytes","length":bytes.len(),"sha256":hex::encode(Sha256::digest(bytes))})
            );
        } else {
            assert_eq!(intent["stdin"], Value::Null);
            assert!(!stdin.exists());
        }
        let stdout = fs::read(capture.join("stdout.bytes")).unwrap();
        let stderr = fs::read(capture.join("stderr.bytes")).unwrap();
        if fail {
            assert!(out.is_err());
            assert!(stdout.is_empty() && stderr.is_empty());
            assert!(!capture.join("started.json").exists());
            assert!(!capture.join("result.json").exists());
            continue;
        }
        let out = out.unwrap();
        assert_eq!(stdout, input.unwrap_or_default());
        assert_eq!(stderr, [0xff, 0xfe]);
        assert_eq!((out.stdout, out.stderr), (stdout, stderr));
        assert_eq!(out.status.code(), Some(7));
        let started = read("started.json");
        let result = read("result.json");
        assert!(started["child_pid"].as_u64().unwrap() > 0);
        assert_eq!(started["child_pid"], result["child_pid"]);
        assert_eq!(result["exit_code"], 7);
        assert_eq!(result["joined"], true);
        assert_eq!(result["task_completion"], "not-claimed");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_input_and_join_keep_wait_errors_ahead_of_pid_publication() {
    use std::cell::Cell;
    assert_eq!(
        policy::capture_streams(|| Err::<u8, _>("stdout"), || panic!()),
        Err("stdout")
    );
    assert_eq!(
        policy::capture_streams(|| Ok(7), || Err("stderr")),
        Err("stderr")
    );
    let calls = Cell::new(0);
    for (started, joined, want) in [
        (Ok(1), Ok(3), Ok(3)),
        (Err("pid"), Ok(4), Err("pid")),
        (Err("pid"), Err("wait"), Err("wait")),
        (Ok(0), Err("wait"), Err("wait")),
    ] {
        assert_eq!(
            policy::join_capture(started, || {
                calls.set(calls.get() + 1);
                joined
            }),
            want
        );
    }
    assert_eq!(calls.get(), 4);
    assert_eq!(
        policy::capture_stdin(None, |_| panic!(), || 7),
        Ok::<_, ()>(7)
    );
    assert_eq!(
        policy::capture_stdin(Some(b""), |b| Ok::<_, ()>(b.len()), || panic!()),
        Ok(0)
    );
    assert_eq!(
        policy::capture_stdin(
            Some(b"ab"),
            |b| {
                assert_eq!(b, b"ab");
                Err("sync")
            },
            || panic!()
        ),
        Err::<usize, _>("sync")
    );
    assert_eq!(
        policy::stable_allocation::<usize, _>(None, |_| panic!()).unwrap_err(),
        "temporary allocation was handed off"
    );
    assert_eq!(
        policy::stable_allocation(Some(&1), |_| Err("moved".into())).unwrap_err(),
        "moved"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_policy_and_roots_require_one_owner_and_exact_identity() {
    assert!(policy::producer_ownership(false, false, true).is_err());
    assert!(policy::producer_ownership(true, false, true).is_err());
    policy::producer_ownership(true, true, true).unwrap();
    assert!(policy::unique_operation(true, true, 3, |i| i == 1));
    assert!(!policy::unique_operation(true, true, 3, |i| {
        assert!(i < 2);
        true
    }));
    assert!(!policy::unique_operation(true, true, 0, |_| panic!()));
    assert!(!policy::unique_operation(false, true, 1, |_| panic!()));
    assert!(!policy::retained_directory(
        true, true, true, false, true, false, true
    ));
    assert!(policy::retained_directory(
        true, true, true, false, false, false, true
    ));
    assert_eq!(
        policy::source_identity(false, || panic!(), "missing", "wrong"),
        Err("missing")
    );
    assert_eq!(
        policy::source_identity(true, || Ok(false), "missing", "wrong"),
        Err("wrong")
    );
    assert_eq!(
        policy::source_identity(true, || Err("git"), "missing", "wrong"),
        Err("git")
    );
    assert_eq!(policy::registered_namespace(false, || panic!()), Ok(false));
    assert_eq!(
        policy::recover_before_open(Some("one"), || panic!()),
        Ok(())
    );
    assert_eq!(
        policy::recover_before_open(None, || Err("recover".into())),
        Err("recover".into())
    );
}

#[cfg(not(verus_keep_ghost))]
fn scoped_producer(root: &std::path::Path, attachments: &str) -> std::path::PathBuf {
    scoped_git_case(root, attachments, false, 0, false)
}

#[cfg(not(verus_keep_ghost))]
fn scoped_git_case(
    root: &std::path::Path,
    attachments: &str,
    redirected: bool,
    git_exit: u8,
    separate_producers: bool,
) -> std::path::PathBuf {
    use serde_json::json;
    use std::os::unix::fs::MetadataExt;
    let config = ".chrono-harness/worktree.json";
    let policy = ".chrono-harness/cleanup.json";
    let entry = ".chrono-harness/config.json";
    let reports = ".chrono-harness/state/reports/";
    let state = ".chrono-harness/state/cleanup/";
    let objects = ".chrono-harness/state/objects/";
    let git = env!("CARGO_BIN_EXE_mock-publication-git");
    let mut settings = json!({"schema":"chrono-worktree-config/v3","host_config":entry,"automatic_cleanup":policy,
        "remote":"origin","git":{"program":git},"environment":{"inherit":[],"values":{"HOME":root}},
        "timeout_seconds":30,"output_limit_bytes":1048576,"report_directory":reports});
    if redirected {
        settings["environment"]["values"]["GIT_OBJECT_DIRECTORY"] = json!("/another/store");
    }
    let mut cleanup = json!({"schema":"chrono-worktree-automatic-cleanup/v2","coordinator_root":"git-main-worktree",
        "state_directory":state,"retained_ref":"refs/heads/dev","retention":"ancestor",
        "remove_branch":false,"allow_evidence_disposal":false,
        "artifacts":[{"path":objects,"disposition":"evidence-retain"}],
        "main_cache_only":true,
        "retained_producers":[{"id":"runs","directory":format!("{objects}runs/"),"temporary":true,
            "operations":["test.ok","test.fail","test.replace","test.both"],
            "generated_outputs":["target/"],"rolling_directory":{"success_keep_seconds":0,
            "failure_keep_seconds":86400,"interrupted_keep_seconds":3600,"metadata_keep_seconds":86400}}]});
    if separate_producers {
        let mut other = cleanup["retained_producers"][0].clone();
        other["id"] = json!("other");
        other["directory"] = json!(format!("{objects}other/"));
        other["operations"] = json!(["test.ok.extra", "test.other"]);
        cleanup["retained_producers"]
            .as_array_mut()
            .unwrap()
            .insert(0, other);
    }
    let host = json!({"schema_version":5,
        "tools":[{"id":"child","program":env!("CARGO_BIN_EXE_mock-worktree-child")}],
        "protocol":{"timeout_seconds":30,"stdout_limit_bytes":1048576},
        "environment":{"inherit":[],"values":{}},
        "registries":{"judges":"judges","projects":"projects","filemap":"files","workflow":"workflow"},
        "artifacts":[{"path":reports,"tracked":false},{"path":state,"tracked":false},{"path":objects,"tracked":false}]});
    fs::create_dir_all(root.join(".git")).unwrap();
    fs::create_dir_all(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(config), settings.to_string()).unwrap();
    fs::write(root.join(policy), cleanup.to_string()).unwrap();
    let id = |path: &std::path::Path| {
        let m = path.metadata().unwrap();
        format!("{}:{}", m.dev(), m.ino())
    };
    let digest = |path: &str| hex::encode(Sha256::digest(fs::read(root.join(path)).unwrap()));
    let scope = root.parent().unwrap().join("scope.json");
    fs::write(
        &scope,
        json!({"schema":"chrono-worktree-scope/v1","roots":[root],"owners":[{
        "root":root,"root_id":id(root),"common_id":id(&root.join(".git")),
        "config_sha256":digest(config),"cleanup_sha256":digest(policy)}]})
        .to_string(),
    )
    .unwrap();
    let head = "a".repeat(64);
    let step = |args: &[&str], stdin: &str, stdout: &str, exit: u8| {
        let mut argv = vec!["--no-replace-objects"];
        if args == ["--version"] {
            argv.clear();
        }
        argv.extend(args);
        json!({"call":{"cwd":root,"argv":argv,"stdin":stdin},"stdout":stdout,"exit":exit})
    };
    let mut check = String::new();
    let mut headers = String::new();
    let mut input = String::new();
    let mut data = String::new();
    for (path, doc) in [
        ("judges", json!({})),
        (
            "projects",
            json!({"scripts":[],"projects":[{"actions":{
                "ok":{"operation":"test.ok","tool":"child","argv":["temporary-result","0"]},
                "fail":{"operation":"test.fail","tool":"child","argv":["temporary-result","7"]},
                "replace":{"operation":"test.replace","tool":"child","argv":["temporary-result","0","replace"]},
                "both":{"operation":"test.both","tool":"child","argv":["temporary-result","7","replace"]},
                "other":{"operation":"test.other","tool":"child","argv":["temporary-result","0"]},
                "plain":{"operation":"test.plain","tool":"child","argv":["streams"]}
            }}]}),
        ),
        ("files", json!({"files":[{"path":config},{"path":policy}]})),
        ("workflow", json!({"target_branch":"dev"})),
    ] {
        let bytes = doc.to_string();
        let oid = hex::encode(Sha256::digest(format!("blob {}\0{bytes}", bytes.len())));
        let header = format!("{oid} blob {}\n", bytes.len());
        check.push_str(&format!("{head}:{path}\n"));
        headers.push_str(&header);
        input.push_str(&format!("{oid}\n"));
        data.push_str(&format!("{header}{bytes}\n"));
    }
    let inventory = format!(
        "worktree {}\0HEAD {head}\0branch refs/heads/dev\0\0{attachments}",
        root.display()
    );
    let identity = format!(
        "{}\n.git\n{}\n{head}\nrefs/heads/dev\n",
        root.display(),
        root.join(".git").display()
    );
    let mut replies = vec![
        step(&["--version"], "", "git version 2.49.0\n", 0),
        step(
            &["rev-parse", "--verify", "--end-of-options", "HEAD"],
            "",
            &head,
            0,
        ),
        step(
            &["worktree", "list", "--porcelain", "-z"],
            "",
            &inventory,
            0,
        ),
        step(&["check-ref-format", "refs/heads/dev"], "", "", 0),
        step(&["symbolic-ref", "--quiet", "refs/heads/dev"], "", "", 1),
        step(
            &[
                "rev-parse",
                "--show-toplevel",
                "--git-common-dir",
                "--absolute-git-dir",
                "HEAD",
                "--symbolic-full-name",
                "HEAD",
            ],
            "",
            &identity,
            0,
        ),
        step(&["cat-file", "--batch-check"], &check, &headers, 0),
        step(&["cat-file", "--batch"], &input, &data, 0),
    ];
    let mut maintenance = step(
        &[
            "maintenance",
            "run",
            "--quiet",
            "--task=loose-objects",
            "--task=incremental-repack",
        ],
        "",
        "",
        git_exit,
    );
    if git_exit != 0 {
        maintenance["stderr"] = json!("cannot write pack");
    }
    replies.push(maintenance);
    let trash = ".chrono-harness/state/objects/runs/rolling-disposals";
    replies.extend([
        step(
            &["ls-tree", "-rz", "--full-tree", &head],
            "",
            &format!("100644 blob {head}\t{config}\x00100644 blob {head}\t{policy}\0"),
            0,
        ),
        step(&["ls-files", "-z"], "", &format!("{config}\0{policy}\0"), 0),
        step(
            &["--literal-pathspecs", "ls-files", "-z", "--", trash],
            "",
            "",
            0,
        ),
        step(
            &[
                "--literal-pathspecs",
                "diff",
                "--cached",
                "--name-only",
                "-z",
                "--no-renames",
                "--ignore-submodules=none",
                "--diff-filter=D",
                "--",
                trash,
            ],
            "",
            "",
            0,
        ),
    ]);
    for (path, doc) in [(config, settings), (policy, cleanup), (entry, host)] {
        replies.push(step(
            &["show", &format!("{head}:{path}")],
            "",
            &doc.to_string(),
            0,
        ));
    }
    fs::write(
        root.join("git-plan"),
        json!([{"replies":replies}]).to_string(),
    )
    .unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    scope
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn read_only_companions_keep_audit_gaps_and_never_acquire_custody() {
    use serde_json::{Value, json};
    let mut strict_trace = Vec::new();
    for case in [
        "strict",
        "routine",
        "manual",
        "producer",
        "failed",
        "drift",
        "outside",
        "broken",
        "read-error",
        "replace",
        "last-scan",
        "empty",
        "prunable",
        "several",
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let base = tmp.path().canonicalize().unwrap();
        let root = base.join("primary");
        let linked = base.join("task");
        let meta = root.join(".git/worktrees/external");
        let attachments = if case == "several" { 3 } else { 1 };
        let extra = if case == "prunable" {
            "prunable stale\0"
        } else {
            ""
        };
        let mut inventory = format!(
            "worktree {}\0HEAD {COMMIT}\0detached\0{extra}\0",
            linked.display()
        );
        let mut roots = vec![root.clone(), linked.clone()];
        for n in 1..attachments {
            let next = base.join(format!("task-{n}"));
            let metadata = root.join(format!(".git/worktrees/other-{n}"));
            fs::create_dir_all(&next).unwrap();
            fs::create_dir_all(&metadata).unwrap();
            fs::write(
                next.join(".git"),
                format!("gitdir: {}\n", metadata.display()),
            )
            .unwrap();
            fs::write(
                metadata.join("gitdir"),
                format!("{}/.git\n", next.display()),
            )
            .unwrap();
            fs::write(metadata.join("commondir"), "../..\n").unwrap();
            inventory.push_str(&format!(
                "worktree {}\0HEAD {COMMIT}\0branch refs/heads/task-{n}\0\0",
                next.display()
            ));
            roots.push(next);
        }
        let scope = scoped_git_case(
            &root,
            &inventory,
            false,
            if case == "failed" { 7 } else { 0 },
            false,
        );
        fs::create_dir_all(&meta).unwrap();
        fs::create_dir_all(linked.join(".chrono-harness")).unwrap();
        let marker = format!("gitdir: {}\n", meta.display());
        fs::write(linked.join(".git"), &marker).unwrap();
        fs::write(meta.join("gitdir"), format!("{}/.git\n", linked.display())).unwrap();
        fs::write(meta.join("commondir"), "../..\n").unwrap();
        let policy = linked.join(".chrono-harness/cleanup.json");
        fs::write(&policy, b"untrusted configuration").unwrap();
        let record = root
            .join(".chrono-harness/state/cleanup/enrollments")
            .join(hex::encode(Sha256::digest(
                linked.as_os_str().as_encoded_bytes(),
            )));
        if case == "broken" {
            fs::create_dir_all(&record).unwrap();
            fs::write(record.join("ledger.json"), b"{").unwrap();
        }
        if case == "empty" {
            fs::create_dir_all(&record).unwrap();
            let lease =
                policy::Lease::acquire(&record.join("metadata.lease"), None, true, true, None)
                    .unwrap()
                    .unwrap();
            fs::write(record.join("owner.json"), json!({"schema":"chrono-worktree-enrollment-owner/v2",
                "admission_id":lease.id(),"coordinator_root":root,"common":root.join(".git"),"path":linked}).to_string()).unwrap();
            fs::write(record.join("ledger.json"), json!({"schema":"chrono-worktree-enrollment-state/v2",
                "admission_id":lease.id(),"coordinator_root":root,"common":root.join(".git"),"entries":[]}).to_string()).unwrap();
        }
        if case != "producer" {
            let store = root.join(".chrono-harness/state/objects/runs");
            let dir = store.join("job");
            fs::create_dir_all(dir.join("target")).unwrap();
            let output = chrono_worktree::RetainedArtifact::begin(
                &store,
                "runs",
                &dir,
                &["target/".into()],
                "reader",
                "result",
            )
            .unwrap();
            for name in ["stdout.bin", "stderr.bin", "binding.json"] {
                fs::write(dir.join(name), b"held").unwrap();
            }
            output.seal().unwrap();
        }
        let plan = root.join("git-plan");
        let mut git: Value = serde_json::from_slice(&fs::read(&plan).unwrap()).unwrap();
        let replies = git[0]["replies"].as_array_mut().unwrap();
        let mut identity = replies
            .iter()
            .find(|r| r["call"]["argv"][2] == "--show-toplevel")
            .unwrap()
            .clone();
        identity["call"]["cwd"] = json!(linked);
        let common = if case == "drift" {
            meta.clone()
        } else {
            root.join(".git")
        };
        identity["stdout"] = json!(format!(
            "{}\n{}\n{}\n{COMMIT}\nHEAD\n",
            linked.display(),
            common.display(),
            meta.display()
        ));
        if case == "read-error" {
            identity["exit"] = json!(128);
            identity["stderr"] = json!("cannot read checkout");
        }
        for n in 1..attachments {
            let mut observation = identity.clone();
            observation["call"]["cwd"] = json!(roots[n + 1]);
            observation["stdout"] = json!(format!(
                "{}\n{}\n{}/.git/worktrees/other-{n}\n{COMMIT}\nrefs/heads/task-{n}\n",
                roots[n + 1].display(),
                common.display(),
                root.display()
            ));
            replies.push(observation);
        }
        replies.push(identity);
        fs::write(&plan, git.to_string()).unwrap();
        let mut doc: Value = serde_json::from_slice(&fs::read(&scope).unwrap()).unwrap();
        if case != "outside" {
            doc["roots"] = json!(roots);
        }
        if case != "strict" {
            doc["read_only_companions"] = json!(true);
        }
        if case == "several" {
            // A selected linked slot still needs enrollment and terminal custody.
            doc["owners"][0]["expire_linked_check_slots"] =
                json!([".chrono-harness/state/collection/check.json"]);
        }
        let bytes = doc.to_string();
        fs::write(&scope, &bytes).unwrap();
        let mut args = vec![
            "maintain".into(),
            "--host-root".into(),
            root.display().to_string(),
            "--scope".into(),
            scope.display().to_string(),
        ];
        if case != "manual" {
            args.extend(["--scope-sha256".into(), hex::encode(Sha256::digest(&bytes))]);
        }
        // Fix independent report expiry to the same branch for command comparisons.
        // Without a live reader it may reopen metadata for each enrolled address.
        let reader = matches!(case, "strict" | "routine" | "manual" | "several").then(|| {
            let reports = root.join(".chrono-harness/state/reports");
            fs::create_dir_all(&reports).unwrap();
            policy::DirectoryLease::shared(&reports).unwrap()
        });
        let began = std::time::Instant::now();
        let result = if matches!(case, "replace" | "last-scan") {
            let marker = linked.join(".git");
            let backup = base.join("original");
            let first = root.join(".git");
            let mut seen = 0;
            chrono_worktree::with_maintenance_observer(
                move |kind, path| {
                    if kind == "scope-entry" && path == first {
                        seen += 1;
                    }
                    let trigger = if case == "replace" {
                        kind == "disposition"
                    } else {
                        seen == 2
                    };
                    if trigger && !backup.exists() {
                        fs::rename(&marker, &backup).unwrap();
                        fs::copy(&backup, &marker).unwrap();
                    }
                },
                || chrono_worktree::run(&args),
            )
        } else {
            chrono_worktree::run(&args)
        };
        let elapsed = began.elapsed();
        let trace = fs::read_to_string(root.join("git-trace")).unwrap();
        let calls = trace.lines().count();
        eprintln!(
            "{case} elapsed={:?} calls={calls} parent_bytes={}",
            elapsed,
            result.stdout.len()
        );
        let success = matches!(case, "routine" | "several");
        assert_eq!(
            result.exit_code,
            if success { 0 } else { 2 },
            "{case} {} {}",
            result.stderr,
            result.stdout
        );
        let parent: Value = serde_json::from_str(&result.stdout).expect(&result.stderr);
        let scan = &parent["maintenance_scope"];
        assert_eq!(scan["complete"], false);
        assert_eq!(scan["managed_success"], success);
        assert_eq!(
            scan["read_only_companions"],
            !matches!(case, "manual" | "strict")
        );
        let action = &scan["owners"][0];
        if case == "outside" {
            assert_eq!(action["action"], "not-established");
            assert_eq!(calls, 1);
            assert_eq!(
                serde_json::from_str::<Value>(&trace).unwrap(),
                json!({"cwd":root,"argv":["--version"],"stdin":""})
            );
            continue;
        }
        let child = read_scoped_receipt(&root, &action["receipt"]);
        assert_eq!(action["complete"], false);
        assert_eq!(child["owned_work_joined"], true);
        let descriptor = &child["complete_inventory"];
        assert_eq!(descriptor["status"], "incomplete");
        assert_eq!(descriptor["member_enumeration_complete"], false);
        assert_eq!(descriptor["measurements_complete"], false);
        assert_eq!(descriptor["publication_complete"], true);
        let raw = fs::read(root.join(descriptor["path"].as_str().unwrap())).unwrap();
        assert_eq!(
            descriptor["receipt"]["sha256"],
            hex::encode(Sha256::digest(&raw))
        );
        let records: Vec<Value> = std::str::from_utf8(&raw)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert!(
            records
                .iter()
                .any(|row| row["kind"] == "unknown-declarations" && row["scope"] == json!(linked))
        );
        if let Some(reader) = &reader {
            reader.stable().unwrap();
            assert_eq!(
                child["standalone_report_retention"]["status"],
                "active-publishers"
            );
            assert_eq!(child["status"], "maintained", "{child}");
            let commands: Vec<Value> = trace
                .lines()
                .map(|line| {
                    let mut call = serde_json::from_str::<Value>(line).unwrap();
                    let cwd = std::path::Path::new(call["cwd"].as_str().unwrap());
                    call["cwd"] = json!(cwd.strip_prefix(&base).unwrap());
                    call
                })
                .collect();
            if case == "strict" {
                strict_trace = commands;
            } else if case == "several" {
                assert_eq!(calls, strict_trace.len() + 6);
            } else {
                assert_eq!(commands, strict_trace, "{case}");
            }
        }
        if case == "routine" {
            assert_eq!(action["inventory"]["read_only_companions"], json!([linked]));
            assert_eq!(parent["status"], "maintained");
            assert_eq!(descriptor["physical_release_bytes"], Value::Null);
            let commands: Vec<Value> = trace
                .lines()
                .map(|line| serde_json::from_str::<Value>(line).unwrap())
                .filter(|row| row["cwd"] == json!(linked))
                .collect();
            assert_eq!(commands.len(), 3);
            assert!(
                commands
                    .iter()
                    .all(|row| row["argv"][1] == "rev-parse" && row["stdin"] == "")
            );
            assert!(records.iter().any(|row| row["kind"] == "worktree-action"
                && row["path"] == json!(linked)
                && row["execution"] == "not-executed"));
        }
        if case == "last-scan" {
            assert_eq!(action["inventory"]["read_only_companions"], json!([linked]));
            assert_eq!(scan["remaining"]["errors"][0]["path"], json!(linked));
            assert_eq!(scan["remaining"]["errors"][0]["action"], "preserved");
            let resumed = chrono_worktree::run(&args);
            assert_eq!(resumed.exit_code, 0, "{}", resumed.stdout);
            let fresh: Value = serde_json::from_str(&resumed.stdout).unwrap();
            assert_eq!(fresh["maintenance_scope"]["complete"], false);
            assert_eq!(fresh["maintenance_scope"]["managed_success"], true);
            assert_ne!(fresh["report_path"], parent["report_path"]);
            assert_eq!(read_scoped_receipt(&root, &action["receipt"]), child);
        }
        if case == "several" {
            assert_eq!(
                action["inventory"]["read_only_companions"],
                json!(roots[1..])
            );
            assert!(
                child["drain"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .all(|row| { roots[1..].iter().all(|path| row["path"] != json!(path)) })
            );
        }
        if case == "producer" {
            assert!(
                records
                    .iter()
                    .any(|r| r["kind"] == "unknown-declarations" && r["scope"] == "runs")
            );
        }
        if case == "failed" {
            assert_eq!(child["git_compaction"]["status"], "failed");
        }
        if case == "broken" {
            assert_eq!(fs::read(record.join("ledger.json")).unwrap(), b"{");
        } else if case == "empty" {
            assert!(record.join("ledger.json").is_file());
        } else {
            assert!(!record.exists());
        }
        if matches!(case, "replace" | "last-scan") {
            assert!(base.join("original").is_file());
        }
        if case == "empty" {
            assert!(
                descriptor["errors"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|e| e.as_str().unwrap().contains("checkout-binding"))
            );
        }
        assert_eq!(fs::read(&policy).unwrap(), b"untrusted configuration");
        assert_eq!(fs::read_to_string(linked.join(".git")).unwrap(), marker);
        assert!(
            child["drain"]
                .as_array()
                .unwrap()
                .iter()
                .all(|row| row["path"] != json!(linked))
        );
        assert!(
            child["linked_output_retention"]
                .as_array()
                .unwrap()
                .is_empty()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
fn scoped_owner_result(root: &std::path::Path, scope: &std::path::Path) -> serde_json::Value {
    let began = std::time::Instant::now();
    let result = chrono_worktree::run(&[
        "maintain".into(),
        "--host-root".into(),
        root.display().to_string(),
        "--scope".into(),
        scope.display().to_string(),
    ]);
    let elapsed = began.elapsed();
    assert_eq!(result.exit_code, 2, "{}", result.stdout);
    let parent: serde_json::Value = serde_json::from_str(&result.stdout).expect(&result.stderr);
    let action = &parent["maintenance_scope"]["owners"][0];
    assert_eq!(action["complete"], false, "{action}");
    let child = read_scoped_receipt(root, &action["receipt"]);
    eprintln!(
        "scoped owner elapsed={elapsed:?}, report={} bytes, joined={}",
        child.to_string().len(),
        child["owned_work_joined"]
    );
    child
}

#[cfg(not(verus_keep_ghost))]
fn read_scoped_receipt(root: &std::path::Path, receipt: &serde_json::Value) -> serde_json::Value {
    let bytes = fs::read(root.join(receipt["path"].as_str().expect(&receipt.to_string()))).unwrap();
    assert_eq!(receipt["sha256"], hex::encode(Sha256::digest(&bytes)));
    serde_json::from_slice(&bytes).unwrap()
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rolling_managed_operation_hands_off_command_outcomes() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap().join("primary");
    scoped_git_case(&root, "", false, 0, true);
    for (operation, code, owner) in [
        ("test.ok", 0, Some("runs")),
        ("test.fail", 7, Some("runs")),
        ("test.other", 0, Some("other")),
        ("test.plain", 7, None),
    ] {
        let result = chrono_worktree::run(&[
            "use".into(),
            "--host-root".into(),
            root.display().to_string(),
            "--operation".into(),
            operation.into(),
        ]);
        let report: serde_json::Value = serde_json::from_str(&result.stdout).expect(&result.stderr);
        assert_eq!(
            result.exit_code,
            if code == 0 { 0 } else { 2 },
            "{}",
            report["error"]
        );
        // The pending reference belongs to this checkout, including when the
        // command fails or has no artifact producer. Read it before recovery.
        let key = hex::encode(Sha256::digest(root.as_os_str().as_encoded_bytes()));
        let ledger: serde_json::Value = serde_json::from_slice(
            &fs::read(
                root.join(".chrono-harness/state/cleanup/enrollments")
                    .join(key)
                    .join("ledger.json"),
            )
            .unwrap(),
        )
        .unwrap();
        let row = ledger["entries"].as_array().unwrap().last().unwrap();
        assert_eq!(row["path"], serde_json::json!(root));
        assert_eq!(row["uses"], serde_json::json!([]));
        let usage = &report["managed_use_receipt"];
        let completed = &row["enrollment"]["completed_uses"];
        assert_eq!(completed.as_array().and_then(|v| v.last()), Some(usage));
        let original = read_scoped_receipt(&root, usage);
        assert_eq!(original["operation"], operation);
        assert_eq!(original["report_path"], report["report_path"]);
        assert_eq!(original["process"], report["managed_process"]);
        assert_eq!(
            original["managed_process_original"],
            report["managed_process_original"]
        );
        let artifact = &report["artifact_directory"];
        let Some(owner) = owner else {
            assert!(report.get("artifact_directory").is_none(), "{report}");
            assert_eq!(report["managed_process"]["exit_code"], code);
            continue;
        };
        assert_eq!(artifact["producer"], owner, "{}", report["error"]);
        let path = std::path::Path::new(artifact["path"].as_str().unwrap());
        assert!(
            path.starts_with(root.join(".chrono-harness/state/objects").join(owner)),
            "{path:?}"
        );
        assert_eq!(
            fs::read_to_string(path.join("result")).unwrap(),
            code.to_string()
        );
        assert_eq!(artifact["handoff"]["status"], "finished");
        let handoff: serde_json::Value = serde_json::from_slice(
            &fs::read(root.join(artifact["handoff"]["report_path"].as_str().unwrap())).unwrap(),
        )
        .unwrap();
        assert_eq!(handoff["disposal"], "not-attempted");
        let object = rolling_record(path);
        assert_eq!(object["rolling"]["terminal"]["failed"], code != 0);
        assert_eq!(object["rolling"]["disposed"], false);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_use_preserves_both_failures_when_the_artifact_directory_changes() {
    let changed = "producer artifact identity changed; preserve object";
    for (operation, code) in [("test.replace", 0), ("test.both", 7)] {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap().join("primary");
        scoped_git_case(&root, "", false, 0, true);
        fs::write(root.join("replace-run"), []).unwrap();
        let result = chrono_worktree::run(&[
            "use".into(),
            "--host-root".into(),
            root.display().to_string(),
            "--operation".into(),
            operation.into(),
        ]);
        let report: serde_json::Value = serde_json::from_str(&result.stdout).expect(&result.stderr);
        assert_eq!(report["managed_process"]["exit_code"], code, "{report}");
        let receipt = read_scoped_receipt(&root, &report["managed_use_receipt"]);
        assert_eq!(receipt["operation"], operation);
        assert_eq!(receipt["process"], report["managed_process"]);
        assert_eq!(
            receipt["managed_process_original"],
            report["managed_process_original"]
        );
        let artifact = &report["artifact_directory"];
        let handoff = &artifact["handoff"];
        assert_eq!(handoff["status"], "failed", "{report}");
        assert_eq!(handoff["error"], changed);
        let saved: serde_json::Value = serde_json::from_slice(
            &fs::read(root.join(handoff["report_path"].as_str().unwrap())).unwrap(),
        )
        .unwrap();
        assert_eq!(saved["status"], "failed");
        assert_eq!(saved["error"], changed);
        assert_eq!(
            fs::read_to_string(root.join("original-run/result")).unwrap(),
            code.to_string()
        );
        let path = std::path::Path::new(artifact["path"].as_str().unwrap());
        assert!(rolling_record(path)["rolling"]["terminal"].is_null());
        assert_eq!(result.exit_code, 2, "artifact handoff failure was lost");
        assert_eq!(report["status"], "failed");
        if code == 0 {
            assert!(report.get("managed_command_failed").is_none());
            assert_eq!(
                report["error"],
                format!("artifact directory handoff failed: \"{changed}\"")
            );
        } else {
            assert_eq!(report["managed_command_failed"], true);
            assert_eq!(
                report["error"],
                "registered managed command failed with exit 7: None"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn rolling_record(path: &std::path::Path) -> serde_json::Value {
    let key = hex::encode(Sha256::digest(path.file_name().unwrap().as_encoded_bytes()));
    let bytes = fs::read(
        path.parent()
            .unwrap()
            .join(format!("producer-records/{key}.json")),
    )
    .unwrap();
    serde_json::from_slice::<serde_json::Value>(&bytes).unwrap()["object"].clone()
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_scope_leases_survive_two_command_bindings_without_new_high_slots() {
    use chrono_worktree::TemporaryHost;
    use std::process::{Command, Stdio};
    if run_lease_test_in_child(
        "local_scope_leases_survive_two_command_bindings_without_new_high_slots",
    ) {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let host = TemporaryHost::allocate(&root, "tests", &["target/".into()], "run-").unwrap();
    // Twenty-seven independent leases fit 202..=254 once but not twice.
    let paths: Vec<_> = (0..27).map(|i| root.join(format!("lease-{i}"))).collect();
    let leases: Vec<_> = paths
        .iter()
        .map(|path| {
            policy::Lease::acquire(path, None, true, false, None)
                .unwrap()
                .unwrap()
        })
        .collect();
    let bind = || {
        let mut command = Command::new(env!("CARGO_BIN_EXE_mock-worktree-child"));
        command
            .arg("streams")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        host.bind_command(&mut command).unwrap();
        let list = command
            .get_envs()
            .find(|(key, _)| *key == "CHRONO_PROCESS_FDS")
            .unwrap()
            .1
            .unwrap()
            .to_str()
            .unwrap();
        let fds: Vec<i32> = list.split(',').map(|s| s.parse().unwrap()).collect();
        assert!(fds.iter().all(|fd| *fd >= 202 && *fd != 255));
        assert_eq!(
            fds.iter().collect::<std::collections::BTreeSet<_>>().len(),
            fds.len()
        );
        // Inherited handles precede the local scopes and need independent copies.
        let local = fds[fds.len() - paths.len()..].to_vec();
        (command, local)
    };
    let (first, a) = bind();
    let (second, b) = bind();
    assert_eq!(a, b, "repeated forwarding consumed new high descriptors");
    drop(host);
    drop(leases);
    drop(first);
    let child = std::thread::spawn(move || {
        let mut command = second;
        command.spawn().unwrap()
    })
    .join()
    .unwrap();
    let busy = paths.iter().all(|path| {
        policy::Lease::acquire(path, None, false, true, None)
            .unwrap()
            .is_none()
    });
    let result = child.wait_with_output().unwrap();
    assert!(busy);
    assert_eq!(result.status.code(), Some(7));
    assert_eq!(result.stderr, [0xff, 0xfe]);
    assert!(result.stdout.is_empty());
    for path in paths {
        assert!(
            policy::Lease::acquire(&path, None, false, true, None)
                .unwrap()
                .is_some()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rolling_interruption_releases_only_the_last_capability() {
    use chrono_worktree::TemporaryHost;
    use std::{
        io::{BufRead, BufReader},
        os::unix::process::ExitStatusExt,
        process::{Command, Stdio},
    };
    if run_lease_test_in_child("rolling_interruption_releases_only_the_last_capability") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap().join("primary");
    scoped_producer(&root, "");
    let child = env!("CARGO_BIN_EXE_mock-worktree-child");
    for killed_owner in [true, false] {
        let mut command = Command::new(child);
        command
            .current_dir(&root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped());
        let (mut worker, path) = if killed_owner {
            let mut worker = command.arg("temporary-owner").spawn().unwrap();
            let mut line = String::new();
            BufReader::new(worker.stdout.take().unwrap())
                .read_line(&mut line)
                .unwrap();
            (worker, std::path::PathBuf::from(line.trim_end()))
        } else {
            let host = TemporaryHost::registered_allocate(
                &root,
                ".chrono-harness/worktree.json",
                "runs",
                "parent-",
            )
            .unwrap();
            let path = host.path().to_owned();
            host.bind_command(&mut command).unwrap();
            let worker = command.arg("streams").spawn().unwrap();
            drop(host);
            (worker, path)
        };
        drop(command);
        let object = rolling_record(&path);
        let binding = &object["cache_lease"];
        let lease = path
            .parent()
            .unwrap()
            .join(binding["path"].as_str().unwrap());
        let exclusive =
            || policy::Lease::acquire(&lease, binding["id"].as_str(), false, true, None).unwrap();
        let busy = exclusive().is_none();
        worker.kill().unwrap();
        assert_eq!(worker.wait().unwrap().signal(), Some(9));
        assert!(busy && exclusive().is_some());
        assert_eq!(rolling_record(&path), object);
        assert!(object["rolling"]["terminal"].is_null() && path.is_dir());
    }
    let mut host = TemporaryHost::registered_allocate(
        &root,
        ".chrono-harness/worktree.json",
        "runs",
        "original-",
    )
    .unwrap();
    let original = root.join("held");
    fs::rename(host.path(), &original).unwrap();
    fs::create_dir(host.path()).unwrap();
    fs::write(host.path().join("foreign"), b"keep").unwrap();
    let failed = host.finish(false).unwrap();
    assert_eq!(failed["status"], "failed", "{failed}");
    assert!(rolling_record(host.path())["rolling"]["terminal"].is_null());
    assert!(host.capability().is_ok() && original.exists());
    assert_eq!(fs::read(host.path().join("foreign")).unwrap(), b"keep");
}

#[cfg(not(verus_keep_ghost))]
fn rolling_scan_cost(count: usize) {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path();
    for i in 0..count {
        fs::write(path.join(i.to_string()), b"x").unwrap();
    }
    let start = std::time::Instant::now();
    let age = policy::idle_seconds(path).unwrap();
    eprintln!(
        "rolling scan {count} members {:?}, idle {age:?}",
        start.elapsed()
    );
    assert!(age.is_some() && !policy::temporary_idle(age, 0));
    assert!(!policy::idle_member(false, false));
    assert!(!policy::idle_member(true, true));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rolling_scan_single() {
    rolling_scan_cost(1);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rolling_scan_thousand() {
    rolling_scan_cost(1000);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn daily_git_maintenance_retains_git_errors_and_refuses_redirected_objects() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap().join("primary");
    let scope = scoped_git_case(&root, "", false, 7, false);
    let child = scoped_owner_result(&root, &scope);
    let result = &child["git_compaction"];
    assert_eq!(result["status"], "failed", "{}", child["error"]);
    assert_eq!(
        result["error"],
        "Git maintenance exited 7: cannot write pack"
    );
    let seen = child["processes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["argv"][1] == "maintenance")
        .unwrap();
    assert_eq!(seen["process"]["exit_code"], 7);
    assert_eq!(seen["process"]["owned_work_joined"], true);
    let time = root.join(".chrono-harness/state/cleanup/git-compaction.json");
    assert!(!time.exists());

    let scope = scoped_git_case(&root, "", true, 0, false);
    let refused = scoped_owner_result(&root, &scope);
    assert_eq!(
        refused["git_compaction"]["error"], "Git object directory redirection is unsupported",
        "{}",
        refused["error"]
    );
    assert!(!time.exists());
    assert_eq!(
        fs::read_to_string(root.join("git-trace"))
            .unwrap()
            .matches("--task=loose-objects")
            .count(),
        0
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_history_preserves_denied_records_and_drains_independent_producers() {
    use chrono_worktree::{RetainedArtifact, TemporaryHost};
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("primary");
    let scope = scoped_producer(&root, "");
    let outside = base.join("former");
    let key = hex::encode(Sha256::digest(outside.as_os_str().as_encoded_bytes()));
    let record = root
        .join(".chrono-harness/state/cleanup/enrollments")
        .join(key);
    fs::create_dir_all(&record).unwrap();
    let lease = policy::Lease::acquire(&record.join("metadata.lease"), None, true, true, None)
        .unwrap()
        .unwrap();
    let owner = json!({"schema":"chrono-worktree-enrollment-owner/v2","admission_id":lease.id(),
        "coordinator_root":root,"common":root.join(".git"),"path":outside})
    .to_string();
    let ledger = json!({"schema":"chrono-worktree-enrollment-state/v2","admission_id":lease.id(),
        "coordinator_root":root,"common":root.join(".git"),"entries":[]})
    .to_string();
    fs::write(record.join("owner.json"), &owner).unwrap();
    fs::write(record.join("ledger.json"), &ledger).unwrap();
    drop(lease);
    let mut allocation =
        TemporaryHost::registered_allocate(&root, ".chrono-harness/worktree.json", "runs", "test-")
            .unwrap();
    fs::write(allocation.path().join("result"), b"preserve").unwrap();
    assert_eq!(allocation.finish(false).unwrap()["status"], "finished");
    let store = allocation.path().parent().unwrap();
    for name in ["released", "pending"] {
        let object = store.join(name);
        fs::create_dir_all(object.join("target")).unwrap();
        let artifact = RetainedArtifact::begin(
            store,
            "runs",
            &object,
            &["target/".into()],
            "reader",
            "result",
        )
        .unwrap();
        for file in ["stdout.bin", "stderr.bin", "binding.json", "target/output"] {
            fs::write(object.join(file), b"data").unwrap();
        }
        artifact.seal().unwrap();
        if name == "released" {
            artifact.release("reader", "joined").unwrap();
        }
    }
    let child = scoped_owner_result(&root, &scope);
    assert_eq!(
        child["git_compaction"]["status"], "git-exited-zero",
        "{}",
        child["error"]
    );
    let seen = child["processes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["argv"][1] == "maintenance")
        .unwrap();
    assert_eq!(seen["process"]["owned_work_joined"], true);
    assert_eq!(seen["process"]["exit_code"], 0);
    assert!(
        child["error"]
            .as_str()
            .unwrap()
            .contains("address outside maintenance scope"),
        "{child}"
    );
    assert_eq!(child["owned_work_joined"], true, "{}", child["error"]);
    let drain = &child["producer_drains"][0];
    assert_eq!(child["complete_inventory"]["status"], "incomplete");
    assert_eq!(child["output_retention"]["status"], "preserved");
    assert_eq!(
        child["worktree_status"]["namespace_issues"][0]["history"],
        "empty"
    );
    assert_eq!(drain["status"], "cleaned", "{}", drain["error"]);
    let original = read_scoped_receipt(&root, &drain["receipt"]);
    let objects = original["producer_objects"].as_array().unwrap();
    assert_eq!(objects.len(), 3);
    for object in objects {
        let status = if object["path"].as_str().unwrap().ends_with("/released") {
            "cleaned"
        } else {
            "protected"
        };
        assert_eq!(object["status"], status, "{object}");
    }
    assert!(!store.join("released/target").exists());
    assert_eq!(
        fs::read(store.join("pending/target/output")).unwrap(),
        b"data"
    );
    assert_eq!(
        fs::read(store.join("released/stdout.bin")).unwrap(),
        b"data"
    );
    assert_eq!(
        fs::read(allocation.path().join("result")).unwrap(),
        b"preserve"
    );
    assert_eq!(
        fs::read_to_string(record.join("owner.json")).unwrap(),
        owner
    );
    assert_eq!(
        fs::read_to_string(record.join("ledger.json")).unwrap(),
        ledger
    );
    assert!(!outside.exists());

    let next = scoped_owner_result(&root, &scope);
    assert_eq!(next["git_compaction"]["status"], "not-due");
    assert_eq!(
        next["git_compaction"]["previous_ms"],
        child["git_compaction"]["observed_ms"]
    );
    assert_eq!(
        fs::read_to_string(root.join("git-trace"))
            .unwrap()
            .matches("--task=loose-objects")
            .count(),
        1
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_history_keeps_unresolved_generations_and_refuses_git_attachments() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("primary");
    let scope = scoped_producer(&root, "");
    let mut originals = Vec::new();
    for name in ["active", "unknown", "retiring"] {
        let path = base.join(name);
        let key = hex::encode(Sha256::digest(path.as_os_str().as_encoded_bytes()));
        let record = root
            .join(".chrono-harness/state/cleanup/enrollments")
            .join(key);
        fs::create_dir_all(&record).unwrap();
        let owner = json!({"schema":"chrono-worktree-enrollment-owner/v1",
            "coordinator_root":root,"common":root.join(".git"),"path":path});
        let mut active = lifecycle_row();
        active["path"] = json!(path);
        let ledger = json!({"schema":"chrono-worktree-enrollment-state/v1",
            "coordinator_root":root,"common":root.join(".git"),"entries":[active]});
        originals.push((record.join("owner.json"), owner.to_string()));
        if name == "active" {
            originals.push((record.join("ledger.json"), ledger.to_string()));
        }
        if name == "retiring" {
            originals.push((
                record.join("retirement.json"),
                json!({"schema":"chrono-worktree-address-retirement/v1",
                "coordinator_root":root,"common":root.join(".git"),"path":path,
                "directory_identity":"old","admission_id":"old","members":[]})
                .to_string(),
            ));
        }
    }
    for (path, bytes) in &originals {
        fs::write(path, bytes).unwrap();
    }
    let child = scoped_owner_result(&root, &scope);
    assert_eq!(child["producer_drains"][0]["status"], "cleaned");
    assert_eq!(child["output_retention"]["status"], "preserved");
    assert!(child["standalone_report_retention"].is_null());
    let issues = child["worktree_status"]["namespace_issues"]
        .as_array()
        .unwrap();
    assert_eq!(issues.len(), 3);
    for issue in issues {
        assert_eq!(issue["action"], "preserved");
        let path = std::path::Path::new(issue["address"].as_str().unwrap());
        assert_eq!(
            issue["history"],
            if path.ends_with("active") {
                "pending"
            } else {
                "unknown"
            }
        );
        assert!(!path.exists());
        assert!(
            !child["drain"]
                .as_array()
                .unwrap()
                .iter()
                .any(|d| d["path"] == issue["address"])
        );
    }
    assert!(
        child["address_retirement"][0]["error"]
            .as_str()
            .unwrap()
            .contains("address outside maintenance scope")
    );
    for (path, bytes) in originals {
        assert_eq!(fs::read_to_string(path).unwrap(), bytes);
    }
    let linked = base.join("external");
    fs::create_dir(&linked).unwrap();
    let scope = scoped_producer(&root, &format!("worktree {}\0locked\0\0", linked.display()));
    let rejected = scoped_owner_result(&root, &scope);
    assert!(
        rejected["error"]
            .as_str()
            .unwrap()
            .contains("address outside maintenance scope")
    );
    assert!(rejected["producer_drains"].is_null());
    assert!(rejected["git_compaction"].is_null());
    assert!(
        !fs::read_to_string(root.join("git-trace"))
            .unwrap()
            .contains("--task=loose-objects")
    );
    let meta = root.join(".git/worktrees/external");
    fs::create_dir_all(&meta).unwrap();
    fs::write(meta.join("gitdir"), format!("{}/.git\n", linked.display())).unwrap();
    fs::write(meta.join("commondir"), "../..\n").unwrap();
    fs::write(linked.join(".git"), format!("gitdir: {}\n", meta.display())).unwrap();
    let denied =
        chrono_worktree::exercise_scope(&scope, None, &root, |_, _| panic!("untrusted attachment"))
            .unwrap();
    assert!(
        denied["owners"][0]["error"]
            .as_str()
            .unwrap()
            .contains("out-of-scope Git attachment")
    );
}

#[cfg(not(verus_keep_ghost))]
struct HistoryInputs {
    originals: Vec<(std::path::PathBuf, Option<Vec<u8>>)>,
    busy: Vec<policy::Lease>,
}

#[cfg(not(verus_keep_ghost))]
impl HistoryInputs {
    fn assert_preserved(&self) {
        for (path, expected) in &self.originals {
            assert_eq!(&fs::read(path).ok(), expected, "{}", path.display());
        }
        for lease in &self.busy {
            lease.stable().unwrap();
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn scoped_history_inputs(
    root: &std::path::Path,
    scope: &std::path::Path,
    names: &[&str],
) -> HistoryInputs {
    use serde_json::{Value, json};
    let mut doc: Value = serde_json::from_slice(&fs::read(scope).unwrap()).unwrap();
    let owner = &mut doc["owners"][0];
    let mut pins = Vec::new();
    let mut files = Vec::new();
    let mut busy = Vec::new();
    let digest = |bytes: &[u8]| hex::encode(Sha256::digest(bytes));
    let state = ".chrono-harness/state/cleanup";
    let reports = ".chrono-harness/state/reports";
    let config = ".chrono-harness/worktree.json";
    let head = "a".repeat(64);
    fs::create_dir_all(root.join(reports)).unwrap();
    for (i, &name) in names.iter().enumerate() {
        let path = root.parent().unwrap().join(name);
        let key = digest(path.as_os_str().as_encoded_bytes());
        let record = root.join(state).join("enrollments").join(key);
        fs::create_dir_all(&record).unwrap();
        let metadata = record.join("metadata.lease");
        let admission = policy::Lease::acquire(&metadata, None, true, true, None)
            .unwrap()
            .unwrap();
        let marker = json!({"schema":"chrono-worktree-enrollment-owner/v2","admission_id":admission.id(),
            "coordinator_root":root,"common":root.join(".git"),"path":path});
        let mut ledger = json!({"schema":"chrono-worktree-enrollment-state/v2","admission_id":admission.id(),
            "coordinator_root":root,"common":root.join(".git"),"entries":[]});
        if name == "metadata-busy" {
            busy.push(admission);
        }
        if name != "empty" {
            let birth = format!("{reports}/create-1-2-{i}.json");
            let lease = format!("{state}/enrollment-{}.lease", digest(birth.as_bytes()));
            let checkout = policy::Lease::acquire(&root.join(&lease), None, true, true, None)
                .unwrap()
                .unwrap();
            files.push(root.join(&lease));
            let branch = format!("feature/{name}");
            let mut row = json!({
                "path":path,"branch":branch,"status":"active","adopted_birth":"established",
                "attachment":{"gitfile_sha256":head,"gitfile_id":"1:2","metadata_id":"1:3",
                    "metadata":root.join(".git/worktrees").join(name)},
                "policy_sha256":owner["cleanup_sha256"],"uses":[],"attempts":[],
                "ownership":{"path":lease,"id":checkout.id(),"generation":1,"cache_pending":true},
                "enrollment":{"kind":"birth","observed_head":head,
                    "policy_inputs":{(config):owner["config_sha256"],".chrono-harness/cleanup.json":owner["cleanup_sha256"]},
                    "receipt":{"report_path":birth,"source_root":root}}
            });
            match name {
                "checkout-busy" => busy.push(checkout),
                "wrong-birth" => {
                    row["enrollment"]["receipt"]["report_path"] =
                        json!(format!("{reports}/create-9-9-9.json"))
                }
                "invalid-generation" => row["ownership"]["generation"] = json!(0),
                "pending-use" => row["uses"] = json!(["use-1-2-3"]),
                "pending_explicit_cleanup" | "observed_explicit_removal" | "age_retirement" => {
                    row["enrollment"][name] = json!({"path":"unresolved"});
                }
                "malformed-history" => row["enrollment"]["terminal_history"] = json!({}),
                "malformed-uses" => row["enrollment"]["interrupted_uses"] = json!(false),
                "unresolved-stage" | "unexpected-report" => {
                    let stage = if name == "unresolved-stage" {
                        "in-progress"
                    } else {
                        "pending"
                    };
                    row["cleanup"] =
                        json!({"stage":stage,"detail":"pending","report_path":"other"});
                }
                "absent" => {
                    row["enrollment"]["terminal_history"] = json!([]);
                    row["enrollment"]["interrupted_uses"] = json!([]);
                }
                "cache_release" | "interrupted_uses" | "terminal_history" => {
                    let missing = format!("{state}/{name}-1-2-{i}.json");
                    files.push(root.join(&missing));
                    let receipt = json!({"path":missing,"sha256":head});
                    row["enrollment"][name] = if name == "cache_release" {
                        receipt
                    } else {
                        json!([receipt])
                    };
                }
                "branch-conflict" => row["branch"] = json!("dev"),
                "other-metadata" => {
                    row["attachment"]["metadata"] = json!(root.join(".git/elsewhere"))
                }
                "reused" => {
                    fs::create_dir(&path).unwrap();
                    fs::write(path.join("current"), b"new work").unwrap();
                    files.push(path.join("current"));
                }
                "link" => symlink(root.parent().unwrap().join("missing"), &path).unwrap(),
                "terminal" | "terminal-peer" | "artifacts" | "bad-terminal" | "failed"
                | "failed-peer" | "missing-receipt" | "changed-receipt" | "changed-intent"
                | "conflicting-intent" | "missing-base" | "empty-base" | "numeric-base"
                | "changed-base" | "intent-schema" => {
                    let artifacts = !matches!(name, "terminal" | "terminal-peer");
                    let source =
                        json!({"path":format!("{state}/finish-1-2-{i}.json"),"sha256":head});
                    let mut handoff = json!({"schema":"chrono-worktree-terminal-handoff/v1","path":path,
                        "attachment":row["attachment"],"head":head,"retained_commit":head,"dispose_evidence":false,
                        "artifacts_only":artifacts,"source":source});
                    let hash = policy::digest(&handoff).unwrap();
                    handoff["established"] = json!(hash);
                    row["status"] = json!("terminal");
                    row["terminal"] = json!({"head":head,"retained_commit":head,"dispose_evidence":false,
                        "artifacts_only":artifacts,"receipt":source,"established":hash});
                    row["cleanup"] = json!({"stage":"pending","detail":"pending"});
                    if name == "bad-terminal" {
                        row["terminal"]["head"] = json!("b".repeat(64));
                    } else if !matches!(name, "terminal" | "terminal-peer" | "artifacts") {
                        let token = format!("cleanup-1-2-{i}");
                        let report = format!("{reports}/{token}.json");
                        let intent = format!("{report}.intent.json");
                        let mut original = json!({"schema":"chrono-worktree-recovery-intent/v1",
                            "operation":"cleanup","source_root":root,"config_path":config,
                            "config_sha256":owner["config_sha256"],"source_commit":head,"registry_digest":head,
                            "report_path":report,"lock_reason":token,"destination":path,"branch_ref":branch,"base":head});
                        // Recompute both receipts below. Matching hashes do not imply
                        // that the pair has the fields required by the publisher.
                        match name {
                            "missing-base" => {
                                original.as_object_mut().unwrap().remove("base");
                            }
                            "empty-base" => original["base"] = json!(""),
                            "numeric-base" => original["base"] = json!(7),
                            _ => (),
                        }
                        let mut request = original.clone();
                        match name {
                            "conflicting-intent" => request["destination"] = json!(root),
                            "changed-base" => request["base"] = json!("b".repeat(64)),
                            "intent-schema" => request["schema"] = json!("other"),
                            _ => (),
                        }
                        let request = request.to_string();
                        original["schema"] = json!("chrono-worktree-report/v1");
                        original["automatic_cleanup"] = json!(true);
                        original["status"] = json!("failed");
                        original["head"] = json!(head);
                        original["worktree_removal"] = json!("preserved");
                        original["terminal_handoff"] = handoff;
                        original["recovery_intent"] =
                            json!({"path":intent,"sha256":digest(request.as_bytes())});
                        let bytes = original.to_string();
                        row["attempts"] = json!([{"path":report,"token":token,
                            "receipt":{"path":report,"sha256":digest(bytes.as_bytes())}}]);
                        row["cleanup"] = json!({"stage":"failed","detail":"original failure","report_path":report});
                        for (file, bytes, changed) in [
                            (&report, bytes, "changed-receipt"),
                            (&intent, request, "changed-intent"),
                        ] {
                            let target = root.join(file);
                            if file != &report || name != "missing-receipt" {
                                fs::write(
                                    &target,
                                    if name == changed {
                                        format!("{bytes}\n")
                                    } else {
                                        bytes
                                    },
                                )
                                .unwrap();
                                // Both originals are old enough to expire without the ledger dependency.
                                fs::File::open(&target)
                                    .unwrap()
                                    .set_modified(std::time::UNIX_EPOCH)
                                    .unwrap();
                            }
                            files.push(target);
                        }
                    }
                }
                _ => (),
            }
            ledger["entries"] = json!([row]);
        }
        let bytes = ledger.to_string();
        fs::write(record.join("owner.json"), marker.to_string()).unwrap();
        fs::write(record.join("ledger.json"), &bytes).unwrap();
        files.extend([
            record.join("owner.json"),
            record.join("ledger.json"),
            metadata,
        ]);
        if name != "unlisted" {
            pins.push(json!({"path":path,"ledger_sha256":digest(bytes.as_bytes())}));
        }
        if name == "changed-ledger" {
            fs::write(record.join("ledger.json"), format!("{bytes}\n")).unwrap();
        }
    }
    owner["historical_absences"] = json!(pins);
    fs::write(scope, doc.to_string()).unwrap();
    let originals = files
        .into_iter()
        .map(|p| {
            let bytes = fs::read(&p).ok();
            (p, bytes)
        })
        .collect();
    HistoryInputs { originals, busy }
}

#[cfg(not(verus_keep_ghost))]
fn authorize_retirement(scope: &std::path::Path) {
    let mut doc: serde_json::Value = serde_json::from_slice(&fs::read(scope).unwrap()).unwrap();
    let pins = doc["owners"][0]["historical_absences"]
        .as_array_mut()
        .unwrap();
    for pin in pins {
        pin["retire_registration"] = serde_json::json!(true);
    }
    fs::write(scope, doc.to_string()).unwrap();
}

#[cfg(not(verus_keep_ghost))]
fn retirement_host(root: &std::path::Path, attachments: &str) -> std::path::PathBuf {
    let scope = scoped_producer(root, attachments);
    let mut run = chrono_worktree::TemporaryHost::registered_allocate(
        root,
        ".chrono-harness/worktree.json",
        "runs",
        "test-",
    )
    .unwrap();
    run.finish(false).unwrap();
    scope
}

#[cfg(not(verus_keep_ghost))]
fn retirement_round(root: &std::path::Path, scope: &std::path::Path) -> serde_json::Value {
    let began = std::time::Instant::now();
    let pin = hex::encode(Sha256::digest(fs::read(scope).unwrap()));
    let out = chrono_worktree::run(&[
        "maintain".into(),
        "--host-root".into(),
        root.display().to_string(),
        "--scope".into(),
        scope.display().to_string(),
        "--scope-sha256".into(),
        pin.clone(),
    ]);
    let elapsed = began.elapsed();
    let parent: serde_json::Value = serde_json::from_str(&out.stdout).expect(&out.stderr);
    let scan = &parent["maintenance_scope"];
    assert_eq!(
        out.exit_code, 0,
        "{} {} {}",
        parent["error"], scan["owners"], out.stderr
    );
    assert_eq!(scan["sha256"], pin);
    assert_eq!(scan["complete"], true);
    let child = read_scoped_receipt(root, &scan["owners"][0]["receipt"]);
    assert_eq!(child["status"], "maintained");
    assert_eq!(child["owned_work_joined"], true);
    assert_eq!(
        child["worktree_status"]["namespace_issues"],
        serde_json::json!([])
    );
    eprintln!(
        "historical retirement elapsed={elapsed:?} processes={} report={} bytes",
        child["processes"].as_array().unwrap().len(),
        child.to_string().len()
    );
    child
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn historical_retirement_does_not_hide_or_take_over_a_companion() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("primary");
    let linked = base.join("external");
    let meta = root.join(".git/worktrees/external");
    let listing = format!("worktree {}\0HEAD {COMMIT}\0detached\0\0", linked.display());
    let scope = retirement_host(&root, &listing);
    fs::create_dir_all(&linked).unwrap();
    fs::create_dir_all(&meta).unwrap();
    let marker = format!("gitdir: {}\n", meta.display());
    fs::write(linked.join(".git"), &marker).unwrap();
    fs::write(meta.join("gitdir"), format!("{}/.git\n", linked.display())).unwrap();
    fs::write(meta.join("commondir"), "../..\n").unwrap();
    let plan = root.join("git-plan");
    let mut git: Value = serde_json::from_slice(&fs::read(&plan).unwrap()).unwrap();
    let replies = git[0]["replies"].as_array_mut().unwrap();
    let mut identity = replies
        .iter()
        .find(|r| r["call"]["argv"][2] == "--show-toplevel")
        .unwrap()
        .clone();
    identity["call"]["cwd"] = json!(linked);
    identity["stdout"] = json!(format!(
        "{}\n{}\n{}\n{COMMIT}\nHEAD\n",
        linked.display(),
        root.join(".git").display(),
        meta.display()
    ));
    replies.push(identity);
    fs::write(plan, git.to_string()).unwrap();

    let _inputs = scoped_history_inputs(&root, &scope, &["active", "failed"]);
    authorize_retirement(&scope);
    let mut doc: Value = serde_json::from_slice(&fs::read(&scope).unwrap()).unwrap();
    doc["roots"] = json!([root, linked]);
    doc["read_only_companions"] = json!(true);
    doc["owners"][0]["expire_linked_check_slots"] =
        json!([".chrono-harness/state/collection/check.json"]);
    let raw = doc.to_string();
    fs::write(&scope, &raw).unwrap();
    let args = [
        "maintain".into(),
        "--host-root".into(),
        root.display().to_string(),
        "--scope".into(),
        scope.display().to_string(),
        "--scope-sha256".into(),
        hex::encode(Sha256::digest(raw.as_bytes())),
    ];
    for expected in ["retired", "already-retired", "conflict"] {
        if expected == "conflict" {
            fs::create_dir(base.join("active")).unwrap();
        }
        let result = chrono_worktree::run(&args);
        let parent: Value = serde_json::from_str(&result.stdout).expect(&result.stderr);
        let scan = &parent["maintenance_scope"];
        let owner = &scan["owners"][0];
        let child = read_scoped_receipt(&root, &owner["receipt"]);
        assert_eq!(
            result.exit_code,
            if expected == "conflict" { 2 } else { 0 },
            "{owner}"
        );
        assert_eq!(scan["managed_success"], expected != "conflict");
        assert_eq!(scan["complete"], false);
        let inventory = &child["complete_inventory"];
        assert_eq!(inventory["status"], "incomplete");
        let raw = fs::read(root.join(inventory["path"].as_str().unwrap())).unwrap();
        assert_eq!(
            inventory["receipt"]["sha256"],
            hex::encode(Sha256::digest(&raw))
        );
        assert!(
            std::str::from_utf8(&raw).unwrap().lines().any(|line| {
                let row: Value = serde_json::from_str(line).unwrap();
                row["kind"] == "unknown-declarations" && row["scope"] == json!(linked)
            }),
            "{expected}"
        );
        assert_eq!(child["linked_output_retention"], json!([]));
        assert_eq!(fs::read_to_string(linked.join(".git")).unwrap(), marker);
        assert!(!linked.join(".chrono-harness").exists());
        let status = &child["worktree_status"];
        if expected == "conflict" {
            // A namespace error means companions are no longer the only gaps.
            assert!(owner["inventory"]["read_only_companions"].is_null());
            assert!(
                inventory["errors"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|e| e.as_str().unwrap().contains("enrollment-namespace"))
            );
            assert_eq!(
                status["namespace_issues"][0]["address"],
                json!(base.join("active"))
            );
            assert!(base.join("active").is_dir());
        } else {
            assert_eq!(
                owner["inventory"]["read_only_companions"],
                json!([linked]),
                "{expected}"
            );
            for name in ["active", "failed"] {
                let row = status["worktrees"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|r| r["path"] == json!(base.join(name)))
                    .unwrap();
                assert_eq!(row["action"], expected);
                assert_eq!(row["task_completion"], "unknown");
                assert_eq!(row["worktree_removal"], "not-claimed");
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn historical_retirement_transfers_once_and_protects_failures_after_scope_exit() {
    use serde_json::{Value, json};
    use std::os::unix::fs::MetadataExt;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("primary");
    let scope = retirement_host(&root, "");
    let plain = fs::read(&scope).unwrap();
    let names = [
        "active",
        "terminal",
        "terminal-peer",
        "failed",
        "failed-peer",
    ];
    let inputs = scoped_history_inputs(&root, &scope, &names);
    let state = root.join(".chrono-harness/state/cleanup");
    let active = state.join("enrollments");
    let archive = state.join("retired-enrollments");
    let key =
        |path: &std::path::Path| hex::encode(Sha256::digest(path.as_os_str().as_encoded_bytes()));
    let observed = retirement_round(&root, &scope);
    inputs.assert_preserved();
    assert!(!archive.exists());
    assert!(
        observed["worktree_status"]["worktrees"]
            .as_array()
            .unwrap()
            .iter()
            .any(|s| s["record_kind"] == "historical-absence")
    );
    let ids = names.map(|name| {
        fs::metadata(active.join(key(&base.join(name))))
            .unwrap()
            .ino()
    });
    authorize_retirement(&scope);
    let mut receipts = Vec::new();
    for expected in ["retired", "already-retired"] {
        let child = retirement_round(&root, &scope);
        let states = child["worktree_status"]["worktrees"].as_array().unwrap();
        let mut current = Vec::new();
        for (i, name) in names.iter().enumerate() {
            let path = base.join(name);
            let row = states.iter().find(|s| s["path"] == json!(path)).unwrap();
            assert_eq!(row["record_kind"], "historical-retirement");
            assert_eq!(row["action"], expected);
            assert_eq!(row["task_completion"], "unknown");
            assert_eq!(row["worktree_removal"], "not-claimed");
            assert_eq!(
                row["enrollment_status"],
                if i == 0 { "active" } else { "terminal" }
            );
            assert!(
                !child["drain"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|s| s["path"] == json!(path))
            );
            assert!(!active.join(key(&path)).exists());
            let dir = archive.join(key(&path));
            assert_eq!(fs::metadata(&dir).unwrap().ino(), ids[i]);
            assert_eq!(fs::read_dir(&dir).unwrap().count(), 4);
            let proof = dir.join("handoff.json");
            assert_eq!(
                row["handoff"]["path"],
                json!(proof.strip_prefix(&root).unwrap())
            );
            let bytes = fs::read(&proof).unwrap();
            let handoff: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(handoff["path"], json!(path));
            assert_eq!(handoff["ledger_sha256"], row["ledger_sha256"]);
            assert_eq!(
                row["handoff"]["sha256"],
                hex::encode(Sha256::digest(&bytes))
            );
            if name.starts_with("failed") {
                assert_eq!(row["cleanup_progress"]["stage"], "failed");
                assert!(handoff["failure"]["intent"]["sha256"].is_string());
            }
            current.push((fs::metadata(proof).unwrap().ino(), bytes));
        }
        if !receipts.is_empty() {
            assert_eq!(receipts, current);
        }
        receipts = current;
    }
    // An identical path cannot turn an old receipt into authorization for a replacement.
    let replacement = base.join("active");
    symlink(base.join("nowhere"), &replacement).unwrap();
    let refused = scoped_owner_result(&root, &scope);
    assert_eq!(
        refused["worktree_status"]["namespace_issues"][0]["address"],
        json!(replacement)
    );
    assert!(replacement.is_symlink());
    fs::remove_file(&replacement).unwrap();
    fs::write(&scope, plain).unwrap();
    // Positive control for ordinary expiry. These unreferenced report members
    // have the same age as the two protected pairs, in the same report directory.
    let reports = root.join(".chrono-harness/state/reports");
    // Expiring the controls must pass both index and staged-deletion checks.
    let plan = root.join("git-plan");
    let mut git: Value = serde_json::from_slice(&fs::read(&plan).unwrap()).unwrap();
    let replies = git[0]["replies"].as_array_mut().unwrap();
    for directory in [
        ".chrono-harness/state/reports",
        ".chrono-harness/state/cleanup",
    ] {
        for argv in [
            vec![
                "--no-replace-objects",
                "--literal-pathspecs",
                "ls-files",
                "-z",
                "--",
                directory,
            ],
            vec![
                "--no-replace-objects",
                "--literal-pathspecs",
                "diff",
                "--cached",
                "--name-only",
                "-z",
                "--no-renames",
                "--ignore-submodules=none",
                "--diff-filter=D",
                "--",
                directory,
            ],
        ] {
            replies.push(json!({"call":{"cwd":root,"argv":argv,"stdin":""},"stdout":"","stderr":"","exit":0}));
        }
    }
    fs::write(plan, git.to_string()).unwrap();
    let controls = ["cleanup-1-2-99.json", "cleanup-1-2-99.json.intent.json"];
    for name in controls {
        let path = reports.join(name);
        fs::write(&path, b"unreferenced").unwrap();
        fs::File::open(path)
            .unwrap()
            .set_modified(std::time::UNIX_EPOCH)
            .unwrap();
    }
    let plain = retirement_round(&root, &scope);
    assert_eq!(plain["standalone_report_retention"]["status"], "rotated");
    assert_eq!(plain["standalone_report_retention"]["removed_files"], 2);
    assert!(controls.iter().all(|name| !reports.join(name).exists()));
    assert!(
        plain["worktree_status"]["worktrees"]
            .as_array()
            .unwrap()
            .iter()
            .all(|s| !names.iter().any(|n| s["path"] == json!(base.join(n))))
    );
    for (path, original) in &inputs.originals {
        let new = path
            .strip_prefix(&active)
            .map_or_else(|_| path.clone(), |p| archive.join(p));
        assert_eq!(&fs::read(&new).ok(), original, "{}", new.display());
    }
    // Even after removing the request, a new writer cannot replace the
    // original address-based consumer, including on a later unscoped round.
    assert!(
        chrono_worktree::prepare_enrollment_directory(
            &state,
            &base.join("failed"),
            &policy::EnrollmentAccess::Shared
        )
        .is_err()
    );
    assert!(!active.join(key(&base.join("failed"))).exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn historical_retirement_recovers_on_either_side_of_the_atomic_move() {
    use serde_json::json;
    for boundary in ["history-prepared", "history-published"] {
        let tmp = tempfile::tempdir().unwrap();
        let base = tmp.path().canonicalize().unwrap();
        let root = base.join("primary");
        let scope = retirement_host(&root, "");
        let _inputs = scoped_history_inputs(&root, &scope, &["failed"]);
        let observe_only = fs::read(&scope).unwrap();
        authorize_retirement(&scope);
        let path = base.join("failed");
        let key = hex::encode(Sha256::digest(path.as_os_str().as_encoded_bytes()));
        let state = root.join(".chrono-harness/state/cleanup");
        let active = state.join("enrollments").join(&key);
        let archived = state.join("retired-enrollments").join(&key);
        let interrupt = path.clone();
        let failed = chrono_worktree::with_maintenance_observer(
            move |kind, directory| {
                if kind == boundary {
                    // Both kernel leases still exclude competing users, even at the new location.
                    assert!(
                        policy::Lease::acquire(
                            &directory.join("metadata.lease"),
                            None,
                            false,
                            false,
                            None
                        )
                        .unwrap()
                        .is_none()
                    );
                    let ledger: serde_json::Value =
                        serde_json::from_slice(&fs::read(directory.join("ledger.json")).unwrap())
                            .unwrap();
                    let owner = ledger["entries"][0]["ownership"]["path"].as_str().unwrap();
                    assert!(
                        policy::Lease::acquire(
                            &interrupt.parent().unwrap().join("primary").join(owner),
                            None,
                            false,
                            false,
                            None
                        )
                        .unwrap()
                        .is_none()
                    );
                    fs::create_dir(&interrupt).unwrap();
                    fs::write(interrupt.join("replacement"), b"protected").unwrap();
                }
            },
            || scoped_owner_result(&root, &scope),
        );
        assert_eq!(failed["output_retention"]["status"], "preserved");
        assert_eq!(
            failed["worktree_status"]["namespace_issues"][0]["address"],
            json!(path)
        );
        let moved = boundary == "history-published";
        assert_eq!(archived.exists(), moved);
        assert_eq!(active.exists(), !moved);
        let proof = if moved { &archived } else { &active };
        let issue = &failed["worktree_status"]["namespace_issues"][0];
        assert_eq!(issue["record_path"], json!(proof));
        assert_eq!(
            issue["action"],
            if moved {
                "verify-retirement"
            } else {
                "preserved"
            }
        );
        let bytes = fs::read(proof.join("handoff.json")).unwrap();
        assert_eq!(fs::read(path.join("replacement")).unwrap(), b"protected");
        fs::rename(&path, base.join("safe")).unwrap();
        if !moved {
            fs::write(&scope, observe_only).unwrap();
            let unpinned = scoped_owner_result(&root, &scope);
            assert!(
                unpinned["worktree_status"]["namespace_issues"][0]["error"]
                    .as_str()
                    .unwrap()
                    .contains("transfer is pending")
            );
            assert_eq!(bytes, fs::read(active.join("handoff.json")).unwrap());
            assert!(!archived.exists());
            authorize_retirement(&scope);
        }
        // The record can be staged or already published. Equal length and
        // identical decoded JSON do not establish the original bytes.
        let handoff = proof.join("handoff.json");
        let mut changed = bytes.clone();
        let whitespace = changed.iter().position(|&b| b == b'\n').unwrap();
        changed[whitespace] = b' ';
        assert_eq!(
            serde_json::from_slice::<serde_json::Value>(&changed).unwrap(),
            serde_json::from_slice::<serde_json::Value>(&bytes).unwrap()
        );
        fs::write(&handoff, &changed).unwrap();
        let conflict = scoped_owner_result(&root, &scope);
        assert_eq!(conflict["output_retention"]["status"], "preserved");
        let issue = &conflict["worktree_status"]["namespace_issues"][0];
        assert_eq!(issue["address"], json!(path));
        assert_eq!(issue["error"], "historical handoff changed");
        assert_eq!(active.exists(), !moved);
        assert_eq!(archived.exists(), moved);
        assert_eq!(fs::read(&handoff).unwrap(), changed);
        fs::write(&handoff, &bytes).unwrap();
        let retry = retirement_round(&root, &scope);
        assert!(
            retry["worktree_status"]["worktrees"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["path"] == json!(path)
                    && r["action"] == if moved { "already-retired" } else { "retired" })
        );
        assert!(!active.exists());
        assert_eq!(bytes, fs::read(archived.join("handoff.json")).unwrap());
        fs::remove_file(archived.join("handoff.json")).unwrap();
        let missing = scoped_owner_result(&root, &scope);
        assert_eq!(missing["output_retention"]["status"], "preserved");
        assert!(!archived.join("handoff.json").exists());
        assert!(!active.exists());
        fs::write(archived.join("handoff.json"), b"broken").unwrap();
        let broken = scoped_owner_result(&root, &scope);
        assert_eq!(broken["output_retention"]["status"], "preserved");
        assert_eq!(fs::read(archived.join("handoff.json")).unwrap(), b"broken");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn historical_retirement_refuses_gaps_and_conflicts_without_stopping_other_addresses() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("primary");
    let scope = retirement_host(&root, "");
    let names = [
        "empty",
        "metadata-busy",
        "checkout-busy",
        "pending-use",
        "pending_explicit_cleanup",
        "observed_explicit_removal",
        "age_retirement",
        "malformed-history",
        "malformed-uses",
        "unresolved-stage",
        "unexpected-report",
        "cache_release",
        "interrupted_uses",
        "terminal_history",
        "reused",
        "link",
        "other-metadata",
        "branch-conflict",
        "bad-terminal",
        "missing-receipt",
        "changed-receipt",
        "changed-intent",
        "conflicting-intent",
        "missing-base",
        "empty-base",
        "numeric-base",
        "changed-base",
        "intent-schema",
        "wrong-birth",
        "invalid-generation",
        "unknown-member",
        "duplicate",
        "reader",
        "absent",
        "drift",
    ];
    let inputs = scoped_history_inputs(&root, &scope, &names);
    let state = root.join(".chrono-harness/state/cleanup");
    let key = |name: &str| {
        hex::encode(Sha256::digest(
            base.join(name).as_os_str().as_encoded_bytes(),
        ))
    };
    let record = |name: &str| state.join("enrollments").join(key(name));
    let archive = state.join("retired-enrollments");
    fs::write(record("unknown-member").join("extra"), b"keep").unwrap();
    fs::create_dir_all(archive.join(key("duplicate"))).unwrap();
    let ledger: serde_json::Value =
        serde_json::from_slice(&fs::read(record("reader").join("ledger.json")).unwrap()).unwrap();
    let _reader = policy::Lease::acquire(
        &root.join(ledger["entries"][0]["ownership"]["path"].as_str().unwrap()),
        None,
        false,
        false,
        None,
    )
    .unwrap()
    .unwrap();
    // Include one eligible address and two invalid requests alongside the held readers.
    let mut doc: serde_json::Value = serde_json::from_slice(&fs::read(&scope).unwrap()).unwrap();
    let pins = doc["owners"][0]["historical_absences"]
        .as_array_mut()
        .unwrap();
    pins.last_mut().unwrap()["ledger_sha256"] = json!("e".repeat(64));
    pins.push(json!({"path":base.join("nowhere"),"ledger_sha256":"a".repeat(64)}));
    fs::write(&scope, doc.to_string()).unwrap();
    authorize_retirement(&scope);
    // A malformed live registration blocks the entire owner at discovery.
    let partial = root.join(".git/worktrees/absent");
    fs::create_dir_all(&partial).unwrap();
    let out = chrono_worktree::run(&[
        "maintain".into(),
        "--host-root".into(),
        root.display().to_string(),
        "--scope".into(),
        scope.display().to_string(),
    ]);
    assert_eq!(out.exit_code, 2);
    let parent: serde_json::Value = serde_json::from_str(&out.stdout).unwrap();
    assert_eq!(
        parent["maintenance_scope"]["owners"][0]["error"],
        "incomplete owner discovery"
    );
    inputs.assert_preserved();
    fs::remove_dir(partial).unwrap();
    let child = scoped_owner_result(&root, &scope);
    let issues = child["worktree_status"]["namespace_issues"]
        .as_array()
        .unwrap();
    for name in [
        "age_retirement",
        "pending_explicit_cleanup",
        "observed_explicit_removal",
        "cache_release",
        "malformed-history",
        "malformed-uses",
        "interrupted_uses",
        "terminal_history",
    ] {
        let error = issues
            .iter()
            .find(|i| i["address"] == json!(base.join(name)))
            .map(|i| &i["error"]);
        assert_eq!(
            error,
            Some(&json!("unknown or busy historical generation")),
            "{name}"
        );
    }
    for (name, expected) in [
        ("unresolved-stage", "unresolved historical cleanup stage"),
        ("unexpected-report", "historical cleanup record mismatch"),
        ("reader", "historical enrollment is busy"),
    ] {
        let issue = issues
            .iter()
            .find(|i| i["address"] == json!(base.join(name)));
        assert_eq!(issue.unwrap()["error"], expected, "{name}");
    }
    for name in [
        "missing-base",
        "empty-base",
        "numeric-base",
        "changed-base",
        "intent-schema",
        "conflicting-intent",
    ] {
        let issue = issues
            .iter()
            .find(|i| i["address"] == json!(base.join(name)));
        assert_eq!(
            issue.map(|i| &i["error"]),
            Some(&json!(
                "historical cleanup failure does not bind this enrollment"
            )),
            "{name}, archived={}",
            archive.join(key(name)).exists()
        );
    }
    assert_eq!(issues.len(), names.len(), "{issues:?}");
    for name in names
        .iter()
        .copied()
        .filter(|n| *n != "absent")
        .chain(["nowhere"])
    {
        assert!(
            issues
                .iter()
                .any(|i| i["address"] == json!(base.join(name)) && i["action"] == "preserved"),
            "{name}"
        );
        assert!(!record(name).join("handoff.json").exists());
    }
    assert_eq!(child["producer_drains"][0]["status"], "cleaned");
    assert_eq!(child["output_retention"]["status"], "preserved");
    assert!(!record("absent").exists());
    assert!(archive.join(key("absent")).join("handoff.json").is_file());
    for (path, original) in &inputs.originals {
        if !path.starts_with(record("absent")) {
            assert_eq!(&fs::read(path).ok(), original, "{}", path.display());
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_history_protects_verified_absences_through_repeated_maintenance() {
    use serde_json::{Value, json};
    use std::io::Write;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("primary");
    let scope = scoped_producer(&root, "");
    let names = ["empty", "active", "terminal", "artifacts", "failed"];
    let inputs = scoped_history_inputs(&root, &scope, &names);
    let store = root.join(".chrono-harness/state/objects/runs");
    let released = store.join("released");
    fs::create_dir_all(released.join("target")).unwrap();
    let artifact = chrono_worktree::RetainedArtifact::begin(
        &store,
        "runs",
        &released,
        &["target/".into()],
        "reader",
        "result",
    )
    .unwrap();
    for file in ["stdout.bin", "stderr.bin", "binding.json", "target/output"] {
        fs::write(released.join(file), b"data").unwrap();
    }
    artifact.seal().unwrap();
    artifact.release("reader", "joined").unwrap();
    let doc: Value = serde_json::from_slice(&fs::read(&scope).unwrap()).unwrap();
    for round in 1..=2 {
        let primary = root.clone();
        let began = std::time::Instant::now();
        let result = chrono_worktree::with_maintenance_observer(
            move |kind, path| assert!(path.starts_with(&primary), "{kind}: {}", path.display()),
            || {
                chrono_worktree::run(&[
                    "maintain".into(),
                    "--host-root".into(),
                    root.display().to_string(),
                    "--scope".into(),
                    scope.display().to_string(),
                ])
            },
        );
        let elapsed = began.elapsed();
        let parent: Value = serde_json::from_str(&result.stdout).expect(&result.stderr);
        let scan = &parent["maintenance_scope"];
        let action = &scan["owners"][0];
        let child = read_scoped_receipt(&root, &action["receipt"]);
        assert_eq!(result.exit_code, 0, "{action} {}", child["worktree_status"]);
        assert_eq!(scan["complete"], true);
        assert_eq!(scan["roots"], json!([root]));
        assert_eq!(action["complete"], true);
        assert_eq!(child["status"], "maintained");
        assert_eq!(child["owned_work_joined"], true);
        assert_eq!(child["producer_drains"][0]["status"], "cleaned");
        assert_eq!(child["worktree_status"]["namespace_issues"], json!([]));
        assert_eq!(child["linked_output_retention"], json!([]));
        assert_eq!(child["standalone_report_retention"]["status"], "rotated");
        let inventory = &child["complete_inventory"];
        assert_eq!(inventory["status"], "observed");
        let bytes = fs::read(root.join(inventory["path"].as_str().unwrap())).unwrap();
        assert_eq!(
            inventory["receipt"]["sha256"],
            hex::encode(Sha256::digest(&bytes))
        );
        let rows: Vec<Value> = std::str::from_utf8(&bytes)
            .unwrap()
            .lines()
            .map(|row| serde_json::from_str(row).unwrap())
            .collect();
        writeln!(
            std::io::stderr(),
            "historical maintenance round={round} records={} elapsed={elapsed:?} scanned={} remaining_scan={} inventory={} bytes",
            names.len(),
            scan["entries_examined"],
            scan["remaining"]["entries_examined"],
            bytes.len()
        )
        .unwrap();
        let states = child["worktree_status"]["worktrees"].as_array().unwrap();
        for (i, name) in names.iter().enumerate() {
            let path = base.join(name);
            assert!(!path.try_exists().unwrap());
            let address = json!(path);
            let state = states.iter().find(|s| s["path"] == address).unwrap();
            assert_eq!(state["record_kind"], "historical-absence");
            assert_eq!(
                state["ledger_sha256"],
                doc["owners"][0]["historical_absences"][i]["ledger_sha256"]
            );
            assert_eq!(state["action"], "preserved");
            assert_eq!(state["physical_present"], false);
            assert_eq!(state["git_registered"], false);
            assert_eq!(state["task_completion"], "unknown");
            assert_eq!(state["worktree_removal"], "not-claimed");
            assert!(
                !child["drain"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|row| row["path"] == address)
            );
            let mut phases = Vec::new();
            for row in rows
                .iter()
                .filter(|r| r["kind"] == "worktree" && r["state"]["path"] == address)
            {
                assert_eq!(&row["state"], state);
                assert!(row.get("measurement").is_none());
                phases.push(row["phase"].as_str().unwrap());
            }
            assert_eq!(phases, ["before", "after"]);
        }
        inputs.assert_preserved();
        assert!(!released.join("target").exists());
        assert_eq!(fs::read(released.join("stdout.bin")).unwrap(), b"data");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_history_refuses_unverified_addresses_individually() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("primary");
    let scope = scoped_producer(&root, "");
    let names = [
        "empty",
        "unlisted",
        "changed-ledger",
        "metadata-busy",
        "checkout-busy",
        "pending-use",
        "cache_release",
        "interrupted_uses",
        "terminal_history",
        "reused",
        "link",
        "other-metadata",
        "branch-conflict",
        "bad-terminal",
        "missing-receipt",
        "changed-receipt",
        "changed-intent",
        "conflicting-intent",
    ];
    let inputs = scoped_history_inputs(&root, &scope, &names);
    let primary = root.clone();
    let child = chrono_worktree::with_maintenance_observer(
        move |kind, path| assert!(path.starts_with(&primary), "{kind}: {}", path.display()),
        || scoped_owner_result(&root, &scope),
    );
    assert_eq!(child["producer_drains"][0]["status"], "cleaned");
    assert_eq!(child["complete_inventory"]["status"], "incomplete");
    assert_eq!(child["output_retention"]["status"], "preserved");
    assert!(child["standalone_report_retention"].is_null());
    let status = &child["worktree_status"];
    let issues = status["namespace_issues"].as_array().unwrap();
    let rows = status["worktrees"].as_array().unwrap();
    assert!(
        rows.iter()
            .any(|row| row["path"] == json!(base.join("empty"))
                && row["record_kind"] == "historical-absence")
    );
    for name in &names[1..] {
        let address = json!(base.join(name));
        let issue = issues
            .iter()
            .find(|issue| issue["address"] == address)
            .unwrap_or_else(|| panic!("no rejection for {name}: {status}"));
        assert_eq!(issue["action"], "preserved");
        assert!(issue["error"].is_string());
        assert!(!rows.iter().any(|row| row["path"] == address));
        assert!(
            !child["drain"]
                .as_array()
                .unwrap()
                .iter()
                .any(|row| row["path"] == address)
        );
    }
    assert_eq!(issues.len(), names.len() - 1);
    assert_eq!(
        fs::read_link(base.join("link")).unwrap(),
        base.join("missing")
    );
    inputs.assert_preserved();
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_history_rechecks_held_absence_before_retention() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("primary");
    let scope = scoped_producer(&root, "");
    let inputs = scoped_history_inputs(&root, &scope, &["active"]);
    let address = base.join("active");
    let path = address.clone();
    let leases: Vec<_> = inputs
        .originals
        .iter()
        .filter(|(p, _)| p.extension().is_some_and(|s| s == "lease"))
        .map(|(p, _)| p.clone())
        .collect();
    assert_eq!(leases.len(), 2);
    let child = chrono_worktree::with_maintenance_observer(
        move |kind, _| {
            if kind == "producer" {
                for lease in &leases {
                    assert!(
                        policy::Lease::acquire(lease, None, false, true, None)
                            .unwrap()
                            .is_none()
                    );
                }
                fs::create_dir(&path).unwrap();
                fs::write(path.join("current"), b"new work").unwrap();
            }
        },
        || scoped_owner_result(&root, &scope),
    );
    assert_eq!(
        child["worktree_status"]["namespace_issues"][0]["address"],
        json!(address)
    );
    assert_eq!(child["output_retention"]["status"], "preserved");
    assert!(child["standalone_report_retention"].is_null());
    assert_eq!(fs::read(address.join("current")).unwrap(), b"new work");
    inputs.assert_preserved();
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_history_cannot_authorize_git_attachments_or_expand_discovery() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let root = base.join("primary");
    let address = base.join("active");
    let scope = scoped_producer(
        &root,
        &format!("worktree {}\0locked\0\0", address.display()),
    );
    let inputs = scoped_history_inputs(&root, &scope, &["active"]);
    let child = scoped_owner_result(&root, &scope);
    assert!(
        child["error"]
            .as_str()
            .unwrap()
            .contains("address outside maintenance scope")
    );
    assert!(child["producer_drains"].is_null());
    assert!(child["git_compaction"].is_null());
    inputs.assert_preserved();
    let mut doc: Value = serde_json::from_slice(&fs::read(&scope).unwrap()).unwrap();
    let first = doc["owners"][0]["historical_absences"][0].clone();
    let digest = &first["ledger_sha256"];
    for invalid in [
        json!([first, first]),
        json!([{"path":base,"ledger_sha256":digest}]),
        json!([{"path":root.join("member"),"ledger_sha256":digest}]),
        json!([{"path":format!("{}/./active",base.display()),"ledger_sha256":digest}]),
        json!([{"path":address,"ledger_sha256":"A".repeat(64)}]),
    ] {
        doc["owners"][0]["historical_absences"] = invalid;
        fs::write(&scope, doc.to_string()).unwrap();
        let error = chrono_worktree::exercise_scope(&scope, None, &root, |_, _| {
            panic!("invalid history was admitted")
        })
        .unwrap_err();
        assert!(error.contains("historical address"), "{error}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn registered_producers_bind_committed_outputs_and_refuse_unowned_paths() {
    use chrono_worktree::{RetainedArtifact, TemporaryHost};
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    fs::create_dir(root.join(".git")).unwrap();
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    let config = ".chrono-harness/worktree.json";
    let policy = ".chrono-harness/cleanup.json";
    let entry = ".chrono-harness/config.json";
    let reports = ".chrono-harness/state/reports/";
    let state = ".chrono-harness/state/cleanup/";
    let objects = ".chrono-harness/state/objects/";
    let git = env!("CARGO_BIN_EXE_mock-publication-git");
    let head = "a".repeat(64);
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":entry,"automatic_cleanup":policy,
        "remote":"origin","git":{"program":git},"environment":{"inherit":[],"values":{"HOME":root}},
        "timeout_seconds":30,"output_limit_bytes":1048576,"report_directory":reports});
    let cleanup = json!({"schema":"chrono-worktree-automatic-cleanup/v2","coordinator_root":root,
    "state_directory":state,"retained_ref":"refs/heads/dev","retention":"ancestor",
    "remove_branch":false,"allow_evidence_disposal":false,
    "artifacts":[{"path":objects,"disposition":"evidence-retain"}],
    "retained_producers":[
        {"id":"runs","directory":format!("{objects}runs/"),"generated_outputs":["target/"]},
        {"id":"temp","directory":format!("{objects}temp/"),"generated_outputs":["out/","bin/"],"temporary":true}
    ]});
    let host = json!({"schema_version":5,
        "registries":{"judges":"judges","projects":"projects","filemap":"files","workflow":"workflow"},
        "artifacts":[{"path":reports,"tracked":false},{"path":state,"tracked":false},{"path":objects,"tracked":false}]});
    fs::write(root.join(config), settings.to_string()).unwrap();
    fs::write(root.join(policy), cleanup.to_string()).unwrap();
    let step = |argv: &[&str], stdin: &str, stdout: &str| json!({"call":{"cwd":root,"argv":argv,"stdin":stdin},"stdout":stdout,"exit":0});
    let blob = |path: &str, body: &str| {
        step(
            &["--no-replace-objects", "show", &format!("{head}:{path}")],
            "",
            body,
        )
    };
    let identity = step(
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
        "",
        &format!(
            "{}\n.git\n{}\n{head}\nrefs/heads/dev\n",
            root.display(),
            root.join(".git").display()
        ),
    );
    let mut direct = step(
        &[
            "--no-replace-objects",
            "symbolic-ref",
            "--quiet",
            "refs/heads/dev",
        ],
        "",
        "",
    );
    direct["exit"] = json!(1);
    let mut check = String::new();
    let mut headers = String::new();
    let mut input = String::new();
    let mut data = String::new();
    for (path, doc) in [
        ("judges", json!({})),
        ("projects", json!({"projects":[]})),
        ("files", json!({"files":[{"path":config},{"path":policy}]})),
        ("workflow", json!({"target_branch":"dev"})),
    ] {
        let bytes = doc.to_string();
        let oid = hex::encode(Sha256::digest(format!("blob {}\0{bytes}", bytes.len())));
        let header = format!("{oid} blob {}\n", bytes.len());
        check.push_str(&format!("{head}:{path}\n"));
        headers.push_str(&header);
        input.push_str(&format!("{oid}\n"));
        data.push_str(&format!("{header}{bytes}\n"));
    }
    let mut plan = vec![
        step(&["--version"], "", "git version 2.49.0\n"),
        step(
            &[
                "--no-replace-objects",
                "rev-parse",
                "--verify",
                "--end-of-options",
                "HEAD",
            ],
            "",
            &head,
        ),
        blob(config, &settings.to_string()),
        blob(policy, &cleanup.to_string()),
        step(
            &["--no-replace-objects", "check-ref-format", "refs/heads/dev"],
            "",
            "",
        ),
        direct,
        identity.clone(),
        blob(entry, &host.to_string()),
        step(
            &["--no-replace-objects", "cat-file", "--batch-check"],
            &check,
            &headers,
        ),
        step(
            &["--no-replace-objects", "cat-file", "--batch"],
            &input,
            &data,
        ),
        identity,
    ];
    let run = |temporary: bool, name: &str, steps: &[serde_json::Value]| {
        fs::write(root.join("git-plan"), serde_json::to_vec(steps).unwrap()).unwrap();
        fs::write(root.join("git-trace"), []).unwrap();
        let result = if temporary {
            TemporaryHost::registered_store(&root, config, name)
        } else {
            RetainedArtifact::registered_store(&root, config, name)
        };
        let trace = fs::read_to_string(root.join("git-trace")).unwrap();
        assert_eq!(trace.lines().count(), steps.len(), "{result:?} {trace}");
        result
    };
    assert_eq!(
        run(false, "runs", &plan).unwrap(),
        (root.join(objects).join("runs"), vec!["target/".to_owned()])
    );
    assert_eq!(
        run(true, "temp", &plan).unwrap(),
        (
            root.join(objects).join("temp"),
            vec!["out/".to_owned(), "bin/".to_owned()]
        )
    );
    assert!(!root.join(objects).exists());
    plan.pop();
    assert_eq!(
        run(true, "runs", &plan).unwrap_err(),
        "temporary producer is not prospectively adopted"
    );
    assert_eq!(
        run(false, "unknown", &plan).unwrap_err(),
        "retained producer store is not declared by its owner"
    );
    let alias = root.join(objects.trim_end_matches('/'));
    symlink(&root, &alias).unwrap();
    for temporary in [false, true] {
        assert_eq!(
            run(temporary, "temp", &plan).unwrap_err(),
            format!("symlink path is not allowed: {}", alias.display())
        );
    }
    assert_eq!(fs::read_link(alias).unwrap(), root);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_birth_and_reference_preserve_originals_on_collision() {
    use chrono_worktree::RetainedArtifact;
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let allocation = root.join("run");
    fs::create_dir(&allocation).unwrap();
    let outputs = ["target/".to_owned()];
    let mut events = Vec::new();
    let artifact = RetainedArtifact::begin_with_birth_observer(
        &root,
        "runs",
        &allocation,
        &outputs,
        "reader",
        "original",
        |event| events.push(event.to_owned()),
    )
    .unwrap();
    assert_eq!(
        events,
        [
            "store-open-entered",
            "birth-gate-entered",
            "birth-gate-acquired",
            "registry-read-entered",
            "registry-read-returned",
            "store-open-returned",
            "object-record-admitted"
        ]
    );
    let digest = |bytes: &[u8]| hex::encode(Sha256::digest(bytes));
    let record = root.join(format!("producer-records/{}.json", digest(b"run")));
    let read = || fs::read(&record).unwrap();
    let object = || serde_json::from_slice::<Value>(&read()).unwrap()["object"].clone();
    let verify = |prefix: &str, receipt: &Value| {
        let bytes = fs::read(root.join(receipt["path"].as_str().unwrap())).unwrap();
        assert_eq!(receipt["sha256"], digest(&bytes));
        let data: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(
            receipt["path"],
            format!(
                "{prefix}-{}.json",
                digest(&serde_json::to_vec(&data).unwrap())
            )
        );
        data
    };
    let first = read();
    let intent = verify("producer-intent", &object()["intent"]);
    assert_eq!(intent["consumer"], "reader");
    assert_eq!(intent["generated_outputs"], json!(outputs));
    assert_eq!(
        RetainedArtifact::begin(&root, "runs", &allocation, &outputs, "reader", "again")
            .err()
            .unwrap(),
        "producer artifact must be one new exact child directory"
    );
    assert_eq!(
        artifact.acquire("second", "waiting").unwrap_err(),
        "unsealed/disposed producer artifact cannot acquire or release consumers"
    );
    assert_eq!(read(), first);
    for file in ["stdout.bin", "stderr.bin", "binding.json"] {
        fs::write(allocation.join(file), b"{}").unwrap();
    }
    artifact.seal().unwrap();
    let sealed = read();
    let snapshot = object();
    verify("producer-publication", &snapshot["publication"]);
    assert_eq!(
        artifact.release("unknown", "done").unwrap_err(),
        "unknown consumer cannot publish released state"
    );
    assert_eq!(
        artifact.acquire("", "waiting").unwrap_err(),
        "consumer/release reason required"
    );
    let request = json!({"schema":"chrono-retained-artifact-reference/v1","path":"run",
        "identity":snapshot["identity"],"intent":snapshot["intent"],"consumer":"second",
        "released":false,"reason":"waiting"});
    let path = root.join(format!(
        "producer-reference-{}.json",
        digest(&serde_json::to_vec(&request).unwrap())
    ));
    fs::write(&path, b"{}").unwrap();
    assert_eq!(
        artifact.acquire("second", "waiting").unwrap_err(),
        "producer receipt collision"
    );
    assert_eq!(read(), sealed);
    assert_eq!(fs::read(&path).unwrap(), b"{}");
    let original = serde_json::to_vec(&request).unwrap();
    fs::write(&path, &original).unwrap();
    artifact.acquire("second", "waiting").unwrap();
    let acquired = object();
    let reference = &acquired["consumers"]["second"];
    assert_eq!(reference["released"], false);
    assert_eq!(verify("producer-reference", &reference["receipt"]), request);
    assert_eq!(fs::read(&path).unwrap(), original);
    artifact.release("second", "done").unwrap();
    let released = object();
    let end = verify(
        "producer-reference",
        &released["consumers"]["second"]["receipt"],
    );
    assert_eq!(end["released"], true);
    assert_eq!(end["reason"], "done");
    assert_eq!(
        released["consumers"]["reader"],
        snapshot["consumers"]["reader"]
    );
    assert_eq!(released["intent"], snapshot["intent"]);
    assert_eq!(fs::read(path).unwrap(), original);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_reference_signals_only_after_a_saved_release() {
    use policy::commit_reference;
    assert_eq!(
        commit_reference(
            Err("receipt".into()),
            |_: u8| panic!(),
            true,
            Some(7),
            |_| panic!()
        ),
        Err("receipt".into())
    );
    assert_eq!(
        commit_reference(
            Ok(3),
            |r| {
                assert_eq!(r, 3);
                Err("save".into())
            },
            true,
            Some(7),
            |_| panic!()
        ),
        Err("save".into())
    );
    for (release, root) in [(false, Some(7)), (true, None), (true, Some(7))] {
        let events = std::cell::RefCell::new(Vec::new());
        commit_reference(
            Ok(3),
            |r| {
                events.borrow_mut().push(r);
                Ok(())
            },
            release,
            root,
            |id| events.borrow_mut().push(id),
        )
        .unwrap();
        assert_eq!(
            events.into_inner(),
            if release && root.is_some() {
                vec![3, 7]
            } else {
                vec![3]
            }
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_declarations_use_native_names_defaults_and_first_match() {
    use policy::{ProducerDeclarations, ProducerLookupError, find_producer_declaration};
    let rows: Vec<policy::ProducerPolicy> = serde_json::from_str(
        r#"[
        {"id":"runs","directory":"one/","generated_outputs":[]},
        {"id":"runs","directory":"two/","generated_outputs":[],"temporary":true},
        {"id":"runs\u0000","directory":"three/","generated_outputs":[],"temporary":true}
    ]"#,
    )
    .unwrap();
    assert_eq!(ProducerDeclarations::len(&rows), 3);
    assert_eq!(rows.name(2), "runs\0");
    assert!(!rows.temporary(0));
    assert!(rows.temporary(1));
    assert!(matches!(
        find_producer_declaration(&rows, "runs", false),
        Ok(0)
    ));
    assert!(matches!(
        find_producer_declaration(&rows, "runs", true),
        Err(ProducerLookupError::NotTemporary(0))
    ));
    assert!(matches!(
        find_producer_declaration(&rows, "runs\0", true),
        Ok(2)
    ));
    assert!(matches!(
        find_producer_declaration(&rows, "run", false),
        Err(ProducerLookupError::Missing)
    ));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_release_observes_native_references_and_preserves_rolling_ownership() {
    use policy::{DrainRoute, Releases, drain_route, ordinary_released};
    use std::collections::BTreeMap;
    let mut refs = BTreeMap::<String, policy::ProducerReference>::new();
    assert!(ordinary_released(false, refs.values()));
    assert!(!ordinary_released(true, refs.values()));
    let entry = |released: bool| {
        serde_json::from_value(
            serde_json::json!({"released":released,"reason":"read","receipt":null}),
        )
        .unwrap()
    };
    refs.insert("c".into(), entry(true));
    refs.insert("a".into(), entry(true));
    refs.insert("b".into(), entry(false));
    let mut flags = refs.values();
    assert_eq!(flags.next_release(), Some(true));
    assert_eq!(flags.next_release(), Some(false));
    assert_eq!(flags.next_release(), Some(true));
    assert_eq!(flags.next_release(), None);
    let route = |released| drain_route(false, true, false, false, released, false);
    assert!(matches!(
        route(ordinary_released(false, refs.values())),
        DrainRoute::Protected
    ));
    refs.insert("b".into(), entry(true));
    assert!(matches!(
        route(ordinary_released(false, refs.values())),
        DrainRoute::Cleanup
    ));
    assert!(!ordinary_released(true, refs.values()));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_directory_wait_honors_deadline_and_stops_on_first_result() {
    use policy::GateEvent::{self, *};
    struct Attempts(std::vec::IntoIter<GateEvent<u8>>, Vec<u64>);
    impl policy::WaitSource<GateEvent<u8>, u64> for Attempts {
        fn receive_event(&mut self) -> GateEvent<u8> {
            self.0.next().expect("extra attempt")
        }
        fn apply_event(&mut self, millis: u64) {
            self.1.push(millis);
        }
    }
    let mut attempts = Attempts(vec![Busy(0), Busy(29), Held(7)].into_iter(), vec![]);
    assert_eq!(policy::acquire_directory(&mut attempts, 30), Ok(Some(7)));
    assert_eq!(attempts.1, [10, 10]);
    let mut attempts = Attempts(vec![Busy(30), Held(7)].into_iter(), vec![]);
    assert_eq!(policy::acquire_directory(&mut attempts, 30), Ok(None));
    assert_eq!((attempts.0.len(), attempts.1.len()), (1, 0));
    let mut attempts = Attempts(vec![Failed("kernel".into())].into_iter(), vec![]);
    assert_eq!(
        policy::acquire_directory(&mut attempts, 30),
        Err("kernel".into())
    );
    assert!(attempts.1.is_empty());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rolling_expiry_keeps_terminal_windows_and_clock_errors() {
    use std::time::{SystemTime, UNIX_EPOCH};
    let policy: policy::RollingPolicy = serde_json::from_value(serde_json::json!({
        "success_keep_seconds":1,"failure_keep_seconds":35000,
        "interrupted_keep_seconds":27000,"metadata_keep_seconds":9
    }))
    .unwrap();
    let seconds = || {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs()
    };
    let before = seconds();
    let (born, expires) = policy.birth_window().unwrap();
    assert!((before..=seconds()).contains(&born));
    assert_eq!(expires, born + 27000);
    for (terminal, diagnostics, expected) in [
        (None, true, 27010),
        (Some((50000, false)), false, 71600),
        (Some((50000, false)), true, 85000),
        (Some((50000, true)), false, 85000),
    ] {
        assert_eq!(
            policy::physical_expiry(10, terminal, diagnostics, 1, 35000, 27000),
            Ok(expected)
        );
    }
    assert_eq!(
        policy::physical_expiry(0, Some((u64::MAX - 21600, false)), false, 21600, 0, 0),
        Ok(u64::MAX)
    );
    assert_eq!(
        policy::physical_expiry(u64::MAX - 21599, None, false, 0, 0, 0),
        Err("temporary expiry overflow")
    );
    assert_eq!(policy::reached_deadline(Ok(9), 10), Ok(false));
    assert_eq!(policy::reached_deadline(Ok(10), 10), Ok(true));
    assert_eq!(
        policy::reached_deadline(Err("clock".into()), 10),
        Err("clock".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_gate_binds_real_contention_to_retry_and_rechecks_the_directory() {
    if run_lease_test_in_child(
        "producer_gate_binds_real_contention_to_retry_and_rechecks_the_directory",
    ) {
        return;
    }
    use policy::{DirectoryAttempts, DirectoryGate, WaitSource};
    use std::time::{Duration, Instant};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap().join("producer");
    let missing = DirectoryGate::acquire(&dir, Instant::now(), Duration::ZERO, &mut |_| {
        panic!("missing directory is not contention")
    })
    .err()
    .unwrap();
    assert!(missing.starts_with("directory ownership "), "{missing}");
    assert!(!dir.exists());
    fs::create_dir(&dir).unwrap();
    let mut held = DirectoryGate::available(&dir).unwrap();
    held.as_ref().unwrap().stable().unwrap();
    let mut count = 0;
    let timeout = DirectoryGate::acquire(&dir, Instant::now(), Duration::ZERO, &mut |event| {
        assert_eq!(event, "birth-gate-busy");
        count += 1;
    })
    .err()
    .unwrap();
    assert!(timeout.contains("producer directory admission remains busy"));
    assert!(timeout.ends_with("bound_millis=0"));
    assert_eq!(count, 1);
    held.as_ref().unwrap().stable().unwrap();
    let mut sleeps = Vec::new();
    let mut observed = Vec::new();
    let mut observer = |event: &str| observed.push(event.to_owned());
    let mut io = DirectoryAttempts {
        directory: &dir,
        began: Instant::now(),
        observer: &mut observer,
        sleep: |delay| {
            sleeps.push(delay);
            if sleeps.len() == 2 {
                drop(held.take().unwrap());
            }
            assert!(sleeps.len() <= 3);
        },
    };
    let gate = policy::acquire_directory(&mut io, u128::MAX)
        .unwrap()
        .unwrap();
    io.apply_event(17);
    assert_eq!(sleeps, [10, 10, 17].map(Duration::from_millis));
    assert_eq!(observed, ["birth-gate-busy", "birth-gate-busy"]);
    gate.stable().unwrap();
    assert!(DirectoryGate::available(&dir).unwrap().is_none());
    let original = dir.with_file_name("original");
    fs::rename(&dir, &original).unwrap();
    fs::create_dir(&dir).unwrap();
    assert_eq!(
        gate.stable().unwrap_err(),
        "held ownership lease identity changed"
    );
    assert!(DirectoryGate::available(&original).unwrap().is_none());
    drop(gate);
    assert!(DirectoryGate::available(&original).unwrap().is_some());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_identity_mismatch_short_circuits_later_observations() {
    assert_eq!(
        policy::admit_birth(true, || panic!("legacy read")),
        Ok(false)
    );
    assert!(
        policy::admit_birth(false, || Ok(true))
            .unwrap_err()
            .contains("preserve original")
    );
    assert_eq!(
        policy::open_identity(
            "chrono-retained-producer/v2",
            "a",
            "b",
            || panic!("directory"),
            || panic!("records")
        ),
        Ok(false)
    );
    assert_eq!(
        policy::owner_unchanged(
            Ok(true),
            || Ok(false),
            || panic!("fingerprint"),
            || panic!("read")
        ),
        Ok(false)
    );
    assert_eq!(
        policy::owner_unchanged(
            Ok(true),
            || Ok(true),
            || Err("fingerprint".into()),
            || panic!("read")
        ),
        Err("fingerprint".into())
    );
    assert_eq!(
        policy::object_address(Err("relative".into()), 2, "producer-records"),
        Err("relative".into())
    );
    assert!(policy::object_address(Ok(()), 1, "producer-records").is_err());
    assert_eq!(
        policy::physical_record(Ok(false), || panic!("symlink")),
        Ok(false)
    );
    let mut loaded = vec![7];
    let mut guard = Some(11);
    policy::drop_binding(&mut loaded, &mut guard);
    assert!(loaded.is_empty() && guard.is_none());
    assert_eq!(
        policy::load_if_held::<(), _>(false, || panic!("decode busy")),
        Ok(false)
    );
    assert_eq!(
        policy::object_exclusion(Err("owner".into()), Some(1), |_| panic!("lease")),
        Err("owner".into())
    );
    assert_eq!(
        policy::accept_owned("a", "b", || panic!("lease"), || panic!("owner")).unwrap_err(),
        "producer record addresses a different allocation"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_record_requires_exact_owner_window_and_consumer_or_cache() {
    assert_eq!(
        policy::exact_registration(
            "chrono-retained-producer-object/v1",
            false,
            || panic!("address"),
            1,
            false
        ),
        Ok(false)
    );
    assert_eq!(
        policy::exact_registration(
            "chrono-retained-producer-object/v1",
            true,
            || Ok(true),
            0,
            false
        ),
        Ok(false)
    );
    assert_eq!(
        policy::exact_registration(
            "chrono-retained-producer-object/v1",
            true,
            || Ok(true),
            0,
            true
        ),
        Ok(true)
    );
    assert_eq!(
        policy::metadata_gate(Some(3), |n| Ok((n, false)), || panic!("fallback")).unwrap_err(),
        "rolling directory metadata identity changed"
    );
    let valid = |deadline, cache| {
        policy::producer_intent(
            true,
            true,
            true,
            true,
            true,
            Some((true, true, 5, deadline)),
            cache,
        )
    };
    assert!(!valid(Some(4), None));
    assert!(valid(Some(5), Some(true)));
    assert!(!valid(Some(6), Some(false)));
    assert!(!policy::legacy_member(false, 1, true));
    assert_eq!(
        policy::save_object(&[1, 2], 0, |_| panic!("multiple")).unwrap_err(),
        "producer save requires one exact owned object"
    );
    assert!(policy::save_object(&[1], 1, |_| panic!("index")).is_err());
    assert_eq!(
        policy::save_object(&[7], 0, |n| Err(n.to_string())),
        Err("7".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn partition_reentry_never_replaces_unknown_bytes_and_rechecks_before_activation() {
    use std::cell::Cell;
    assert!(policy::partition_entry(false, || panic!("lookup")).is_err());
    assert_eq!(policy::namespace_birth(true, || panic!("new")), Ok(()));
    assert!(policy::namespace_birth(false, || Ok(false)).is_err());
    for (existing, record, writes) in [
        (None, false, true),
        (Some(true), false, false),
        (None, true, true),
        (Some(true), true, true),
    ] {
        let called = Cell::new(false);
        policy::partition_write(Ok(existing), record, || {
            called.set(true);
            Ok(())
        })
        .unwrap();
        assert_eq!(called.get(), writes);
    }
    for record in [false, true] {
        assert!(policy::partition_write(Ok(Some(false)), record, || panic!("replace")).is_err());
    }
    assert_eq!(
        policy::partition_source(Ok(false), || panic!("fingerprint")),
        Ok(false)
    );
    for stop in 0..=4 {
        let calls = Cell::new(0);
        let step = |i: usize| {
            assert_eq!(calls.replace(i + 1), i);
            if i == stop {
                Err(i.to_string())
            } else {
                Ok(())
            }
        };
        let out =
            policy::activate_partition(step(0), || step(1), || step(2).map(|_| true), || step(3));
        if stop == 4 {
            assert_eq!(out, Ok(()))
        } else {
            assert_eq!(out, Err(stop.to_string()))
        }
        assert_eq!(calls.get(), (stop + 1).min(4));
    }
    assert!(
        policy::activate_partition(Ok(()), || Ok(()), || Ok(false), || panic!("activate")).is_err()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_and_receipt_errors_keep_the_original_diagnosis() {
    assert_eq!(
        policy::published_bytes(false, || panic!("decode")),
        Ok(false)
    );
    assert_eq!(
        policy::sealed_publication(true, None::<u8>, |_| panic!("missing")).unwrap_err(),
        "producer publication is missing"
    );
    assert_eq!(
        policy::consumer_publication(None::<u8>, false, true, |_| panic!("inline")),
        Ok(())
    );
    assert!(policy::consumer_publication(None::<u8>, true, true, |_| panic!("inline")).is_err());
    assert_eq!(
        policy::consumer_publication(Some("read"), true, false, |e| Err(e.into())),
        Err("read".into())
    );
    assert_eq!(
        policy::retain_receipt(Ok(Some(vec![7])), |v| Ok(v == &[7]), || panic!("rewrite")),
        Ok(vec![7])
    );
    assert_eq!(
        policy::retain_receipt(Ok(Some(1)), |_| Ok(false), || panic!("collision")),
        Err("producer receipt collision".into())
    );
    assert_eq!(
        policy::retain_receipt(Ok(None), |_| panic!("decode"), || Ok(9)),
        Ok(9)
    );
    assert_eq!(
        policy::store_resolution("failed", Some("load"), Some(7)),
        Err("load".into())
    );
    let mut root = Some(1);
    assert!(policy::bind_coordinator(&mut root, false, 2).is_err());
    assert_eq!(root, Some(1));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_release_keeps_disposal_and_notification_boundaries() {
    assert!(!policy::reference_signal(false, Some(1), |_| panic!(
        "acquire"
    )));
    assert!(!policy::reference_signal(true, None::<u8>, |_| panic!(
        "no root"
    )));
    assert!(policy::reference_signal(true, Some(2), |n| assert_eq!(
        n,
        2
    )));
    assert!(policy::reference_state(false, false, false, true, true).is_err());
    assert!(policy::reference_state(false, true, false, false, false).is_ok());
    assert!(policy::reference_state(true, false, true, false, true).is_err());
    assert!(policy::reference_state(true, false, true, true, true).is_ok());
    assert_eq!(
        policy::reference_state(true, false, false, true, false),
        Err("unknown consumer cannot publish released state")
    );
    assert_eq!(
        policy::generated_directory(Ok(None), || panic!("missing")),
        Ok(None::<u8>)
    );
    assert!(policy::generated_directory::<u8, _>(Ok(Some(false)), || panic!("file")).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn producer_rejects_changed_sealed_evidence_before_rewriting_registration() {
    use chrono_worktree::RetainedArtifact;
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let allocation = root.join("output");
    fs::create_dir(&allocation).unwrap();
    let begin = |paths: &[String]| {
        RetainedArtifact::begin(&root, "runs", &allocation, paths, "reader", "processing")
    };
    assert!(begin(&["target/".into(), "target/nested/".into()]).is_err());
    assert!(begin(&["binding.json/".into()]).is_err());
    assert!(!root.join("objects.json").exists());
    let artifact = begin(&["target/".into()]).unwrap();
    let registration = fs::read_dir(root.join("producer-records"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let original = fs::read(&registration).unwrap();
    assert!(artifact.release("reader", "early").is_err());
    assert_eq!(fs::read(&registration).unwrap(), original);
    for name in ["stdout.bin", "stderr.bin", "binding.json"] {
        fs::write(allocation.join(name), b"{}").unwrap();
    }
    artifact.seal().unwrap();
    let sealed = fs::read(&registration).unwrap();
    assert_ne!(sealed, original);
    assert!(artifact.release("unknown", "done").is_err());
    fs::write(allocation.join("stdout.bin"), b"[]").unwrap();
    let error = "producer original evidence changed; preserve object";
    assert_eq!(
        RetainedArtifact::resume(&root, "runs", &allocation)
            .err()
            .unwrap(),
        error
    );
    assert_eq!(artifact.release("reader", "done").unwrap_err(), error);
    assert_eq!(fs::read(&registration).unwrap(), sealed);
    fs::write(allocation.join("stdout.bin"), b"{}").unwrap();
    RetainedArtifact::resume(&root, "runs", &allocation)
        .unwrap()
        .release("reader", "done")
        .unwrap();
    assert_ne!(fs::read(&registration).unwrap(), sealed);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn linked_slots_are_separate_from_primary_requests_and_checked_before_dispatch() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap().join("primary");
    let scope = scoped_producer(&root, "");
    let mut doc: Value = serde_json::from_slice(&fs::read(&scope).unwrap()).unwrap();
    let slot = ".chrono-harness/state/collection/check.json";
    doc["owners"][0]["expire_linked_check_slots"] = json!([slot]);
    for local in [false, true] {
        let mut expected = json!({"operation":"observe-maintenance"});
        if local {
            doc["owners"][0]["expire_local_check_slots"] = json!([slot]);
            expected["expire_local_check_slots"] = json!([slot]);
        }
        fs::write(&scope, doc.to_string()).unwrap();
        let mut calls = 0;
        let result = chrono_worktree::exercise_scope(&scope, None, &root, |_, request| {
            calls += 1;
            assert_eq!(request, expected);
            Ok(
                json!({"status":"maintained","round_started":true,"owned_work_joined":true,
                "output_retention":{"local_check_slots":{(slot):{"status":"retained"}}},
                "complete_inventory":{"publication_complete":true,"status":"observed"}}),
            )
        })
        .unwrap();
        assert_eq!(calls, 1);
        assert_eq!(result["complete"], true, "{result}");
    }
    for invalid in [
        json!([slot, slot]),
        json!([".chrono-harness/state/../check.json"]),
        json!([".chrono-harness/state/collection/report.json"]),
        json!(["/check.json"]),
        json!(["other/path/check.json"]),
    ] {
        doc["owners"][0]["expire_linked_check_slots"] = invalid;
        fs::write(&scope, doc.to_string()).unwrap();
        assert!(
            chrono_worktree::exercise_scope(&scope, None, &root, |_, _| panic!("dispatch"))
                .is_err()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn linked_selection_requires_a_handed_off_generation_and_a_stable_exclusive_lease() {
    if run_lease_test_in_child(
        "linked_selection_requires_a_handed_off_generation_and_a_stable_exclusive_lease",
    ) {
        return;
    }
    use policy::{explicit_generation, linked_observation, linked_slot_lease};
    let settled = explicit_generation(true, false, true, false, 0, false);
    for (requested, state, generation, handed_off) in [
        (false, "terminal", settled, true),
        (true, "active", settled, true),
        (true, "retained", settled, true),
        (true, "terminal", settled, false),
        (
            true,
            "terminal",
            explicit_generation(true, true, true, false, 0, false),
            true,
        ),
        (
            true,
            "terminal",
            explicit_generation(true, false, false, false, 0, false),
            true,
        ),
        (
            true,
            "terminal",
            explicit_generation(true, false, true, true, 0, false),
            true,
        ),
        (
            true,
            "terminal",
            explicit_generation(true, false, true, false, 1, false),
            true,
        ),
        (
            true,
            "terminal",
            explicit_generation(true, false, true, false, 0, true),
            true,
        ),
    ] {
        let denied = linked_slot_lease(requested, state, generation, handed_off, || {
            panic!("must not acquire a checkout lease")
        });
        assert_eq!(denied, Ok(None::<u8>));
    }
    let acquire = |outcome| linked_slot_lease(true, "terminal", settled, true, || outcome);
    assert_eq!(acquire(Err("bad lease".into())), Err("bad lease".into()));
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().canonicalize().unwrap().join("owner.lease");
    let reader = policy::Lease::acquire(&path, None, true, false, None)
        .unwrap()
        .unwrap();
    let id = reader.id().to_owned();
    let take = || policy::Lease::acquire(&path, Some(&id), false, true, None);
    let busy = linked_slot_lease(true, "terminal", settled, true, take).unwrap();
    assert!(busy.is_none());
    assert_eq!(
        linked_observation(
            busy.as_ref(),
            |_| panic!("lease"),
            |selected| {
                assert!(!selected);
                Ok(true)
            }
        ),
        Ok(true)
    );
    drop(reader);
    let held = linked_slot_lease(true, "terminal", settled, true, take).unwrap();
    assert_eq!(
        linked_observation(held.as_ref(), policy::Lease::stable, |_| Ok(false)),
        Err("selected linked retention disappeared".into())
    );
    assert_eq!(
        linked_observation(held.as_ref(), policy::Lease::stable, |selected| {
            assert!(selected);
            assert!(take()?.is_none());
            Ok(true)
        }),
        Ok(true)
    );
    assert_eq!(
        linked_observation(held.as_ref(), policy::Lease::stable, |_| Err(
            "runner".into()
        )),
        Err("runner".into())
    );
    assert!(
        linked_observation(held.as_ref(), policy::Lease::stable, |_| {
            fs::rename(&path, path.with_extension("held")).unwrap();
            fs::write(&path, b"replacement").unwrap();
            Ok(true)
        })
        .is_err()
    );
    assert!(
        linked_observation(held.as_ref(), policy::Lease::stable, |_| panic!("changed")).is_err()
    );
    assert_eq!(acquire(Ok(Some(9u8))), Ok(Some(9u8)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn linked_maintenance_reports_each_selected_slot_without_inheriting_primary_rights() {
    use serde_json::{Value, json};
    use std::io::Write;
    for count in [0, 1, 256] {
        let slots: Vec<_> = (0..count)
            .map(|i| format!(".chrono-harness/state/{i}/check.json"))
            .collect();
        let mut record = json!({"root":"/primary","root_id":"1:2","common_id":"1:3",
            "config_sha256":"a".repeat(64),"cleanup_sha256":"b".repeat(64),
            "expire_collection_baselines":true,"expire_local_check_slots":[".chrono-harness/state/main/check.json"]});
        if count != 0 {
            record["expire_linked_check_slots"] = json!(slots);
        }
        let owner: policy::ScopeOwner = serde_json::from_value(record).unwrap();
        let selection = owner.retention(true);
        let mut expected = json!({"operation":"observe-maintenance"});
        let mut receipt = json!({});
        if count > 0 {
            expected["expire_local_check_slots"] = json!(slots);
            for slot in &slots {
                receipt["local_check_slots"][slot] = json!({"status":"retained"});
            }
        }
        let began = std::time::Instant::now();
        let mut calls = 0;
        for _ in 0..100 {
            policy::linked_observation(
                (count > 0).then_some(&1u8),
                |_| Ok(()),
                |eligible| {
                    calls += 1;
                    assert_eq!(eligible, count > 0);
                    assert_eq!(selection.request(), expected);
                    selection.validate(&receipt)?;
                    Ok(true)
                },
            )
            .unwrap();
        }
        let elapsed = began.elapsed();
        assert_eq!(calls, 100);
        writeln!(
            std::io::stderr(),
            "linked slots={count} calls={calls} elapsed={elapsed:?} request={} receipt={} bytes",
            expected.to_string().len(),
            receipt.to_string().len()
        )
        .unwrap();
        let Some(last) = slots.last() else { continue };
        let row = &mut receipt["local_check_slots"][last];
        *row = Value::Null;
        assert!(selection.validate(&receipt).is_err());
        for status in ["released", "retained", "unoccupied"] {
            receipt["local_check_slots"][last] = json!({"status":status});
            selection.validate(&receipt).unwrap();
        }
        for status in [
            "failed",
            "not-established",
            "",
            "different-generation",
            "missing-generation",
            "unresolved-inputs",
            "unknown",
        ] {
            receipt["local_check_slots"][last] = json!({"status":status});
            assert!(selection.validate(&receipt).unwrap_err().contains(last));
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scope_input_limits_and_pins_reject_before_decode() {
    assert_eq!(
        policy::bounded_input(false, 8, |_| panic!("non-file")).unwrap_err(),
        "expected physical file"
    );
    assert_eq!(
        policy::bounded_input(true, 2, |n| {
            assert_eq!(n, 3);
            Ok(vec![1, 2])
        }),
        Ok(vec![1, 2])
    );
    assert_eq!(
        policy::bounded_input(true, 2, |_| Ok(vec![1, 2, 3])).unwrap_err(),
        "scope input exceeds limit"
    );
    assert!(policy::pinned_scope::<(), _>(Some("old"), "new", || panic!("decode")).is_err());
    assert_eq!(policy::pinned_scope(Some("new"), "new", || Ok(7)), Ok(7));
    for status in [None, Some(""), Some("not-established"), Some("failed")] {
        assert!(!policy::slot_result(status));
    }
    assert!(policy::slot_result(Some("retained")));
    assert!(policy::baseline_result(false, None, None, None));
    assert!(!policy::baseline_result(true, Some(0), None, Some(0)));
    assert!(!policy::baseline_result(true, Some(1), Some(0), Some(0)));
    assert!(policy::baseline_result(true, Some(0), Some(0), Some(1)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn owner_rounds_visit_every_owner_and_keep_discovery_or_first_failure() {
    for clean in [true, false] {
        for stop in 0..=3 {
            let (state, actions, ok) = policy::owner_rounds(10, clean, 3, |s, i| {
                assert_eq!(s, i + 10);
                (s + 1, s, i != stop)
            });
            assert_eq!(
                (state, actions, ok),
                (13, vec![10, 11, 12], clean && stop == 3)
            );
        }
    }
    assert_eq!(
        policy::final_scan::<(), _>(0, true, || panic!("nothing ran")),
        (None, true)
    );
    assert_eq!(policy::final_scan(1, true, || (3, false)), (Some(3), false));
    assert_eq!(policy::final_scan(1, false, || (3, true)), (Some(3), false));
    assert!(!policy::audited_round(
        true,
        true,
        "maintained",
        false,
        "observed"
    ));
    assert!(!policy::audited_round(
        true,
        false,
        "maintained",
        true,
        "observed"
    ));
    assert!(policy::audited_round(
        true,
        true,
        "maintained",
        true,
        "observed"
    ));
    assert!(policy::scope_status(None).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn owner_admission_binds_identity_before_launch_and_checks_the_original() {
    use std::cell::Cell;
    assert_eq!(
        policy::owner_observation(false, false, None),
        Some("owner outside scope")
    );
    assert_eq!(
        policy::owner_observation(false, true, None),
        Some("owner was not observed")
    );
    assert_eq!(
        policy::owner_observation(true, false, Some((true, true, false))),
        Some("owner identity differs from registration")
    );
    assert_eq!(
        policy::same_owner(Ok::<_, ()>(false), || panic!("git id")),
        Ok(false)
    );
    let marked = Cell::new(false);
    assert_eq!(
        policy::run_admitted::<(), (), _, _, _>(
            Err("outside"),
            || panic!("mark"),
            |_| panic!("launch")
        ),
        Err("outside")
    );
    assert_eq!(
        policy::run_admitted(
            Ok(4),
            || marked.set(true),
            |cfg| {
                assert!(marked.get());
                assert_eq!(cfg, 4);
                Err::<(), _>("offline")
            }
        ),
        Err("offline")
    );
    assert_eq!(
        policy::report_original::<(), _>(None, |_| panic!("read")).unwrap_err(),
        "missing owner report path"
    );
    assert_eq!(
        policy::report_original(Some("out"), |p| Ok((3, p != "out"))).unwrap_err(),
        "owner report changed"
    );
    assert_eq!(
        policy::report_original(Some("out"), |_| Ok((3, true))),
        Ok(("out", 3))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scope_links_and_directory_traversal_preserve_failed_boundaries() {
    use policy::Admission;
    assert!(matches!(
        policy::address_admission(false, true, Some(true)),
        Admission::Outside
    ));
    assert!(matches!(
        policy::address_admission(true, false, Some(false)),
        Admission::Unverified
    ));
    assert!(matches!(
        policy::address_admission(true, false, None),
        Admission::Absent
    ));
    assert_eq!(
        policy::absent_address(Err::<(), _>("absolute"), || panic!("stat")),
        Err("absolute")
    );
    assert!(policy::registered_link(true, true, None, Some(true)));
    assert!(!policy::registered_link(true, true, Some(false), None));
    assert!(!policy::registered_link(true, false, None, Some(true)));
    assert_eq!(
        policy::enter_directory(2, 1, 257, || panic!("insert")),
        Err("cross-volume boundary")
    );
    assert_eq!(
        policy::enter_directory(1, 1, 257, || panic!("insert")),
        Err("directory depth exceeded")
    );
    assert_eq!(policy::enter_directory(1, 1, 256, || false), Ok(false));
    assert_eq!(
        policy::pointer_step(0, true, false, |_| None, |_| panic!("push")),
        Err("invalid Git pointer parent")
    );
    assert!(policy::registration_target(false, || panic!("common")).is_err());
    assert_eq!(
        policy::checked_subtree(Err("read"), || panic!("stable")),
        Err("read")
    );
    assert_eq!(
        policy::checked_subtree(Ok(12), || Err("changed")),
        Err("changed")
    );
    assert_eq!(policy::file_charge(0, false, true, 512), (Some("link"), 0));
    assert_eq!(policy::file_charge(1, false, true, 512), (None, 512));
    assert_eq!(
        policy::account_entry(7, Err("unreadable"), |e| assert_eq!(e, "unreadable")),
        Ok(7)
    );
    assert_eq!(
        policy::account_entry(u64::MAX, Ok::<_, ()>(1), |_| panic!("read")),
        Err("byte count overflow")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn managed_resources_use_detached_head_and_reject_unsafe_paths() {
    use policy::Resource;
    assert_eq!(policy::implicit_claim(1, 2, 3), (vec![], vec![1, 2, 3]));
    assert_eq!(
        policy::decode_claim::<(), _, _, _>("old", "actual", || "identity", || panic!("decode")),
        Err("identity")
    );
    assert!(matches!(
        policy::resource_kind("git:branch", true, false, false, false),
        Resource::Head
    ));
    assert!(matches!(
        policy::resource_kind("git:branch", false, true, false, false),
        Resource::Branch
    ));
    assert!(matches!(
        policy::resource_kind("git:branch", false, false, false, false),
        Resource::DetachedError
    ));
    for part in ["", ".", "..", ".GiT"] {
        assert!(!policy::checkout_component(
            part,
            part.eq_ignore_ascii_case(".git")
        ));
    }
    assert!(policy::checkout_component("git", false));
    assert_eq!(
        policy::resolve_claim::<u8, _, _>(Err("read"), || panic!("writes")),
        Err("read")
    );
    assert_eq!(policy::scope_required(1, || panic!("exists")), Ok(true));
    assert_eq!(
        policy::scope_required(0, || Err("lookup".into())),
        Err("lookup".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publication_reaches_only_the_first_failing_operation() {
    use std::cell::Cell;
    for stop in 0..=5 {
        let calls = Cell::new(0);
        let step = |i| {
            assert_eq!(calls.replace(i + 1), i);
            if i == stop { Err(i) } else { Ok(()) }
        };
        let result = policy::publish_claim(
            step(0),
            || step(1),
            || step(2),
            || step(3),
            || {
                step(4)?;
                Ok(17)
            },
        );
        if stop == 5 {
            assert_eq!(result, Ok(17));
        } else {
            assert_eq!(result, Err(stop));
        }
        assert_eq!(calls.get(), (stop + 1).min(5));
    }
    assert_eq!(policy::recover_staging(None, || panic!("remove")), Ok(()));
    assert!(policy::recover_staging(Some(false), || panic!("wrong identity")).is_err());
    assert_eq!(
        policy::recover_staging(Some(true), || Err("remove".into())),
        Err("remove".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn live_claims_do_not_expire_and_unstable_leases_prevent_unlink() {
    assert_eq!(
        policy::sweep_claim(
            Ok(None::<u8>),
            |_| panic!("stable"),
            || panic!("unlink"),
            || Err("conflict")
        ),
        Err("conflict")
    );
    assert_eq!(
        policy::sweep_claim(
            Ok(Some(7)),
            |l| Err(*l),
            || panic!("unlink"),
            || panic!("conflict")
        ),
        Err(7)
    );
    assert_eq!(
        policy::sweep_claim(
            Ok(Some(7)),
            |_| Ok(()),
            || Ok::<_, ()>(()),
            || panic!("conflict")
        ),
        Ok(true)
    );
    assert_eq!(
        policy::cleanup_claims(Ok(false), || panic!("lease"), |_: &u8| Err("sweep")),
        Ok(0)
    );
    assert_eq!(
        policy::cleanup_claims(Ok(true), || Ok(None::<u8>), |_| Err("sweep")),
        Ok(0)
    );
    assert!(!policy::release_claim(
        Some(1),
        |_| None::<u8>,
        |_| panic!("stable"),
        || panic!("child still holds file")
    ));
    assert!(!policy::release_claim(
        Some(1),
        |_| Some(2),
        |_| false,
        || panic!("unstable")
    ));
    assert!(policy::release_claim(
        Some(1),
        |g| Some(g + 1),
        |lease| *lease == 2,
        || true
    ));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn custody_replay_preserves_invalid_history_and_stops_on_the_first_broken_link() {
    assert_eq!(
        policy::cache_release(None::<u8>, |_| panic!("no receipt")),
        Ok(None)
    );
    assert_eq!(policy::cache_release(Some(7), |n| Ok(n)), Ok(Some(7)));
    assert_eq!(
        policy::cache_release(Some(7), |_| Err("read".into())),
        Err("read".into())
    );
    let chain = |previous, distinct, disjoint| {
        policy::cache_receipt(
            "chrono-main-cache-adoption/v1",
            true,
            previous,
            "unknown",
            "not-performed",
            "not-claimed",
            true,
            2,
            distinct,
            disjoint,
        )
    };
    assert!(chain(true, 2, true));
    assert!(!chain(true, 1, true));
    assert!(!chain(true, 2, false));
    let result = policy::replay_entries(1, 3, |owned, i| {
        assert!(i < 2);
        policy::extend_custody(
            owned,
            chain(i == 0, 2, true),
            if i == 1 {
                Err("bad head".into())
            } else {
                Ok(())
            },
            |n| {
                assert_eq!((n, i), (1, 0));
                (n + 2, true)
            },
        )
    });
    assert_eq!(
        result.unwrap_err(),
        "main cache adoption chain does not bind current custody"
    );
    assert_eq!(
        policy::extend_custody(1, true, Err("bad head".into()), |_| panic!("union")),
        Err("bad head".into())
    );
    assert_eq!(
        policy::extend_custody(1, true, Ok(()), |n| (n + 1, false)).unwrap_err(),
        "main cache adoption has an invalid ownership transition"
    );
    let kept = policy::inventory_pass(Vec::new(), 4, |rows, i| {
        policy::protected_history(rows, i, [None, Some(true), Some(false), None][i])
    });
    assert_eq!(kept, [0, 2, 3]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn custody_requires_distinct_declared_paths_and_only_transfers_the_difference() {
    assert!(!policy::disposable_selection(2, 1, 2, |_, _| panic!(
        "duplicate"
    )));
    assert!(!policy::disposable_selection(1, 1, 0, |_, _| panic!(
        "empty"
    )));
    assert!(!policy::disposable_selection(3, 3, 2, |i, j| {
        assert!(i < 2);
        i == 0 && j == 1
    }));
    assert!(policy::disposable_selection(2, 2, 2, |i, j| {
        assert!(i == 0 || j == 0);
        i != j
    }));
    let held = policy::custody_delta(Vec::new(), "old", true);
    assert!(policy::already_managed(held.len()));
    assert_eq!(policy::custody_delta(held, "new", false), ["new"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn custody_rechecks_identity_paths_bytes_and_lease_before_advancing() {
    use std::cell::Cell;
    for stop in ["entry", "paths", "read", "changed", "lease", "ok"] {
        let last = Cell::new("start");
        let step = |from, to| {
            assert_eq!(last.replace(to), from);
            if stop == to {
                Err(to.to_owned())
            } else {
                Ok(())
            }
        };
        let out = policy::recheck_custody(
            step("start", "entry"),
            || step("entry", "paths"),
            || {
                step("paths", "read")?;
                Ok(stop != "changed")
            },
            || step("read", "lease"),
        );
        match stop {
            "changed" => assert_eq!(
                (out.unwrap_err().as_str(), last.get()),
                (
                    "current custody declaration changed before adoption",
                    "read"
                )
            ),
            "ok" => assert_eq!((out, last.get()), (Ok(()), "lease")),
            _ => assert_eq!((out.unwrap_err().as_str(), last.get()), (stop, stop)),
        }
    }
    assert_eq!(
        policy::advance_owner(None::<(u64, ())>, true, "missing").unwrap_err(),
        "missing"
    );
    assert_eq!(
        policy::advance_owner(Some((u64::MAX, ())), true, "missing").unwrap_err(),
        "ownership generation overflow"
    );
    assert_eq!(
        policy::advance_owner(Some((u64::MAX - 1, 17)), false, "missing"),
        Ok((17, u64::MAX, false))
    );
    assert_eq!(
        policy::qualified_adoption(Err("attachment"), || panic!("lease")),
        Err("attachment")
    );
    assert_eq!(
        policy::qualified_adoption(Ok(()), || Err("lease")),
        Err("lease")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_adoption_keeps_same_branch_and_requires_explicit_detached_import() {
    assert!(policy::migration_enrollment("retained"));
    assert!(!policy::migration_enrollment("pending"));
    assert_eq!(policy::migration_branch("HEAD", None), Ok("HEAD"));
    assert!(policy::migration_branch("refs/tags/x", None).is_err());
    assert_eq!(policy::migration_branch("refs/heads/x", Some("x")), Ok("x"));
    let change = |branch, kind, status, terminal, registered| {
        policy::checkout_change(
            branch, "old", "initial", status, terminal, kind, false, registered,
        )
    };
    assert_eq!(change("old", "birth", "retained", true, false), Ok(None));
    assert!(change("HEAD", "birth", "active", false, true).is_err());
    assert_eq!(
        change("HEAD", "import", "active", false, false),
        Ok(Some(Some("HEAD")))
    );
    assert_eq!(
        change("initial", "birth", "active", false, true),
        Ok(Some(None))
    );
    assert!(change("new", "birth", "active", false, false).is_err());
    assert!(change("new", "birth", "retained", false, true).is_err());
    assert!(change("new", "import", "active", true, true).is_err());
    assert_eq!(policy::transfer_birth(true, Some(7)), None);
    assert_eq!(policy::transfer_birth(false, Some(7)), Some(7));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn policy_source_and_replay_do_not_replace_an_invalid_fixed_input() {
    assert_eq!(
        policy::migration_source(false, || panic!("wrong HEAD")).unwrap_err(),
        "cleanup policy source changed before adoption"
    );
    assert_eq!(
        policy::migration_source(true, || Err("tree".into())),
        Err("tree".into())
    );
    assert!(policy::migration_receipt(
        "chrono-worktree-policy-migration/v1",
        true,
        true,
        "not-claimed",
        "not-performed"
    ));
    assert!(!policy::migration_receipt(
        "chrono-worktree-policy-migration/v1",
        true,
        false,
        "not-claimed",
        "not-performed"
    ));
    assert_eq!(
        policy::historical_source(Err("head".into()), false, false),
        Err("head".into())
    );
    assert!(policy::historical_source(Ok(()), false, true).is_err());
    assert_eq!(
        policy::binding_source(1, Some((Err("oid"), 2, false, false))),
        Err("oid")
    );
    assert_eq!(
        policy::binding_source(1, Some((Ok::<_, ()>(()), 2, true, false))),
        Ok((2, true, false))
    );
    assert_eq!(
        policy::binding_source::<_, ()>(1, None),
        Ok((1, true, true))
    );
    assert_eq!(
        policy::migration_blob::<u8, _, _>(
            Err("path".into()),
            true,
            || panic!("blob"),
            |_| panic!("digest")
        ),
        Err("path".into())
    );
    assert_eq!(
        policy::migration_blob::<u8, _, _>(Ok(()), false, || panic!("absent"), Option::is_none),
        Ok(None)
    );
    assert_eq!(
        policy::migration_blob(Ok(()), true, || Ok(5), |n| *n == Some(6)).unwrap_err(),
        "migration source does not match retained policy inputs"
    );
    assert_eq!(
        policy::policy_snapshots::<u8, _, _>(Err("previous"), || panic!("next")),
        Err("previous")
    );
    assert_eq!(
        policy::policy_snapshots(Ok::<_, ()>(vec![1, 2]), || Ok(vec![3])),
        Ok(vec![1, 2, 3])
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn policy_requalification_keeps_error_priority_and_protects_the_original() {
    assert_eq!(
        policy::policy_admission(false, false, false),
        Err("migration target must adopt its own committed policy/configuration")
    );
    assert!(policy::policy_admission(true, false, false).is_err());
    assert!(policy::policy_admission(true, false, true).is_ok());
    assert!(!policy::changed_policy(true, true, true));
    assert!(policy::changed_policy(true, true, false));
    assert_eq!(policy::current_binding(false, 1, 2), 1);
    assert_eq!(policy::current_binding(true, 1, 2), 2);
    assert_eq!(
        policy::recheck_policy(Ok(false), Some(7), |_| panic!("source")).unwrap_err(),
        "migration target policy changed before adoption"
    );
    assert_eq!(
        policy::recheck_policy(Ok(true), Some(7), |s| Ok(s == 8)).unwrap_err(),
        "cleanup policy source changed before adoption"
    );
    assert_eq!(
        policy::recheck_policy(Ok(true), None::<u8>, |_| panic!("source")),
        Ok(())
    );
    assert_eq!(
        policy::protect_migration(None::<u8>, |_| panic!("no receipt")),
        Ok(())
    );
    assert_eq!(
        policy::publish_adoption(
            Ok(()),
            17,
            || policy::protect_migration(Some("original"), |r| Err(r.to_string())),
            |_| panic!("unprotected save")
        ),
        Err("original".into())
    );
    assert_eq!(
        policy::publish_adoption(Err("lease"), 17, || panic!("report"), |_| panic!("save")),
        Err("lease")
    );
    assert_eq!(
        policy::publish_adoption(Ok(()), 17, || Ok(()), |received| Err(received)),
        Err(17)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn migration_reconciles_results_before_uses_and_checks_the_updated_entry() {
    use policy::MigrationFailure::*;
    for stop in ["handoff", "uses", "pending", "ok"] {
        let out = policy::settle_migration(
            1,
            true,
            true,
            |s| {
                assert_eq!(s, 1);
                if stop == "handoff" {
                    Err("result")
                } else {
                    Ok(2)
                }
            },
            |s| {
                assert_eq!(s, 2);
                if stop == "uses" { Err("use") } else { Ok(3) }
            },
            |s| {
                assert_eq!(*s, 3);
                stop != "pending"
            },
        );
        assert!(matches!(
            (stop, out),
            ("handoff", Err(ResultHandoff("result")))
                | ("uses", Err(Interrupted("use")))
                | ("pending", Err(Pending))
                | ("ok", Ok(3))
        ));
    }
    assert!(matches!(
        policy::settle_migration(
            1,
            false,
            true,
            |_| panic!("result"),
            |s| Err(s),
            |_| panic!("check")
        ),
        Err(Unchanged(1))
    ));
    assert!(matches!(
        policy::settle_migration(
            1,
            true,
            false,
            |_| panic!("result"),
            |s| Ok::<_, ()>(s + 1),
            |s| *s == 2
        ),
        Ok(2)
    ));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retiring_address_rechecks_original_members_and_stops_before_the_first_effect() {
    use policy::{checked_member, member_read, retire_members, retirement_snapshot};
    use std::cell::{Cell, RefCell};
    assert_eq!(
        member_read("a".into(), || Ok(vec![1]), || Ok("b".into())).unwrap_err(),
        "enrollment retirement member changed"
    );
    assert_eq!(
        checked_member(
            Ok(false),
            2,
            || Ok(3),
            || panic!("read changed size"),
            |early| {
                assert!(early);
                "size".into()
            }
        ),
        Err("size".into())
    );
    for fields in [(false, true, 2), (true, false, 2), (true, true, 3)] {
        assert_eq!(
            checked_member(
                Ok(false),
                2,
                || Ok(2),
                || Ok(fields),
                |early| {
                    assert!(!early);
                    "changed".into()
                }
            ),
            Err("changed".into())
        );
    }
    assert_eq!(
        retirement_snapshot(3, |i| match i {
            0 => Ok(i),
            1 => Err("read".into()),
            _ => panic!("read past failure"),
        }),
        Err("read".into())
    );
    assert_eq!(
        retire_members(
            3,
            |i| if i == 2 { Err("last".into()) } else { Ok(true) },
            |_| panic!("removed before preflight")
        ),
        Err("last".into())
    );
    let reads = Cell::new(0);
    let actions = RefCell::new(Vec::new());
    let result = retire_members(
        3,
        |i| {
            assert_eq!(reads.get() % 3, i);
            reads.set(reads.get() + 1);
            Ok(i != 1)
        },
        |i| {
            assert!(reads.get() > 3);
            actions.borrow_mut().push(i);
            Ok(())
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(reads.get(), 6);
    assert_eq!(*actions.borrow(), [0, 2]);
    assert_eq!(
        retire_members(
            3,
            |_| Ok(true),
            |i| {
                assert_eq!(i, 0);
                Err("remove".into())
            }
        ),
        Err("remove".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retirement_owner_and_vacancy_reject_rebound_addresses() {
    use policy::{address_vacant, registered_address, retirement_candidate, retirement_owner};
    for (gate, entries, leases, primary) in [
        (false, 0, 0, false),
        (true, 1, 0, false),
        (true, 0, 1, false),
        (true, 0, 0, true),
    ] {
        assert_eq!(
            retirement_candidate(gate, entries, leases, primary, || panic!("stat")),
            Ok(false)
        );
    }
    assert!(registered_address(3, |i| {
        assert!(i < 2);
        i == 1
    }));
    assert!(address_vacant(Ok(false), || panic!("Git probe")).is_err());
    assert!(address_vacant(Ok(true), || Ok(true)).is_err());
    assert_eq!(address_vacant(Ok(true), || Ok(false)), Ok(()));
    for bad in 0..=11 {
        let accepted = retirement_owner(
            if bad == 0 {
                ""
            } else {
                "chrono-worktree-address-retirement/v1"
            },
            bad != 1,
            bad != 2,
            || Ok(bad != 3),
            bad == 4,
            || Ok(bad != 5),
            if bad == 6 { 2 } else { 3 },
            if bad == 7 { "other" } else { "ledger.json" },
            if bad == 8 { "other" } else { "owner.json" },
            if bad == 9 { "other" } else { "metadata.lease" },
            bad != 10,
        );
        assert_eq!(accepted, Ok(bad == 11));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retirement_rechecks_the_lease_and_declaration_before_removal() {
    use policy::{finish_address, member_effect, retirement_admission, stable_retirement};
    let held = retirement_admission(
        Some(false),
        || panic!("wrong lease"),
        || panic!("stat"),
        || Ok(Some(7)),
        |_| Ok(()),
    );
    assert_eq!(held.unwrap_err(), "retirement admission changed");
    let busy = retirement_admission(
        None,
        || panic!("not held"),
        || Ok(false),
        || Ok(None::<u8>),
        |_| panic!("not acquired"),
    );
    assert_eq!(
        busy.unwrap_err(),
        "retiring enrollment still has live metadata consumers"
    );
    let acquired = retirement_admission(
        None,
        || panic!("not held"),
        || Ok(false),
        || Ok(Some(7)),
        |l| {
            assert_eq!(*l, 7);
            Ok(())
        },
    );
    assert_eq!(acquired, Ok(Some(7)));
    let changed = stable_retirement(Ok(()), || Ok(()), || Ok(false));
    assert_eq!(
        member_effect(changed, true, || panic!("lease"), || panic!("read")).unwrap_err(),
        "enrollment retirement declaration changed"
    );
    assert_eq!(
        member_effect(Ok(()), false, || panic!("not held"), || Ok(false)).unwrap_err(),
        "retirement member disappeared"
    );
    assert!(
        finish_address(
            false,
            || panic!("unknown member"),
            || panic!("directory"),
            || panic!("check")
        )
        .is_err()
    );
    assert_eq!(
        finish_address(
            true,
            || Err("declaration".into()),
            || panic!("directory"),
            || panic!("check")
        ),
        Err("declaration".into())
    );
    assert_eq!(
        finish_address(true, || Ok(()), || Ok(()), || Ok(false)).unwrap_err(),
        "retired enrollment removal is unverified"
    );
    assert_eq!(
        finish_address(true, || Ok(()), || Ok(()), || Ok(true)),
        Ok(())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retirement_walk_stops_on_enumeration_error_and_rechecks_under_lock() {
    use policy::{DirectoryRows, resume_candidate, resume_locked, walk_directory};
    struct Rows(usize);
    impl DirectoryRows<usize> for Rows {
        fn next_row(&mut self) -> Option<usize> {
            assert!(self.0 < 2, "prefetched after failure");
            self.0 += 1;
            Some(self.0)
        }
    }
    assert_eq!(
        walk_directory(Rows(0), 0, |last, row| {
            assert_eq!(row, last + 1);
            if row == 2 {
                Err("read".into())
            } else {
                Ok(row)
            }
        }),
        Err("read".into())
    );
    assert_eq!(resume_candidate(false, || panic!("names")), Ok(false));
    assert_eq!(resume_candidate(true, || Ok((false, false))), Ok(false));
    assert_eq!(resume_candidate(true, || Ok((false, true))), Ok(true));
    assert_eq!(
        resume_locked(
            (),
            Ok(None::<u8>),
            || panic!("busy"),
            |_, _| panic!("remove"),
            |_, _| panic!("resume")
        ),
        Ok(())
    );
    assert_eq!(
        resume_locked(
            (),
            Ok(Some(8)),
            || Ok(false),
            |_, _| panic!("changed"),
            |g, _| {
                assert_eq!(*g, 8);
                Err("preserve".into())
            }
        ),
        Err("preserve".into())
    );
    assert_eq!(
        resume_locked(
            (),
            Ok(Some(9)),
            || Ok(true),
            |g, _| {
                assert_eq!(*g, 9);
                Ok(())
            },
            |_, _| panic!("empty")
        ),
        Ok(())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn service_reads_only_the_selected_socket_operation_and_preserves_errno() {
    use policy::{Hint, peek_result, read_socket, socket_failure};
    assert_eq!(read_socket(true, || Ok::<_, ()>(()), || panic!()), Ok(()));
    assert_eq!(
        read_socket(false, || panic!(), || Err::<(), _>("receive")),
        Err("receive")
    );
    assert_eq!(peek_result(0, || panic!()), Ok::<_, String>(()));
    assert_eq!(peek_result(-1, || "peek"), Err("peek"));
    assert!(matches!(
        socket_failure(true, false, || panic!()),
        Hint::Empty
    ));
    assert!(matches!(
        socket_failure(false, true, || panic!()),
        Hint::Interrupted
    ));
    assert!(
        matches!(socket_failure(false,false,||"read error".into()),Hint::Failed(e) if e=="read error")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn service_queue_retries_interruptions_and_stops_at_the_first_failure() {
    use policy::{Hint::*, service_queue};
    struct Socket {
        events: std::collections::VecDeque<policy::Hint>,
        batches: Vec<usize>,
        fail_round: bool,
    }
    impl policy::QueueIo for Socket {
        fn read_hint(&mut self, peek: bool) -> policy::Hint {
            if peek {
                return Received;
            }
            self.events.pop_front().expect("read beyond first stop")
        }
        fn execute_round(&mut self, batch: usize) -> Result<(), String> {
            self.batches.push(batch);
            if self.fail_round {
                Err("round".into())
            } else {
                Ok(())
            }
        }
    }
    let mut socket = Socket {
        events: [
            Interrupted,
            Received,
            Interrupted,
            Empty,
            Received,
            Failed("socket".into()),
            Received,
            Empty,
            Empty,
        ]
        .into(),
        batches: Vec::new(),
        fail_round: false,
    };
    assert_eq!(service_queue(&mut socket, true), Ok(true));
    assert!(socket.batches.is_empty());
    assert_eq!(service_queue(&mut socket, false), Err("socket".into()));
    assert_eq!(socket.batches, [1]);
    assert_eq!(socket.events.len(), 3);
    socket.fail_round = true;
    assert_eq!(service_queue(&mut socket, false), Err("round".into()));
    assert_eq!(socket.events.len(), 1);
    assert_eq!(socket.batches, [1, 1]);
    let (receiver, sender) = std::os::unix::net::UnixDatagram::pair().unwrap();
    sender.send(&[]).unwrap();
    let mut rounds = 0;
    chrono_worktree::serve_maintenance_socket(&receiver, || {
        rounds += 1;
        Ok(())
    })
    .unwrap();
    assert_eq!(rounds, 1);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn service_checks_descriptor_and_queue_before_waiting() {
    use policy::{inherited_socket, launch_descriptors, queued_service, secure_socket};
    assert_eq!(
        launch_descriptors(5, false, 0),
        Err("launch_activate_socket failed")
    );
    assert_eq!(
        launch_descriptors(0, false, 1),
        Err("activation returned no socket descriptors")
    );
    for n in [0, 2] {
        assert!(launch_descriptors(0, true, n).is_err());
    }
    assert_eq!(launch_descriptors(0, true, 1), Ok(()));
    assert_eq!(inherited_socket(Some(17), 17, Some("1")), Ok(3));
    for (pid, n) in [
        (None, Some("1")),
        (Some(18), Some("1")),
        (Some(17), Some("2")),
        (Some(17), None),
    ] {
        assert!(inherited_socket(pid, 17, n).is_err());
    }
    assert_eq!(
        secure_socket(-1, || panic!("set flags"), || "get".into()),
        Err("get".into())
    );
    assert_eq!(secure_socket(0, || -1, || "set".into()), Err("set".into()));
    assert_eq!(
        queued_service(
            Ok(7),
            |_| Err("invalid".into()),
            |_| panic!("peek"),
            |_| panic!("wait")
        ),
        Err("invalid".into())
    );
    assert_eq!(
        queued_service(Ok(7), |_| Ok(()), |_| Ok(false), |_| panic!("empty")),
        Ok(())
    );
    assert_eq!(
        queued_service(Ok(7), |_| Ok(()), |_| Ok(true), |_| Err("lease".into())),
        Err("lease".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn service_arguments_and_lease_preserve_the_first_error() {
    use policy::{round_executor, service_binding, service_options, wake_result};
    let args = ["service", "--config", "c", "--host-root", "root"].map(String::from);
    assert_eq!(
        service_options(&args, 1, (None, None)),
        Ok((Some(&args[4]), Some(&args[2])))
    );
    for (suffix, error) in [
        (&["--unknown"][..], "invalid service argument"),
        (&["--unknown", "x"][..], "unknown service argument"),
        (&["--config", "d"][..], "invalid service argument"),
    ] {
        let mut input = args.to_vec();
        input.extend(suffix.iter().map(|s| s.to_string()));
        assert_eq!(service_options(&input, 1, (None, None)), Err(error));
    }
    assert_eq!(
        service_binding(Err("registration".into()), 1, || panic!("blob"), true),
        Err("registration".into())
    );
    for (bytes, state) in [(true, false), (false, true)] {
        assert!(service_binding(Ok(()), 1, || Ok(bytes), state).is_err());
    }
    assert_eq!(
        round_executor(
            Some(7),
            true,
            |_| Err("lease".into()),
            || -> Result<Option<u8>, _> { panic!("reacquire") }
        ),
        Err("lease".into())
    );
    assert!(round_executor(Some(7), false, |_| panic!("stable"), || Ok(Some(1))).is_err());
    let (hint, round) = wake_result(Err("offline".into()));
    assert_eq!(hint.as_deref(), Some("offline"));
    assert!(round.is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn service_retry_needs_every_field_of_the_failed_locked_cleanup() {
    use policy::{locked_cleanup, retry_attachment, terminal_binding};
    for invalid in 0..=14 {
        let ok = locked_cleanup(
            invalid != 0,
            if invalid == 1 {
                "old"
            } else {
                "chrono-worktree-report/v1"
            },
            if invalid == 2 { "start" } else { "cleanup" },
            if invalid == 3 { "success" } else { "failed" },
            invalid != 4,
            invalid != 5,
            invalid != 6,
            invalid != 7,
            invalid != 8,
            invalid != 9,
            invalid != 10,
            invalid != 11,
            invalid != 12,
            invalid != 13,
        );
        let outcome = retry_attachment(
            Err("unlocked".into()),
            Some(1),
            Some(2),
            Some(3),
            |t, a, r| {
                assert_eq!((t, a, r), (1, 2, 3));
                Ok(ok)
            },
            |a| {
                assert_eq!(invalid, 14);
                assert_eq!(a, 2);
                Err("retry".into())
            },
        );
        assert_eq!(
            outcome.unwrap_err(),
            if invalid == 14 { "retry" } else { "unlocked" }
        );
    }
    for (terminal, attempt, receipt) in [
        (None, Some(2), Some(3)),
        (Some(1), None, Some(3)),
        (Some(1), Some(2), None),
    ] {
        assert_eq!(
            retry_attachment(
                Err("unlocked".into()),
                terminal,
                attempt,
                receipt,
                |_, _, _| panic!("read"),
                |_| panic!("retry")
            ),
            Err("unlocked".into())
        );
    }
    assert_eq!(
        terminal_binding(true, || Err("handoff".into()), || panic!("fallback")),
        Err("handoff".into())
    );
    assert_eq!(
        terminal_binding(false, || panic!("handoff"), || true),
        Ok(true)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn service_reprotects_the_failed_address_before_observing_the_next() {
    use policy::{cleanup_disposition, drain_address, drain_enrollments};
    let calls = drain_enrollments(
        Vec::new(),
        3,
        |mut v, i| {
            v.push((i, "observe"));
            v
        },
        |mut v, i| {
            v.push((i, "reopen"));
            (v, if i == 1 { Err("failed".into()) } else { Ok(()) })
        },
        |mut v, i, e| {
            assert_eq!(e, "failed");
            v.push((i, "protect"));
            v
        },
    );
    assert_eq!(
        calls,
        [
            (0, "observe"),
            (0, "reopen"),
            (1, "observe"),
            (1, "reopen"),
            (1, "protect"),
            (2, "observe"),
            (2, "reopen")
        ]
    );
    assert_eq!(
        drain_address(
            0,
            Err("restore".into()),
            |_| panic!("drain"),
            |_| panic!("retire")
        ),
        Err("restore".into())
    );
    assert_eq!(
        drain_address(0, Ok(()), |_| Err("drain".into()), |_| panic!("retire")),
        Err("drain".into())
    );
    assert_eq!(
        drain_address(
            0,
            Ok(()),
            |i| Ok((i + 1, vec![])),
            |i| {
                assert_eq!(i, 1);
                Err("retire".into())
            }
        ),
        Err("retire".into())
    );
    assert_eq!(
        cleanup_disposition(true, false, false),
        ("preserved", false, true)
    );
    assert_eq!(
        cleanup_disposition(false, true, true),
        ("preserved", false, false)
    );
    assert_eq!(
        cleanup_disposition(false, false, false),
        ("failed", true, true)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn service_preserves_unsafe_stores_and_runs_independent_owners_in_order() {
    use policy::{
        host_maintenance, linked_access, linked_probe, linked_result, linked_sweep,
        physical_retention, producer_receipt,
    };
    assert!(physical_retention(Ok(false)).is_err());
    assert_eq!(physical_retention(Err((true, "gone".into()))), Ok(false));
    assert_eq!(
        linked_probe(Ok(()), || Ok(false), || Ok(false)),
        Ok(Some("not-adopted"))
    );
    assert_eq!(linked_probe(Ok(()), || Ok(false), || Ok(true)), Ok(None));
    assert_eq!(
        linked_probe(Ok(()), || Err("probe".into()), || panic!("workspace")),
        Err("probe".into())
    );
    assert_eq!(linked_access(true, || panic!("probe")), Ok(None));
    assert_eq!(linked_result("absent", || panic!("sweep")), Ok("absent"));
    let (calls, result) = linked_sweep(
        Vec::new(),
        |mut v| {
            v.push("captures");
            v
        },
        |mut v| {
            v.push("logs");
            v
        },
        |mut v| {
            v.push("retention");
            (v, Ok(false))
        },
    );
    assert_eq!(calls, ["captures", "logs", "retention"]);
    assert_eq!(linked_result("ready", || result), Ok("no-adopted-storage"));
    assert_eq!(
        linked_result("ready", || Err("store".into())),
        Err("store".into())
    );
    assert_eq!(
        host_maintenance(0, || panic!("stable"), || panic!("run")),
        Ok(())
    );
    assert_eq!(
        host_maintenance(1, || Err("changed".into()), || panic!("run")),
        Err("changed".into())
    );
    let recorded = std::cell::Cell::new(false);
    assert_eq!(
        producer_receipt(
            "failed",
            || recorded.set(true),
            || {
                assert!(recorded.get());
                "producer".into()
            }
        ),
        Err("producer".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn inventory_writes_charge_the_newline_and_commit_only_complete_rows() {
    use chrono_worktree::write_inventory_record as record;
    use serde_json::json;
    let (mut bytes, mut rows) = (3, 1);
    let mut output = Vec::new();
    let row = json!({"a":1});
    let result = record(&mut output, &row, &mut bytes, &mut rows, |n| {
        assert_eq!(n, 11);
        Err("quota".into())
    });
    assert_eq!(result.unwrap_err(), "quota");
    assert!(output.is_empty());
    assert_eq!((bytes, rows), (3, 1));
    let mut slice = [0; 3];
    let result = record(&mut &mut slice[..], &row, &mut bytes, &mut rows, |_| Ok(()));
    assert!(result.is_err());
    assert_eq!(&slice, b"{\"a");
    assert_eq!((bytes, rows), (3, 1));
    record(&mut output, &row, &mut bytes, &mut rows, |_| Ok(())).unwrap();
    assert_eq!(output, b"{\"a\":1}\n");
    assert_eq!((bytes, rows), (11, 2));
    for (mut bytes, mut rows, why) in [
        (u64::MAX, 0, "inventory byte overflow"),
        (0, u64::MAX, "inventory row overflow"),
    ] {
        let previous = (bytes, rows);
        assert_eq!(
            record(&mut output, &row, &mut bytes, &mut rows, |_| panic!(
                "charged overflow"
            ))
            .unwrap_err(),
            why
        );
        assert_eq!((bytes, rows), previous);
        assert_eq!(output.len(), 8);
    }
    assert_eq!(
        policy::record_once(Some("first".into()), || panic!("retried")),
        Err("first".into())
    );
    assert_eq!(
        policy::record_once(None, || Err("write".into())),
        Err("write".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn inventory_flush_failure_never_syncs_or_retries_on_drop() {
    use chrono_worktree::{finish_inventory_writer, inventory_writer};
    use std::io::Write;
    struct Fails(usize);
    impl Write for Fails {
        fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
            self.0 += 1;
            assert_eq!(data, b"abc");
            Err(std::io::Error::other("disk"))
        }
        fn flush(&mut self) -> std::io::Result<()> {
            panic!("ignored write failure")
        }
    }
    let mut output = Fails(0);
    let mut writer = inventory_writer(&mut output);
    assert_eq!(writer.capacity(), 64 * 1024);
    writer.write_all(b"abc").unwrap();
    let result = finish_inventory_writer(writer, |_| panic!("synced a partial row"));
    assert_eq!(result.unwrap_err(), "inventory flush: disk");
    assert_eq!(output.0, 1);
    let mut writer = inventory_writer(Vec::new());
    writer.write_all(b"row").unwrap();
    let result = finish_inventory_writer(writer, |data| {
        assert_eq!(data, b"row");
        Err("denied".into())
    });
    assert_eq!(result.unwrap_err(), "inventory sync: denied");
    let mut pending = Vec::new();
    let mut writer = inventory_writer(&mut pending);
    writer.write_all(b"not persisted").unwrap();
    let result = policy::persist_inventory(
        writer,
        Some("partial".into()),
        |w| {
            let _ = w.into_parts();
        },
        |_| panic!("flushed"),
    );
    assert_eq!(result.unwrap_err(), "partial");
    assert!(pending.is_empty());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn inventory_window_and_receipt_bind_the_written_json_lines() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let parent = || json!({"report_path":"maintain","maintenance_trigger":"test","producer_drains":[{"name":"one"},{"name":"two"}]});
    let mut report = parent();
    let mut writer = policy::InventoryReport::begin(&root, &mut report).unwrap();
    let path = root.join("maintain.inventory.jsonl");
    assert_eq!(report["complete_inventory"]["publication_complete"], false);
    assert!(policy::InventoryReport::begin(&root, &mut parent()).is_err());
    let missing = writer.measure(&root.join("absent"));
    assert_eq!(missing["presence"], "absent");
    for field in ["window_started_unix_millis", "window_finished_unix_millis"] {
        assert!(missing[field].is_u64());
    }
    writer.finish(&mut report).unwrap();
    let original = fs::read(&path).unwrap();
    let descriptor = &report["complete_inventory"];
    assert_eq!(descriptor["publication_complete"], true);
    assert_eq!(descriptor["status"], "observed");
    assert_eq!(descriptor["byte_length"], original.len());
    assert_eq!(
        descriptor["receipt"]["sha256"],
        hex::encode(Sha256::digest(&original))
    );
    assert_eq!(original.last(), Some(&b'\n'));
    let rows: Vec<Value> = std::str::from_utf8(&original)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(rows.len(), 4);
    assert_eq!(descriptor["rows"], 4);
    assert_eq!(rows[0]["kind"], "scope");
    assert_eq!(rows[1]["original"]["name"], "one");
    assert_eq!(rows[2]["original"]["name"], "two");
    assert_eq!(rows[3]["kind"], "completion");
    assert_eq!(rows[3]["data_rows"], 3);
    assert_eq!(
        rows[3]["data_bytes"],
        original
            .iter()
            .enumerate()
            .filter(|(_, b)| **b == b'\n')
            .nth(2)
            .unwrap()
            .0
            + 1
    );
    assert_eq!(
        descriptor["window_started_unix_millis"],
        rows[0]["window_started_unix_millis"]
    );
    assert_eq!(
        descriptor["window_finished_unix_millis"],
        rows[3]["window_finished_unix_millis"]
    );
    assert!(descriptor["elapsed_millis"].is_u64());
    assert_eq!(policy::elapsed_millis(u64::MAX as u128), Some(u64::MAX));
    assert_eq!(policy::elapsed_millis(u64::MAX as u128 + 1), None);
    assert!(policy::timestamp().unwrap() > 0);
    assert!(policy::InventoryReport::begin(&root, &mut parent()).is_err());
    assert_eq!(fs::read(path).unwrap(), original);

    // The held writer can finish successfully even if the original path vanished.
    let mut lost = json!({"report_path":"lost","maintenance_trigger":"test"});
    let writer = policy::InventoryReport::begin(&root, &mut lost).unwrap();
    fs::rename(root.join("lost.inventory.jsonl"), root.join("moved")).unwrap();
    let error = writer.finish(&mut lost).unwrap_err();
    assert!(error.contains("lost.inventory.jsonl"), "{error}");
    assert_eq!(lost["complete_inventory"]["publication_complete"], false);
    assert!(lost["complete_inventory"].get("receipt").is_none());
    assert!(fs::read(root.join("moved")).unwrap().ends_with(b"\n"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn inventory_reuses_only_declaration_bodies_and_projects_all_matching_actions() {
    use chrono_worktree::{
        compact_inventory_retention_record as compact, inventory_worktree_action as action,
    };
    use serde_json::json;
    use std::path::Path;
    let mut first = std::collections::BTreeMap::new();
    let body = json!({"path":"a"});
    let mut row = json!({"kind":"round","record":body});
    compact(&mut row, &mut first, 1).unwrap();
    assert!(first.is_empty());
    row["kind"] = json!("declaration-state");
    compact(&mut row, &mut first, 3).unwrap();
    assert_eq!(row["record"], body);
    let mut other = json!({"kind":"declaration-state","record":{"path":"b"}});
    compact(&mut other, &mut first, 4).unwrap();
    assert_eq!(first.len(), 2);
    row["measurement"] = json!(9);
    compact(&mut row, &mut first, 5).unwrap();
    assert_eq!(
        row,
        json!({"kind":"declaration-state","record_ref":3,"measurement":9})
    );
    let drain = json!([{"path":"a"},null,{"path":"b"},{"path":"a"}]);
    let selected = action(Path::new("a"), &drain);
    assert_eq!(
        selected["parent_report_pointers"],
        json!(["/drain/0", "/drain/3"])
    );
    assert_eq!(selected["execution"], "see original results");
    assert_eq!(
        action(Path::new("c"), &drain)["selection"],
        "not-selected-or-not-reached"
    );
    assert_eq!(
        action(Path::new("a"), &json!(null))["execution"],
        "not-executed"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn inventory_root_fails_closed_and_preserves_the_first_measurement_error() {
    use policy::{observe_root, timed_measurement};
    assert_eq!(
        observe_root(Err("parent".into()), || panic!("lstat"), || Ok(0)),
        Err("parent".into())
    );
    assert_eq!(
        observe_root(
            Ok(()),
            || Ok(true),
            || -> Result<u8, _> { panic!("walked link") }
        ),
        Err("inventory root is a symbolic link".into())
    );
    assert_eq!(
        observe_root(
            Ok(()),
            || Err((false, "denied".into())),
            || -> Result<u8, _> { panic!("walked unknown") }
        ),
        Err("denied".into())
    );
    assert_eq!(
        observe_root(Ok(()), || Err((true, "gone".into())), || Ok(0)),
        Ok((false, 0))
    );
    assert_eq!(
        observe_root(Ok(()), || Ok(false), || Ok(12)),
        Ok((true, 12))
    );
    for (footprint, start, expected) in [
        (Err("walk".into()), Err("start".into()), "walk"),
        (Ok(1), Err("start".into()), "start"),
        (Ok(1), Ok(1), "end"),
    ] {
        assert_eq!(
            timed_measurement(footprint, start, Err("end".into())).unwrap_err(),
            expected
        );
    }
    assert_eq!(timed_measurement(Ok(7), Ok(1), Ok(2)), Ok(7));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn inventory_keeps_partial_observations_and_never_measures_an_alias_twice() {
    use policy::{snapshot_index, unknown_policy, worktree_measurement};
    let entries = ["disposed", "active", "active"];
    assert_eq!(snapshot_index(0, |_| panic!("empty")), None);
    assert_eq!(
        snapshot_index(3, |i| {
            assert!(i < 2);
            entries[i]
        }),
        Some(1)
    );
    assert_eq!(snapshot_index(3, |_| "disposed"), Some(2));
    let visits = policy::inventory_pass(Vec::new(), 4, |mut v, i| {
        v.push(i);
        v
    });
    assert_eq!(visits, [0, 1, 2, 3]);
    for missing in [true, false] {
        assert_eq!(
            policy::status_available(String::new(), Err("partial".into()), missing, |_, e| e),
            ("partial".to_owned(), !missing)
        );
    }
    for (path, address, phase, expected) in [
        (Some("a"), true, "before", (2, Some("a"), true)),
        (Some("a"), true, "after", (1, None, true)),
        (Some("a"), false, "before", (1, None, true)),
        (None, true, "before", (0, None, false)),
    ] {
        assert_eq!(
            worktree_measurement(0, path, address, phase, |s, _| s + 1, |s, p| (s + 1, p)),
            expected
        );
    }
    assert_eq!(unknown_policy(true, Some("a"), |_| false), Some("a"));
    assert_eq!(unknown_policy(true, Some("a"), |_| true), None);
    assert_eq!(unknown_policy(false, Some("a"), |_| panic!("alias")), None);
    assert_eq!(
        policy::declaration_measurement(true, None, Some("meta")),
        None
    );
    assert_eq!(
        policy::declaration_measurement(false, Some("path"), Some("meta"))
            .unwrap()
            .0,
        "meta"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn inventory_publication_requires_persistence_identity_and_read_guard() {
    use policy::{inventory_receipt, inventory_status, partial_rows, publish_inventory};
    use std::cell::Cell;
    let recorded = Cell::new(false);
    let result = inventory_receipt(
        (),
        Err("sync".into()),
        |_| recorded.set(true),
        || -> Result<u8, _> { panic!("read partial file") },
    );
    assert_eq!(result, Err("sync".into()));
    assert!(recorded.get());
    assert_eq!(
        inventory_receipt(
            (),
            Ok(()),
            |_| panic!("marked partial"),
            || Err::<u8, _>("identity".into())
        ),
        Err("identity".into())
    );
    assert_eq!(partial_rows(Some(0)), Some(0));
    assert_eq!(partial_rows(Some(2)), None);
    assert_eq!(partial_rows(None), None);
    let failed = publish_inventory(
        Some(1),
        1,
        |p, status| {
            assert_eq!((p, status), (1, "failed"));
            Err("completion".into())
        },
        || -> Result<u8, _> { panic!("guard after failure") },
    );
    assert_eq!(failed, Err("completion".into()));
    assert_eq!(
        publish_inventory(
            Some(2),
            0,
            |_, s| {
                assert_eq!(s, "observed");
                Ok(())
            },
            || Err::<u8, _>("guard".into())
        ),
        Err("guard".into())
    );
    assert_eq!(
        publish_inventory(None::<u8>, 0, |_, _| panic!("no adoption"), || Ok(5)),
        Ok(5)
    );
    assert_eq!(
        inventory_status(0, true, true, false),
        ("observed", true, true)
    );
    assert_eq!(
        inventory_status(0, true, true, true),
        ("incomplete", false, false)
    );
    assert_eq!(
        inventory_status(1, true, false, false),
        ("incomplete", true, false)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recovery_preserves_errors_and_never_replaces_a_rejected_original() {
    for missing in [false, true] {
        let result = policy::reconcile_file(
            Err((missing, "read".into())),
            |_| panic!("decoded absent file"),
            || {
                assert!(missing);
                Ok(7)
            },
        );
        assert_eq!(result, if missing { Ok(7) } else { Err("read".into()) });
    }
    let rejected = policy::reconcile_file(
        Ok(vec![1]),
        |bytes| {
            assert_eq!(bytes, [1]);
            Err::<u8, _>("decode".into())
        },
        || panic!("replaced malformed receipt"),
    );
    assert_eq!(rejected, Err("decode".into()));
    assert_eq!(
        policy::lifecycle_result(
            "a",
            Some(("b", 1)),
            |_| panic!("foreign receipt"),
            || -> Result<u8, _> { panic!("fallback") }
        )
        .unwrap_err(),
        "original lifecycle result path changed"
    );
    assert_eq!(
        policy::lifecycle_result("a", Some(("a", 3)), |r| Ok(r), || panic!("fallback")),
        Ok(3)
    );
    assert_eq!(
        policy::lifecycle_result("a", None::<(&str, u8)>, |_| panic!("receipt"), || Ok(5)),
        Ok(5)
    );
    for same in [Ok(true), Ok(false), Err("reader".to_owned())] {
        let result = policy::reuse_original(true, || true, || same.clone(), || panic!("rewrite"));
        assert_eq!(
            result,
            same.and_then(|valid| if valid {
                Ok(())
            } else {
                Err("retained lifecycle input changed".into())
            })
        );
    }
    assert_eq!(
        policy::reuse_original(
            false,
            || panic!("stat"),
            || panic!("reader"),
            || Err("publish".into())
        ),
        Err("publish".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn inventory_failure_cannot_fall_back_to_an_unreferenced_original() {
    use std::cell::Cell;
    for stop in [
        "open", "accept", "deps", "create", "write", "bind", "complete", "ok", "plain", "declined",
    ] {
        let last = Cell::new("start");
        let step = |from, to: &'static str| {
            assert_eq!(last.replace(to), from);
            if stop == to {
                Err(to.to_owned())
            } else {
                Ok(())
            }
        };
        let owner = policy::original_owner(
            step("start", "open").map(|()| (stop != "plain").then_some(9)),
            |i| {
                assert_eq!(*i, 9);
                step("open", "accept")?;
                Ok(stop != "declined")
            },
        );
        let result = policy::publish_automatic(
            owner,
            || {
                step("accept", "deps")?;
                Ok(vec![1, 2])
            },
            |i| {
                assert_eq!(i, 9);
                step("deps", "create")?;
                Ok(13)
            },
            |p| {
                assert_eq!(*p, 13);
                step("create", "write")
            },
            |deps| {
                assert_eq!(deps, [1, 2]);
                step("write", "bind")
            },
            |p| {
                assert_eq!(p, 13);
                step("bind", "complete")
            },
            || {
                assert!(matches!(stop, "plain" | "declined"));
                step(if stop == "plain" { "open" } else { "accept" }, "file")
            },
        );
        match stop {
            "ok" => {
                assert_eq!(result, Ok(()));
                assert_eq!(last.get(), "complete");
            }
            "plain" | "declined" => {
                assert_eq!(result, Ok(()));
                assert_eq!(last.get(), "file");
            }
            _ => {
                assert_eq!(result.unwrap_err(), stop);
                assert_eq!(last.get(), stop);
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn contributor_receipts_and_disk_events_preserve_the_original_failure() {
    use policy::AllocationReply::*;
    use std::cell::Cell;
    let outcome = policy::allocation_reply;
    assert!(matches!(
        outcome(Some("busy"), true, false, Some("succeeded"), true),
        Refused(73, "busy")
    ));
    assert!(matches!(
        outcome(Some("bad"), false, false, None, false),
        Refused(2, "bad")
    ));
    assert!(matches!(
        outcome(None, false, false, Some("succeeded"), true),
        Unavailable
    ));
    assert!(matches!(outcome(None, false, true, None, false), Failed));
    assert!(matches!(
        outcome(None, true, false, Some("succeeded"), true),
        Prepared
    ));
    assert!(matches!(
        outcome(None, true, false, Some("claimed"), true),
        Claimed
    ));
    assert!(matches!(
        outcome(None, true, false, Some("claimed"), false),
        Failed
    ));
    assert!(matches!(
        outcome(None, true, false, Some("reused"), false),
        Reused
    ));
    assert_eq!(
        policy::disk_events::<u8, _>(false, |_| panic!("disabled")),
        Ok(None)
    );
    for stop in [0, 1, 2] {
        let cursor = Cell::new(0);
        let result = policy::disk_events(true, |target| {
            let i = cursor.get();
            assert_eq!(target, i == 1);
            cursor.set(i + 1);
            if i == stop {
                return Err(format!("sample {i}"));
            }
            Ok(i)
        });
        if stop == 2 {
            assert_eq!(result.unwrap(), Some([0, 1]));
        } else {
            assert_eq!(cursor.get(), stop + 1);
            let e = result.unwrap_err();
            assert_eq!(
                policy::contributor_refusal(Err(e), "reason".into(), |_| panic!("published")),
                Err(format!("sample {stop}"))
            );
        }
    }
    let samples = policy::sample_lines(2, |i| format!("line {i}"));
    assert_eq!(
        policy::contributor_line(samples, "receipt"),
        "line 0\nline 1\nreceipt\n"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn contributor_route_validates_all_commands_and_stops_at_the_first_failure() {
    use std::cell::RefCell;
    for fail in [1, 2, 3, 4, 5, 6, 7, 8, 9] {
        let calls = RefCell::new(Vec::new());
        let step = |n| {
            calls.borrow_mut().push(n);
            if n == fail {
                Err(format!("failed {n}"))
            } else {
                Ok(())
            }
        };
        let outcome = policy::contributor_route(
            false,
            true,
            |pending| {
                step(if pending { 2 } else { 1 })?;
                Ok(if pending { 8 } else { 9 })
            },
            || {
                policy::resolve_commands(2, |i| {
                    step(3 + i)?;
                    Ok((5 + i, Some(7)))
                })
            },
            |command, input| {
                let n = *command;
                assert_eq!(input.map(String::as_str), (n == 7).then_some("accepted"));
                step(n)?;
                Ok(match n {
                    5 => (78, "unused".into(), "declined ".into()),
                    6 => (0, "accepted".into(), "chosen ".into()),
                    7 => (0, "shown".into(), "presented ".into()),
                    8 => (5, "ignored".into(), "hint".into()),
                    _ => panic!("unexpected fallback"),
                })
            },
        );
        assert_eq!(calls.into_inner(), (1..=fail.min(8)).collect::<Vec<_>>());
        match fail {
            8 => assert_eq!(
                outcome,
                Ok((
                    0,
                    "shown".into(),
                    "declined chosen presented failed 8\n".into()
                ))
            ),
            9 => assert_eq!(
                outcome,
                Ok((0, "shown".into(), "declined chosen presented hint".into()))
            ),
            _ => assert_eq!(outcome.unwrap_err(), format!("failed {fail}")),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn contributor_advice_and_fallback_never_load_the_other_route() {
    for advisory in [true, false] {
        let result = policy::contributor_route(
            advisory,
            false,
            |pending| {
                assert_eq!(pending, advisory);
                Ok(pending)
            },
            || panic!("provider list"),
            |c, input| {
                assert_eq!(*c, advisory);
                assert!(input.is_none());
                Ok((73, "output".into(), "diagnostic".into()))
            },
        );
        assert_eq!(result, Ok((73, "output".into(), "diagnostic".into())));
    }
    for code in [-1, 256] {
        assert_eq!(
            policy::provider_exit(code, false, true, true, true),
            Err(false)
        );
    }
    for (failed, joined, out, err) in [
        (true, true, true, true),
        (false, false, true, true),
        (false, true, false, true),
        (false, true, true, false),
    ] {
        assert_eq!(
            policy::provider_exit(-1, failed, joined, out, err),
            Err(true)
        );
    }
    assert_eq!(policy::provider_exit(255, false, true, true, true), Ok(255));
    for key in ["", "bad-key", "PATH="] {
        assert!(!policy::provider_environment(key.as_bytes()));
    }
    assert!(policy::provider_environment(b"ROOT_1"));
    assert_eq!(
        policy::contributor_token(
            "key",
            Some("explicit"),
            Some("VAR"),
            Some("file"),
            |_| panic!("env"),
            |_| panic!("host")
        ),
        Ok("explicit".into())
    );
    let args = (0..17).map(|i| i.to_string()).collect::<Vec<_>>();
    assert!(policy::refusal_request(&args[..14], "file").is_err());
    assert_eq!(
        policy::refusal_request(&args, "file").unwrap(),
        [
            "1", "2", "--routes", "file", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12",
            "13", "14"
        ]
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn selected_host_document_validates_every_platform_before_reading_the_target() {
    use chrono_worktree::selected_policy;
    use serde_json::json;
    let entry = ".chrono-harness/config.json";
    let target = ".chrono-harness/local.json";
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let select = |doc: serde_json::Value, next: serde_json::Value, historical| {
        let mut reads = vec![];
        let result = selected_policy(entry, historical, |path| {
            reads.push(path.to_owned());
            let value = if path == entry {
                &doc
            } else {
                assert_eq!(path, target);
                &next
            };
            Ok(serde_json::to_vec(value).unwrap())
        });
        (result, reads)
    };
    let v5 = json!({"schema_version":5});
    let selector =
        json!({"schema":"chrono-git-configs/v1","platforms":{(platform.clone()):target}});
    let (result, reads) = select(selector.clone(), v5.clone(), false);
    assert_eq!(result.unwrap(), target);
    assert_eq!(reads, [entry, target]);
    let historical =
        json!({"schema_version":4,"artifacts":[{"path":"historical/","tracked":false}]});
    let resolved = policy::read_policy(entry, true, |path| {
        let document = if path == entry {
            &selector
        } else {
            assert_eq!(path, target);
            &historical
        };
        Ok(serde_json::to_vec(document).unwrap())
    })
    .unwrap();
    assert_eq!(resolved.into_selected().unwrap(), historical);
    for invalid in [
        json!(null),
        json!({"schema":null}),
        json!({"schema":"unknown"}),
        json!({"schema":"chrono-git-configs/v1","platforms":{"other":target}}),
        json!({"schema":"chrono-git-configs/v1","platforms":{(platform.clone()):entry}}),
        json!({"schema":"chrono-git-configs/v1","platforms":{(platform.clone()):target,"zzzz":"outside"}}),
        json!({"schema":"chrono-git-configs/v1","platforms":{(platform.clone()):target,"zzzz ":target}}),
    ] {
        let (result, reads) = select(invalid, v5.clone(), false);
        assert!(result.is_err());
        assert_eq!(reads, [entry]);
    }
    for (version, historical, accepted) in [
        (3, false, false),
        (3, true, true),
        (4, false, false),
        (4, true, true),
        (5, false, true),
        (6, true, false),
    ] {
        let policy = json!({"schema_version":version});
        let (result, reads) = select(policy.clone(), v5.clone(), historical);
        assert_eq!(result.is_ok(), accepted);
        assert_eq!(reads, [entry]);
        let (result, reads) = select(selector.clone(), policy, historical);
        assert_eq!(result.is_ok(), accepted);
        assert_eq!(reads, [entry, target]);
    }
    assert!(select(selector.clone(), selector, true).0.is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn artifact_filter_preserves_order_multiplicity_and_directory_boundaries() {
    for part in ["", ".", "..", ".git"] {
        assert!(!policy::artifact_component(part));
    }
    assert!(policy::artifact_component(".github"));
    assert!(policy::artifact_directory(None, |_| panic!("missing")).is_err());
    assert!(policy::artifact_directory(Some("file"), |s| s.strip_suffix('/')).is_err());
    let (prefix, physical) =
        policy::artifact_directory(Some("a/"), |s| s.strip_suffix('/')).unwrap();
    assert_eq!(physical, "a");
    let mut dirs = vec![];
    for (tracked, parts) in [(Some(true), true), (None, true), (Some(false), false)] {
        assert!(policy::register_directory(&mut dirs, prefix, Ok(()), tracked, parts).is_err());
        assert!(dirs.is_empty());
    }
    policy::register_directory(&mut dirs, prefix, Ok(()), Some(false), true).unwrap();
    assert_eq!(
        policy::register_directory(&mut dirs, prefix, Ok(()), Some(false), true).unwrap_err(),
        "duplicate worktree artifact directory: a/"
    );
    assert_eq!(dirs, ["a/"]);
    let paths = ["a/one", "ab", "x", "x", "a/two", "other"].map(str::to_owned);
    let filtered = policy::standalone_paths(&paths, &dirs, |path, prefix| path.starts_with(prefix));
    assert_eq!(filtered, ["ab", "x", "x", "other"]);
    assert_eq!(
        policy::checked_batch(&paths, Ok(filtered.clone())).unwrap(),
        filtered
    );
    for reply in [vec!["x", "x", "x"], vec!["other", "ab"], vec!["foreign"]] {
        assert!(
            policy::checked_batch(&paths, Ok(reply.into_iter().map(str::to_owned).collect()))
                .is_err()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn standalone_custody_stops_before_read_and_returns_only_the_checked_document() {
    use serde_json::json;
    let client = policy::RegistrationClient::Standalone;
    for (config, expected) in [
        (json!({}), "worktree custody FILEMAP path missing"),
        (
            json!({"registries":{"filemap":"../map"}}),
            "invalid relative path: \"../map\"",
        ),
        (
            json!({"registries":{"filemap":"map"}}),
            "missing worktree artifact registrations",
        ),
    ] {
        assert_eq!(
            client
                .custody(&config, |_| panic!("unapproved read"))
                .unwrap_err(),
            expected
        );
    }
    let dir = json!({"path":"out/","tracked":false});
    for (artifacts, expected) in [
        (json!([{}]), "missing artifact path"),
        (
            json!([{"path":"out"}]),
            "worktree artifact must name a directory",
        ),
        (
            json!([{"path":"../escape/","tracked":true}]),
            "invalid relative path: \"../escape\"",
        ),
        (
            json!([{"path":"out/"}]),
            "invalid worktree artifact directory: out/",
        ),
        (
            json!([{"path":"out/","tracked":true}]),
            "invalid worktree artifact directory: out/",
        ),
        (
            json!([{"path":"a/.git/b/","tracked":false}]),
            "invalid worktree artifact directory: a/.git/b/",
        ),
        (
            json!([{"path":"a//b/","tracked":false}]),
            "invalid worktree artifact directory: a//b/",
        ),
        (
            json!([{"path":"a/./b/","tracked":false}]),
            "invalid worktree artifact directory: a/./b/",
        ),
        (
            json!([dir, dir, {}]),
            "duplicate worktree artifact directory: out/",
        ),
    ] {
        let config = json!({"registries":{"filemap":"map"},"artifacts":artifacts});
        assert_eq!(
            client
                .custody(&config, |_| panic!("invalid artifacts"))
                .unwrap_err(),
            expected
        );
    }
    let config = json!({"registries":{"filemap":"map"},"artifacts":[dir,{"path":"a/.github/","tracked":false}]});
    assert_eq!(
        client
            .custody(&config, |_| Err("blob unavailable".into()))
            .unwrap_err(),
        "blob unavailable"
    );
    assert!(
        client
            .custody(&config, |_| Ok(b"{".to_vec()))
            .unwrap_err()
            .contains("EOF")
    );
    for (document, expected) in [
        (json!({}), "missing worktree file registrations"),
        (
            json!({"files":[{"path":"a"}, {}, {"path":"../bad"}]}),
            "worktree registration path",
        ),
        (
            json!({"files":[{"path":"../bad"}, {}]}),
            "invalid relative path: \"../bad\"",
        ),
    ] {
        assert_eq!(
            client
                .custody(&config, |_| Ok(document.to_string().into_bytes()))
                .unwrap_err(),
            expected
        );
    }
    let map = json!({"files":[{"path":"a"},{"path":"policy"}],"extra":1});
    let checked = client
        .custody(&config, |path| {
            assert_eq!(path, "map");
            Ok(map.to_string().into_bytes())
        })
        .unwrap();
    assert_eq!(checked, map);
    policy::registered_policy_inputs(&config, &checked, "policy", "a/.github/reports/").unwrap();
    let paths = ["out/x", "out", "a/.github/job", "outside", "out"].map(str::to_string);
    assert_eq!(
        client.nonartifact_paths(&config, &paths).unwrap(),
        ["out", "outside", "out"]
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_registry_reads_bind_policy_and_stop_on_the_first_missing_document() {
    for stop in ["different", "config", "projects", "workflow", "ok"] {
        let mut calls = vec![];
        let result = policy::load_registries(
            &mut calls,
            "a",
            if stop == "different" { "b" } else { "a" },
            |calls, selected| {
                assert_eq!(selected, "a");
                calls.push("config");
                (stop != "config").then_some((calls, 0u8))
            },
            |calls, config, field| {
                assert_eq!(*config, 0);
                calls.push(field);
                let v = policy::registry_document(field, Some(field), |p| {
                    (stop != p).then_some(calls.len() as u8)
                })?;
                Ok((calls, v))
            },
        );
        let expected = match stop {
            "different" => vec![],
            "config" => vec!["config"],
            "projects" => vec!["config", "projects"],
            _ => vec!["config", "projects", "workflow"],
        };
        assert_eq!(calls, expected);
        if stop == "ok" {
            assert_eq!(result.unwrap(), (0, 2, 3));
        } else {
            assert!(result.is_err());
        }
    }
    assert_eq!(
        policy::registry_document("projects", None, |_| -> Option<u8> { panic!("no path") })
            .unwrap_err(),
        "missing validated registry path"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn registered_custody_checks_each_reply_and_limits_the_actual_capture() {
    if run_lease_test_in_child("registered_custody_checks_each_reply_and_limits_the_actual_capture")
    {
        return;
    }
    use serde_json::{Value, json};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let program = env!("CARGO_BIN_EXE_mock-publication-git");
    let settings = serde_json::from_value(json!({"schema":"chrono-worktree-config/v3",
        "host_config":"entry","registration_program":program,"git":{"program":program},"remote":"origin",
        "environment":{"inherit":[],"values":{}},"report_directory":"reports/",
        "timeout_seconds":30,"output_limit_bytes":1024})).unwrap();
    let client = policy::RegistrationClient::bind(&root, &settings, &Default::default()).unwrap();
    let config =
        json!({"registries":{"filemap":"map"},"artifacts":[{"path":"out/","tracked":false}]});
    let map = json!({"files":[{"path":"policy"}]});
    let approve = json!({"operation":"custody-config","config":config});
    let validate = json!({"operation":"custody-filemap","filemap":map});
    let paths = ["a", "out/x", "a", "b"].map(str::to_string);
    let batch = json!({"operation":"nonartifact-paths","config":{"artifacts":config["artifacts"]},"paths":paths});
    let mut plan = Vec::new();
    let mut step = |request: &Value, stdout: String, exit: i32| {
        plan.push(
            json!({"call":{"cwd":root,"argv":["worktree-inputs-v1"],"stdin":request.to_string()},
            "stdout":stdout,"stderr":"diagnostic\n","exit":exit}),
        );
    };
    let accepted = json!({"filemap_path":"map"}).to_string();
    step(&approve, json!({"filemap_path":"other"}).to_string(), 0);
    step(&approve, accepted.clone(), 0);
    for valid in [json!(false), json!(null), json!(true)] {
        step(&approve, accepted.clone(), 0);
        step(&validate, json!({"valid":valid}).to_string(), 0);
    }
    for reply in [
        json!(["a", "a", "b"]),
        json!(["b", "a"]),
        json!(["a", "a", "a"]),
        json!(["extra"]),
    ] {
        step(&batch, json!({"paths":reply}).to_string(), 0);
    }
    step(&batch, "invalid".into(), 17);
    let plain = json!({"operation":"snapshot","entry":"entry","documents":{}});
    let tree = json!({"operation":"snapshot","entry":"entry","documents":{},"tree":{}});
    let limits = [(&plain, plain.to_string().len() + 256), (&tree, 1024)];
    for (request, limit) in limits {
        step(request, format!("{:limit$}", "true"), 0);
        step(request, format!("{:limit$} ", "true"), 17);
    }
    let large_paths = (0..128)
        .map(|i| format!("src/part-{i}.rs"))
        .collect::<Vec<_>>();
    let large = json!({"operation":"nonartifact-paths","config":{"artifacts":config["artifacts"]},"paths":large_paths});
    plan.push(
        json!({"call":{"cwd":root,"argv":["worktree-inputs-v1"],"stdin":large.to_string()},
        "stdout":json!({"paths":large_paths}).to_string(),"bulk":"both","exit":0}),
    );
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    let no_read = |_: &str| panic!("path not admitted");
    assert_eq!(
        client
            .custody(&json!({"registries":{"filemap":"../map"}}), |_| panic!(
                "invalid path"
            ))
            .unwrap_err(),
        "invalid relative path: \"../map\""
    );
    assert_eq!(
        client.custody(&config, no_read).unwrap_err(),
        "registration custody FILEMAP path differs"
    );
    assert_eq!(
        client
            .custody(&config, |_| Err("read failed".into()))
            .unwrap_err(),
        "read failed"
    );
    let read = |path: &str| {
        assert_eq!(path, "map");
        Ok(map.to_string().into_bytes())
    };
    for _ in 0..2 {
        assert_eq!(
            client.custody(&config, read).unwrap_err(),
            "registration custody FILEMAP is not valid"
        );
    }
    let checked = client.custody(&config, read).unwrap();
    assert_eq!(checked, map);
    policy::registered_policy_inputs(&config, &checked, "policy", "out/start/").unwrap();
    assert_eq!(
        client.nonartifact_paths(&config, &paths).unwrap(),
        ["a", "a", "b"]
    );
    for _ in 0..3 {
        assert_eq!(
            client.nonartifact_paths(&config, &paths).unwrap_err(),
            "registration returned paths outside the queried batch"
        );
    }
    assert_eq!(
        client.nonartifact_paths(&config, &paths).unwrap_err(),
        "worktree-inputs-v1 exited 17: diagnostic"
    );
    let policy::RegistrationClient::Registered(ref registered) = client else {
        panic!("explicit registration");
    };
    for (request, limit) in limits {
        assert_eq!(registered.query::<bool>(request), Ok(true));
        let error = registered.query::<bool>(request).unwrap_err();
        let (cause, child) = error.split_once("; child ").unwrap();
        assert_eq!(
            cause,
            format!("worktree command exceeded its stdout bound ({limit} B)")
        );
        let (pid, argv) = child.split_once(", argv ").unwrap();
        assert!(pid.parse::<u32>().unwrap() > 0);
        assert_eq!(
            serde_json::from_str::<Value>(argv).unwrap(),
            json!([program, "worktree-inputs-v1"])
        );
    }
    assert_eq!(
        client.nonartifact_paths(&config, &large_paths).unwrap(),
        large_paths
    );
    let dirs = fs::read_to_string(root.join("transfers")).unwrap();
    assert_eq!(dirs.lines().count(), 1);
    assert!(!std::path::Path::new(dirs.trim()).exists());
    let trace = fs::read_to_string(root.join("git-trace")).unwrap();
    let calls: Vec<Value> = trace
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(
        calls,
        plan.iter().map(|s| s["call"].clone()).collect::<Vec<_>>()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn registration_budgets_only_expand_for_snapshots_and_capture_errors_win() {
    for (len, tree, limit, expected) in [
        (0, false, 999, 256),
        (8, true, 1, 264),
        (8, true, 1024, 1024),
        (usize::MAX - 256, false, 1, usize::MAX),
    ] {
        assert_eq!(policy::registration_bound(len, tree, limit), Ok(expected));
    }
    assert_eq!(
        policy::registration_bound(usize::MAX - 255, true, usize::MAX).unwrap_err(),
        "registration response bound overflow"
    );
    for (failure, code, expected) in [
        (Some("truncated".to_owned()), 9, Err("truncated".to_owned())),
        (None, 9, Err("exit 9".to_owned())),
        (None, 0, Ok(42)),
    ] {
        let reply = policy::command_response(
            failure,
            code,
            b"raw",
            |n| {
                assert_eq!(expected, Err("exit 9".to_owned()));
                format!("exit {n}")
            },
            |bytes| {
                assert_eq!(bytes, b"raw");
                assert_eq!(code, 0);
                Ok(42)
            },
        );
        assert_eq!(reply, expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_admission_and_prepared_original_fallback_are_fail_closed() {
    let schema = "chrono-check-input-request/v1";
    for (kind, source, absolute, native, prepared) in [
        ("bad", "local", true, false, false),
        (schema, "remote", true, false, false),
        (schema, "local", false, false, false),
        (schema, "local", true, true, false),
        (schema, "local", true, false, true),
    ] {
        assert!(
            policy::prepare_request(kind, source, absolute, native, prepared, || panic!(
                "sent invalid input"
            ))
            .is_err()
        );
    }
    assert_eq!(
        policy::prepare_request(schema, "local", true, false, false, || Err("runner".into())),
        Err("runner".into())
    );
    assert_eq!(
        policy::prepared_path(Err("relative".into()), false),
        Err("relative".into())
    );
    assert!(policy::prepared_path(Ok(()), false).is_err());
    assert!(policy::prepared_path(Ok(()), true).is_ok());
    for (published, expected) in [
        (Ok(true), Ok("path".to_owned())),
        (Err("owner".to_owned()), Err("owner".to_owned())),
    ] {
        assert_eq!(
            policy::retain_prepared("path", published, || panic!("unexpected local write")),
            expected
        );
    }
    assert_eq!(
        policy::retain_prepared("path", Ok(false), || Err("sync".into())),
        Err("sync".into())
    );
    assert_eq!(
        policy::retain_prepared("path", Ok(false), || Ok(())),
        Ok("path".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn standalone_filemap_keeps_the_selected_document_and_first_validation_error() {
    use std::cell::RefCell;
    for (stop, expected) in [
        ("config", Err("missing worktree host configuration")),
        ("path", Err("missing worktree filemap")),
        ("map", Err("missing worktree filemap document")),
        ("files", Err("bad files")),
        ("artifacts", Err("bad artifacts")),
        ("ok", Ok(2)),
    ] {
        let calls = RefCell::new(Vec::new());
        let result = policy::standalone_filemap(
            (stop != "config").then_some(1),
            |config| {
                assert_eq!(config, 1);
                calls.borrow_mut().push("path");
                (stop != "path").then_some("selected")
            },
            |name| {
                assert_eq!(name, "selected");
                calls.borrow_mut().push("map");
                (stop != "map").then_some(2)
            },
            |map| {
                assert_eq!(map, 2);
                calls.borrow_mut().push("files");
                if stop == "files" {
                    Err("bad files".into())
                } else {
                    Ok(())
                }
            },
            |config| {
                assert_eq!(config, 1);
                calls.borrow_mut().push("artifacts");
                if stop == "artifacts" {
                    Err("bad artifacts".into())
                } else {
                    Ok(())
                }
            },
        );
        assert_eq!(result, expected.map_err(String::from));
        let steps = ["path", "map", "files", "artifacts"];
        let count = match stop {
            "config" => 0,
            "path" => 1,
            "map" => 2,
            "files" => 3,
            _ => 4,
        };
        assert_eq!(calls.into_inner(), steps[..count]);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_registry_rejects_first_role_document_or_local_path_error() {
    if run_lease_test_in_child("fixed_registry_rejects_first_role_document_or_local_path_error") {
        return;
    }
    use serde_json::json;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    fs::create_dir(root.join(".git")).unwrap();
    let git = env!("CARGO_BIN_EXE_mock-publication-git");
    let entry = "config";
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":entry,
        "remote":"origin","git":{"program":git},"environment":{"inherit":[],"values":{"HOME":root}},
        "timeout_seconds":30,"output_limit_bytes":1048576,"report_directory":"reports/"});
    let show = |head: &str, path: &str, stdout: &str| {
        json!({"call":{"cwd":root,
        "argv":["--no-replace-objects","show",format!("{head}:{path}")],"stdin":""},"stdout":stdout,"exit":0})
    };
    let mut plan = vec![json!({"call":{"cwd":root,"argv":["--version"],"stdin":""},
        "stdout":"git version 2.49.0\n","exit":0})];
    let cases = [
        ("a", "missing judges registry"),
        ("b", "invalid relative path: \"../bad\""),
        ("c", "first: expected value"),
        ("d", "map: expected value"),
        ("e", "invalid relative path: \"../file\""),
        ("f", "missing worktree artifact registrations"),
    ];
    for (id, _) in cases {
        let head = id.repeat(40);
        let registries = match id {
            "a" => json!({}),
            "b" => json!({"judges":"../bad"}),
            _ => json!({"judges":entry,"projects":"first","filemap":"map","workflow":"map"}),
        };
        plan.push(show(
            &head,
            entry,
            &json!({"schema_version":5,"registries":registries}).to_string(),
        ));
        if !matches!(id, "a" | "b") {
            plan.push(show(&head, "first", if id == "c" { "?" } else { "{}" }));
            plan.push(show(
                &head,
                "map",
                match id {
                    "e" => r#"{"files":[{"path":"../file"},{}]}"#,
                    "f" => r#"{"files":[]}"#,
                    _ => "!",
                },
            ));
        }
    }
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    let report = policy::with_report(
        &root,
        ".chrono-harness/worktree.json",
        serde_json::from_value(settings.clone()).unwrap(),
        &serde_json::to_vec(&settings).unwrap(),
        "inspect",
        "observed",
        |runner, _, _| {
            for (id, expected) in cases {
                let error = policy::registrations(runner, &root, &id.repeat(40), entry)
                    .err()
                    .unwrap();
                assert!(error.starts_with(expected), "{id}: {error}");
            }
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(report["status"], "observed", "{report}");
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
fn fixed_snapshot_retries_failed_tree_and_queries_only_new_siblings() {
    if run_lease_test_in_child("fixed_snapshot_retries_failed_tree_and_queries_only_new_siblings") {
        return;
    }
    use serde_json::json;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    fs::create_dir(root.join(".git")).unwrap();
    let git = env!("CARGO_BIN_EXE_mock-publication-git");
    let entry = "filemap.entry.json";
    let projects = "filemap.projects.json";
    let extra = "filemap.sibling.json";
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":entry,
        "remote":"origin","git":{"program":git},"registration_program":git,
        "environment":{"inherit":[],"values":{"HOME":root}},
        "timeout_seconds":30,"output_limit_bytes":1048576,"report_directory":"reports/"});
    let config = json!({"schema_version":5,"registries":{
        "judges":entry,"projects":projects,"filemap":"map","workflow":"map"}});
    let files = json!({"reserved_files":[],"files":[]});
    let effective = json!({"files":[{"path":"expanded"}]});
    let head = "a".repeat(64);
    let step = |argv: &[&str], stdin: &str, stdout: &str| {
        json!({
        "call":{"cwd":root,"argv":argv,"stdin":stdin},"stdout":stdout,"exit":0})
    };
    let tree_args = [
        "--no-replace-objects",
        "ls-tree",
        "-rz",
        "--full-tree",
        &head,
    ];
    let mut failed = step(&tree_args, "", "");
    failed["exit"] = json!(128);
    failed["stderr"] = json!("tree unavailable");
    let tree = format!(
        "100755 blob {head}\t{extra}\x00100644 blob {head}\t{projects}\x00100644 blob {head}\t{entry}\0"
    );
    let documents =
        json!({(entry):config,(projects):{"projects":[]},"map":files,(extra):{"sibling":true}});
    let mut headers = String::new();
    let mut ids = String::new();
    let mut frames = String::new();
    for name in [projects, "map", extra] {
        let bytes = documents[name].to_string();
        let oid = hex::encode(Sha256::digest(format!("blob {}\0{bytes}", bytes.len())));
        let header = format!("{oid} blob {}\n", bytes.len());
        headers.push_str(&header);
        ids.push_str(&format!("{oid}\n"));
        frames.push_str(&format!("{header}{bytes}\n"));
    }
    let request = step(
        &["worktree-inputs-v1"],
        &json!({"operation":"snapshot","entry":entry,"documents":documents,
            "tree":{(entry):"100644",(projects):"100644",(extra):"100755"}})
        .to_string(),
        &json!({"effective_config":entry,"filemap":effective}).to_string(),
    );
    let plan = [
        step(&["--version"], "", "git version 2.49.0\n"),
        step(
            &["--no-replace-objects", "show", &format!("{head}:{entry}")],
            "",
            &config.to_string(),
        ),
        failed,
        step(&tree_args, "", &tree),
        step(
            &["--no-replace-objects", "cat-file", "--batch-check"],
            &format!("{head}:{projects}\n{head}:map\n{head}:{extra}\n"),
            &headers,
        ),
        step(
            &["--no-replace-objects", "cat-file", "--batch"],
            &ids,
            &frames,
        ),
        request.clone(),
        request,
    ];
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    let report = policy::with_report(
        &root,
        ".chrono-harness/worktree.json",
        serde_json::from_value(settings.clone()).unwrap(),
        &serde_json::to_vec(&settings).unwrap(),
        "inspect",
        "observed",
        |runner, _, _| {
            assert_eq!(
                policy::registrations(runner, &root, &head, entry)
                    .err()
                    .unwrap(),
                "Git ls-tree exited 128: tree unavailable"
            );
            for _ in 0..2 {
                let (snapshot, digest) = policy::registrations(runner, &root, &head, entry)?;
                assert_eq!(digest, policy::digest(&documents)?);
                assert_eq!(snapshot.config(), &config);
                assert_eq!(snapshot.projects(), &documents[projects]);
                assert_eq!(snapshot.workflow(), &files);
                assert_eq!(snapshot.filemap(), &effective);
            }
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(report["status"], "observed", "{report}");
    assert_eq!(
        fs::read_to_string(root.join("git-trace"))
            .unwrap()
            .lines()
            .count(),
        plan.len()
    );
}

#[cfg(not(verus_keep_ghost))]
fn copy_cleanup_policy(root: &std::path::Path) -> serde_json::Value {
    serde_json::json!({"schema":"chrono-worktree-automatic-cleanup/v2","coordinator_root":root,
        "state_directory":".chrono-harness/state/automatic/","retained_ref":"refs/heads/dev","retention":"ancestor",
        "remove_branch":false,"allow_evidence_disposal":false,"artifacts":[],
        "retained_producers":[{"id":"copies","directory":".chrono-harness/state/copies/",
            "generated_outputs":["target/"],"fixture_bodies":true,"temporary":true}]})
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_registration_uses_the_selected_documents_and_the_effective_filemap() {
    if run_lease_test_in_child(
        "fixed_registration_uses_the_selected_documents_and_the_effective_filemap",
    ) {
        return;
    }
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().canonicalize().unwrap();
    let root = home.join("main");
    let target = home.join("topic");
    fs::create_dir_all(root.join(".git")).unwrap();
    fs::create_dir_all(target.join("reports")).unwrap();
    fs::write(target.join("reports/keep"), b"original").unwrap();
    let git = env!("CARGO_BIN_EXE_mock-publication-git");
    let entry = ".chrono-harness/config.json";
    let selected = ".chrono-harness/local.json";
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let selector = json!({"schema":"chrono-git-configs/v1","platforms":{(platform):selected}});
    let bootstrap = ".chrono-harness/ci/bootstrap.json";
    let script = ".chrono-harness/ci/start.sh";
    let alternate = ".chrono-harness/ci/alternate.json";
    let unlisted = ".chrono-harness/ci/unlisted.json";
    let other_script = ".chrono-harness/ci/other.sh";
    let inactive = ".chrono-harness/ci/inactive.json";
    let invalid = ".chrono-harness/ci/invalid.json";
    let missing = ".chrono-harness/ci/no-script.json";
    let adoption = json!({"schema":"chrono-bootstrap/v1","participation":{},
        "entrypoint":{"script":script,"tool":"launcher"}})
    .to_string();
    let unregistered = "worktree configuration is not explicitly registered in FILEMAP";
    let rejected_bootstrap = [
        (
            alternate,
            json!({"schema":"chrono-bootstrap/v1","participation":{},
            "entrypoint":{"script":other_script,"tool":"launcher"}})
            .to_string(),
            unregistered,
        ),
        (unlisted, adoption.clone(), unregistered),
        (
            inactive,
            json!({"schema":"chrono-bootstrap/v1","participation":null}).to_string(),
            "bootstrap has not adopted participation",
        ),
        (
            missing,
            json!({"schema":"chrono-bootstrap/v1","participation":{}}).to_string(),
            "bootstrap entrypoint script",
        ),
        (
            invalid,
            json!({"schema":"chrono-bootstrap/v1","participation":{},
            "entrypoint":{"script":"../entry"}})
            .to_string(),
            "invalid relative path: \"../entry\"",
        ),
    ];
    let source = "exit 0\n";
    let config = json!({"schema_version":5,
        "tools":[{"id":"launcher","program":git}],
        "environment":{"inherit":[],"values":{"BASE":"kept","CHRONO_WORKTREE_BOOTSTRAP":"old"}},
        "protocol":{"timeout_seconds":17,"stdout_limit_bytes":8192},
        "registries":{"judges":"judges","projects":"projects","filemap":"files","workflow":"workflow"},
        "artifacts":[{"path":"reports/","tracked":false}]});
    let projects = json!({"projects":[{"id":"worktree"}]});
    let workflow = json!({"target_branch":"dev"});
    let raw =
        json!({"files":[{"path":"local"},{"path":bootstrap},{"path":script},{"path":alternate}]});
    let effective = json!({"files":[{"path":"expanded"}]});
    let head = "a".repeat(64);
    let historical = "b".repeat(64);
    let missing = "c".repeat(64);
    let mut documents = json!({(entry):selector,(selected):config});
    let (mut check, mut headers, mut input, mut data) =
        (String::new(), String::new(), String::new(), String::new());
    for (name, doc) in [
        ("judges", &json!({})),
        ("projects", &projects),
        ("files", &raw),
        ("workflow", &workflow),
    ] {
        let bytes = doc.to_string();
        let oid = hex::encode(Sha256::digest(format!("blob {}\0{bytes}", bytes.len())));
        let header = format!("{oid} blob {}\n", bytes.len());
        check.push_str(&format!("{head}:{name}\n"));
        headers.push_str(&header);
        input.push_str(&format!("{oid}\n"));
        data.push_str(&format!("{header}{bytes}\n"));
        documents[name] = doc.clone();
    }
    let step = |argv: &[&str], stdin: &str, stdout: &str| json!({"call":{"cwd":root,"argv":argv,"stdin":stdin},"stdout":stdout,"exit":0});
    for reply in [None, Some(selected), Some(entry)] {
        let mut copy_host = None;
        let mut settings = json!({"schema":"chrono-worktree-config/v3","host_config":entry,
            "remote":"origin","git":{"program":git},"environment":{"inherit":[],"values":{"HOME":root}},
            "timeout_seconds":30,"output_limit_bytes":1048576,"report_directory":"reports/"});
        let mut plan = vec![
            step(&["--version"], "", "git version 2.49.0\n"),
            step(
                &["--no-replace-objects", "show", &format!("{head}:{entry}")],
                "",
                &selector.to_string(),
            ),
            step(
                &[
                    "--no-replace-objects",
                    "show",
                    &format!("{head}:{selected}"),
                ],
                "",
                &config.to_string(),
            ),
        ];
        if reply.is_none() {
            let old = step(
                &[
                    "--no-replace-objects",
                    "show",
                    &format!("{historical}:{entry}"),
                ],
                "",
                r#"{"schema_version":4}"#,
            );
            let mut absent = step(
                &[
                    "--no-replace-objects",
                    "show",
                    &format!("{missing}:{entry}"),
                ],
                "",
                "",
            );
            absent["exit"] = json!(128);
            absent["stderr"] = json!("missing policy");
            plan.splice(1..1, [old, absent]);
        }
        if reply.is_some() {
            settings["registration_program"] = json!(git);
            plan.push(step(
                &[
                    "--no-replace-objects",
                    "ls-tree",
                    "-rz",
                    "--full-tree",
                    &head,
                ],
                "",
                "",
            ));
        }
        plan.push(step(
            &["--no-replace-objects", "cat-file", "--batch-check"],
            &check,
            &headers,
        ));
        plan.push(step(
            &["--no-replace-objects", "cat-file", "--batch"],
            &input,
            &data,
        ));
        if let Some(path) = reply {
            plan.push(step(
                &["worktree-inputs-v1"],
                &json!({"operation":"snapshot","entry":entry,"documents":documents}).to_string(),
                &json!({"effective_config":path,"filemap":effective}).to_string(),
            ));
        } else {
            let at_target = |args: &[&str], stdin: &str, stdout: &str| {
                let mut row = step(args, stdin, stdout);
                row["call"]["cwd"] = json!(target);
                row
            };
            let branch = "refs/heads/feature/task";
            let saved = "refs/heads/dev";
            let rows = format!(
                "worktree {}\0HEAD {head}\0branch {saved}\0\0worktree {}\0HEAD {head}\0branch {branch}\0\0",
                root.display(),
                target.display()
            );
            let identity = format!(
                "{}\n../main/.git\n../main/.git/worktrees/task\n{head}\n{branch}\n",
                target.display()
            );
            plan.extend([
                step(
                    &["--no-replace-objects", "check-ref-format", branch],
                    "",
                    "",
                ),
                step(&["--no-replace-objects", "check-ref-format", saved], "", ""),
                step(
                    &[
                        "--no-replace-objects",
                        "rev-parse",
                        "--revs-only",
                        "--end-of-options",
                        saved,
                        &format!("{head}^{{commit}}"),
                    ],
                    "",
                    &format!("{head}\n{head}\n"),
                ),
                step(
                    &[
                        "--no-replace-objects",
                        "merge-base",
                        "--is-ancestor",
                        &head,
                        &head,
                    ],
                    "",
                    "",
                ),
                step(
                    &[
                        "--no-replace-objects",
                        "worktree",
                        "list",
                        "--porcelain",
                        "-z",
                    ],
                    "",
                    &rows,
                ),
                at_target(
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
                    "",
                    &identity,
                ),
                step(
                    &["--no-replace-objects", "rev-parse", "--git-common-dir"],
                    "",
                    " .git\n",
                ),
                at_target(
                    &["--no-replace-objects", "show", &format!("{head}:{entry}")],
                    "",
                    &selector.to_string(),
                ),
                at_target(
                    &[
                        "--no-replace-objects",
                        "show",
                        &format!("{head}:{selected}"),
                    ],
                    "",
                    &config.to_string(),
                ),
                at_target(
                    &["--no-replace-objects", "cat-file", "--batch-check"],
                    &check,
                    &headers,
                ),
                at_target(
                    &["--no-replace-objects", "cat-file", "--batch"],
                    &input,
                    &data,
                ),
                at_target(
                    &[
                        "--no-replace-objects",
                        "rev-parse",
                        "--verify",
                        "--end-of-options",
                        "HEAD",
                    ],
                    "",
                    &head,
                ),
                at_target(
                    &[
                        "--no-replace-objects",
                        "ls-tree",
                        "-rz",
                        "--full-tree",
                        &head,
                    ],
                    "",
                    "",
                ),
                at_target(
                    &["--no-replace-objects", "ls-files", "--stage", "-z"],
                    "",
                    "",
                ),
                at_target(
                    &[
                        "--no-replace-objects",
                        "ls-files",
                        "--others",
                        "--directory",
                        "--no-empty-directory",
                        "-z",
                        "--",
                        ".",
                        ":(top,exclude,literal)reports/",
                    ],
                    "",
                    "",
                ),
                at_target(
                    &["--no-replace-objects", "ls-files", "-z"],
                    "",
                    "reports/keep\0",
                ),
                at_target(&["--no-replace-objects", "ls-files", "-z"], "", ""),
            ]);
            let metadata = root.join(".git/worktrees/topic");
            let query = ["--no-replace-objects", "rev-parse", "--absolute-git-dir"];
            let mut git_error = at_target(&query, "", "");
            git_error["exit"] = json!(128);
            git_error["stderr"] = json!("no attachment");
            plan.push(git_error);
            for _ in 0..2 {
                plan.push(at_target(&query, "", &format!("{}\n", metadata.display())));
            }
            let at_head = || {
                step(
                    &[
                        "--no-replace-objects",
                        "rev-parse",
                        "--verify",
                        "--end-of-options",
                        "HEAD",
                    ],
                    "",
                    &head,
                )
            };
            for (file, bytes, _) in &rejected_bootstrap {
                plan.push(at_head());
                plan.push(step(
                    &["--no-replace-objects", "show", &format!("{head}:{file}")],
                    "",
                    bytes,
                ));
            }
            plan.extend([
                at_head(),
                step(
                    &[
                        "--no-replace-objects",
                        "show",
                        &format!("{head}:{bootstrap}"),
                    ],
                    "",
                    &adoption,
                ),
                at_head(),
                step(
                    &["--no-replace-objects", "show", &format!("{head}:{script}")],
                    "",
                    source,
                ),
                at_head(),
            ]);
            // Only the two admitted copies reach the coordinator recheck.
            let mut copy_config = settings.clone();
            copy_config["automatic_cleanup"] = json!(".chrono-harness/copy-policy.json");
            copy_config["report_directory"] = json!(".chrono-harness/state/copy-reports/");
            fs::create_dir_all(root.join(".chrono-harness")).unwrap();
            plan.push(at_head());
            for (file, bytes) in [
                (".chrono-harness/copy-config.json", copy_config.to_string()),
                (
                    ".chrono-harness/copy-policy.json",
                    copy_cleanup_policy(&root).to_string(),
                ),
            ] {
                fs::write(root.join(file), &bytes).unwrap();
                plan.push(step(
                    &["--no-replace-objects", "show", &format!("{head}:{file}")],
                    "",
                    &bytes,
                ));
            }
            // Recheck HEAD for the second copy. Both immutable blobs are cached.
            plan.push(at_head());
            // A real, randomly allocated path binds every Git invocation in the copy checks.
            let copy_policy = copy_cleanup_policy(&root);
            let dir = root.join(
                copy_policy["retained_producers"][0]["directory"]
                    .as_str()
                    .unwrap(),
            );
            let host = chrono_worktree::TemporaryHost::allocate(
                &dir,
                "copies",
                &["target/".into()],
                "run-",
            )
            .unwrap();
            let checkout = host.path().join("checkout");
            copy_host = Some(host);
            let at_copy = |args: &[&str], stdout: &str| {
                let mut row = step(args, "", stdout);
                row["call"]["cwd"] = json!(checkout);
                row
            };
            let checkout_head = |top: &std::path::Path, oid: &str| {
                at_copy(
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
                    &format!(
                        "{}\n.git\n{}/.git\n{oid}\n{branch}\n",
                        top.display(),
                        top.display()
                    ),
                )
            };
            let tree = |oid: &str, files: &str| {
                at_copy(
                    &["--no-replace-objects", "ls-tree", "-rz", "--full-tree", oid],
                    files,
                )
            };
            let index = |files: &str| at_copy(&["--no-replace-objects", "ls-files", "-z"], files);
            let mut failed_tree = tree(&historical, "");
            failed_tree["stderr"] = json!("tree unavailable");
            failed_tree["exit"] = json!(128);
            let mut failed_index = index("");
            failed_index["stderr"] = json!("index unavailable");
            failed_index["exit"] = json!(128);
            // Wrong root and read failures must preserve the same enrolled member.
            // Reuse successful immutable trees only. Read the live index every time.
            plan.extend([
                checkout_head(&root, &head),
                checkout_head(&checkout, &historical),
                failed_tree,
                checkout_head(&checkout, &head),
                tree(&head, &format!("100644 blob {missing}\tbody\0")),
                index("other\0"),
                checkout_head(&checkout, &historical),
                tree(&historical, &format!("100644 blob {missing}\tother\0")),
                failed_index,
                checkout_head(&checkout, &historical),
                index("body\0"),
                checkout_head(&checkout, &historical),
                index("other\0"),
                at_head(),
            ]);
            let inventory = [
                "--no-replace-objects",
                "worktree",
                "list",
                "--porcelain",
                "-z",
            ];
            let ghost = format!("worktree {}\0locked\0\0", home.join("gone").display());
            plan.extend([
                step(&inventory, "", &ghost),
                step(&inventory, "", &ghost),
                step(&inventory, "", &ghost),
            ]);
            let mut unavailable = step(&inventory, "", "");
            unavailable["stderr"] = json!("inventory unavailable");
            unavailable["exit"] = json!(128);
            plan.push(unavailable);
        }
        fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
        fs::write(root.join("git-trace"), []).unwrap();
        let report = policy::with_report(&root,".chrono-harness/worktree.json",
            serde_json::from_value(settings.clone()).unwrap(), &serde_json::to_vec(&settings).unwrap(),
            "inspect","observed", |runner, _, _| {
                if reply.is_none() {
                    assert_eq!(policy::registrations(runner,&root,&historical,entry).err().unwrap(),
                        format!("{entry}: expected direct host schema_version 5 (3/4 only as historical data), got 4"));
                    assert_eq!(policy::registrations(runner,&root,&missing,entry).err().unwrap(),
                        "Git show exited 128: missing policy");
                }
                let result = policy::registrations(runner,&root,&head,entry);
                if reply == Some(entry) {
                    assert_eq!(result.err().unwrap(), "registration and worktree selected different fixed policies");
                    return Ok(());
                }
                let (snapshot,digest) = result?;
                assert_eq!(digest, policy::digest(&documents)?);
                assert_eq!(snapshot.entry_path(),entry);
                assert_eq!(snapshot.config(),&config);
                assert_eq!(snapshot.projects(),&projects);
                assert_eq!(snapshot.workflow(),&workflow);
                let (map, accepted, rejected) = if reply.is_some() {
                    (&effective,"expanded","local")
                } else { (&raw,"local","expanded") };
                assert_eq!(snapshot.filemap(),map);
                policy::registered_policy(&snapshot,accepted,"reports/start/")?;
                assert_eq!(policy::registered_policy(&snapshot,rejected,"elsewhere/").unwrap_err(),
                    "worktree configuration is not explicitly registered in FILEMAP");
                assert_eq!(policy::registered_policy(&snapshot,accepted,"reports-other/").unwrap_err(),
                    "worktree report directory lacks a registered untracked artifact owner");
                if reply.is_none() {
                    policy::check_artifacts(&snapshot, &["reports/a","reports/b"])?;
                    assert_eq!(policy::check_artifacts(&snapshot,&["reports/a","reports-other/b"]).unwrap_err(),
                        "maintenance input/output lacks a registered artifact owner");
                    let cleanup = || policy::LocalCleanup {
                        path:target.clone(), branch:"feature/task".into(), head:head.clone(),
                        retained_ref:"refs/heads/dev".into(), retained_commit:head.clone(),
                        retention:policy::Retention::Ancestor, allow_retained_ref_advance:false,
                        discard_artifacts:vec!["reports/".into()], remove_branch:true, allow_absent_worktree:false,
                    };
                    let mut attempt=json!({});
                    assert_eq!(cleanup().execute_checked(runner,&root,&snapshot,"guard",&mut attempt,
                        "import", |_| Err("lease lost".into())),Err("lease lost".into()));
                    assert_eq!(attempt,json!({}));
                    let mut guards=0;
                    let outcome=cleanup().execute_checked(runner,&root,&snapshot,"guard",&mut attempt,
                        "import", |_| { guards+=1; Ok(()) });
                    assert_eq!(outcome,Err("disposal directory contains tracked paths: reports/".into()));
                    assert_eq!(guards,1);
                    assert_eq!(attempt["artifact_disposals"], json!([]));
                    assert_eq!(attempt["worktree_removal"], "not-attempted");
                    assert!(attempt.get("recovery_intent").is_none());
                    assert_eq!(cleanup().disposal_paths(runner,&target)?,[target.join("reports")]);
                    assert_eq!(fs::read(target.join("reports/keep")).unwrap(),b"original");
                    use std::os::unix::fs::MetadataExt;
                    let metadata=root.join(".git/worktrees/topic");
                    fs::create_dir_all(&metadata).unwrap();
                    let marker=target.join(".git");
                    assert_eq!(policy::attachment(runner,&target).err().unwrap(),"Git rev-parse exited 128: no attachment");
                    let bytes=format!("gitdir: {}\n",metadata.display());
                    fs::write(&marker,&bytes).unwrap();
                    let identity=|path:&std::path::Path| {
                        let m=fs::symlink_metadata(path).unwrap();
                        format!("{}:{}",m.dev(),m.ino())
                    };
                    let observed=policy::attachment(runner,&target)?;
                    assert_eq!(json!(observed),json!({"gitfile_sha256":hex::encode(Sha256::digest(bytes.as_bytes())),
                        "gitfile_id":identity(&marker),"metadata":metadata,"metadata_id":identity(&metadata)}));
                    let saved=target.join("original-gitfile");
                    fs::rename(&marker,&saved).unwrap();
                    symlink(&saved,&marker).unwrap();
                    assert_eq!(policy::attachment(runner,&target).err().unwrap(),"only an existing linked worktree can enroll");
                    assert_eq!(fs::read_to_string(&saved).unwrap(),bytes);

                    fs::create_dir_all(root.join(".chrono-harness/ci")).unwrap();
                    let launch=|runner:&mut policy::Runner,path:&str| {
                        let (request,scope)=policy::managed_request("bootstrap",Some(path),None).unwrap();
                        assert_eq!(scope,"bootstrap.build");
                        assert_eq!(policy::managed_entry(&request,None,true),Ok(None));
                        assert!(policy::managed_entry(&request,None,false).is_err());
                        assert_eq!(policy::managed_entry(&request,Some(9),true),Ok(Some(9)));
                        policy::managed_command(&request,||panic!("unexpected check"),
                            |config| policy::bootstrap_command(runner,&root,&snapshot,config),
                            |_|panic!("unexpected registered operation"))
                    };
                    assert_eq!(launch(runner,"outside").err().unwrap(),"bootstrap configuration must be a registered CI policy");
                    assert_eq!(launch(runner,".chrono-harness/ci-other/a").err().unwrap(),"bootstrap configuration must be a registered CI policy");
                    assert_eq!(launch(runner,"../policy").err().unwrap(),"invalid relative path: \"../policy\"");
                    fs::write(root.join(other_script),source).unwrap();
                    for (path,bytes,expected) in &rejected_bootstrap {
                        fs::write(root.join(path),bytes).unwrap();
                        assert_eq!(launch(runner,path).err().unwrap(),*expected,"{path}");
                    }
                    fs::write(root.join(bootstrap),"changed").unwrap();
                    assert_eq!(launch(runner,bootstrap).err().unwrap(),"bootstrap configuration differs from commit");
                    fs::write(root.join(bootstrap),&adoption).unwrap();
                    fs::write(root.join(script),"changed").unwrap();
                    assert_eq!(launch(runner,bootstrap).err().unwrap(),"bootstrap entrypoint differs from commit");
                    fs::write(root.join(script),source).unwrap();
                    let command=launch(runner,bootstrap)?;
                    assert_eq!(command.program,git);
                    assert_eq!(command.args,[script,root.to_str().unwrap(),bootstrap]);
                    assert_eq!(command.env["BASE"],"kept");
                    assert_eq!(command.env["CHRONO_WORKTREE_BOOTSTRAP"],root.to_str().unwrap());
                    assert_eq!((command.timeout_seconds,command.output_limit_bytes),(17,8192));
                    observe_fixed_registration(runner, snapshot, digest, &root, &target, copy_host.unwrap())?;
                }
                Ok(())
            }).unwrap();
        assert_eq!(report["status"], "observed", "{report}");
        assert_eq!(
            fs::read_to_string(root.join("git-trace"))
                .unwrap()
                .lines()
                .count(),
            plan.len()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
fn observe_producer_drain(
    inputs: &policy::PolicyInputs,
    runner: &mut policy::Runner,
    root: &std::path::Path,
    host: chrono_worktree::TemporaryHost,
) -> Result<(), String> {
    use chrono_worktree::RetainedArtifact;
    use serde_json::json;
    let directory = ".chrono-harness/state/producer-test/";
    let path = root.join(directory);
    let producer = |id: &str| -> policy::ProducerPolicy {
        serde_json::from_value(
            json!({"id":id,"directory":directory,"generated_outputs":["target/"]}),
        )
        .unwrap()
    };
    let mut out = json!({"producer_objects":[]});
    producer("runs").drain(inputs, runner, &mut out)?;
    assert_eq!(out["producer_objects"][0]["status"], "protected-unknown");
    assert!(!path.exists());
    let allocation = path.join("active");
    fs::create_dir_all(&allocation).unwrap();
    let artifact = RetainedArtifact::begin(
        &path,
        "runs",
        &allocation,
        &["target/".into()],
        "reader",
        "evidence",
    )?;
    drop(artifact);
    let owner = fs::read(path.join("objects.json")).unwrap();
    let record = fs::read_dir(path.join("producer-records"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let before = fs::read(&record).unwrap();
    producer("runs").drain(inputs, runner, &mut out)?;
    let row = &out["producer_objects"][1];
    assert_eq!(row["status"], "protected");
    assert_eq!(row["path"], format!("{directory}active"));
    assert_eq!(row["evidence"], "retained");
    assert_eq!(
        producer("other")
            .drain(inputs, runner, &mut out)
            .unwrap_err(),
        "producer owner identity differs; preserve objects"
    );
    assert_eq!(out["producer_objects"].as_array().unwrap().len(), 2);
    assert_eq!(fs::read(&record).unwrap(), before);
    assert_eq!(fs::read(path.join("objects.json")).unwrap(), owner);
    assert!(allocation.is_dir());
    assert_eq!(
        policy::drain_records(
            7,
            Some("active"),
            |state, address| {
                assert_eq!((state, address), (7, "active"));
                Err::<(), _>("load")
            },
            |_| panic!()
        ),
        Err("load")
    );
    assert_eq!(
        policy::drain_records(8, None, |_, _| panic!(), |state| Ok::<_, ()>(state)),
        Ok(8)
    );
    observe_copy_drain(inputs, runner, root, host)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn observe_copy_drain(
    inputs: &policy::PolicyInputs,
    runner: &mut policy::Runner,
    root: &std::path::Path,
    host: chrono_worktree::TemporaryHost,
) -> Result<(), String> {
    use chrono_worktree::TemporaryHost;
    use serde_json::{Value, json};
    let declaration = &copy_cleanup_policy(root)["retained_producers"][0];
    let producer: policy::ProducerPolicy = serde_json::from_value(declaration.clone()).unwrap();
    let dir = root.join(declaration["directory"].as_str().unwrap());
    let source = root.join("source");
    let member = host.path().join("body");
    fs::write(&source, b"one").unwrap();
    let original = TemporaryHost::register_copy(&dir, "copies", &source, &member, None, "fixture")?;
    fs::copy(&original, &member).unwrap();
    let checkout = host.path().join("checkout");
    fs::create_dir(&checkout).unwrap();
    let nested = checkout.join("body");
    let retained =
        TemporaryHost::register_copy(&dir, "copies", &source, &nested, Some(&checkout), "fixture")?;
    let mut drain = |error: Option<&str>| {
        let mut report = json!({"producer_objects":[]});
        let result = producer.drain(inputs, runner, &mut report);
        match error {
            Some(message) => assert!(
                result.is_err_and(|e| e.contains(message)),
                "{report} nested_exists={}",
                nested.exists()
            ),
            None => assert_eq!(result, Ok(()), "{report}"),
        }
        report["producer_objects"][0]["fixture_bodies"].clone()
    };
    let receipt = |address: &Value| -> Value {
        let bytes = fs::read(dir.join(address["path"].as_str().unwrap())).unwrap();
        assert_eq!(address["sha256"], hex::encode(Sha256::digest(&bytes)));
        serde_json::from_slice(&bytes).unwrap()
    };
    assert_eq!(drain(None)["status"], "protected");
    assert_eq!(fs::read(&member).unwrap(), b"one");
    drop(host);
    fs::write(&original, b"two").unwrap();
    let failed = drain(Some("copied input original unavailable or changed"));
    assert_eq!(failed["status"], "failed");
    assert!(failed["members"][0]["intent"].is_null());
    assert_eq!(fs::read(&member).unwrap(), b"one");
    fs::write(&original, b"one").unwrap();
    fs::write(&member, b"two").unwrap();
    let changed = drain(Some(
        "copied body differs or is partial; preserve original member",
    ));
    let failure = receipt(&changed["members"][0]["receipt"]);
    assert_eq!(failure["status"], "failed");
    assert_eq!(failure["intent"], changed["members"][0]["intent"]);
    assert_eq!(receipt(&failure["intent"])["member"], "body");
    assert_eq!(fs::read(&member).unwrap(), b"two");
    fs::write(&member, b"one").unwrap();
    let complete = drain(None);
    assert_eq!(complete["status"], "recovered");
    assert_eq!(
        receipt(&complete["members"][0]["receipt"])["status"],
        "verified-absent"
    );
    assert!(!member.exists());
    assert_eq!(drain(None)["members"][0]["status"], "already-absent");
    fs::copy(&retained, &nested).unwrap();
    let marker = checkout.join(".git");
    for target in ["missing", ".git"] {
        std::os::unix::fs::symlink(target, &marker).unwrap();
        let rejected = drain(Some("nonphysical Git marker"));
        let row = &rejected["members"][1];
        assert_eq!(row["path"], "checkout/body");
        let failure = receipt(&row["receipt"]);
        assert_eq!(failure["status"], "failed");
        assert_eq!(failure["intent"], row["intent"]);
        assert_eq!(receipt(&row["intent"])["member"], "checkout/body");
        assert_eq!(fs::read(&nested).unwrap(), b"one");
        assert_eq!(
            fs::read_link(&marker).unwrap(),
            std::path::Path::new(target)
        );
        fs::remove_file(&marker).unwrap();
    }
    let cleared = drain(None);
    assert_eq!(
        receipt(&cleared["members"][1]["receipt"])["status"],
        "verified-absent"
    );
    assert!(!nested.exists());
    // Recreate the exact enrolled bytes in the same allocation with a physical marker.
    fs::copy(&retained, &nested).unwrap();
    fs::create_dir(&marker).unwrap();
    for reason in [
        "copied body Git root differs",
        "Git ls-tree exited 128: tree unavailable",
        "copied body is committed or staged source",
        "Git ls-files exited 128: index unavailable",
        "copied body is committed or staged source",
    ] {
        let denied = drain(Some(reason));
        let row = &denied["members"][1];
        assert_eq!(row["path"], "checkout/body");
        let failure = receipt(&row["receipt"]);
        assert_eq!(failure["status"], "failed");
        assert!(
            failure["error"].as_str().unwrap().contains(reason),
            "{failure}"
        );
        assert_eq!(failure["intent"], row["intent"]);
        assert_eq!(receipt(&row["intent"])["member"], "checkout/body");
        assert_eq!(fs::read(&nested).unwrap(), b"one");
        assert_eq!(fs::read(&retained).unwrap(), b"one");
    }
    let untracked = drain(None);
    assert_eq!(
        receipt(&untracked["members"][1]["receipt"])["status"],
        "verified-absent"
    );
    assert!(!nested.exists());
    assert!(marker.is_dir());
    assert_eq!(fs::read(retained).unwrap(), b"one");
    assert_eq!(fs::read(original).unwrap(), b"one");
    assert_eq!(fs::read(source).unwrap(), b"one");
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn observe_fixed_registration(
    runner: &mut policy::Runner,
    snapshot: policy::Registrations,
    digest: String,
    root: &std::path::Path,
    target: &std::path::Path,
    host: chrono_worktree::TemporaryHost,
) -> Result<(), String> {
    use policy::{DirectoryLease, EnrollmentAccess, Lease, Manager};
    use serde_json::{Value, json};
    use std::sync::Arc;
    let state = ".chrono-harness/state/automatic/";
    let directory = root.join(state);
    let common = root.join(".git");
    let config = copy_cleanup_policy(root);
    let policy: policy::Policy = serde_json::from_value(config.clone()).unwrap();
    let namespace = policy::policy_namespace(&policy);
    assert_eq!(namespace.schema, "chrono-worktree-automatic-cleanup/v2");
    assert_eq!(namespace.coordinator, root.as_os_str().as_encoded_bytes());
    assert_eq!(namespace.state_directory, state);
    let compare = |field: &str, value: Value| {
        let mut changed = config.clone();
        changed[field] = value;
        let other = policy::policy_namespace(&serde_json::from_value(changed).unwrap());
        chrono_worktree::verified_owner_publication::coordinator_history(false, &namespace, &other)
    };
    assert_eq!(
        compare("retained_ref", json!("refs/heads/topic")),
        Some(true)
    );
    assert_eq!(
        compare("schema", json!("chrono-worktree-automatic-cleanup/v1")),
        None
    );
    assert_eq!(compare("coordinator_root", json!(target)), None);
    assert_eq!(compare("state_directory", json!("different/")), None);

    let registrations = Arc::new(snapshot);
    let inputs = policy::PolicyInputs {
        policy: policy.clone(),
        policy_path: "policy".into(),
        policy_bytes: config.to_string().into_bytes(),
        config_path: ".chrono-harness/copy-config.json".into(),
        config_bytes: b"source".to_vec(),
        source_root: target.into(),
        source_head: "a".repeat(64),
        anchor_head: "b".repeat(64),
        anchor_config_bytes: b"anchor".to_vec(),
        anchor_policy_path: "policy".into(),
        anchor_policy_bytes: config.to_string().into_bytes(),
        anchor_policy: policy,
        anchor_filemap_digest: policy::digest(registrations.filemap())?,
        registrations: Arc::clone(&registrations),
        registry_digest: digest.clone(),
        common: common.clone(),
    };
    let mut report = json!({"keep":true,"source_root":"obsolete"});
    inputs.report_source(&mut report);
    assert_eq!(
        report,
        json!({"keep":true,"source_root":root,"policy_source_root":target,
        "policy_source_commit":"a".repeat(64),"source_commit":"b".repeat(64),
        "lifecycle_coordinator_root":root})
    );
    observe_producer_drain(&inputs, runner, root, host)?;
    for reason in ["birth", "finish", "use-completed"] {
        assert_eq!(
            policy::handoff(&inputs, reason),
            json!({
                "schema":"chrono-maintenance-handoff/v1","reason":reason,
                "coordinator_root":root,"responsibility":"existing-owner-state",
                "activation":"after-original-publication","accepted":false,
                "round_completion":"not-established","disposal":"not-attempted"
            })
        );
    }
    let manager = Manager::from_inputs(
        runner,
        inputs,
        "observer",
        target,
        EnrollmentAccess::Shared,
        false,
        false,
        false,
    )?;
    let record = |path: &std::path::Path| {
        directory
            .join("enrollments")
            .join(hex::encode(Sha256::digest(
                path.to_str().unwrap().as_bytes(),
            )))
    };
    let primary = record(target);
    let ledger = primary.join("ledger.json");
    let owner = primary.join("owner.json");
    let before = [fs::read(&ledger).unwrap(), fs::read(&owner).unwrap()];
    let missing = directory.join("enrollments/retiring");
    fs::create_dir(&missing).unwrap();
    {
        let gate = DirectoryLease::shared(&missing)?;
        let mut recovery = json!({"unchanged":true});
        let declaration = missing.join("retirement.json");
        let mut resume =
            |out: &mut Value| manager.resume_address(runner, &missing, &gate, None, out);
        assert_eq!(
            resume(&mut recovery).unwrap_err(),
            fs::read(&declaration).unwrap_err().to_string()
        );
        let wrong=json!({"schema":"chrono-worktree-address-retirement/v1","coordinator_root":target,
            "common":root.join(".git"),"path":target,"directory_identity":"wrong","admission_id":"x","members":[]}).to_string();
        fs::write(&declaration, &wrong).unwrap();
        assert_eq!(
            resume(&mut recovery).unwrap_err(),
            "enrollment retirement ownership mismatch; preserve metadata"
        );
        assert_eq!(fs::read_to_string(&declaration).unwrap(), wrong);
        assert_eq!(recovery, json!({"unchanged":true}));
        for (field, step) in [
            ("address_retirement", 1),
            ("lease_retirement", 2),
            ("address_retirement", 3),
        ] {
            policy::retirement_note(&mut recovery, field, json!(step));
        }
        assert_eq!(
            recovery,
            json!({"unchanged":true,"address_retirement":[1,3],"lease_retirement":[2]})
        );
        fs::remove_file(declaration).unwrap();
    }
    assert_eq!(manager.enrollment_paths()?, [target]);
    manager.observe_attention(runner, &mut report, false)?;
    let status = &report["worktree_status"];
    assert_eq!(status["scope"], "target");
    assert_eq!(status["namespace_issues"], json!([]));
    assert_eq!(status["worktrees"].as_array().unwrap().len(), 1);
    assert_eq!(status["worktrees"][0]["path"], json!(target));
    assert_eq!(status["worktrees"][0]["ledger_path"], json!(ledger));

    let extra = root.parent().unwrap().join("another");
    let second = record(&extra);
    fs::create_dir(&second).unwrap();
    fs::write(
        second.join("owner.json"),
        json!({"schema":"chrono-worktree-enrollment-owner/v1",
        "coordinator_root":root,"common":common,"path":extra})
        .to_string(),
    )
    .unwrap();
    let agent = json!({"id":"observer","environment":"AGENT"});
    let mut last = lifecycle_row();
    last["path"] = json!(extra);
    last["status"] = json!("disposed");
    last["branch"] = json!("last");
    let mut active = last.clone();
    active["status"] = json!("active");
    active["branch"] = json!("first-live");
    active["creator_agent"] = agent.clone();
    active["enrollment"]["receipt"]["creator_agent"] = agent.clone();
    let mut other = json!({"schema":"chrono-worktree-enrollment-state/v1",
        "coordinator_root":root,"common":common,"entries":[last,active,last]});
    fs::write(second.join("ledger.json"), other.to_string()).unwrap();
    assert_eq!(manager.enrollment_paths()?, [extra.as_path(), target]);
    report["agent"] = json!({"status":"known","identity":agent});
    manager.observe_attention(runner, &mut report, false)?;
    let status = &report["worktree_status"];
    assert_eq!(status["scope"], "target-and-current-agent");
    assert_eq!(status["namespace_issues"][0]["owner_missing"], true);
    assert_eq!(status["agent_observation_complete"], false);
    let rows = status["worktrees"].as_array().unwrap();
    let found = rows.iter().find(|r| r["path"] == json!(extra)).unwrap();
    assert_eq!(found["branch"], "first-live");
    assert_eq!(found["agent_attention_required"], true);
    assert_eq!(status["unreadable_records"], 0);

    other["entries"] = json!([last]);
    other["retired_leases"] = json!([{"ownership":{"path":"old","id":"id","cache_pending":false,
        "generation":1},"branch":"pending","creator_agent":agent}]);
    fs::write(second.join("ledger.json"), other.to_string()).unwrap();
    let damaged = root.parent().unwrap().join("gone");
    fs::create_dir(record(&damaged)).unwrap();
    fs::write(
        record(&damaged).join("owner.json"),
        json!({"path":damaged}).to_string(),
    )
    .unwrap();
    fs::write(record(&damaged).join("ledger.json"), b"{").unwrap();
    fs::write(
        missing.join("owner.json"),
        json!({"path":target}).to_string(),
    )
    .unwrap();
    fs::write(directory.join("enrollments/unknown"), b"preserve").unwrap();
    let rejected = manager.enrollment_paths().unwrap_err();
    assert!(rejected.contains("enrollment declaration address differs from its namespace"));
    assert!(rejected.contains("enrollment namespace contains an unknown member"));
    manager.observe_attention(runner, &mut report, true)?;
    let status = &report["worktree_status"];
    assert_eq!(status["scope"], "coordinator");
    assert_eq!(status["namespace_issues"].as_array().unwrap().len(), 2);
    assert_eq!(status["unreadable_records"], 1);
    let rows = status["worktrees"].as_array().unwrap();
    let failed = rows
        .iter()
        .find(|row| row["path"] == json!(damaged))
        .unwrap();
    assert_eq!(failed["work_state"], "unknown");
    assert_eq!(failed["git_observation"]["status"], "blocked");
    assert_eq!(
        failed["git_observation"]["preserved_reason"],
        "Git-registered worktree has no current enrollment; explicit import required"
    );
    assert_eq!(
        fs::read(record(&damaged).join("ledger.json")).unwrap(),
        b"{"
    );
    let expected = "Git worktree exited 128: inventory unavailable";
    assert_eq!(
        manager.observe_attention(runner, &mut report, false),
        Err(expected.into())
    );
    let status = &report["worktree_status"];
    assert_eq!(status["inventory_error"], expected);
    let rows = status["worktrees"].as_array().unwrap();
    assert_eq!(rows[0]["next_action"], "inspect-git-inventory");
    assert!(
        rows.iter()
            .any(|r| r["path"] == json!(extra) && r["branch"] == "last")
    );
    assert!(rows.iter().any(|r| r["path"] == json!(extra)
        && r["branch"] == "pending"
        && r["agent_attention_required"] == true));
    assert_eq!(
        [fs::read(&ledger).unwrap(), fs::read(&owner).unwrap()],
        before
    );
    let released = |phase: &str, expected: bool| -> Result<(), String> {
        for path in [
            directory.join("deployment.lease"),
            primary.join("metadata.lease"),
        ] {
            assert_eq!(
                Lease::acquire(&path, None, false, true, None)?.is_some(),
                expected,
                "{phase} file lease at {path:?}"
            );
        }
        assert_eq!(
            DirectoryLease::acquire(&primary, true, None)?.is_some(),
            expected,
            "{phase} directory lease at {primary:?}"
        );
        Ok(())
    };
    released("original manager", false)?;
    let mut sample = lifecycle_row();
    sample["path"] = json!(target);
    sample["attachment"]["metadata"] = json!(root.join(".git"));
    sample["enrollment"]["idle_observation"] = json!({"since_ns":0});
    let entry = |v: &Value| serde_json::from_value::<policy::LifecycleEntry>(v.clone()).unwrap();
    assert_eq!(manager.age_eligible(&entry(&sample), true), Ok(false));
    let mut fixed = manager.into_inputs();
    released("after original manager handoff", true)?;
    assert!(Arc::ptr_eq(&fixed.registrations, &registrations));
    assert_eq!(fixed.registry_digest, digest);
    assert_eq!(fixed.config_bytes, b"source");
    assert_eq!(fixed.anchor_config_bytes, b"anchor");
    let mut idle = config.clone();
    idle["age_policy"] = json!({"idle_after_seconds":86400,"preserved_branch_prefix":"keep/"});
    fixed.policy = serde_json::from_value(idle).unwrap();
    let reopened = Manager::from_inputs(
        runner,
        fixed,
        "resume",
        target,
        EnrollmentAccess::Existing,
        false,
        false,
        false,
    )?;
    released("reopened manager", false)?;
    let age = |row: &Value| reopened.age_eligible(&entry(row), false);
    let marker = root.join(".git/MERGE_HEAD");
    let lock = root.join(".git/index.lock");
    fs::write(&marker, b"merge").unwrap();
    fs::write(&lock, b"busy").unwrap();
    assert_eq!(
        age(&sample),
        Err("unfinished Git operation: MERGE_HEAD".into())
    );
    let mut skip = sample.clone();
    skip["cache_only"] = json!(true);
    assert_eq!(age(&skip), Ok(false));
    skip["cache_only"] = json!(false);
    skip["path"] = json!(root);
    assert_eq!(age(&skip), Ok(false));
    fs::remove_file(marker).unwrap();
    assert_eq!(
        age(&sample),
        Err("unfinished Git operation: index.lock".into())
    );
    fs::remove_file(lock).unwrap();
    assert_eq!(age(&sample), Err("unknown Git activity at HEAD".into()));
    fs::write(root.join(".git/HEAD"), b"head").unwrap();
    assert_eq!(age(&sample), Ok(false));
    assert_eq!(
        reopened.age_after_disposals(&entry(&sample), true, &[target.join("gone")]),
        Ok(false)
    );
    symlink("HEAD", root.join(".git/index")).unwrap();
    assert_eq!(age(&sample), Err("unknown Git activity at index".into()));
    assert!(Arc::ptr_eq(
        &reopened.into_inputs().registrations,
        &registrations
    ));
    released("after reopened manager handoff", true)?;
    assert_eq!(
        [fs::read(&ledger).unwrap(), fs::read(&owner).unwrap()],
        before
    );
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn standalone_registration_requires_v3_without_an_explicit_program() {
    assert_eq!(
        policy::registration_program(None),
        "chrono-judge-registration"
    );
    assert_eq!(policy::registration_program(Some("fixed")), "fixed");
    let v3 = "chrono-worktree-config/v3";
    assert_eq!(
        policy::bind_registration(v3, false, 1, || panic!("bound")),
        Ok(1)
    );
    for (kind, configured) in [(v3, true), ("unknown", false), ("unknown", true)] {
        assert_eq!(
            policy::bind_registration(kind, configured, 1, || Err("identity".into())),
            Err("identity".into())
        );
    }
    assert_eq!(
        policy::registration_route(None::<u8>, || Ok(1), |_| panic!("query")),
        Ok(1)
    );
    assert_eq!(
        policy::registration_route(Some(8), || panic!("fallback"), |r| Ok(r)),
        Ok(8)
    );
    assert_eq!(
        policy::snapshot_tree(false, || -> Result<(), String> { panic!("tree") }),
        Ok(None)
    );
    assert_eq!(policy::snapshot_tree(true, || Ok(3)), Ok(Some(3)));
    assert!(policy::custody_path("map", Some("map")).is_ok());
    for other in [None, Some("other")] {
        assert!(policy::custody_path("map", other).is_err());
    }
    for valid in [None, Some(false), Some(true)] {
        assert_eq!(policy::custody_reply(valid).is_ok(), valid == Some(true));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn bootstrap_dispatch_preserves_deadlines_and_failure_sources() {
    for (given, expected) in [(None, 30), (Some(90), 90), (Some(0), 0)] {
        assert_eq!(
            policy::bootstrap_capture(given, |seconds| {
                assert_eq!(seconds, expected);
                Ok((0, b"ok", "ignored"))
            }),
            Ok(b"ok")
        );
        assert_eq!(
            policy::bootstrap_capture(given, |_| Ok((128, (), "stderr"))),
            Err("stderr")
        );
        assert_eq!(
            policy::bootstrap_capture::<(), _, _>(given, |_| Err("timeout")),
            Err("timeout")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fetch_intent_binds_the_original_bytes_before_fetch_and_refuses_overwrite() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    let input = json!({"operation":"start","source_root":root,"source_commit":COMMIT,
        "source_registry_digest":"registered","config_path":".chrono-harness/worktree.json",
        "config_sha256":"config","fetch_ref":"refs/chrono-harness/fetch/start-1","remote":"origin",
        "target_ref":"refs/heads/dev","lock_reason":"start-1","report_path":".chrono-harness/state/start-1.json"});
    let path = ".chrono-harness/state/start-1.json.fetch-intent.json";
    let mut missing = input.clone();
    missing["remote"] = Value::Null;
    assert_eq!(
        policy::publish_fetch_intent(&root, &mut missing).unwrap_err(),
        "recovery intent lacks remote"
    );
    assert!(!root.join(path).exists());
    let mut report = input.clone();
    report["base"] = json!("not yet observed");
    policy::publish_fetch_intent(&root, &mut report).unwrap();
    let original = fs::read(root.join(path)).unwrap();
    let mut expected = input.clone();
    expected["schema"] = json!("chrono-worktree-fetch-intent/v1");
    assert_eq!(
        serde_json::from_slice::<Value>(&original).unwrap(),
        expected
    );
    assert_eq!(
        report["fetch_intent"],
        json!({"path":path,"sha256":hex::encode(Sha256::digest(&original))})
    );
    let mut conflict = input;
    conflict["remote"] = json!("other");
    let result: Result<(), String> =
        policy::after_intent(policy::publish_fetch_intent(&root, &mut conflict), || {
            panic!("fetch after publication error")
        });
    assert!(result.unwrap_err().contains("recovery intent publication"));
    assert!(conflict.get("fetch_intent").is_none());
    assert_eq!(fs::read(root.join(path)).unwrap(), original);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn interrupted_fetch_binds_the_configuration_and_original_report_address() {
    let schema = "chrono-worktree-fetch-intent/v1";
    let check = |kind, op, root, hash, registration, remote| {
        policy::fetch_identity(
            kind,
            op,
            "root",
            root,
            "cfg",
            "cfg",
            hash,
            "hash",
            registration,
            remote,
            "origin",
        )
    };
    assert!(check(schema, "start", Some("root"), "hash", "registry", "origin").is_ok());
    assert!(
        check(
            schema,
            "reconstruct",
            Some("root"),
            "hash",
            "registry",
            "origin"
        )
        .is_ok()
    );
    assert_eq!(
        check(schema, "start", None, "hash", "registry", "origin").unwrap_err(),
        "source root is not UTF-8"
    );
    for failure in [
        check("bad", "start", None, "hash", "registry", "origin"),
        check(schema, "finish", None, "hash", "registry", "origin"),
        check(schema, "start", Some("other"), "hash", "registry", "origin"),
        check(schema, "start", Some("root"), "bad", "registry", "origin"),
        check(schema, "start", Some("root"), "hash", "", "origin"),
        check(schema, "start", Some("root"), "hash", "registry", "other"),
    ] {
        assert_eq!(
            failure.unwrap_err(),
            "interrupted-fetch/configuration identity mismatch"
        );
    }
    let reference = "refs/chrono-harness/fetch/start-1";
    let report = "logs/start-1.json";
    let path = "logs/start-1.json.fetch-intent.json";
    for (operation, heads, reference, report, path, ok) in [
        ("start", true, reference, report, path, true),
        ("reconstruct", true, reference, report, path, false),
        ("start", false, reference, report, path, false),
        ("start", true, "other", report, path, false),
        ("start", true, reference, "other", path, false),
        ("start", true, reference, report, "other", false),
    ] {
        assert_eq!(
            policy::fetch_addresses(
                operation,
                heads,
                "start-1",
                |prefix| "start-1".starts_with(prefix),
                reference,
                "logs/",
                report,
                path
            )
            .is_ok(),
            ok
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn removal_scopes_require_an_owner_grant_and_nonempty_bound_rights() {
    use std::cell::Cell;
    for (stop, expected, last) in [
        ("missing", Ok(None), 0),
        ("metadata", Err("denied"), 0),
        ("open", Err("open"), 1),
        ("refused", Ok(None), 1),
        ("transfer", Err("transfer"), 2),
        ("empty", Err("missing removal descriptors"), 2),
        ("bind", Err("bind"), 3),
        ("granted", Ok(Some(7)), 3),
    ] {
        let phase = Cell::new(0);
        let metadata = match stop {
            "missing" => Err((true, "absent".into())),
            "metadata" => Err((false, "denied".into())),
            _ => Ok(()),
        };
        let out = policy::removal_scope(
            policy::removal_policy(metadata),
            || {
                assert_eq!(phase.replace(1), 0);
                if stop == "open" {
                    return Err("open".into());
                }
                Ok((42, stop != "refused"))
            },
            |session| {
                assert_eq!((session, phase.replace(2)), (42, 1));
                if stop == "transfer" {
                    return Err("transfer".into());
                }
                Ok((session, if stop == "empty" { vec![] } else { vec![7] }))
            },
            |session, fds| {
                assert_eq!((session, phase.replace(3)), (42, 2));
                assert_eq!(fds, [7]);
                if stop == "bind" {
                    return Err("bind".into());
                }
                Ok(fds[0])
            },
        );
        assert_eq!((out, phase.get()), (expected.map_err(str::to_string), last));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn remote_cleanup_stops_at_each_failed_check_and_retains_attempt_status() {
    use policy::{RemoteCheck, RemoteSelection};
    use serde_json::json;
    let selection = RemoteSelection {
        remote: "origin",
        endpoint: "url",
        branch_ref: "refs/heads/feature/change",
        retained_ref: "refs/heads/dev",
        retained: COMMIT,
        head: COMMIT,
        retry_absent: false,
    };
    let order = [
        "remote",
        "saved",
        "ls-remote",
        "stable",
        "saved",
        "remote",
        "push",
        "ls-remote",
        "saved",
        "remote",
        "stable",
    ];
    for stop in 0..order.len() {
        let mut report =
            json!({"remote_branch_removed":false,"remote_branch_removal":"not-attempted"});
        let mut calls = Vec::new();
        let result = selection.run(&mut report, |action| {
            let step = match action {
                RemoteCheck::Saved => "saved",
                RemoteCheck::Stable => "stable",
                RemoteCheck::Git(args) => args[0],
            };
            let index = calls.len();
            calls.push(step.to_owned());
            if index == stop {
                return Err(format!("stop {index}"));
            }
            Ok(match step {
                "remote" => b"url\n".to_vec(),
                "ls-remote" if index == 2 => {
                    format!("{COMMIT}\trefs/heads/feature/change\n{COMMIT}\trefs/heads/dev\n")
                        .into_bytes()
                }
                "ls-remote" => format!("{COMMIT}\trefs/heads/dev\n").into_bytes(),
                _ => vec![],
            })
        });
        assert_eq!(result.unwrap_err(), format!("stop {stop}"));
        assert_eq!(calls, order[..=stop]);
        assert_eq!(report["remote_branch_removed"], false);
        assert_eq!(
            report["remote_branch_removal"],
            if stop >= 6 {
                "attempted-unverified"
            } else {
                "not-attempted"
            }
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn remote_selection_requires_the_registered_distinct_target_and_usable_url() {
    assert_eq!(
        policy::remote_target(None).unwrap_err(),
        "missing workflow target"
    );
    let target = policy::remote_target(Some("dev")).unwrap();
    assert_eq!(target, "refs/heads/dev");
    for (branch, retained, feature, integration, url, allowed) in [
        ("topic", "refs/heads/dev", true, false, "repo", true),
        ("topic", "refs/heads/dev", false, true, "repo", true),
        ("topic", "refs/heads/dev", false, false, "repo", false),
        (
            "refs/heads/dev",
            "refs/heads/dev",
            true,
            true,
            "repo",
            false,
        ),
        ("topic", "wrong", true, false, "repo", false),
        ("topic", "refs/heads/dev", true, false, "", false),
        ("topic", "refs/heads/dev", true, false, "-option", false),
        ("topic", "refs/heads/dev", true, false, "repo\n", false),
    ] {
        assert_eq!(
            policy::remote_admission(
                branch,
                retained,
                &target,
                feature,
                integration,
                url,
                url.starts_with('-'),
                url.contains(['\0', '\r', '\n'])
            )
            .is_ok(),
            allowed
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn descriptor_requests_use_the_exact_offset_and_stop_on_a_short_batch_or_first_error() {
    use std::cell::RefCell;
    for (counts, expected_offsets, total) in [
        (vec![0], vec![0], 0),
        (vec![1], vec![0], 1),
        (vec![31], vec![0], 31),
        (vec![32, 0], vec![0, 32], 32),
        (vec![32, 32, 1], vec![0, 32, 64], 65),
    ] {
        let offsets = RefCell::new(vec![]);
        let all = policy::collect_rights(
            0usize,
            |step, offset| {
                offsets.borrow_mut().push(offset);
                Ok((step + 1, counts[step]))
            },
            |step, mut prior| {
                let count = counts[*step - 1];
                assert_ne!(count, 0);
                prior.extend(prior.len()..prior.len() + count);
                Ok(prior)
            },
        );
        assert_eq!(all.unwrap(), (0..total).collect::<Vec<_>>());
        assert_eq!(offsets.into_inner(), expected_offsets);
    }
    for (reply, transfer, error) in [
        (Err("request".to_owned()), None, "request"),
        (Ok(33), None, "invalid removal descriptor count"),
        (Ok(2), Some(Err("recvmsg".to_owned())), "recvmsg"),
        (Ok(2), Some(Ok(1)), "incomplete removal descriptor transfer"),
        (Ok(1), Some(Ok(2)), "incomplete removal descriptor transfer"),
    ] {
        let all = policy::collect_rights(
            (),
            |(), offset| {
                assert_eq!(offset, 0);
                reply.clone().map(|n| ((), n))
            },
            |_, _prior| {
                let delivered = transfer.clone().expect("invalid receive")?;
                Ok(vec![0u8; delivered])
            },
        );
        assert_eq!(all.unwrap_err(), error);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn descriptor_marker_precedes_drain_and_each_right_is_secured_before_advancing() {
    use std::cell::Cell;
    struct Rights<'a>(&'a Cell<usize>);
    impl policy::Rights<usize> for Rights<'_> {
        fn next_right(&mut self) -> Option<usize> {
            let i = self.0.get();
            self.0.set(i + 1);
            (i < 3).then_some(i)
        }
    }
    for (bytes, marker, truncated) in [(0, 1, false), (2, 1, false), (1, 0, false), (1, 1, true)] {
        let cursor = Cell::new(0);
        let result =
            policy::receive_rights(bytes, marker, truncated, vec![], Rights(&cursor), |_| {
                panic!("invalid transfer")
            });
        assert_eq!(result.unwrap_err(), "invalid removal descriptor transfer");
        assert_eq!(cursor.get(), 0);
    }
    for fail in [false, true] {
        let cursor = Cell::new(0);
        let secured = Cell::new(0);
        let result = policy::receive_rights(1, 1, false, vec![9], Rights(&cursor), |fd| {
            assert_eq!(cursor.get(), *fd + 1);
            assert_eq!(secured.replace(*fd + 1), *fd);
            if fail && *fd == 1 {
                Err("fcntl".into())
            } else {
                Ok(())
            }
        });
        if fail {
            assert_eq!(result.unwrap_err(), "fcntl");
            assert_eq!(cursor.get(), 2);
        } else {
            assert_eq!(result.unwrap(), [9, 0, 1, 2]);
            assert_eq!(secured.get(), 3);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
struct Feed<E, A> {
    events: std::vec::IntoIter<E>,
    effects: Vec<(usize, A)>,
}

#[cfg(not(verus_keep_ghost))]
impl<E, A> policy::WaitSource<E, A> for Feed<E, A> {
    fn receive_event(&mut self) -> E {
        self.events.next().expect("read past terminal event")
    }
    fn apply_event(&mut self, action: A) {
        self.effects.push((self.events.len(), action));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_receipts_bind_original_bytes_and_reject_the_first_invalid_input() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let path = ".chrono-harness/state/source";
    let receipt = ".chrono-harness/state/receipt";
    let bytes = b"a\0b\xff";
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    fs::write(root.join(path), bytes).unwrap();
    let input = policy::retained_input(root, path, bytes, "bytes");
    assert_eq!(
        input,
        json!({
            "schema":"chrono-worktree-retained-input/v1","source_root":root,"path":path,
            "format":"bytes","byte_length":4,"sha256":hex::encode(Sha256::digest(bytes))
        })
    );
    assert_eq!(policy::state_bytes(root, path).unwrap(), bytes);
    assert_eq!(policy::retained_bytes(root, &input).unwrap(), bytes);
    let nested = serde_json::to_vec(&json!({"terminal_input":input})).unwrap();
    fs::write(root.join(receipt), &nested).unwrap();
    let reference = policy::retained_input(root, receipt, &nested, "receipt");
    let report = json!({"prior_report":{"input":reference},"drain":[{"input":reference}]});
    policy::verify_inputs(root, &report).unwrap();
    let mismatch = "original lifecycle receipt changed: retained input mismatch";
    for changed in [&b"a\0c\xff"[..], &b"a"[..]] {
        fs::write(root.join(path), changed).unwrap();
        assert_eq!(policy::verify_inputs(root, &report).unwrap_err(), mismatch);
        assert_eq!(fs::read(root.join(path)).unwrap(), changed);
    }
    fs::remove_file(root.join(path)).unwrap();
    let missing = fs::read(root.join(path)).unwrap_err().to_string();
    assert_eq!(policy::verify_inputs(root, &report).unwrap_err(), missing);
    for key in ["schema", "source_root", "format"] {
        let mut bad = input.clone();
        bad[key] = json!("foreign");
        assert_eq!(
            policy::retained_bytes(root, &bad).unwrap_err(),
            "invalid retained lifecycle input binding"
        );
    }
    let mut extra = input.clone();
    extra["unexpected"] = json!(true);
    assert!(
        policy::retained_bytes(root, &extra)
            .unwrap_err()
            .starts_with("invalid retained lifecycle input:")
    );
    let malformed = json!({"terminal_input":extra,"migration_inputs":[{"input":false}],"drain":[{"input":false}]});
    assert!(
        policy::verify_inputs(root, &malformed)
            .unwrap_err()
            .starts_with("invalid retained lifecycle input at /terminal_input:")
    );
    symlink(root.join(receipt), root.join(path)).unwrap();
    assert!(
        policy::state_bytes(root, path)
            .unwrap_err()
            .starts_with("symlink path is not allowed:")
    );
    assert_eq!(fs::read(root.join(receipt)).unwrap(), nested);
}

#[cfg(not(verus_keep_ghost))]
fn nested_retained_rows(field: &str, invalid: &str) {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    let path = ".chrono-harness/state/nested";
    let leaf = ".chrono-harness/state/leaf";
    let verify = |rows| {
        let bytes = serde_json::to_vec(&json!({(field):rows})).unwrap();
        fs::write(root.join(path), &bytes).unwrap();
        let input = policy::retained_input(root, path, &bytes, "receipt");
        let result = policy::verify_inputs(root, &json!({"prior_report":{"input":input}}));
        assert_eq!(fs::read(root.join(path)).unwrap(), bytes);
        result
    };
    // A committed migration blob or a preserved drain row need not carry a copy.
    let unreferenced = json!({"path":"unreferenced"});
    let input = policy::retained_input(root, leaf, b"{ }", "receipt");
    let rows = json!([unreferenced, {"input":input}]);
    fs::write(root.join(leaf), b"{ }").unwrap();
    verify(rows.clone()).unwrap();
    fs::write(root.join(leaf), b"{}\n").unwrap();
    assert_eq!(
        verify(rows).unwrap_err(),
        "original lifecycle receipt changed: retained input mismatch"
    );
    assert_eq!(fs::read(root.join(leaf)).unwrap(), b"{}\n");
    let malformed = json!([unreferenced, {"input":false}]);
    assert!(verify(malformed).unwrap_err().starts_with(invalid));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn nested_migration_reads_its_own_retained_input() {
    nested_retained_rows("migration_inputs", "invalid retained migration input:");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn nested_drain_reads_its_own_retained_input() {
    nested_retained_rows("drain", "invalid retained drain input:");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_rows_preserve_the_first_decode_error_before_inline_drain() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let mut report = json!({
        "migration_inputs":[{"input":false}],
        "drain":[{"report":{}},{"input":false}]
    });
    let error = |value: &serde_json::Value| policy::verify_inputs(tmp.path(), value).unwrap_err();
    assert!(error(&report).starts_with("invalid retained migration input:"));
    report["migration_inputs"] = json!([]);
    assert!(error(&report).starts_with("invalid retained drain input:"));
    report["drain"][1] = json!({});
    assert_eq!(
        error(&report),
        "inline lifecycle drain reports are not the current contract"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_identity_distinguishes_each_field_and_rechecks_duplicate_bindings() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    let path = ".chrono-harness/state/row";
    let bytes = br#"{"drain":[{"report":{}}]}"#;
    fs::write(root.join(path), bytes).unwrap();
    let valid = policy::retained_input(root, path, bytes, "bytes");
    // The worklist pops the last input first. Its valid bytes must not vouch for another row.
    let verify = |other| {
        policy::verify_inputs(
            root,
            &json!({"terminal_input":other,"prior_report":{"input":valid}}),
        )
    };
    verify(valid.clone()).unwrap();
    let missing = ".chrono-harness/state/absent";
    let mismatch = "original lifecycle receipt changed: retained input mismatch";
    let binding = "invalid retained lifecycle input binding";
    for (field, value, error) in [
        ("sha256", json!("wrong"), mismatch),
        ("byte_length", json!(bytes.len() + 1), mismatch),
        ("source_root", json!("foreign"), binding),
        ("schema", json!("foreign"), binding),
        (
            "format",
            json!("receipt"),
            "inline lifecycle drain reports are not the current contract",
        ),
    ] {
        let mut other = valid.clone();
        other[field] = value;
        assert_eq!(verify(other).unwrap_err(), error, "{field}");
    }
    let mut other = valid.clone();
    other["path"] = json!(missing);
    assert_eq!(
        verify(other).unwrap_err(),
        fs::read(root.join(missing)).unwrap_err().to_string()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn observed_results_preserve_absence_digest_and_failed_rebind_identity() {
    use policy::{ExpectedResult, observe_rebind_result, observe_result};
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    let intent = ".chrono-harness/state/intent";
    let result = ".chrono-harness/state/result";
    let descriptor = json!({
        "source_root":root,"source_commit":"commit","config_path":"config","config_sha256":"hash",
        "registry_digest":"registry","report_path":result,"lock_reason":"lock","destination":"destination",
        "branch_ref":"branch","head":"head","index_tree":"tree"
    });
    let bytes = serde_json::to_vec(&descriptor).unwrap();
    fs::write(root.join(intent), &bytes).unwrap();
    let absent = ExpectedResult::Absent {};
    let mut report = json!({});
    let initial = observe_result(
        root,
        intent,
        bytes.clone(),
        descriptor.clone(),
        result,
        &absent,
        &mut report,
    )
    .unwrap();
    assert_eq!(
        report,
        json!({"original_outcome":"unknown","prior_result":{"path":result,"presence":"absent"}})
    );
    initial.stable().unwrap();
    fs::write(root.join(result), []).unwrap();
    assert_eq!(
        initial.stable().unwrap_err(),
        "interrupted-operation evidence changed during recovery"
    );
    let mut prior = descriptor.clone();
    prior["schema"] = json!("chrono-worktree-report/v1");
    prior["operation"] = json!("rebind");
    prior["status"] = json!("failed");
    let raw = serde_json::to_vec(&prior).unwrap();
    fs::write(root.join(result), &raw).unwrap();
    assert!(initial.stable().is_err());
    for bad in [
        absent,
        ExpectedResult::Present {
            sha256: "wrong".into(),
        },
    ] {
        let mut untouched = json!({});
        assert_eq!(
            observe_rebind_result(
                root,
                intent,
                bytes.clone(),
                descriptor.clone(),
                result,
                &bad,
                &mut untouched
            )
            .err()
            .unwrap(),
            "original result presence or digest mismatch"
        );
        assert_eq!(untouched, json!({}));
    }
    let expected = ExpectedResult::Present {
        sha256: hex::encode(Sha256::digest(&raw)),
    };
    let mut ordinary = json!({});
    assert_eq!(
        observe_result(
            root,
            intent,
            bytes.clone(),
            descriptor.clone(),
            result,
            &expected,
            &mut ordinary
        )
        .err()
        .unwrap(),
        "original result declares a terminal outcome; use its ordinary maintenance contract"
    );
    assert_eq!(ordinary["prior_result"]["input_bytes"], json!(raw));
    assert!(ordinary.get("original_outcome").is_none());
    for key in descriptor.as_object().unwrap().keys() {
        let mut wrong = descriptor.clone();
        wrong[key.as_str()] = json!("changed");
        let mut rejected = json!({});
        assert_eq!(
            observe_rebind_result(
                root,
                intent,
                bytes.clone(),
                wrong,
                result,
                &expected,
                &mut rejected
            )
            .err()
            .unwrap(),
            "original failed rebind differs from retained intent"
        );
        assert!(rejected.get("original_outcome").is_none());
    }
    let evidence = observe_rebind_result(
        root,
        intent,
        bytes.clone(),
        descriptor,
        result,
        &expected,
        &mut report,
    )
    .unwrap();
    assert_eq!(report["original_outcome"], "failed");
    evidence.stable().unwrap();
    let mut changed = serde_json::from_slice::<serde_json::Value>(&bytes).unwrap();
    changed["source_commit"] = json!("Commit");
    let changed = serde_json::to_vec(&changed).unwrap();
    assert_eq!(changed.len(), bytes.len());
    fs::write(root.join(intent), &changed).unwrap();
    assert_eq!(
        evidence.stable().unwrap_err(),
        "interrupted-operation evidence changed during recovery"
    );
    assert_eq!(fs::read(root.join(result)).unwrap(), raw);
    assert_eq!(fs::read(root.join(intent)).unwrap(), changed);
    fs::write(root.join(intent), &bytes).unwrap();
    evidence.stable().unwrap();
    fs::write(root.join(result), b"changed").unwrap();
    assert_eq!(
        evidence.stable().unwrap_err(),
        "interrupted-operation evidence changed during recovery"
    );
    assert_eq!(fs::read(root.join(intent)).unwrap(), bytes);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn nested_receipts_use_the_enrollment_role_once_per_identity() {
    use serde_json::json;
    let Some(root) = retention_child("nested_receipts_use_the_enrollment_role_once_per_identity")
    else {
        return;
    };
    let dir = ".chrono-harness/state/";
    fs::create_dir_all(root.join(dir)).unwrap();
    let namespace = policy::Lease::acquire(&root.join("namespace"), None, true, false, None)
        .unwrap()
        .unwrap();
    let store = policy::LifecycleOriginals {
        root: &root,
        directory: dir,
        scope: &root,
        namespace: &namespace,
        gate: None,
    };
    let leaf = ".chrono-harness/state/leaf";
    let outer = ".chrono-harness/state/outer";
    fs::write(root.join(leaf), b"data").unwrap();
    let inner = policy::retained_input(&root, leaf, b"data", "bytes");
    let row = json!({"input":inner});
    let bytes = serde_json::to_vec(&json!({"migration_inputs":[row],"drain":[row]})).unwrap();
    fs::write(root.join(outer), &bytes).unwrap();
    let input = policy::retained_input(&root, outer, &bytes, "receipt");
    let report = json!({"prior_report":{"input":input}});
    let role = format!(
        "worktree-enrollment:{}",
        hex::encode(Sha256::digest(root.as_os_str().as_encoded_bytes()))
    );
    let read = |path: &str| json!({"operation":"publication","action":{"kind":"read","path":path,"consumer":role}});
    let release = |token: u64| json!({"operation":"publication","action":{"kind":"release-read","token":token}});
    let ok = json!({"Ok":null});
    let exchanges = [
        (json!({"operation":"explicit-read-scopes"}), ok.clone()),
        (read(outer), json!({"Ok":1})),
        (release(1), ok.clone()),
        (read(leaf), json!({"Ok":2})),
        (release(2), ok.clone()),
        (read(outer), json!({"Ok":3})),
        (release(3), ok),
        (read(leaf), json!({"Err":"nested reader refused"})),
    ];
    fs::write(
        root.join("exchanges.json"),
        serde_json::to_vec(&exchanges).unwrap(),
    )
    .unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    let _owner = policy::RetentionInventory::adopted(&root).unwrap().unwrap();
    store.verify_inputs(&report).unwrap();
    assert_eq!(
        store.verify_inputs(&report).unwrap_err(),
        "nested reader refused"
    );
}

#[cfg(not(verus_keep_ghost))]
fn retention_child(child: &str) -> Option<std::path::PathBuf> {
    use std::{
        env,
        io::{Read, Seek, Write},
        path::Path,
        process::{Command, Stdio},
    };
    let trace = |stage: &str| {
        let _ = std::io::stderr().write_all(format!("retention test {child} {stage}\n").as_bytes());
    };
    let Some(home) = env::var_os("CHRONO_RETENTION_TEST_HOME") else {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().canonicalize().unwrap();
        let bin = home.join("bin");
        fs::create_dir(&bin).unwrap();
        symlink(
            env!("CARGO_BIN_EXE_mock-worktree-child"),
            bin.join("chrono-harness"),
        )
        .unwrap();
        // Join the selected test independently of pipe writers held across concurrent forks.
        let mut stdout = tempfile::tempfile().unwrap();
        // A timed-out test never returns to read a private stderr file. Keep the
        // last exchange visible in the native operation's existing error stream.
        trace("starting");
        let status = Command::new(env::current_exe().unwrap())
            .args(["--exact", child, "--nocapture"])
            .env_clear()
            .env("PATH", &bin)
            .env("HOME", &home)
            .env("CHRONO_RETENTION_TEST_HOME", &home)
            .stdin(Stdio::null())
            .stdout(stdout.try_clone().unwrap())
            .stderr(Stdio::inherit())
            .status()
            .unwrap();
        trace(&format!("exited {status}"));
        stdout.rewind().unwrap();
        let mut bytes = Vec::new();
        stdout.read_to_end(&mut bytes).unwrap();
        let output = String::from_utf8_lossy(&bytes);
        assert!(
            status.success() && output.contains("1 passed;"),
            "{child} {status}\n{output}"
        );
        assert_eq!(
            fs::read(home.join("exchanges-complete")).unwrap(),
            b"joined"
        );
        return None;
    };
    trace(&format!("entered pid={}", std::process::id()));
    let root = Path::new(&home);
    assert_eq!(Path::new(&env::var_os("PATH").unwrap()), root.join("bin"));
    assert_eq!(
        fs::read_link(root.join("bin/chrono-harness")).unwrap(),
        Path::new(env!("CARGO_BIN_EXE_mock-worktree-child"))
    );
    Some(root.to_owned())
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retention_closes_the_request_socket_before_waiting_on_early_response_eof() {
    use serde_json::json;
    let Some(root) =
        retention_child("retention_closes_the_request_socket_before_waiting_on_early_response_eof")
    else {
        return;
    };
    let request = json!({"operation":"maintenance"});
    fs::write(
        root.join("exchanges.json"),
        serde_json::to_vec(&[(&request, "end-responses")]).unwrap(),
    )
    .unwrap();
    let mut session = policy::RetentionSession::open(&root).unwrap();
    let error = session
        .observe_maintenance(request.clone(), |_| panic!("unexpected frame"))
        .unwrap_err();
    assert_eq!(
        error,
        "retained-artifacts-v1 ended without a response: exit status: 0"
    );
    assert_eq!(
        session.observe_maintenance(request, |_| panic!("frame after EOF")),
        Err("retention session closed".to_owned())
    );
    assert_eq!(
        fs::read(root.join("exchanges-complete")).unwrap(),
        b"joined"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_session_preserves_frames_and_checks_transferred_files() {
    use serde_json::{Value, json};
    use std::io::Read;
    let Some(root) =
        retention_child("retained_session_preserves_frames_and_checks_transferred_files")
    else {
        return;
    };
    let request = json!({"operation":"maintenance"});
    let query = json!({"operation":"scoped-descriptors","offset":0});
    let rights =
        |count, marker| json!({"response":{"Ok":count},"marker":marker,"rights":["b","a"]});
    let exchanges = vec![
        (
            request.clone(),
            json!({"frames":[{"observation":1},{"observation":2},{"Err":"first"}]}),
        ),
        (
            request.clone(),
            json!({"frames":[{"observation":3},{"Ok":{"total":3}}]}),
        ),
        (request.clone(), json!({"frames":[{"invalid":4}]})),
        (query.clone(), json!({"Ok":33})),
        (query.clone(), rights(2, 0)),
        (query.clone(), rights(1, 1)),
        (query.clone(), rights(2, 1)),
    ];
    fs::write(root.join("a"), b"first").unwrap();
    fs::write(root.join("b"), b"second").unwrap();
    fs::write(
        root.join("exchanges.json"),
        serde_json::to_vec(&exchanges).unwrap(),
    )
    .unwrap();
    let mut session = policy::RetentionSession::open(&root).unwrap();
    let mut seen = Vec::new();
    assert_eq!(
        session
            .observe_maintenance(request.clone(), |row| seen.push(row))
            .unwrap_err(),
        "first"
    );
    assert_eq!(seen, [json!(1), json!(2)]);
    assert_eq!(
        session
            .observe_maintenance(request.clone(), |row| seen.push(row))
            .unwrap(),
        json!({"total":3})
    );
    assert!(
        session
            .observe_maintenance(request, |_| panic!("invalid observation"))
            .is_err()
    );
    assert_eq!(seen, [json!(1), json!(2), json!(3)]);
    for expected in [
        "invalid removal descriptor count",
        "invalid removal descriptor transfer",
        "incomplete removal descriptor transfer",
    ] {
        assert_eq!(session.descriptors().unwrap_err(), expected);
    }
    let fds = session.descriptors().unwrap();
    drop(session);
    assert_eq!(
        fs::read(root.join("exchanges-complete")).unwrap(),
        b"joined"
    );
    assert_eq!(fds.len(), 2);
    for (fd, expected) in fds.into_iter().zip(["second", "first"]) {
        assert!(
            rustix::io::fcntl_getfd(&fd)
                .unwrap()
                .contains(rustix::io::FdFlags::CLOEXEC)
        );
        let mut contents = String::new();
        fs::File::from(fd).read_to_string(&mut contents).unwrap();
        assert_eq!(contents, expected);
    }

    let path = "original";
    assert!(policy::RemovalGuard::one(&root, path).unwrap().is_none());
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    assert!(policy::RemovalGuard::one(&root, "../escape").is_err());
    let open = json!({"operation":"open-removal","paths":[path]});
    let check = json!({"operation":"check-removal"});
    let removal = |script: Vec<(Value, Value)>| {
        fs::remove_file(root.join("exchanges-complete")).unwrap();
        fs::write(
            root.join("exchanges.json"),
            serde_json::to_vec(&script).unwrap(),
        )
        .unwrap();
        policy::RemovalGuard::one(&root, path)
    };
    assert!(
        removal(vec![(open.clone(), json!({"Ok":false}))])
            .unwrap()
            .is_none()
    );
    assert_eq!(
        removal(vec![
            (open.clone(), json!({"Ok":true})),
            (query.clone(), json!({"Ok":0}))
        ])
        .err()
        .unwrap(),
        "missing removal descriptors"
    );
    let guard = removal(vec![
        (open, json!({"Ok":true})),
        (query, rights(2, 1)),
        (check.clone(), json!({"Ok":null})),
        (check, json!({"Err":"guard lost"})),
    ])
    .unwrap()
    .unwrap();
    guard.stable().unwrap();
    assert_eq!(guard.stable().unwrap_err(), "guard lost");
    drop(guard);
    assert_eq!(fs::read(root.join("a")).unwrap(), b"first");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_members_require_the_right_directory_and_write_only_after_admission() {
    use serde_json::{Value, json};
    let Some(root) = retention_child(
        "retained_members_require_the_right_directory_and_write_only_after_admission",
    ) else {
        return;
    };
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    let directory = "bundle-λ";
    let dir = root.join(directory);
    let sibling = root.join("bundle-λ-more");
    fs::create_dir(&dir).unwrap();
    fs::create_dir(&sibling).unwrap();
    symlink(&sibling, dir.join("escape")).unwrap();
    let source = root.join("source");
    fs::write(&source, b"original").unwrap();
    let dest = dir.join("item");
    let target = root.join("report");
    fs::write(&target, b"before").unwrap();
    let ok = json!({"Ok":null});
    let publication = |action: Value| json!({"operation":"publication","action":action});
    let create = |path: &str| {
        publication(
            json!({"kind":"create-referenced","path":path,"producer":"p","reference":"r","outcome":null}),
        )
    };
    let close = |path: &str| publication(json!({"kind":"close","path":path}));
    let link =
        publication(json!({"kind":"hard-link","path":directory,"source":source,"name":"previous"}));
    let reserve =
        publication(json!({"kind":"reserve-write","path":directory,"name":"item","length":3}));
    let replace = publication(json!({"kind":"reserve-content","path":"report","length":3}));
    let accept = json!({"operation":"accepts","producer":"p","path":"stream"});
    let bytes = b"a\n\0";
    let stream = json!({"operation":"publish-stream","producer":"p","path":"stream",
        "sha256":hex::encode(Sha256::digest(bytes)),"length":3,"outcome":null});
    let exchanges = vec![
        (json!({"operation":"explicit-read-scopes"}), ok.clone()),
        (create(directory), ok.clone()),
        (link.clone(), json!({"Err":"link refused"})),
        (link, ok.clone()),
        (reserve.clone(), json!({"Err":"quota"})),
        (reserve.clone(), json!({"Ok":dest})),
        (reserve, json!({"Ok":dest})),
        (close(directory), ok.clone()),
        (create("report"), ok.clone()),
        (replace.clone(), json!({"Err":"deny replace"})),
        (replace, json!({"Ok":target})),
        (close("report"), ok),
        (accept.clone(), json!({"Ok":false})),
        (accept.clone(), json!({"Ok":true})),
        (stream.clone(), json!({"receive":2})),
        (accept, json!({"Ok":true})),
        (stream, json!({"content":bytes,"result":{"Ok":true}})),
    ];
    fs::write(
        root.join("exchanges.json"),
        serde_json::to_vec(&exchanges).unwrap(),
    )
    .unwrap();
    let owner = policy::RetentionInventory::adopted(&root).unwrap().unwrap();
    let bundle = owner
        .create_referenced("p", directory, "r", Value::Null)
        .unwrap();
    for other in [&dir, &sibling.join("item"), &dir.join("escape/item")] {
        assert_eq!(
            bundle.reserve_file(other, 3).unwrap_err(),
            "member outside publication"
        );
        assert_eq!(
            bundle.hard_link_file(&source, other).unwrap_err(),
            "member outside publication"
        );
    }
    let previous = dir.join("previous");
    assert_eq!(
        bundle.hard_link_file(&source, &previous).unwrap_err(),
        "link refused"
    );
    bundle.hard_link_file(&source, &previous).unwrap();
    assert_eq!(bundle.write_file(&dest, bytes).unwrap_err(), "quota");
    assert!(!dest.exists());
    bundle.write_file(&dest, bytes).unwrap();
    assert!(bundle.write_file(&dest, b"new").is_err());
    assert_eq!(fs::read(&dest).unwrap(), bytes);
    drop(bundle);
    let report = owner
        .create_referenced("p", "report", "r", Value::Null)
        .unwrap();
    assert_eq!(
        report.replace_file(&dest, bytes).unwrap_err(),
        "replacement outside publication"
    );
    assert_eq!(
        report.replace_file(&target, bytes).unwrap_err(),
        "deny replace"
    );
    assert_eq!(fs::read(&target).unwrap(), b"before");
    report.replace_file(&target, bytes).unwrap();
    assert_eq!(fs::read(&target).unwrap(), bytes);
    drop(report);
    let publish = || policy::publish_owned_original(&root, "p", "stream", bytes, Value::Null);
    assert!(!publish().unwrap());
    assert!(
        publish()
            .unwrap_err()
            .contains("did not accept the content stream")
    );
    assert!(publish().unwrap());
    assert_eq!(fs::read(&source).unwrap(), b"original");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retention_session_binds_publication_and_stops_before_unacknowledged_handoffs() {
    use serde_json::{Value, json};
    let Some(home) = retention_child(
        "retention_session_binds_publication_and_stops_before_unacknowledged_handoffs",
    ) else {
        return;
    };
    let root = home.as_path();
    let producer = "lifecycle-original";
    let path = ".chrono-harness/state/report";
    let role = "recovery:report";
    let used = ".chrono-harness/state/used";
    let cache = ".chrono-harness/state/cache";
    let input = ".chrono-harness/state/input";
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    let usage = serde_json::to_vec(
        &json!({"schema":"chrono-worktree-managed-use-result/v1","report_path":path}),
    )
    .unwrap();
    let release =
        serde_json::to_vec(&json!({"schema":"chrono-main-cache-release/v1","report_path":path}))
            .unwrap();
    fs::write(root.join(used), &usage).unwrap();
    fs::write(root.join(cache), &release).unwrap();
    fs::write(root.join(input), b"abc").unwrap();
    let report = json!({"report_path":path,
        "managed_use_receipt":{"path":used,"sha256":hex::encode(Sha256::digest(&usage))},
        "main_cache_release":{"path":cache,"sha256":hex::encode(Sha256::digest(&release))}
    });
    policy::bind_report_inputs(root, &report).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    let ok = json!({"Ok":null});
    let fact = |f: Value| json!({"operation":"inventory","fact":f});
    let publish = |action: Value| json!({"operation":"publication","action":action});
    let create = publish(
        json!({"kind":"create-referenced","path":path,"producer":producer,
        "reference":role,"outcome":{"status":"pending"}}),
    );
    let accept = json!({"operation":"accepts","producer":producer,"path":path});
    let read = |p: &str| publish(json!({"kind":"read","path":p,"consumer":null}));
    let release_read = |n: u64| publish(json!({"kind":"release-read","token":n}));
    let forward = json!({"operation":"dependencies","path":path,"originals":[cache,used]});
    let reverse = |p: &str| json!({"operation":"dependencies","path":p,"originals":[path]});
    let exchanges = vec![
        (json!({"operation":"explicit-read-scopes"}), ok.clone()),
        (
            fact(json!({"action":"references","role":role,"paths":[used,cache]})),
            ok.clone(),
        ),
        (
            fact(json!({"action":"references","role":role,"paths":[used],"prune":true})),
            json!({"Err":"cannot prune"}),
        ),
        (
            fact(json!({"action":"published","path":input,"sha256":"digest","length":3})),
            json!({"Ok":false}),
        ),
        (
            fact(json!({"action":"status","producer":producer,"path":path})),
            json!({"Ok":{"status":"saved"}}),
        ),
        (accept.clone(), json!({"Ok":true})),
        (accept.clone(), json!({"Ok":false})),
        (accept, json!({"Ok":"not a boolean"})),
        (
            publish(json!({"kind":"retain-diagnostic","path":path})),
            ok.clone(),
        ),
        (create.clone(), json!({"Err":"creation denied"})),
        (create.clone(), ok.clone()),
        (
            publish(json!({"kind":"scope","path":path,"inputs":false})),
            json!({"Ok":4}),
        ),
        (publish(json!({"kind":"end-scope","token":4})), ok.clone()),
        (
            publish(json!({"kind":"scope","path":path,"inputs":true})),
            json!({"Ok":5}),
        ),
        (publish(json!({"kind":"end-scope","token":5})), ok.clone()),
        (
            publish(json!({"kind":"check-length","path":path,"length":17})),
            json!({"Err":"limit"}),
        ),
        (
            publish(json!({"kind":"protect-consumer","path":path,"consumer":role})),
            json!({"Ok":{"reader":6}}),
        ),
        (
            publish(json!({"kind":"complete","path":path,"outcome":{"status":"failed"}})),
            json!({"Err":"complete failed"}),
        ),
        (create, ok.clone()),
        (publish(json!({"kind":"close","path":path})), ok.clone()),
        (
            publish(json!({"kind":"reference-held","slot":"current","path":path,"inputs":[input]})),
            json!({"Ok":7}),
        ),
        (release_read(7), ok.clone()),
        (
            publish(json!({"kind":"read","path":input,"consumer":role})),
            json!({"Err":"reader refused"}),
        ),
        (
            publish(json!({"kind":"read","path":input,"consumer":role})),
            json!({"Ok":8}),
        ),
        (release_read(8), ok.clone()),
        (forward.clone(), json!({"Err":"forward denied"})),
        (forward.clone(), ok.clone()),
        (read(used), json!({"Ok":9})),
        (release_read(9), ok.clone()),
        (forward.clone(), ok.clone()),
        (read(used), ok.clone()),
        (reverse(used), json!({"Err":"reverse denied"})),
        (forward, ok.clone()),
        (read(used), ok.clone()),
        (reverse(used), ok.clone()),
        (read(cache), ok.clone()),
        (reverse(cache), ok),
    ];
    fs::write(
        root.join("exchanges.json"),
        serde_json::to_vec(&exchanges).unwrap(),
    )
    .unwrap();
    let owner = policy::RetentionInventory::adopted(root).unwrap().unwrap();
    owner
        .reference_paths(role, &[used.into(), cache.into()])
        .unwrap();
    assert_eq!(
        owner
            .prune_reference_paths(role, &[used.into()])
            .unwrap_err(),
        "cannot prune"
    );
    assert!(!owner.published_original(input, "digest", 3).unwrap());
    assert_eq!(
        owner.producer_status(producer, path).unwrap(),
        json!({"status":"saved"})
    );
    assert!(owner.accepts(producer, path).unwrap());
    assert!(!owner.accepts(producer, path).unwrap());
    assert!(owner.accepts(producer, path).is_err());
    owner.retain_diagnostic_path(path).unwrap();
    let begin = || owner.create_referenced(producer, path, role, json!({"status":"pending"}));
    assert_eq!(begin().err().unwrap(), "creation denied");
    let publication = begin().unwrap();
    drop(
        policy::published_output_scope(&publication)
            .unwrap()
            .unwrap(),
    );
    drop(
        policy::publication_read_scope(&publication)
            .unwrap()
            .unwrap(),
    );
    assert_eq!(publication.check_length(17).unwrap_err(), "limit");
    assert_eq!(
        publication.protect_consumer(role).unwrap(),
        json!({"reader":6})
    );
    assert_eq!(
        publication
            .complete(json!({"status":"failed"}))
            .unwrap_err(),
        "complete failed"
    );
    drop(begin().unwrap());
    drop(
        policy::reference_report(root, "current", path, &[input.into()])
            .unwrap()
            .unwrap(),
    );
    assert_eq!(
        policy::state_bytes_for_consumer(root, input, Some(role)).unwrap_err(),
        "reader refused"
    );
    assert_eq!(
        policy::state_bytes_for_consumer(root, input, Some(role)).unwrap(),
        b"abc"
    );
    assert_eq!(
        policy::bind_report_inputs(root, &report).unwrap_err(),
        "forward denied"
    );
    let mut bad = report.clone();
    bad["managed_use_receipt"]["sha256"] = json!("changed");
    assert_eq!(
        policy::bind_report_inputs(root, &bad).unwrap_err(),
        "pending report handoff original changed"
    );
    assert_eq!(
        policy::bind_report_inputs(root, &report).unwrap_err(),
        "reverse denied"
    );
    policy::bind_report_inputs(root, &report).unwrap();
    eprintln!(
        "retention publication {} bound final inputs",
        std::process::id()
    );
    drop(owner);
    eprintln!("retention publication {} dropped owner", std::process::id());
    assert_eq!(fs::read(root.join(used)).unwrap(), usage);
    assert_eq!(fs::read(root.join(cache)).unwrap(), release);
}

#[cfg(not(verus_keep_ghost))]
fn run_lease_test_in_child(name: &str) -> bool {
    use std::{env, process::Command};
    // Isolate last-close assertions from concurrent forks by unrelated tests.
    if env::var("CHRONO_LEASE_TEST").as_deref() == Ok(name) {
        return false;
    }
    let out = Command::new(env::current_exe().unwrap())
        .args(["--exact", name, "--nocapture"])
        .env("CHRONO_LEASE_TEST", name)
        .output()
        .unwrap();
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).contains("1 passed;"),
        "{}\n{}\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    true
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_leases_bind_raw_paths_and_release_the_coordinator_on_error() {
    if run_lease_test_in_child(
        "checkout_leases_bind_raw_paths_and_release_the_coordinator_on_error",
    ) {
        return;
    }
    use policy::{AllocationPolicy, Lease};
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};

    let allocation: AllocationPolicy = serde_json::from_value(serde_json::json!({
        "namespace": "lane", "kinds": ["math"], "pins": [],
        "stale_config_key": "worktreeStaleHead", "reuse_after_seconds": 4,
        "maximum_age_seconds": 6, "minimum_available_percent": 0,
        "maintenance_lock": "host/lock", "initialization_locks": "host/init"
    }))
    .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let common = tmp.path();
    let target = common.join(OsStr::from_bytes(b"checkout-\xff"));
    let other = common.join(OsStr::from_bytes(b"checkout-\xfe"));
    let coordinator = common.join("host/lock");
    let init = common.join("host/init");
    let digest = hex::encode(Sha256::digest(target.as_os_str().as_bytes()));
    let lock = init.join(format!("{digest}.lock"));
    let acquire = |wait| allocation.checkout_leases(common, &target, wait);

    fs::create_dir(common.join("host")).unwrap();
    let busy = Lease::acquire(&coordinator, None, true, true, None)
        .unwrap()
        .unwrap();
    assert_eq!(acquire(false).err().unwrap(), "host maintenance is busy");
    assert!(!init.exists());
    drop(busy);
    let (first, second) = acquire(true).unwrap();
    assert_eq!(
        fs::metadata(&init).unwrap().permissions().mode() & 0o777,
        0o700
    );
    assert_eq!(
        fs::metadata(&lock).unwrap().permissions().mode() & 0o777,
        0o600
    );
    for path in [&coordinator, &lock] {
        assert!(
            Lease::acquire(path, None, false, false, None)
                .unwrap()
                .is_none()
        );
    }
    drop(first);
    assert_eq!(
        acquire(false).err().unwrap(),
        "checkout initialization is busy"
    );
    let independent = allocation.checkout_leases(common, &other, false).unwrap();
    second.stable().unwrap();
    drop(independent);
    drop(second);
    drop(acquire(false).unwrap());

    let saved = common.join("saved");
    fs::rename(&init, &saved).unwrap();
    symlink(&saved, &init).unwrap();
    assert_eq!(
        acquire(false).err().unwrap(),
        format!("symlink path is not allowed: {}", init.display())
    );
    fs::remove_file(&init).unwrap();
    fs::write(&init, b"preserve").unwrap();
    assert!(acquire(false).is_err());
    assert_eq!(fs::read(&init).unwrap(), b"preserve");
    assert!(
        Lease::acquire(&coordinator, None, false, true, None)
            .unwrap()
            .is_some()
    );
    fs::remove_file(&coordinator).unwrap();
    symlink(&init, &coordinator).unwrap();
    assert_eq!(
        acquire(true).err().unwrap(),
        format!("symlink path is not allowed: {}", coordinator.display())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn file_leases_keep_the_open_inode_and_never_expire_a_live_reader() {
    if run_lease_test_in_child("file_leases_keep_the_open_inode_and_never_expire_a_live_reader") {
        return;
    }
    use policy::Lease;
    use std::{os::unix::fs::MetadataExt, time::Duration};
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("owner");
    let acquire = |expected, create, exclusive, wait| {
        Lease::acquire(&file, expected, create, exclusive, wait)
    };
    assert!(
        acquire(None, false, false, None)
            .err()
            .unwrap()
            .starts_with("ownership lease unavailable; preserve work")
    );
    assert!(!file.exists());
    let reader = acquire(None, true, false, None).unwrap().unwrap();
    let metadata = fs::metadata(&file).unwrap();
    let id = format!("{}:{}", metadata.dev(), metadata.ino());
    assert_eq!(reader.id(), id);
    assert!(acquire(Some(&id), true, false, None).is_err());
    assert_eq!(
        acquire(Some("wrong"), false, false, None).err().unwrap(),
        "ownership lease identity changed; preserve work"
    );
    let peer = acquire(Some(&id), false, false, None).unwrap().unwrap();
    assert!(acquire(None, false, true, None).unwrap().is_none());
    assert_eq!(
        acquire(None, false, true, Some(Duration::from_millis(3)))
            .err()
            .unwrap(),
        format!(
            "ownership remains busy at {}; kernel ownership was not expired",
            file.display()
        )
    );
    drop(peer);
    assert!(acquire(None, false, true, None).unwrap().is_none());
    reader.stable().unwrap();
    let original = tmp.path().join("original");
    fs::rename(&file, &original).unwrap();
    fs::write(&file, b"replacement").unwrap();
    assert_eq!(reader.id(), id);
    assert_eq!(
        reader.stable().unwrap_err(),
        "held ownership lease identity changed"
    );
    assert!(acquire(Some(&id), false, true, None).is_err());
    assert_eq!(fs::read(&file).unwrap(), b"replacement");
    drop(reader);
    assert!(
        Lease::acquire(&original, Some(&id), false, true, None)
            .unwrap()
            .is_some()
    );
    let link = tmp.path().join("link");
    symlink(&original, &link).unwrap();
    assert!(Lease::acquire(&link, None, false, true, None).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn directory_leases_share_only_the_original_physical_directory() {
    if run_lease_test_in_child("directory_leases_share_only_the_original_physical_directory") {
        return;
    }
    use policy::DirectoryLease;
    use std::time::Duration;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("stage");
    let acquire = |exclusive, wait| DirectoryLease::acquire(&dir, exclusive, wait);
    fs::create_dir(&dir).unwrap();
    let held = DirectoryLease::shared(&dir).unwrap();
    let peer = acquire(false, None).unwrap().unwrap();
    assert!(acquire(true, None).unwrap().is_none());
    drop(peer);
    assert_eq!(
        acquire(true, Some(Duration::ZERO)).err().unwrap(),
        format!(
            "ownership remains busy at {}; kernel ownership was not expired",
            dir.display()
        )
    );
    held.stable().unwrap();
    let moved = tmp.path().join("moved");
    fs::rename(&dir, &moved).unwrap();
    fs::create_dir(&dir).unwrap();
    assert_eq!(
        held.stable().unwrap_err(),
        "held ownership lease identity changed"
    );
    assert!(acquire(true, None).unwrap().is_some());
    assert!(
        DirectoryLease::acquire(&moved, true, None)
            .unwrap()
            .is_none()
    );
    drop(held);
    assert!(
        DirectoryLease::acquire(&moved, true, None)
            .unwrap()
            .is_some()
    );
    fs::remove_dir(&dir).unwrap();
    symlink(&moved, &dir).unwrap();
    assert!(DirectoryLease::shared(&dir).is_err());
    assert!(
        acquire(false, None)
            .err()
            .unwrap()
            .starts_with("directory ownership ")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn lease_kernel_passes_nanoseconds_before_reacquiring_the_real_file() {
    if run_lease_test_in_child("lease_kernel_passes_nanoseconds_before_reacquiring_the_real_file") {
        return;
    }
    use policy::{KernelAttempts, WaitSource};
    use std::time::{Duration, Instant};
    let tmp = tempfile::NamedTempFile::new().unwrap();
    let held = tmp.as_file();
    held.try_lock().unwrap();
    let file = fs::File::open(tmp.path()).unwrap();
    let mut observed = vec![];
    let mut io = KernelAttempts {
        file: &file,
        exclusive: true,
        timed_from: Some(Instant::now()),
        sleep: |delay: Duration| {
            if observed.is_empty() {
                held.unlock().unwrap();
            }
            observed.push(delay);
        },
    };
    let stop = policy::wait_lease(&mut io, Some(30_000_000_000));
    assert_eq!(
        policy::finish_lease(stop, || Ok(7), || panic!()),
        Ok(Some(7))
    );
    assert!(matches!(
        held.try_lock(),
        Err(std::fs::TryLockError::WouldBlock)
    ));
    io.apply_event(1);
    io.apply_event(17);
    assert_eq!(
        observed,
        [
            Duration::from_millis(10),
            Duration::from_nanos(1),
            Duration::from_nanos(17)
        ]
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn lease_wait_sleeps_only_on_contention_and_keeps_the_first_stop() {
    use policy::LeaseEvent::*;
    let mut io = Feed {
        events: vec![
            Interrupted,
            Contended(0),
            Interrupted,
            Contended(10_000_001),
            Acquired,
            Failed("late".into()),
        ]
        .into_iter(),
        effects: vec![],
    };
    let stop = policy::wait_lease(&mut io, Some(10_000_002));
    assert_eq!(io.effects, [(4, 10_000_000), (2, 1)]);
    assert_eq!(io.events.len(), 1);
    assert_eq!(
        policy::finish_lease(stop, || Ok(8), || panic!("busy")),
        Ok(Some(8))
    );
    for (event, limit, expected) in [
        (Contended(0), None, Ok(None)),
        (Contended(0), Some(0), Err("timeout".to_owned())),
        (Contended(9), Some(9), Err("timeout".to_owned())),
        (Contended(10), Some(9), Err("timeout".to_owned())),
        (Failed("EIO".into()), Some(9), Err("EIO".to_owned())),
        (Acquired, Some(0), Err("changed".to_owned())),
    ] {
        let mut io = Feed {
            events: vec![Interrupted, event, Acquired].into_iter(),
            effects: vec![],
        };
        let end = policy::wait_lease(&mut io, limit);
        let actual =
            policy::finish_lease(end, || Err::<u8, _>("changed".into()), || "timeout".into());
        assert_eq!(actual, expected);
        assert!(io.effects.is_empty());
        assert_eq!(io.events.len(), 1);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn maintenance_emits_before_the_next_read_and_preserves_terminal_errors() {
    use policy::MaintenanceEvent::*;
    for result in [
        Ok(4),
        Err("EOF".to_owned()),
        Err("decode".to_owned()),
        Err("owner".to_owned()),
    ] {
        let mut io = Feed {
            events: vec![
                Observation(3),
                Observation(1),
                Complete(result.clone()),
                Observation(2),
            ]
            .into_iter(),
            effects: vec![],
        };
        let outcome = policy::session_request(&mut io, Ok, policy::observe_rows);
        assert_eq!(outcome, result);
        assert_eq!(io.effects, [(3, 3), (2, 1)]);
        assert_eq!(io.events.len(), 1);
    }
    let mut io = Feed::<policy::MaintenanceEvent<u8>, u8> {
        events: vec![Complete(Ok(8))].into_iter(),
        effects: vec![],
    };
    assert_eq!(
        policy::session_request(&mut io, |_| Err("write".into()), policy::observe_rows),
        Err("write".into())
    );
    assert_eq!(io.events.len(), 1);
    assert_eq!(policy::observe_rows(&mut io), Ok(8));
    assert!(io.effects.is_empty());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recovery_records_before_release_and_keeps_the_first_error() {
    use std::cell::Cell;
    for stop in [1, 2, 3, 4] {
        let last = Cell::new(0);
        let step = |state| {
            assert_eq!(last.replace(state), state - 1);
            if state == stop {
                Err(state)
            } else {
                Ok(state + 1)
            }
        };
        let result = policy::record_recovery(
            1,
            "original",
            |s, r| {
                assert_eq!(r, "original");
                step(s)
            },
            step,
            step,
        );
        assert_eq!(result, if stop == 4 { Ok(4) } else { Err(stop) });
        assert_eq!(last.get(), stop.min(3));
    }
    for (path, attached, owner, error) in [
        (
            false,
            true,
            None,
            "interrupted use intent binding changed; preserve record",
        ),
        (
            true,
            false,
            None,
            "interrupted use intent binding changed; preserve record",
        ),
        (true, true, None, "missing use ownership"),
        (
            true,
            true,
            Some((true, false)),
            "interrupted use intent binding changed; preserve record",
        ),
        (
            true,
            true,
            Some((false, true)),
            "interrupted use intent binding changed; preserve record",
        ),
    ] {
        assert_eq!(
            policy::interrupted_use_binding(path, attached, owner).unwrap_err(),
            error
        );
    }
    assert_eq!(
        policy::interrupted_use_binding(true, true, Some((true, true))),
        Ok(())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn interrupted_birth_requires_the_exact_enrollment_and_two_stable_observations() {
    use policy::AdoptedBirth::{Established, InterruptedNotEstablished};
    use std::cell::Cell;
    assert_eq!(
        policy::birth_recovery_needed(false, Some("birth"), false, false, || panic!("unsealed")),
        Ok(true)
    );
    for (adopted, kind, sealed, recovered) in [
        (true, "birth", false, false),
        (false, "import", false, false),
        (false, "birth", true, false),
        (false, "birth", false, true),
    ] {
        assert_eq!(
            policy::birth_recovery_needed(adopted, Some(kind), sealed, recovered, || Err(
                "not ready".into()
            )),
            Err("not ready".into())
        );
    }
    for (status, kind, report) in [
        ("terminal", "birth", true),
        ("active", "other", true),
        ("active", "birth", false),
    ] {
        assert_eq!(
            policy::seal_enrollment(status, Some(kind), report).unwrap_err(),
            "birth enrollment changed before receipt publication"
        );
    }
    assert_eq!(
        policy::seal_enrollment("active", Some("birth"), true),
        Ok(())
    );
    assert_eq!(
        policy::birth_report_source(false, None).unwrap_err(),
        "birth original report is outside registered lifecycle evidence"
    );
    assert_eq!(
        policy::birth_report_source(true, None).unwrap_err(),
        "birth original source root"
    );
    let schema = "chrono-worktree-interrupted-birth/v2";
    for (s, b) in [("other", true), (schema, false)] {
        assert_eq!(
            policy::reconciled_birth(Some(s), b, || panic!("verify")).unwrap_err(),
            "interrupted birth reconciliation binding changed"
        );
    }
    assert_eq!(
        policy::reconciled_birth(Some(schema), true, || Err("changed".into())),
        Err("changed".into())
    );
    for fact in [None, Some(Established)] {
        assert_eq!(
            policy::release_interrupted_birth(
                fact,
                None,
                None,
                || panic!("lease"),
                |_| panic!("path"),
                |_, _| panic!("release"),
                || panic!("recheck")
            ),
            Ok(())
        );
    }
    for stop in ["before", "path", "release", "after", "ok"] {
        let last = Cell::new("start");
        let step = |from, to: &'static str| {
            assert_eq!(last.replace(to), from);
            if stop == to {
                Err(to.to_owned())
            } else {
                Ok(())
            }
        };
        let result = policy::release_interrupted_birth(
            Some(InterruptedNotEstablished),
            Some("root"),
            Some("report"),
            || step("start", "before"),
            |p| {
                assert_eq!(p, "report");
                step("before", "path")
            },
            |s, p| {
                assert_eq!((s, p), ("root", "report"));
                step("path", "release")
            },
            || step("release", "after"),
        );
        if stop == "ok" {
            assert_eq!(result, Ok(()));
            assert_eq!(last.get(), "after");
        } else {
            assert_eq!(result.unwrap_err(), stop);
            assert_eq!(last.get(), stop);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn finish_holds_the_lease_across_use_and_birth_recovery() {
    use std::cell::Cell;
    for (gate, inside) in [(true, false), (false, true)] {
        assert_eq!(
            policy::managed_lease(Some((&5, inside)), gate, |_| -> Result<Option<u8>, _> {
                panic!("acquire")
            })
            .unwrap_err(),
            "enrollment lease policy mismatch"
        );
    }
    assert_eq!(
        policy::managed_lease(None::<(&u8, bool)>, false, |_| -> Result<Option<u8>, _> {
            panic!("acquire")
        })
        .unwrap_err(),
        "enrollment has no kernel ownership; preserve legacy state"
    );
    for stop in ["legacy", "open", "busy", "uses", "birth", "ok"] {
        let last = Cell::new("start");
        let result = policy::finish_recovery(
            stop != "legacy",
            5,
            |s| {
                assert_eq!(last.replace("open"), "start");
                policy::managed_lease(Some((s, true)), true, |id| match stop {
                    "open" => Err("open".into()),
                    "busy" => Ok(None),
                    _ => Ok(Some(*id + 1)),
                })
            },
            |s, l| {
                assert_eq!((s, *l), (5, 6));
                assert_eq!(last.replace("uses"), "open");
                if stop == "uses" {
                    Err("uses".into())
                } else {
                    Ok(7)
                }
            },
            |s, l| {
                assert_eq!((s, *l), (7, 6));
                assert_eq!(last.replace("birth"), "uses");
                if stop == "birth" {
                    Err("birth".into())
                } else {
                    Ok(())
                }
            },
        );
        match stop {
            "legacy" => {
                assert_eq!(result, Ok(None));
                assert_eq!(last.get(), "start");
            }
            "busy" => {
                assert_eq!(
                    result.unwrap_err(),
                    "worktree has live registered consumers; preserve it"
                );
                assert_eq!(last.get(), "open");
            }
            "ok" => {
                assert_eq!(result, Ok(Some(6)));
                assert_eq!(last.get(), "birth");
            }
            _ => {
                assert_eq!(result.unwrap_err(), stop);
                assert_eq!(last.get(), stop);
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn finish_checks_pins_and_excludes_report_paths_without_probing_them() {
    assert_eq!(
        policy::finish_route(true, Some("denied")),
        Err("denied".into())
    );
    assert_eq!(policy::finish_route(false, None), Ok(false));
    assert_eq!(policy::finish_route(true, None), Ok(true));
    assert_eq!(
        policy::landing_pin(None, "head", |_| panic!("no pin")),
        Ok(())
    );
    assert_eq!(
        policy::landing_pin(Some("bad"), "head", |_| Err("oid".into())),
        Err("oid".into())
    );
    assert_eq!(
        policy::landing_pin(Some("other"), "head", |_| Ok(())).unwrap_err(),
        "verified landing pin differs from retained reference"
    );
    assert_eq!(
        policy::landing_pin(Some("head"), "head", |_| Ok(())),
        Ok(())
    );
    assert!(policy::snapshot_artifacts(true, false, true, true));
    assert!(!policy::snapshot_artifacts(true, true, true, true));
    assert!(!policy::snapshot_artifacts(true, false, true, false));
    for (eligible, parent, child) in [
        (false, false, false),
        (true, true, false),
        (true, false, true),
    ] {
        assert_eq!(
            policy::finish_artifact(
                eligible,
                parent,
                child,
                || -> Result<Option<u8>, String> { panic!("probe") },
                |_| panic!("read")
            ),
            Ok(None)
        );
    }
    assert_eq!(
        policy::finish_artifact(
            true,
            false,
            false,
            || Err("unsafe".into()),
            |_: u8| panic!("read")
        ),
        Err("unsafe".into())
    );
    assert_eq!(
        policy::finish_artifact(true, false, false, || Ok(None), |_: u8| panic!("absent")),
        Ok(None)
    );
    for result in [Ok("v1".to_string()), Err("unreadable".to_string())] {
        assert_eq!(
            policy::finish_artifact(
                true,
                false,
                false,
                || Ok(Some(3)),
                |p| {
                    assert_eq!(p, 3);
                    result.clone()
                }
            ),
            Ok(Some(result))
        );
    }
    assert_eq!(policy::previous_terminal(Some((9, true))), None);
    assert_eq!(policy::previous_terminal(Some((9, false))), Some(9));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retention_requires_an_explicitly_missing_policy_or_an_enabled_session() {
    assert_eq!(
        policy::retention_inventory(Err((true, "absent".into())), || -> Result<u8, _> {
            panic!("opened absent policy")
        }),
        Ok(None)
    );
    assert_eq!(
        policy::retention_inventory(Err((false, "denied".into())), || -> Result<u8, _> {
            panic!("opened inaccessible policy")
        }),
        Err("denied".into())
    );
    assert_eq!(policy::retention_inventory(Ok(()), || Ok(7)), Ok(Some(7)));
    assert_eq!(
        policy::retention_inventory(Ok(()), || Err::<u8, _>("connect".into())),
        Err("connect".into())
    );
    use std::cell::Cell;
    for stop in ["cache", "open", "enable", "ok"] {
        let last = Cell::new("start");
        let result = policy::retention_session(
            (stop == "cache").then_some(9),
            || {
                assert_eq!(last.replace("open"), "start");
                if stop == "open" {
                    Err("open".into())
                } else {
                    Ok(2)
                }
            },
            |s| {
                assert_eq!(s, 2);
                assert_eq!(last.replace("enable"), "open");
                if stop == "enable" {
                    Err("enable".into())
                } else {
                    Ok(3)
                }
            },
            |s| {
                assert_eq!(s, 3);
                assert_eq!(last.replace("register"), "enable");
                4
            },
        );
        match stop {
            "cache" => {
                assert_eq!(result, Ok(9));
                assert_eq!(last.get(), "start");
            }
            "ok" => {
                assert_eq!(result, Ok(4));
                assert_eq!(last.get(), "register");
            }
            _ => {
                assert_eq!(result.unwrap_err(), stop);
                assert_eq!(last.get(), stop);
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn held_read_and_reference_guards_preserve_owner_and_token() {
    use policy::RetentionScope;
    for input in [Ok(None), Err("inventory".to_string())] {
        assert_eq!(
            policy::held_original(
                input.clone(),
                |_| panic!("acquire"),
                |_: u8, _| -> u8 { panic!("bind") }
            ),
            input
        );
    }
    for token in [
        Ok(Some(0)),
        Ok(Some(u64::MAX)),
        Ok(None),
        Err("read".to_string()),
    ] {
        let result = policy::held_original(
            Ok(Some(19)),
            |owner| {
                assert_eq!(*owner, 19);
                token.clone()
            },
            |owner, token| (owner, token),
        );
        assert_eq!(result, token.map(|t| t.map(|id| (19, id))));
    }
    assert_eq!(policy::scope_fields(RetentionScope::Inputs), (None, true));
    assert_eq!(
        policy::scope_fields(RetentionScope::Output("out")),
        (Some("out"), false)
    );
    assert_eq!(
        policy::scope_fields(RetentionScope::Publication("pub")),
        (Some("pub"), true)
    );
    assert_eq!(
        policy::report_role("slot", |s| {
            assert_eq!(s, "slot");
            "digest".into()
        }),
        "current-report:digest"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn output_paths_keep_directory_boundaries_and_distinct_diagnostics() {
    assert_eq!(
        policy::relative_output(None, |_| panic!("outside")).unwrap_err(),
        "output outside adopted host"
    );
    assert_eq!(
        policy::relative_output(Some(None), |_| panic!("encoding")).unwrap_err(),
        "output path UTF8"
    );
    assert_eq!(
        policy::relative_output(Some(Some("../entry")), |s| {
            assert_eq!(s, "../entry");
            Err("traversal".into())
        }),
        Err("traversal".into())
    );
    let relative = policy::relative_output(Some(Some("bundle/out")), |_| Ok(())).unwrap();
    let prefix = policy::publication_prefix("bundle");
    assert_eq!(
        policy::publication_member(relative.strip_prefix(&prefix)).unwrap(),
        "out"
    );
    for other in ["bundle", "bundle-old/out", "other/bundle/out"] {
        assert_eq!(
            policy::publication_member(other.strip_prefix(&prefix)).unwrap_err(),
            "member outside publication"
        );
    }
    assert_eq!(policy::output_address(b"", b""), Ok(()));
    assert_eq!(policy::output_address(b"log-", b".json"), Ok(()));
    for (prefix, suffix) in [("a/b", ""), ("", "/"), ("/", "file"), ("a", "x/")] {
        assert_eq!(
            policy::output_address(prefix.as_bytes(), suffix.as_bytes()).unwrap_err(),
            "output address prefix/suffix"
        );
    }
    assert_eq!(
        policy::replacement_address(Err("parent".into()), "a", || -> Result<u8, _> {
            panic!("reserve")
        }),
        Err("parent".into())
    );
    assert_eq!(
        policy::replacement_address(Ok("a/b".into()), "a", || -> Result<u8, _> {
            panic!("reserve")
        })
        .unwrap_err(),
        "replacement outside publication"
    );
    assert_eq!(
        policy::replacement_address(Ok("a".into()), "a", || Ok(7)),
        Ok(7)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_output_never_retries_an_owner_decision_as_a_plain_write() {
    use std::cell::Cell;
    for directory in [false, true] {
        for answer in [Ok(Some(7)), Ok(None), Err("owner".to_string())] {
            let result = policy::create_output(
                Ok(Some(11)),
                directory,
                |i, d| {
                    assert_eq!((i, d), (11, directory));
                    answer.clone()
                },
                || panic!("mkdir"),
                || panic!("file"),
            );
            assert_eq!(result, answer);
        }
        let used = Cell::new(None);
        let result = policy::create_output(
            Ok(None),
            directory,
            |_: u8, _| -> Result<Option<u8>, _> { panic!("owner") },
            || {
                assert_eq!(used.replace(Some(true)), None);
                Ok(())
            },
            || {
                assert_eq!(used.replace(Some(false)), None);
                Ok(())
            },
        );
        assert_eq!(result, Ok(None));
        assert_eq!(used.get(), Some(directory));
    }
    assert_eq!(
        policy::create_output(
            Err("inventory".into()),
            false,
            |_: u8, _| -> Result<Option<u8>, _> { panic!("owner") },
            || panic!("mkdir"),
            || panic!("file")
        ),
        Err("inventory".into())
    );
    assert_eq!(
        policy::selected_publication(Err("resume".into()), || -> u8 { panic!("created") }),
        Err("resume".into())
    );
    assert_eq!(
        policy::selected_publication(Ok(false), || -> u8 { panic!("created") }),
        Ok(None)
    );
    assert_eq!(policy::selected_publication(Ok(true), || 8), Ok(Some(8)));
    assert_eq!(
        policy::copy_original(
            Some(3),
            |i| {
                assert_eq!(i, 3);
                Err("copy".into())
            },
            || panic!("fallback")
        ),
        Err("copy".into())
    );
    assert_eq!(
        policy::copy_original(None, |_: u8| panic!("owner"), || Ok(())),
        Ok(())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_writes_observe_reservation_bytes_and_first_error() {
    use std::cell::Cell;
    for stop in ["reserve", "open", "write", "sync", "ok"] {
        let last = Cell::new("start");
        let step = |from, to: &'static str| {
            assert_eq!(last.replace(to), from);
            if stop == to {
                Err(to.to_owned())
            } else {
                Ok(())
            }
        };
        let result = policy::write_admitted(
            step("start", "reserve").map(|()| "owner/path"),
            b"data",
            |path| {
                assert_eq!(path, "owner/path");
                step("reserve", "open")?;
                Ok(3)
            },
            |f, bytes| {
                assert_eq!(f, 3);
                assert_eq!(bytes, b"data");
                step("open", "write")?;
                Ok(5)
            },
            |f| {
                assert_eq!(f, 5);
                step("write", "sync")
            },
        );
        if stop == "ok" {
            assert_eq!(result, Ok(()));
            assert_eq!(last.get(), "sync");
        } else {
            assert_eq!(result.unwrap_err(), stop);
            assert_eq!(last.get(), stop);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn completion_errors_do_not_close_the_publication_twice() {
    for reply in [Ok(()), Err("complete".to_string())] {
        let mut open = true;
        assert_eq!(
            policy::finish_publication(&mut open, || reply.clone()),
            reply
        );
        assert!(!open);
        assert_eq!(
            policy::close_unfinished(open, || panic!("closed twice")),
            Ok(())
        );
    }
    assert_eq!(
        policy::close_unfinished(true, || Err("close".into())),
        Err("close".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn lease_collision_requires_an_unpinned_create_and_a_matching_path() {
    for (create, pinned, exists, answer) in [
        (false, true, false, Ok(1)),
        (true, false, true, Ok(2)),
        (true, true, true, Err("open".into())),
        (true, false, false, Err("open".into())),
    ] {
        let result = policy::open_ownership(
            create,
            pinned,
            || {
                assert!(create);
                Err((exists, "open".into()))
            },
            |retry| {
                assert_eq!(retry, create);
                if retry {
                    assert!(exists && !pinned);
                    Ok(2)
                } else {
                    Ok(1)
                }
            },
        );
        assert_eq!(result, answer);
    }
    assert_eq!(
        policy::open_ownership(true, true, || Ok(7), |_| panic!("reopened")),
        Ok(7)
    );
    let changed = "ownership lease identity changed; preserve work";
    assert_eq!(
        policy::lease_binding(Some("other"), "file", || panic!("path")).unwrap_err(),
        changed
    );
    assert_eq!(
        policy::lease_binding(None, "file", || Ok("replacement".into())).unwrap_err(),
        changed
    );
    assert_eq!(
        policy::lease_binding(Some("file"), "file", || Err("metadata".into())),
        Err("metadata".into())
    );
    assert_eq!(
        policy::lease_binding(None, "file", || Ok("file".into())),
        Ok(())
    );
    assert!(policy::stable_ownership(false, false, true, "file", || panic!("inode")).is_err());
    assert!(policy::stable_ownership(true, false, true, "dir", || "changed".into()).is_err());
    assert!(policy::stable_ownership(true, false, true, "dir", || "dir".into()).is_ok());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unstable_ownership_cannot_produce_an_inheritable_capability() {
    assert_eq!(
        policy::checked_capability(Err("stale"), || -> Result<u8, _> { panic!("clone") }),
        Err("stale")
    );
    assert_eq!(
        policy::checked_capability(Ok(()), || Err::<u8, _>("clone")),
        Err("clone")
    );
    assert_eq!(
        policy::held_lease(7, |v| {
            assert_eq!(*v, 7);
            Err("replaced".into())
        }),
        Err("replaced".into())
    );
    assert_eq!(policy::held_lease(7, |_| Ok(())), Ok(7));
    assert_eq!(policy::locking_mode(true, || 3, || panic!("shared")), 3);
    assert_eq!(policy::locking_mode(false, || panic!("exclusive"), || 4), 4);
    for observed in [Err("inspection".to_string()), Ok(true)] {
        assert!(policy::machine_lock(observed, || -> Result<u8, _> { panic!("lock") }).is_err());
    }
    assert_eq!(policy::machine_lock(Ok(false), || Ok(3)), Ok(3));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn descriptor_copies_avoid_stdio_and_the_reserved_shell_number() {
    for fd in [-1, 0, 1, 2] {
        assert_eq!(policy::copy_start(fd, || "alias"), Err("alias"));
    }
    assert_eq!(policy::copy_start(3, || "alias"), Ok(202));
    assert_eq!(
        policy::copy_capability(Ok((9, 254)), |_| -> Result<_, u8> { panic!("retry") }),
        Ok(9)
    );
    assert_eq!(
        policy::copy_capability(Ok((9, 255)), |n| {
            assert_eq!(n, 256);
            Ok::<_, u8>(10)
        }),
        Ok(10)
    );
    assert_eq!(
        policy::copy_capability(Ok((9, 255)), |_| Err("retry")),
        Err("retry")
    );
    assert_eq!(
        policy::copy_capability(Err("copy"), |_| -> Result<u8, _> { panic!("retry") }),
        Err("copy")
    );
    assert_eq!(policy::descriptor_environment(None), Ok(None));
    assert!(policy::descriptor_environment(Some(None)).is_err());
    assert_eq!(
        policy::descriptor_environment(Some(Some("3,4"))),
        Ok(Some("3,4"))
    );
    assert!(!policy::keep_capability_scope(5, 5));
    assert!(policy::keep_capability_scope(6, 5));
    assert!(!policy::directory_identity(5, 1, 6, 1));
    assert!(!policy::directory_identity(5, 1, 5, 2));
    assert!(policy::directory_identity(5, 1, 5, 1));
    assert_eq!(policy::carried_directory(0, |_| panic!("empty")), Ok(false));
    for stop in [Ok(true), Err("metadata".to_owned())] {
        let observed = policy::carried_directory(3, |i| match i {
            0 => Ok(false),
            1 => stop.clone(),
            _ => panic!("searched past the first result"),
        });
        assert_eq!(observed, stop);
    }
    assert!(policy::unbound_descriptors(true).is_err());
    assert!(policy::unbound_descriptors(false).is_ok());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn inherited_list_stops_at_first_invalid_field_before_probing_scopes() {
    let invalid = "invalid ownership descriptor";
    let rejected = "invalid or duplicate ownership descriptor";
    for (text, fields, expected) in [
        ("9,3,255", 3, Ok(vec![9, 3, 255])),
        ("3,3,x", 2, Err(rejected)),
        ("3,,3", 2, Err(invalid)),
        ("2,x", 1, Err(rejected)),
        ("", 1, Err(invalid)),
    ] {
        let mut count = 0;
        let mut items = text.split(',');
        let result = policy::inherited_descriptors(&mut policy::NativeAttempts(|()| {
            items.next().map(|field| {
                count += 1;
                field.parse().ok()
            })
        }));
        assert_eq!(count, fields);
        assert_eq!(result, expected.map_err(str::to_owned));
    }
    for found in [Ok(true), Err("metadata".to_owned())] {
        assert_eq!(
            policy::search_scopes(found.clone(), || panic!("probed local scope")),
            found
        );
    }
    let local = policy::search_scopes(Ok(false), || Ok(true));
    assert!(
        policy::machine_lock(local, || -> Result<(), String> { panic!("nested lock") }).is_err()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn child_flags_hide_every_original_before_exposing_copies_and_stop_on_error() {
    use std::cell::RefCell;
    for fail in [0, 1, 2, 3, 4, 5] {
        let events = RefCell::new(Vec::new());
        let event = |id| {
            events.borrow_mut().push(id);
            if fail == id { Err(id) } else { Ok(()) }
        };
        let result = policy::child_flags(2, 3, event, |i| event(i + 2));
        assert_eq!(result, if fail == 5 { Ok(()) } else { Err(fail) });
        assert_eq!(
            events.into_inner(),
            (0..(fail + 1).min(5)).collect::<Vec<_>>()
        );
    }
    assert_eq!(
        policy::gather_descriptors(
            Ok(vec![1]),
            |mut v| {
                v.push(2);
                Ok(v)
            },
            |mut v| {
                v.push(3);
                Ok::<_, u8>(v)
            }
        ),
        Ok(vec![1, 2, 3])
    );
    assert_eq!(
        policy::gather_descriptors(Ok(3), |_| Err("local"), |_| panic!("extra")),
        Err("local")
    );
    let mut installed = true;
    let none = policy::forward_carrier(
        &mut installed,
        Vec::<u8>::new(),
        |_, _| -> u8 { panic!("empty") },
        |v| *v = false,
    );
    assert!(none.is_none() && !installed);
    let value = policy::forward_carrier(1, vec![3, 4], |c, v| (c, v), |_| panic!("remove"));
    assert_eq!(value, Some((1, vec![3, 4])));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retention_session_requires_matching_length_before_content_and_response() {
    use std::cell::Cell;
    for stop in ["send", "ready", "write", "result", "ok"] {
        let last = Cell::new("start");
        let phase = |from, to: &'static str| {
            assert_eq!(last.replace(to), from);
            if stop == to {
                Err(to.to_owned())
            } else {
                Ok(())
            }
        };
        let reply = policy::session_request(
            1,
            |s| {
                assert_eq!(s, 1);
                phase("start", "send")?;
                Ok(2)
            },
            |s| {
                let admitted = policy::stream_ready(
                    s,
                    3,
                    |size| {
                        assert_eq!(size, 3);
                        phase("send", "ready").is_ok()
                    },
                    || "ready".to_string(),
                );
                policy::stream_original(
                    admitted,
                    b"abc",
                    |s, bytes| {
                        assert_eq!(s, 2);
                        assert_eq!(bytes, b"abc");
                        phase("ready", "write")?;
                        Ok(3)
                    },
                    |s| {
                        assert_eq!(s, 3);
                        phase("write", "result")?;
                        Ok(false)
                    },
                )
            },
        );
        if stop == "ok" {
            assert_eq!(reply, Ok(false));
            assert_eq!(last.get(), "result");
        } else {
            assert_eq!(reply.unwrap_err(), stop);
            assert_eq!(last.get(), stop);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn maintenance_and_eof_preserve_protocol_error_precedence() {
    assert_eq!(
        policy::maintenance_carrier(false, || panic!("policy"), || panic!("context")),
        Ok(None)
    );
    assert_eq!(
        policy::maintenance_carrier(true, || Err("policy".into()), || panic!("context")),
        Err("policy".into())
    );
    assert_eq!(
        policy::maintenance_carrier(true, || Ok(true), || panic!("context")),
        Ok(Some(true))
    );
    for context in [false, true] {
        assert_eq!(
            policy::maintenance_carrier(true, || Ok(false), || context),
            Ok(Some(context))
        );
    }
    assert_eq!(
        policy::session_line(Err("read".into()), "partial".into(), || panic!("wait")),
        Err("read".into())
    );
    assert_eq!(
        policy::session_line(Ok(2), "ok".into(), || panic!("wait")),
        Ok("ok".into())
    );
    assert_eq!(
        policy::session_line(Ok(0), String::new(), || Ok("status".into())),
        Err("status".into())
    );
    assert_eq!(
        policy::session_line(Ok(0), String::new(), || Err("wait".into())),
        Err("wait".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recovery_stops_at_failed_save_and_keeps_the_read_capability() {
    use std::cell::Cell;
    struct Guard<'a>(&'a Cell<bool>);
    impl Drop for Guard<'_> {
        fn drop(&mut self) {
            self.0.set(false);
        }
    }
    let held = Cell::new(false);
    let mut visits = Vec::new();
    let result = policy::recover_entries(&mut visits, 4, |state, i| {
        assert!(!held.replace(true));
        state.push(i);
        let transfer = policy::terminal_transfer(
            Ok(Some((i, Some(Guard(&held)), vec![i as u8]))),
            |bytes| Ok(bytes[0] as usize),
            |id, value| {
                assert_eq!(id, value);
                Ok(*id != 0)
            },
            |id, bytes, guarded| {
                assert!(guarded && held.get());
                assert_ne!(*id, 0);
                assert_eq!(bytes, &[i as u8]);
                Ok(format!("receipt-{i}"))
            },
        );
        policy::save_transfer(
            state,
            transfer,
            |s, binding| {
                assert_eq!(binding, format!("receipt-{i}"));
                s.push(10 + i);
                s
            },
            |s| {
                assert!(held.get());
                assert_eq!(s.last(), Some(&(10 + i)));
                match i {
                    1 => Ok(()),
                    2 => Err("write failed".into()),
                    _ => panic!("unexpected save"),
                }
            },
        )
    });
    assert_eq!(result.unwrap_err(), "write failed");
    assert_eq!(visits, [0, 1, 11, 2, 12]);
    assert!(!held.get());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cleanup_consumption_stops_at_first_failure_and_uses_the_published_bytes() {
    use std::cell::Cell;
    for stop in [
        "lock",
        "read",
        "publication",
        "unpublished",
        "producer",
        "decode",
        "ok",
    ] {
        let last = Cell::new("candidate");
        let step = |previous, current| {
            assert_eq!(last.replace(current), previous);
            if stop == current {
                Err(current)
            } else {
                Ok(())
            }
        };
        let original = policy::guarded_receipt(
            Ok(Some(42)),
            |id| {
                assert_eq!(*id, 42);
                step("candidate", "lock")
            },
            |id| {
                assert_eq!(*id, 42);
                step("lock", "read")?;
                Ok(vec![3, 7])
            },
        );
        let result = policy::consume_cleanup(
            original,
            |id, len| {
                assert_eq!((*id, len), (42, 2));
                step("read", "publication")?;
                Ok(stop != "unpublished")
            },
            |id| {
                assert_eq!(*id, 42);
                step("publication", "producer")?;
                Ok(9)
            },
            |bytes| {
                assert_eq!(bytes, &[3, 7]);
                step("producer", "decode")?;
                Ok(bytes[1])
            },
            |id, source, report| {
                assert_eq!(last.replace("ok"), "decode");
                (*id, *source, *report) == (42, 9, 7)
            },
        );
        match stop {
            "unpublished" => {
                assert_eq!(last.get(), "publication");
                assert_eq!(result, Ok(false));
            }
            "ok" => assert_eq!(result, Ok(true)),
            other => assert_eq!(result, Err(other)),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn interrupted_intent_rejects_invalid_identity_before_publication() {
    let schema = "chrono-worktree-recovery-intent/v1";
    for op in ["start", "reconstruct", "cleanup"] {
        let owner = policy::intent_creator(schema, Some(op), || {
            assert_ne!(op, "cleanup");
            Ok::<_, ()>(7)
        });
        assert_eq!(owner.unwrap(), (op != "cleanup").then_some(7));
    }
    let check = |op: &str, root: Option<&str>, digest: bool| {
        policy::interrupted_identity(
            schema, true, op, root, "root", true, digest, true, true, true, true, true, true,
        )
    };
    assert!(check("start", Some("root"), true).is_ok());
    assert_eq!(
        check("cleanup", None, true).unwrap_err(),
        "source root is not UTF-8"
    );
    for invalid in [
        check("other", None, true),
        check("start", Some("root"), false),
        check("reconstruct", Some("other"), true),
    ] {
        assert_eq!(
            invalid.unwrap_err(),
            "interrupted-operation/configuration identity mismatch"
        );
    }
    assert_eq!(policy::intent_text(Some("")), None);
    assert_eq!(policy::intent_text(Some("head")), Some("head"));
    assert_eq!(
        policy::publish_intent(
            Err("publication"),
            || panic!("register"),
            || panic!("fallback")
        ),
        Err("publication")
    );
    assert_eq!(
        policy::publish_intent(Ok(true), || Err("role"), || panic!("fallback")),
        Err("role")
    );
    assert_eq!(
        policy::publish_intent(Ok(false), || panic!("role"), || Err("no-clobber")),
        Err("no-clobber")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn interrupted_evidence_preserves_terminal_outcomes_and_failed_rebind_identity() {
    use policy::RecoveryResult;
    assert!(policy::expected_original(None, None, |_| panic!("absent")).is_ok());
    assert!(
        policy::expected_original(Some("id"), Some(&[1]), |b| {
            assert_eq!(b, &[1]);
            "id".into()
        })
        .is_ok()
    );
    for (expected, observed) in [
        (None, Some(&[1][..])),
        (Some("id"), None),
        (Some("id"), Some(&[2][..])),
    ] {
        let error =
            policy::expected_original(expected, observed, |_| "changed".into()).unwrap_err();
        assert_eq!(error, "original result presence or digest mismatch");
    }
    assert_eq!(
        policy::observed_outcome(None, false, || panic!("absent")),
        Ok("unknown")
    );
    assert_eq!(
        policy::observed_outcome(Some(RecoveryResult::Unknown), true, || panic!("unknown")),
        Ok("failed")
    );
    let terminal =
        policy::observed_outcome(Some(RecoveryResult::Terminal), false, || panic!("terminal"));
    assert_eq!(
        terminal.unwrap_err(),
        "original result declares a terminal outcome; use its ordinary maintenance contract"
    );
    assert_eq!(
        policy::observed_outcome(Some(RecoveryResult::FailedRebind), false, || true),
        Ok("failed")
    );
    assert_eq!(
        policy::observed_outcome(Some(RecoveryResult::FailedRebind), false, || false).unwrap_err(),
        "original failed rebind differs from retained intent"
    );
    let failed = policy::recovery_guards("intent", "result", |p| {
        if p == "intent" {
            Ok(Some(p))
        } else {
            Err("result")
        }
    });
    assert_eq!(failed, Err("result"));
    assert_eq!(
        policy::recovery_guards("intent", "result", |p| Ok::<_, ()>(Some(p))),
        Ok((Some("intent"), Some("result")))
    );
    assert_eq!(
        policy::outcome_error(false, || -> u8 { panic!("hashed successful output") }),
        None
    );
    assert_eq!(policy::outcome_error(true, || 7), Some(7));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn settlement_binds_before_releasing_and_stops_at_the_first_error() {
    use std::cell::Cell;
    for stop in [
        "path",
        "collect",
        "publish",
        "inventory",
        "reverse",
        "process",
        "diagnostic",
        "report",
        "ok",
    ] {
        let last = Cell::new("start");
        let step = |from, to: &'static str| {
            assert_eq!(last.replace(to), from);
            if stop == to {
                Err(to.to_owned())
            } else {
                Ok(())
            }
        };
        let result = policy::settle_dependencies(
            (stop != "path").then_some("result"),
            || {
                step("start", "collect")?;
                Ok(vec![3, 5])
            },
            |p, inputs| {
                assert_eq!(p, "result");
                assert_eq!(inputs, &[3, 5]);
                step("collect", "publish")
            },
            || step("publish", "inventory"),
            || step("inventory", "reverse"),
            |p| {
                assert_eq!(p, "result");
                policy::settle_recovery_roles(
                    true,
                    Some("failed"),
                    Some("start"),
                    || step("reverse", "process"),
                    || step("process", "diagnostic"),
                    || step("diagnostic", "report"),
                )
            },
        );
        match stop {
            "path" => {
                assert_eq!(result.unwrap_err(), "lifecycle result path");
                assert_eq!(last.get(), "start");
            }
            "ok" => {
                assert!(result.is_ok());
                assert_eq!(last.get(), "report");
            }
            _ => {
                assert_eq!(result.unwrap_err(), stop);
                assert_eq!(last.get(), stop);
            }
        }
    }
    for (joined, failed, rebind, expected) in [
        (false, true, true, 2),
        (true, true, true, 3),
        (false, false, true, 4),
        (true, false, false, 5),
        (false, true, false, 6),
    ] {
        let log = Cell::new(0);
        let role = |bit| {
            log.set(log.get() + bit);
            Ok::<_, ()>(())
        };
        let result = policy::settle_recovery_roles(
            joined,
            failed.then_some("failed"),
            rebind.then_some("rebind"),
            || role(1),
            || role(2),
            || role(4),
        );
        assert_eq!(result, Ok(()));
        assert_eq!(log.get(), expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_input_selection_preserves_decode_and_inline_error_order() {
    for stop in [0, 1, 2, 3] {
        let next = std::cell::Cell::new(0);
        let valid = policy::all_recovery_rows(3, |i| {
            assert_eq!(next.replace(i + 1), i);
            i != stop
        });
        assert_eq!(valid, stop == 3);
        assert_eq!(next.get(), (stop + 1).min(3));
    }
    assert_eq!(
        policy::owner_stage(Some("other"), Some("foreign")),
        Ok(None)
    );
    assert_eq!(
        policy::owner_stage(Some("chrono-worktree-owner-adoption/v1"), None).unwrap_err(),
        "owner adoption stage path"
    );
    assert_eq!(
        policy::owner_stage(Some("chrono-worktree-owner-adoption/v1"), Some("stage")),
        Ok(Some("stage"))
    );
    for (report, bytes) in [(true, false), (false, true), (true, true)] {
        let bad = policy::collect_report_inputs(
            (),
            policy::reject_inline_prior(report, bytes),
            |_| panic!("pointers"),
            |_| panic!("migrations"),
            |_| panic!("drain"),
            || panic!("inline"),
        );
        assert_eq!(
            bad.unwrap_err(),
            "inline lifecycle prior reports are not the current contract"
        );
    }
    for fail in [0, 1, 2, 3, 4] {
        let mut seen = Vec::new();
        let step = |log: &mut Vec<u8>, n| {
            assert_eq!(log.len(), n as usize);
            log.push(n);
            if n == fail {
                Err(format!("invalid {n}"))
            } else {
                Ok(())
            }
        };
        let result = policy::collect_report_inputs(
            &mut seen,
            policy::reject_inline_prior(false, false),
            |s| {
                step(s, 0)?;
                Ok(s)
            },
            |s| {
                step(s, 1)?;
                Ok(s)
            },
            |s| step(s, 2),
            || fail == 3,
        );
        match fail {
            3 => assert_eq!(
                result.unwrap_err(),
                "inline lifecycle drain reports are not the current contract"
            ),
            4 => assert_eq!(result, Ok(())),
            _ => assert_eq!(result.unwrap_err(), format!("invalid {fail}")),
        }
        assert_eq!(seen.len(), usize::from(fail.min(2)) + 1);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_bytes_require_local_source_valid_format_length_and_digest() {
    let schema = "chrono-worktree-retained-input/v1";
    for (s, local, format) in [
        ("other", true, "receipt"),
        (schema, false, "bytes"),
        (schema, true, "unknown"),
    ] {
        assert_eq!(
            policy::retained_binding(s, local, format).unwrap_err(),
            "invalid retained lifecycle input binding"
        );
    }
    assert_eq!(policy::retained_binding(schema, true, "bytes"), Ok(()));
    assert_eq!(policy::retained_binding(schema, true, "receipt"), Ok(()));
    let error = "original lifecycle receipt changed: retained input mismatch";
    assert_eq!(
        policy::retained_content(vec![7], 2, |_| panic!("premature hash")).unwrap_err(),
        error
    );
    assert_eq!(
        policy::retained_content(vec![7], 1, |_| false).unwrap_err(),
        error
    );
    assert_eq!(
        policy::retained_content(vec![7], 1, |bytes| bytes == &[7]),
        Ok(vec![7])
    );
    assert_eq!(
        policy::visit_retained("bytes", || Ok(vec![7]), |_| panic!("decoded raw bytes")),
        Ok(())
    );
    assert_eq!(
        policy::visit_retained(
            "receipt",
            || Ok(vec![7]),
            |b| {
                assert_eq!(b, [7]);
                Err("nested".into())
            }
        ),
        Err("nested".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_worklist_checks_duplicates_but_only_expands_new_identities() {
    use std::cell::RefCell;
    use std::collections::BTreeSet;
    for failure in [None, Some("binding"), Some("decode")] {
        let marks = RefCell::new(Vec::new());
        let reads = RefCell::new(Vec::new());
        let result = policy::verify_worklist(
            BTreeSet::new(),
            vec![0, 1],
            BTreeSet::len,
            |mut seen, &id| {
                marks.borrow_mut().push(id);
                if failure == Some("binding") && seen.contains(&id) {
                    return Err("binding".to_string());
                }
                let fresh = seen.insert(id);
                Ok((seen, fresh))
            },
            |&id, mut work| {
                reads.borrow_mut().push(id);
                match id {
                    1 => work.extend([2, 1]),
                    2 if failure == Some("decode") => return Err("decode".to_string()),
                    2 => work.push(1),
                    _ => (),
                }
                Ok(work)
            },
        );
        assert_eq!(result, failure.map_or(Ok(()), |e| Err(e.to_string())));
        let (expected_marks, expected_reads) = match failure {
            Some("binding") => (vec![1, 1], vec![1]),
            Some("decode") => (vec![1, 1, 2], vec![1, 2]),
            _ => (vec![1, 1, 2, 1, 0], vec![1, 2, 0]),
        };
        assert_eq!(marks.into_inner(), expected_marks);
        assert_eq!(reads.into_inner(), expected_reads);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn failed_scoped_read_cannot_reopen_as_an_unscoped_consumer() {
    use std::cell::Cell;
    struct Guard<'a>(&'a Cell<bool>);
    impl Drop for Guard<'_> {
        fn drop(&mut self) {
            self.0.set(false);
        }
    }
    let live = Cell::new(true);
    let refused = policy::recovery_read(
        Some("role"),
        |_| Err::<(), _>("lease"),
        || panic!("fallback"),
        || -> Result<(), _> { panic!("read") },
    );
    assert_eq!(refused, Err("lease"));
    for role in [None, Some("caller")] {
        live.set(true);
        let result = policy::recovery_read(
            role,
            |id| {
                assert_eq!(Some(id), role);
                Ok(Guard(&live))
            },
            || {
                assert!(role.is_none());
                Ok(Guard(&live))
            },
            || {
                assert!(live.get());
                Err::<(), _>("io")
            },
        );
        assert_eq!(result, Err("io"));
        assert!(!live.get());
    }
    let invalid =
        policy::validated_state_path(Err("relative".into()), false, || -> Result<(), String> {
            panic!("resolve")
        });
    assert_eq!(invalid.unwrap_err(), "relative");
    let outside = policy::validated_state_path(Ok(()), false, || -> Result<(), String> {
        panic!("resolve")
    });
    assert_eq!(
        outside.unwrap_err(),
        "maintenance inputs must be under .chrono-harness/state"
    );
    for (missing, expected) in [(true, Ok(None::<u8>)), (false, Err("metadata".into()))] {
        assert_eq!(
            policy::original_file(Err((missing, "metadata".into())), || panic!("read")),
            expected
        );
    }
    assert_eq!(
        policy::original_file(Ok(false), || -> Result<u8, String> { panic!("read") }).unwrap_err(),
        "original result is not a regular file"
    );
    assert_eq!(policy::original_file(Ok(true), || Ok(9)), Ok(Some(9)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn lifecycle_caller_must_obtain_the_actual_publication_reference() {
    let none = policy::protect_consumer(None, Some(7), |_, _| -> Result<u8, String> {
        panic!("no caller")
    });
    assert_eq!(none, Ok(None));
    let missing =
        policy::protect_consumer(Some("caller"), None::<u8>, |_, _| -> Result<u8, String> {
            panic!("missing publication")
        });
    assert_eq!(
        missing.unwrap_err(),
        "report consumer requires adopted lifecycle retention"
    );
    assert_eq!(
        policy::protect_consumer(Some("caller"), Some(7), |_, _| Err::<u8, _>(
            "refused".into()
        )),
        Err("refused".into())
    );
    assert_eq!(
        policy::protect_consumer(Some("caller"), Some(7), |p, c| {
            assert_eq!(c, "caller");
            Ok(p + 1)
        }),
        Ok(Some(("caller", 8)))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn final_reports_only_discharge_their_exact_pending_result() {
    assert_eq!(
        policy::result_fields(0),
        ("completed_uses", "managed_use_receipt")
    );
    assert_eq!(
        policy::result_fields(1),
        ("main_cache_releases", "main_cache_release")
    );
    let schema = Some("chrono-worktree-report/v1");
    for status in [Some("used"), Some("finished"), Some("failed")] {
        assert!(policy::result_report_matches(schema, true, status, true));
        assert!(!policy::result_report_matches(None, true, status, true));
        assert!(!policy::result_report_matches(schema, false, status, true));
        assert!(!policy::result_report_matches(schema, true, status, false));
    }
    for status in [None, Some("created"), Some("used\0")] {
        assert!(!policy::result_report_matches(schema, true, status, true));
    }
    for schema in [
        "chrono-worktree-managed-use-result/v1",
        "chrono-main-cache-release/v1",
    ] {
        assert_eq!(
            policy::result_back_reference(Some(schema), Some("final")),
            Some("final")
        );
    }
    assert_eq!(policy::result_back_reference(schema, Some("final")), None);
    for missing in [false, true] {
        let outcome =
            policy::result_document(Err((missing, "io".into())), |_| -> Result<u8, String> {
                panic!("decode missing report")
            });
        assert_eq!(outcome, if missing { Ok(None) } else { Err("io".into()) });
    }
    assert_eq!(
        policy::result_document(Ok(vec![0]), |_| Err::<u8, _>("bad JSON".into())),
        Ok(None)
    );
    assert_eq!(
        policy::result_document(Ok(vec![7]), |bytes| Ok(bytes[0])),
        Ok(Some((vec![7], 7)))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unconfirmed_publication_cannot_bind_or_consume_a_pending_result() {
    assert_eq!(
        policy::bind_published_result(
            false,
            || -> Result<Option<()>, String> { panic!("open") },
            |_| panic!("query"),
            || panic!("bind")
        ),
        Ok(false)
    );
    assert_eq!(
        policy::bind_published_result(
            true,
            || Err::<Option<()>, _>("open".into()),
            |_| panic!("query"),
            || panic!("bind")
        ),
        Err("open".into())
    );
    assert_eq!(
        policy::bind_published_result(
            true,
            || Ok(Some(7)),
            |owner| {
                assert_eq!(*owner, 7);
                Ok(false)
            },
            || panic!("bind")
        ),
        Ok(false)
    );
    assert_eq!(
        policy::bind_published_result(
            true,
            || Ok(Some(7)),
            |_| Err("publish".into()),
            || panic!("bind")
        ),
        Err("publish".into())
    );
    assert_eq!(
        policy::bind_published_result(true, || Ok(None::<()>), |_| panic!("query"), || Ok(())),
        Ok(true)
    );
    assert_eq!(
        policy::bind_published_result(true, || Ok(Some(7)), |_| Ok(true), || Err("bind".into())),
        Err("bind".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn report_edges_require_verified_bytes_and_same_destination() {
    assert_eq!(
        policy::bind_result_dependencies(None, |_| panic!("forward"), || panic!("reverse"))
            .unwrap_err(),
        "lifecycle result path"
    );
    assert_eq!(
        policy::bind_result_dependencies(
            Some("target"),
            |p| {
                assert_eq!(p, "target");
                Err("forward".into())
            },
            || panic!("reverse")
        )
        .unwrap_err(),
        "forward"
    );
    let changed = policy::bind_result_original(
        false,
        || -> Result<u8, String> { panic!("decode") },
        |_| panic!("path"),
        |_| panic!("attach"),
    );
    assert_eq!(
        changed.unwrap_err(),
        "pending report handoff original changed"
    );
    let different = policy::bind_result_original(
        true,
        || Ok("other"),
        |p| *p == "target",
        |_| panic!("attach"),
    );
    assert_eq!(
        different.unwrap_err(),
        "pending result names another final report"
    );
    let failure = policy::bind_result_dependencies(
        Some("target"),
        |_| Ok(()),
        || {
            policy::bind_result_original(
                true,
                || Ok("target"),
                |p| *p == "target",
                |p| {
                    assert_eq!(*p, "target");
                    Err("dependency".into())
                },
            )
        },
    );
    assert_eq!(failure.unwrap_err(), "dependency");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn both_guards_survive_trimming_and_a_failed_atomic_save() {
    use std::cell::Cell;
    struct Guard<'a>(&'a Cell<bool>);
    impl Drop for Guard<'_> {
        fn drop(&mut self) {
            self.0.set(false);
        }
    }
    for (before, expected, empty) in [(vec![7, 9, 7], vec![9], false), (vec![7], vec![], true)] {
        let report = Cell::new(true);
        let receipt = Cell::new(true);
        let cleared = Cell::new(false);
        let pending = policy::guarded_result(Ok(true), (Guard(&report), Guard(&receipt))).unwrap();
        let result = policy::finish_pending_result(
            before,
            pending,
            |mut rows| {
                rows.retain(|r| policy::keep_pending_result(*r == 7));
                let is_empty = rows.is_empty();
                Ok((rows, is_empty))
            },
            |rows| {
                assert!(rows.is_empty());
                cleared.set(true);
                Ok(rows)
            },
            |rows| {
                assert!(report.get() && receipt.get());
                assert_eq!(*rows, expected);
                assert_eq!(cleared.get(), empty);
                Err("write")
            },
        );
        assert_eq!(result, Err("write"));
        assert!(!report.get() && !receipt.get());
    }
    let pending = policy::guarded_result(Ok(false), ()).unwrap();
    assert_eq!(
        policy::finish_pending_result(
            7,
            pending,
            |_| panic!("trim"),
            |_| panic!("clear"),
            |_| panic!("write")
        ),
        Ok::<_, ()>(7)
    );
    assert_eq!(
        policy::finish_pending_result(
            7,
            Some(()),
            |_| Ok((8, true)),
            |_| Err("clear"),
            |_| panic!("write")
        ),
        Err("clear")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn only_an_unguarded_unpublished_terminal_can_consume_cleanup() {
    for (inventory, guarded, published, fallback, expected) in [
        (None, true, false, false, Ok("binding")),
        (Some(7), true, true, false, Ok("binding")),
        (Some(7), false, false, true, Ok("binding")),
        (
            Some(7),
            false,
            false,
            false,
            Err("terminal original publication is not established"),
        ),
        (
            Some(7),
            true,
            false,
            true,
            Err("terminal original publication is not established"),
        ),
    ] {
        let result = policy::publication_digest(
            Ok(inventory),
            guarded,
            |i| {
                assert_eq!(*i, 7);
                Ok(published)
            },
            |i| {
                assert_eq!(*i, 7);
                assert!(!guarded && !published);
                Ok(fallback)
            },
            || {
                assert!(expected.is_ok());
                Ok("binding".into())
            },
        );
        assert_eq!(result.as_deref().map_err(String::as_str), expected);
    }
    use std::cell::Cell;
    struct Inventory<'a>(&'a Cell<bool>);
    impl Drop for Inventory<'_> {
        fn drop(&mut self) {
            self.0.set(false);
        }
    }
    let live = Cell::new(true);
    let binding = policy::publication_digest(
        Ok(Some(Inventory(&live))),
        true,
        |_| Ok(true),
        |_| panic!("unexpected cleanup"),
        || {
            assert!(live.get());
            Ok("binding".into())
        },
    );
    assert_eq!(binding.unwrap(), "binding");
    assert!(!live.get());
    let failed = policy::publication_digest(
        Ok(Some(7)),
        false,
        |_| Ok(false),
        |_| Err("cleanup unavailable".into()),
        || panic!("hashed after failed cleanup"),
    );
    assert_eq!(failed.unwrap_err(), "cleanup unavailable");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn lifecycle_receipt_checks_identity_before_decoding_the_same_bytes() {
    let changed = policy::lifecycle_bytes(vec![0], "other", "expected", |_| {
        panic!("decoded changed bytes")
    });
    assert_eq!(changed.unwrap_err(), "original lifecycle receipt changed");
    let failed = policy::lifecycle_bytes(vec![3], "id", "id", |_| Err("inputs".into()));
    assert_eq!(failed.unwrap_err(), "inputs");
    let accepted = policy::lifecycle_bytes(vec![7, 9], "id", "id", |bytes| {
        assert_eq!(bytes.as_slice(), &[7, 9]);
        Ok(())
    });
    assert_eq!(accepted.unwrap(), [7, 9]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recovered_cleanup_rejects_missing_wrong_and_unsealed_receipts() {
    let absent = policy::cleanup_candidate(true, Some(("last", None::<&str>)), |_, _| {
        panic!("decoded a directory without a receipt")
    });
    assert_eq!(absent, Ok::<_, &str>(None));
    let mismatch = policy::cleanup_candidate(true, Some(("last", Some("old"))), |a, r| {
        Ok::<_, &str>(policy::cleanup_path(r, a, "last"))
    });
    assert_eq!(mismatch, Ok(None));
    let invalid =
        policy::cleanup_candidate(true, Some(("last", Some("last"))), |_, _| Err("decode"));
    assert_eq!(invalid, Err("decode"));
    assert!(!policy::released_record(1, Some("released"), Some(false)));
    assert!(!policy::released_record(1, Some("pending"), Some(true)));
    assert!(!policy::released_record(0, None, None));
    assert!(policy::released_record(1, Some("released"), Some(true)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn interrupted_attempt_checks_owner_then_binding_then_path() {
    for (retired, last) in [
        (true, Some((1, false))),
        (false, None),
        (false, Some((1, true))),
    ] {
        let skipped = policy::pending_cleanup(
            retired,
            last,
            None::<u8>,
            || -> Result<Option<u8>, String> { panic!("unexpected binding lookup") },
            |_| panic!("unexpected path lookup"),
        );
        assert_eq!(skipped, Ok(None));
    }
    let last = Some((7, false));
    let missing = policy::pending_cleanup(
        false,
        last,
        None::<u8>,
        || -> Result<Option<u8>, String> { panic!("missing owner") },
        |_| panic!("path"),
    );
    assert_eq!(missing.unwrap_err(), "cleanup result has no terminal owner");
    for (handoff, error) in [
        (Err("lookup".to_string()), "lookup"),
        (
            Ok(None::<u8>),
            "cleanup result terminal facts not established",
        ),
    ] {
        let result = policy::pending_cleanup(false, last, Some(8), || handoff, |_| panic!("path"));
        assert_eq!(result.unwrap_err(), error);
    }
    let mismatch = policy::pending_cleanup(false, last, Some(8), || Ok(Some(9)), |_| false);
    assert_eq!(
        mismatch.unwrap_err(),
        "cleanup result path differs from its recorded invocation"
    );
    assert_eq!(
        policy::pending_cleanup(false, last, Some(8), || Ok(Some(9)), |a| *a == 7),
        Ok(Some((7, 8, 9)))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn interrupted_report_skips_only_a_single_known_unfinished_producer() {
    for (count, sealed) in [(0, Some(false)), (2, Some(false)), (1, None)] {
        assert!(!policy::defer_cleanup(count, sealed, true, true, false));
    }
    assert!(policy::defer_cleanup(1, Some(false), false, false, true));
    assert!(policy::defer_cleanup(1, Some(true), true, true, false));
    assert!(!policy::defer_cleanup(1, Some(true), true, true, true));
    let skipped = policy::read_cleanup_result(
        true,
        || -> Result<(), String> { panic!("lock") },
        || panic!("read"),
        |_| -> Result<u8, String> { panic!("decode") },
        |_, _| panic!("check"),
        |_| panic!("hash"),
    );
    assert_eq!(skipped, Ok(None));
    for (bound, published, expected) in [
        (
            false,
            true,
            "cleanup result does not bind this terminal attempt",
        ),
        (true, false, "cleanup result publication is not established"),
        (true, true, "inputs"),
    ] {
        let refused = policy::read_cleanup_result(
            false,
            || Ok(1),
            || Ok(vec![2]),
            |b| Ok(b[0]),
            |b, v| {
                assert_eq!(b, &[*v]);
                policy::confirm_cleanup(
                    bound,
                    || {
                        assert!(bound);
                        Ok(published)
                    },
                    || {
                        assert!(published);
                        Err("inputs".into())
                    },
                )
            },
            |_| panic!("hashed rejected input"),
        );
        assert_eq!(refused.unwrap_err(), expected);
    }
    let accepted = policy::read_cleanup_result(
        false,
        || Ok(5),
        || Ok(vec![9]),
        |b| Ok(b[0]),
        |_, v| policy::confirm_cleanup(*v == 9, || Ok(true), || Ok(())),
        |b| b[0].to_string(),
    );
    assert_eq!(accepted, Ok(Some((5, "9".into()))));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_stops_before_later_paths_and_untrusted_leases() {
    use policy::{attachment_matches, canonical_step, check_owner};
    let kernel = "chrono-worktree-automatic-cleanup/v2";
    let legacy = "chrono-worktree-automatic-cleanup/v1";
    for outcome in [Err("io"), Ok(false)] {
        assert_eq!(canonical_step(outcome, || panic!("later path")), outcome);
    }
    assert_eq!(canonical_step(Ok(true), || Err("top")), Err("top"));
    assert_eq!(canonical_step::<&str, _>(Ok(true), || Ok(false)), Ok(false));
    type Read = fn() -> Result<String, String>;
    assert!(check_owner::<Read>(kernel, None).is_err());
    assert!(check_owner::<Read>(legacy, None).is_ok());
    for (schema, inside) in [(legacy, true), (kernel, false)] {
        let result = check_owner(
            schema,
            Some((inside, "dev:1", || panic!("accessed untrusted owner"))),
        );
        assert_eq!(result.unwrap_err(), "enrollment ownership policy mismatch");
    }
    let io = check_owner(kernel, Some((true, "d:1", || Err("io".into()))));
    assert_eq!(io.unwrap_err(), "io");
    let stale = check_owner(kernel, Some((true, "d:1", || Ok("d:2".into()))));
    assert_eq!(stale.unwrap_err(), "enrollment lease identity changed");
    assert!(check_owner(kernel, Some((true, "d:1", || Ok("d:1".into())))).is_ok());
    assert!(attachment_matches(
        true, "sha", "id", "meta", "sha", "id", "meta"
    ));
    for (path, sha, id, meta) in [
        (false, "sha", "id", "meta"),
        (true, "x", "id", "meta"),
        (true, "sha", "x", "meta"),
        (true, "sha", "id", "x"),
    ] {
        assert!(!attachment_matches(
            path, sha, id, meta, "sha", "id", "meta"
        ));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn a_missing_terminal_is_not_a_changed_binding() {
    use policy::{terminal_handoff, terminal_payload};
    let unbound = terminal_payload(None, || -> i32 { panic!("unbound serialization") });
    for missing in [None, Some(unbound)] {
        assert_eq!(
            terminal_handoff(missing, true, |_| panic!("unexpected digest")),
            Ok(None)
        );
    }
    let known = Some(terminal_payload(Some("exact"), || 7));
    let retired = terminal_handoff(known, true, |_| panic!("retired digest"));
    let changed = terminal_handoff(known, false, |_| Ok("exact ".into()));
    assert_eq!(
        retired,
        Err("terminal handoff binding changed; preserve originals".into())
    );
    assert_eq!(changed, retired);
    assert_eq!(
        terminal_handoff(known, false, |_| Err("io".into())),
        Err("io".into())
    );
    let handed = terminal_handoff(known, false, |value| {
        assert_eq!(*value, 7);
        Ok("exact".into())
    });
    assert_eq!(handed, Ok(Some((7, "exact"))));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cleanup_short_circuits_before_opening_or_removing_foreign_state() {
    use policy::{after_check, birth_admission, current_enrollment, ledger_snapshot, release_gate};
    assert_eq!(
        after_check::<(), _, _>(Err("lease"), || panic!("read after loss")),
        Err("lease")
    );
    assert_eq!(
        ledger_snapshot(Ok(vec![1, 3]), &[1, 2], "changed"),
        Err("changed")
    );
    assert_eq!(ledger_snapshot(Err("io"), &[1], "changed"), Err("io"));
    assert!(!release_gate(
        true,
        b"id",
        || panic!("owner read"),
        || panic!("removed")
    ));
    for bytes in [None, Some(b"i".to_vec()), Some(b"id\n".to_vec())] {
        assert!(!release_gate(
            false,
            b"id",
            || bytes,
            || panic!("removed foreign gate")
        ));
    }
    let mut calls = 0;
    assert!(release_gate(
        false,
        b"id",
        || Some(b"id".to_vec()),
        || {
            calls += 1;
            true
        }
    ));
    assert_eq!(calls, 1);
    let rows = [(true, "disposed"), (false, "active"), (true, "retained")];
    assert_eq!(current_enrollment(4, |i| rows[i]), Some(2));
    assert_eq!(current_enrollment(2, |i| rows[i]), None);
    for (path, error) in [(Err("io"), "io"), (Ok(true), "taken")] {
        assert_eq!(
            birth_admission(path, || panic!("called Git"), "taken", "attached"),
            Err(error)
        );
    }
    assert_eq!(
        birth_admission(Ok(false), || Err("git"), "taken", "attached"),
        Err("git")
    );
    assert_eq!(
        birth_admission(Ok(false), || Ok(true), "taken", "attached"),
        Err("attached")
    );
    assert!(birth_admission(Ok(false), || Ok(false), "taken", "attached").is_ok());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn detached_and_ambiguous_checkouts_do_not_gain_branch_authority() {
    use policy::{AttachmentCheck, attachment_check, inspect_locks};
    assert!(matches!(
        attachment_check(true, true, false),
        AttachmentCheck::Reject
    ));
    assert!(matches!(
        attachment_check(true, false, true),
        AttachmentCheck::Reject
    ));
    assert!(matches!(
        attachment_check(false, false, true),
        AttachmentCheck::Linked
    ));
    assert!(matches!(
        attachment_check(true, true, true),
        AttachmentCheck::Main
    ));
    let locks = [None, None, Some("locked")];
    assert_eq!(inspect_locks(4, |i| locks[i]), Err((2, "locked")));
    assert!(inspect_locks(2, |i| locks[i]).is_ok());
    use policy::{InventoryPath::*, branch_lock, checkout_reference_matches, maintenance_target};
    assert_eq!(branch_lock(Some("HEAD"), "dev"), None);
    assert_eq!(branch_lock(None, "HEAD"), None);
    assert_eq!(branch_lock(None, "dev").as_deref(), Some("refs/heads/dev"));
    assert_eq!(
        branch_lock(Some("refs/heads/x"), "dev").as_deref(),
        Some("refs/heads/x")
    );
    assert!(!checkout_reference_matches(false, None, "HEAD"));
    assert!(!checkout_reference_matches(
        true,
        Some("refs/heads/x"),
        "refs/heads/x"
    ));
    assert_eq!(maintenance_target(false, &[Other, Target, Other]), Ok(1));
    for rows in [
        vec![],
        vec![Target],
        vec![Other, Target, Target],
        vec![Other, Target, Overlap],
        vec![Other, Missing, Target],
    ] {
        assert!(maintenance_target(false, &rows).is_err());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn disposal_requests_removal_only_for_candidates_of_the_current_handoff() {
    use chrono_worktree::{artifact_generation, dispose_generations};
    use serde_json::json;
    use std::collections::BTreeMap;

    let Some(root) =
        retention_child("disposal_requests_removal_only_for_candidates_of_the_current_handoff")
    else {
        return;
    };
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    let names = ["reports/", "cache/"].map(String::from);
    let paths = names
        .each_ref()
        .map(|name| root.join(name.trim_end_matches('/')));
    let done = root.join("exchanges-complete");
    let original = paths[0].join("original");
    fs::create_dir(&paths[0]).unwrap();
    fs::write(&original, b"keep").unwrap();
    let generation = artifact_generation(&paths[0]).unwrap();

    // The owner refuses the very same request with and without a handoff.
    // A replaced generation has a real binding and must still take the guard.
    for case in ["legacy", "bound", "replaced", "unbound"] {
        fs::create_dir(&paths[1]).unwrap();
        fs::write(paths[1].join("output"), b"discard").unwrap();
        let mut inventory =
            BTreeMap::from([(names[1].clone(), artifact_generation(&paths[1]).unwrap())]);
        if case != "unbound" {
            inventory.insert(names[0].clone(), generation.clone());
        }
        if case == "replaced" {
            fs::rename(&paths[0], root.join("previous")).unwrap();
            fs::create_dir(&paths[0]).unwrap();
            fs::write(&original, b"keep").unwrap();
        }
        let mut report = json!({"automatic_cleanup":true,"artifact_disposals":[]});
        let mut visits = 0usize;
        let mut requested = false;
        let outcome = dispose_generations(
            &root,
            &names,
            &paths,
            &mut report,
            (case != "legacy").then_some(&inventory),
            || {
                // Each retained-artifacts session is joined before the next path.
                if visits == 1 {
                    requested = done.exists();
                }
                if done.exists() {
                    assert_eq!(fs::read(&done).unwrap(), b"joined");
                    fs::remove_file(&done).unwrap();
                }
                let path = names[visits].trim_end_matches('/');
                let open = json!({"operation":"open-removal","paths":[path]});
                let exchanges = if visits == 0 && case != "replaced" {
                    json!([[open, {"Err":"protected"}]])
                } else {
                    json!([
                        [open, {"Ok":true}],
                        [{"operation":"scoped-descriptors","offset":0},
                            {"response":{"Ok":1},"marker":1,"rights":["reports/original"]}],
                        [{"operation":"check-removal"}, {"Ok":null}]
                    ])
                };
                fs::write(
                    root.join("exchanges.json"),
                    serde_json::to_vec(&exchanges).unwrap(),
                )
                .unwrap();
                visits += 1;
                Ok(())
            },
        );
        let rows = report["artifact_disposals"].as_array().unwrap();
        assert_eq!(visits, 2);
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0]["path"], names[0]);
        assert_eq!(rows[0]["status"], "preserved");
        assert_eq!(fs::read(&original).unwrap(), b"keep");
        assert_eq!(rows[1]["path"], names[1]);
        assert_eq!(rows[1]["status"], "verified-absent");
        assert_eq!(rows[1]["bytes_after"], 0);
        assert!(!paths[1].exists());
        assert_eq!(fs::read(&done).unwrap(), b"joined");
        assert_eq!(
            requested,
            case != "unbound",
            "{case}: open-removal reports, outcome={outcome:?}, {report}"
        );
        if matches!(case, "legacy" | "bound") {
            assert_eq!(outcome, Err("reports/: protected".to_owned()));
            assert_eq!(rows[0]["error"], "protected");
        } else {
            assert_eq!(outcome, Ok(()));
            assert!(rows[0].get("error").is_none());
            assert_eq!(
                rows[0]["reason"],
                "artifact absent at handoff or generation changed"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn handed_artifacts_only_release_the_exact_recorded_generation() {
    use chrono_worktree::{artifact_generation, dispose_generations};
    use serde_json::json;
    use std::{collections::BTreeMap, fs, os::unix::fs::symlink};
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let names: Vec<String> = ["ready/", "rebuilt/", "edited/", "new/"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let paths: Vec<_> = names
        .iter()
        .map(|s| root.join(s.trim_end_matches('/')))
        .collect();
    let create = |p: &std::path::Path| {
        fs::create_dir(p).unwrap();
        fs::write(p.join("handed.bin"), vec![7; 327680]).unwrap();
    };
    let mut before = BTreeMap::new();
    for (name, path) in names.iter().zip(&paths).take(3) {
        create(path);
        before.insert(name.clone(), artifact_generation(path).unwrap());
    }
    fs::rename(&paths[1], root.join("old")).unwrap();
    create(&paths[1]);
    fs::write(paths[2].join("handed.bin"), vec![2; 327680]).unwrap();
    create(&paths[3]);
    let run = || {
        let mut report = json!({"automatic_cleanup":true,"artifact_disposals":[]});
        dispose_generations(&root, &names, &paths, &mut report, Some(&before), || Ok(())).unwrap();
        report
    };
    let first = run();
    assert_eq!(first["artifact_disposals"][0]["bytes_before"], 327680);
    assert_eq!(first["artifact_disposals"][0]["bytes_after"], 0);
    assert!(!paths[0].exists());
    create(&paths[0]);
    let second = run();
    for (i, path) in paths.iter().enumerate() {
        assert!(path.join("handed.bin").exists());
        assert_eq!(second["artifact_disposals"][i]["status"], "preserved");
    }
    symlink(&paths[0], paths[1].join("foreign")).unwrap();
    assert!(artifact_generation(&paths[1]).is_err());
    fs::create_dir(paths[2].join(".git")).unwrap();
    assert!(artifact_generation(&paths[2]).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_source_preserves_direct_history_and_prefers_head_to_index() {
    use policy::{SourceCommit, created_commit, retained_history, source_commit};
    assert!(matches!(
        source_commit("A", "A", Some("A")),
        SourceCommit::Head
    ));
    assert!(matches!(
        source_commit("B", "A", Some("B")),
        SourceCommit::Index
    ));
    assert!(matches!(
        source_commit("C", "A", Some("B")),
        SourceCommit::Create
    ));
    assert!(matches!(
        source_commit("B", "A", None),
        SourceCommit::Create
    ));
    assert_eq!(
        retained_history("ref", "A", "B"),
        Err("source custody requires a direct retained branch")
    );
    assert_eq!(
        retained_history("", "A", "B"),
        Err("retained source branch changed")
    );
    assert!(retained_history("", "A", "A").is_ok());
    assert_eq!(
        created_commit(128, || panic!(), || "git".into()),
        Err("git".into())
    );
    assert_eq!(
        created_commit(0, || Err("invalid oid".into()), || panic!()),
        Err("invalid oid".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_retirement_defers_only_source_drift_and_waits_for_durable_intent() {
    use policy::{AgeAction, age_action, cache_generation, require_reuse_age};
    assert_eq!(require_reuse_age(Err("clock".into())), Err("clock".into()));
    assert!(require_reuse_age(Ok(false)).is_err());
    assert!(matches!(
        age_action(false, || panic!()),
        Ok(AgeAction::Reuse)
    ));
    assert!(matches!(age_action(true,||Err("registry".into())),Err(e) if e=="registry"));
    assert!(
        matches!(age_action(true,||Ok(Err("working tree".into()))),Ok(AgeAction::Defer(e)) if e=="working tree")
    );
    assert!(matches!(
        age_action(true, || Ok(Ok(()))),
        Ok(AgeAction::Retire)
    ));
    use policy::preserve_or_settle;
    assert_eq!(
        preserve_or_settle(
            7,
            Ok(true),
            |s| {
                assert_eq!(s, 7);
                Ok(())
            },
            |_| panic!()
        ),
        Ok(None::<u8>)
    );
    assert_eq!(
        preserve_or_settle(7, Ok(false), |_| panic!(), |s| Ok(s)),
        Ok(Some(7))
    );
    assert_eq!(
        preserve_or_settle(7, Err("scan".into()), |_| panic!(), |_| panic!()),
        Err::<Option<u8>, _>("scan".into())
    );
    assert_eq!(cache_generation(u64::MAX - 1), Ok(u64::MAX));
    assert_eq!(
        cache_generation(u64::MAX),
        Err("age cache generation overflow")
    );
    let result = policy::record_recovery(
        0,
        7,
        |_, receipt| Ok(receipt),
        |attached| {
            assert_eq!(attached, 7);
            Err("save")
        },
        |_| panic!("cleanup before save"),
    );
    assert_eq!(result, Err("save"));
    assert_eq!(
        policy::record_recovery(
            0,
            7,
            |_, receipt| Ok(receipt),
            |attached| Ok(attached + 1),
            |saved| {
                assert_eq!(saved, 8);
                Ok(saved)
            }
        ),
        Ok::<_, &str>(8)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_retirement_checks_receipt_owner_and_activity_again_before_deletion() {
    use policy::{age_lock_matches, retirement_check, retirement_identity};
    let check = |binding, terminal| {
        retirement_identity(
            Some("chrono-worktree-age-retirement/v1"),
            binding,
            "H",
            "r",
            terminal,
        )
    };
    assert!(check(true, Some(("H", "r"))));
    assert!(!check(false, Some(("H", "r"))));
    for t in [None, Some(("changed", "r")), Some(("H", "other"))] {
        assert!(!check(true, t));
    }
    assert!(!age_lock_matches(None, "token", false));
    assert!(age_lock_matches(None, "token", true));
    assert!(age_lock_matches(Some("token"), "token", false));
    assert!(!age_lock_matches(Some("foreign"), "token", true));
    assert_eq!(
        policy::ledger_snapshot(Ok(b"new".to_vec()), b"old", "drift"),
        Err("drift")
    );
    assert_eq!(
        retirement_check((), Ok(false), || panic!(), |_| panic!()),
        Ok(())
    );
    assert_eq!(
        retirement_check((), Err("io".into()), || panic!(), |_| panic!()),
        Err("io".into())
    );
    assert_eq!(
        retirement_check((), Ok(true), || Ok(false), |_| panic!()),
        Err("checkout no longer has verified deletion age".into())
    );
    assert_eq!(
        retirement_check((), Ok(true), || Ok(true), |_| Err("changed".into())),
        Err("changed".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cleanup_checks_bind_pinned_and_advancing_refs_to_git_results() {
    use policy::{LocalCleanup, RemoteCleanup, Retention};
    let head = "a".repeat(40);
    let pinned = "b".repeat(40);
    let advanced = "c".repeat(40);
    let target = "refs/heads/dev";
    let remote = RemoteCleanup {
        head: head.clone(),
        retained_commit: pinned.clone(),
        branch: "feature/topic".into(),
        expected_url: "https://example.invalid/repo".into(),
        retained_ref: target.into(),
        retention: Retention::Ancestor,
        allow_absent_ref: false,
    };
    let mut local = LocalCleanup {
        path: "unused".into(),
        branch: remote.branch.clone(),
        head: head.clone(),
        retained_ref: target.into(),
        retained_commit: pinned.clone(),
        retention: Retention::Ancestor,
        allow_retained_ref_advance: false,
        discard_artifacts: vec![],
        remove_branch: true,
        allow_absent_worktree: false,
    };

    let remote_pin = format!("{pinned}^{{commit}}");
    let commit = format!("{head}^{{commit}}");
    let query =
        |reference: &str| format!("rev-parse --revs-only --end-of-options {reference} {commit}");
    let ancestor = format!("merge-base --is-ancestor {head} {pinned}");
    let advance = format!("merge-base --is-ancestor {pinned} {advanced}");
    let success = format!("{pinned}\n{head}\n");
    let changed = format!("{advanced}\n{head}\n");
    for (reply, error) in [
        (
            format!("{advanced}\nbad\n"),
            "expected full nonzero lowercase commit OID",
        ),
        (
            format!("{advanced}\nbad\nextra\n"),
            "cleanup retention inputs did not resolve to the expected object IDs",
        ),
        (
            format!("{pinned}\n"),
            "cleanup retention inputs did not resolve to the expected object IDs",
        ),
        (changed.clone(), "retained reference changed"),
        (
            format!("{pinned}\n{advanced}\n"),
            "cleanup HEAD is not a commit",
        ),
    ] {
        let mut calls = vec![];
        let result = remote.saved(|args| {
            calls.push(args.join(" "));
            Ok(reply.as_bytes().to_vec())
        });
        assert_eq!(result.unwrap_err(), error);
        assert_eq!(calls, [query(&remote_pin)]);
    }
    assert_eq!(
        remote.saved(|_| Ok(vec![255])).unwrap_err(),
        "Git output is not UTF-8"
    );
    assert_eq!(
        remote.saved(|_| Err("resolve".into())).unwrap_err(),
        "resolve"
    );
    let mut calls = vec![];
    remote
        .saved(|args| {
            calls.push(args.join(" "));
            Ok(success.as_bytes().to_vec())
        })
        .unwrap();
    assert_eq!(calls, [query(&remote_pin), ancestor.clone()]);

    assert_eq!(
        local
            .saved(|args| {
                assert_eq!(
                    args,
                    [
                        "rev-parse",
                        "--revs-only",
                        "--end-of-options",
                        target,
                        &commit
                    ]
                );
                Ok(changed.as_bytes().to_vec())
            })
            .unwrap_err(),
        "retained reference changed"
    );
    local.allow_retained_ref_advance = true;
    for failed in [Some(1), Some(2), None] {
        let mut calls = vec![];
        let result = local.saved(|args| {
            let i = calls.len();
            calls.push(args.join(" "));
            if failed == Some(i) {
                return Err(format!("ancestry {i}"));
            }
            Ok(changed.as_bytes().to_vec())
        });
        let expected = [query(target), advance.clone(), ancestor.clone()];
        assert_eq!(calls, expected[..failed.unwrap_or(2) + 1]);
        assert_eq!(
            result,
            failed.map_or(Ok(()), |i| Err(format!("ancestry {i}")))
        );
    }

    local.retention = Retention::SameTree;
    for (second, expected) in [
        (&head, Ok(())),
        (
            &pinned,
            Err("retained commit does not preserve the exact worktree tree".to_string()),
        ),
    ] {
        let mut calls = vec![];
        let result = local.saved(|args| {
            calls.push(args.join(" "));
            Ok(format!("{changed}{head}\n{second}\n").into_bytes())
        });
        assert_eq!(
            calls,
            [
                format!("{} {head}^{{tree}} {pinned}^{{tree}}", query(target)),
                advance.clone()
            ]
        );
        assert_eq!(result, expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn maintenance_retention_never_substitutes_ancestry_for_equal_trees() {
    use policy::{
        reach_commit, retained_reference_ancestor_required, retention_count, retention_proof,
    };
    assert!(retention_count(false, 2).is_ok());
    assert!(retention_count(true, 4).is_ok());
    for n in [0, 2, 3, 5] {
        assert!(retention_count(true, n).is_err());
    }
    assert!(retained_reference_ancestor_required(false, false).is_err());
    assert_eq!(retained_reference_ancestor_required(false, true), Ok(true));
    assert_eq!(reach_commit("a", "a", || panic!()), Ok(()));
    assert_eq!(
        reach_commit("a", "b", || Err("diverged".into())),
        Err("diverged".into())
    );
    assert_eq!(
        retention_proof("b", "a", None, || panic!()),
        Err("cleanup HEAD is not a commit".into())
    );
    assert!(retention_proof("a", "a", Some(("x", "y")), || panic!()).is_err());
    assert_eq!(
        retention_proof("a", "a", Some(("x", "x")), || panic!()),
        Ok(())
    );
    assert_eq!(
        retention_proof("a", "a", None, || Err("not ancestor".into())),
        Err("not ancestor".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn maintenance_unlock_brackets_the_effect_and_refuses_overlapping_inventory() {
    use policy::{guarded_unlock, recovery_index, registration_conflict, report_field};
    use std::cell::RefCell;
    assert_eq!(
        report_field(Some(""), || "missing".into()),
        Err("missing".into())
    );
    assert_eq!(report_field(Some("path"), || panic!()), Ok("path"));
    assert_eq!(
        recovery_index("a", "b", false),
        Err("reconciled index tree mismatch")
    );
    assert_eq!(
        recovery_index("a", "b", true),
        Err("index changed while releasing recovery lock")
    );
    assert_eq!(
        guarded_unlock((), || Err("before".into()), |_| panic!(), |_| panic!()),
        Err("before".into())
    );
    assert_eq!(
        guarded_unlock((), || Ok(()), |_| Err("unlock".into()), |_| panic!()),
        Err("unlock".into())
    );
    let steps = RefCell::new(Vec::new());
    let stable = || {
        let mut calls = steps.borrow_mut();
        calls.push("stable");
        if calls.len() > 1 {
            Err("original changed".into())
        } else {
            Ok(())
        }
    };
    let outcome = guarded_unlock(
        1,
        stable,
        |s| {
            steps.borrow_mut().push("unlock");
            Ok(s + 1)
        },
        |s| {
            assert_eq!(s, 2);
            steps.borrow_mut().push("inspect");
            Ok(())
        },
    );
    assert_eq!(outcome, Err("original changed".into()));
    assert_eq!(*steps.borrow(), ["stable", "unlock", "inspect", "stable"]);
    assert!(registration_conflict(true, false, true, false));
    assert!(registration_conflict(false, true, true, false));
    assert!(registration_conflict(false, false, false, true));
    assert!(!registration_conflict(false, false, true, true));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_activity_excludes_only_the_removed_parent_and_still_measures_children() {
    use std::time::{Duration, SystemTime, UNIX_EPOCH};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let parents = std::collections::BTreeSet::from([root.to_path_buf()]);
    assert_eq!(policy::activity(root, &parents).unwrap(), 0);
    let file = fs::File::create(root.join("new")).unwrap();
    let future = SystemTime::now() + Duration::from_secs(3600);
    file.set_modified(future).unwrap();
    let expected = file
        .metadata()
        .unwrap()
        .modified()
        .unwrap()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos() as u64;
    assert_eq!(policy::activity(root, &parents).unwrap(), expected);
    assert_eq!(
        policy::checkout_change_nanos(-1, 0),
        Err("invalid checkout change time")
    );
    assert!(policy::checkout_change_nanos(i64::MAX, 0).is_err());
    assert_eq!(policy::activity_timestamp(u64::MAX as u128), Ok(u64::MAX));
    assert!(policy::activity_timestamp(u64::MAX as u128 + 1).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_idle_requires_head_and_both_observation_windows() {
    use policy::{git_activity, idle_policy, recheck_idle};
    assert!(idle_policy(true, 1, b"saved/"));
    assert!(!idle_policy(false, 1, b"saved/"));
    assert!(!idle_policy(true, 0, b"saved/"));
    assert!(!idle_policy(true, 1, b"saved"));
    let now = 2_000_000_000;
    assert_eq!(recheck_idle(now, None, 1, || panic!()), Ok(false));
    assert_eq!(recheck_idle(now, Some(1), 2, || panic!()), Ok(false));
    assert_eq!(recheck_idle(now, Some(0), 2, || Ok(0)), Ok(true));
    assert_eq!(recheck_idle(now, Some(0), 2, || Ok(1)), Ok(false));
    assert_eq!(
        recheck_idle(now, Some(0), 2, || Err("scan".into())),
        Err("scan".into())
    );
    for name in ["index", "logs/HEAD"] {
        assert_eq!(
            git_activity(7, name, false, true, || panic!(), || panic!()),
            Ok(7)
        );
    }
    assert_eq!(
        git_activity(7, "HEAD", false, true, || panic!(), || "absent".into()),
        Err("absent".into())
    );
    assert_eq!(
        git_activity(7, "index", false, false, || panic!(), || "io".into()),
        Err("io".into())
    );
    assert_eq!(
        git_activity(7, "HEAD", true, false, || Ok(8), || panic!()),
        Ok(8)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn idle_cache_receipt_is_bound_even_when_the_attempt_did_not_finish() {
    use policy::{CleanupStage, active_cache, observed_cleanup_result, record_cache_receipt};
    for status in ["terminal", "retained", "active"] {
        let outcome = observed_cleanup_result(
            active_cache(status, true),
            status,
            None,
            Some("failed"),
            Some("preserved"),
        );
        assert!(matches!(outcome.stage, CleanupStage::Failed));
        assert!(!outcome.cleaned);
        let bind = |path, generation, intent| {
            record_cache_receipt(outcome.cache, outcome.cleaned, path, generation, intent)
        };
        assert!(bind(true, true, true), "{status} lost a published failure");
        assert!(!bind(false, true, true));
        assert!(!bind(true, false, true));
        assert!(!bind(true, true, false));
    }
    assert!(!record_cache_receipt(false, true, true, true, true));
    assert!(record_cache_receipt(true, true, true, true, true));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn idle_cache_retry_needs_a_bound_current_failure() {
    let mut binding = policy::CacheHistoryBinding {
        receipt_matches: true,
        result_checkout_matches: true,
        result_generation_matches: true,
        result_intent_matches: true,
        intent_checkout_matches: true,
        intent_attachment_matches: true,
        intent_generation_matches: true,
        owner_matches: true,
    };
    let check = |b: &policy::CacheHistoryBinding| {
        policy::custody_retry(b, "failed", true, 3, 3, true, true, true)
    };
    assert!(check(&binding));
    assert!(!policy::cache_history_result(&binding, "failed"));
    assert!(policy::cache_history_result(&binding, "cleaned"));
    for (status, pending, generation, path, head, saved) in [
        ("cleaned", true, 3, true, true, true),
        ("failed", false, 3, true, true, true),
        ("failed", true, 4, true, true, true),
        ("failed", true, 3, false, true, true),
        ("failed", true, 3, true, false, true),
        ("failed", true, 3, true, true, false),
    ] {
        assert!(!policy::custody_retry(
            &binding, status, pending, 3, generation, path, head, saved
        ));
    }
    binding.result_intent_matches = false;
    assert!(!check(&binding));
    binding.result_intent_matches = true;
    binding.intent_attachment_matches = false;
    assert!(!check(&binding));
    binding.intent_attachment_matches = true;
    binding.owner_matches = false;
    assert!(!check(&binding));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn idle_cache_plan_distinguishes_custody_from_a_refused_attempt() {
    use chrono_worktree::dispose_generations;
    use serde_json::{Value, json};
    let Some(root) =
        retention_child("idle_cache_plan_distinguishes_custody_from_a_refused_attempt")
    else {
        return;
    };
    let names = ["cache/", "results/"].map(String::from);
    let held = vec![names[1].clone()];
    let plan = |recovering| policy::idle_cache_plan(&root, &names, recovering);
    let receipt = root.join("exchanges-complete");
    let prepare = |frames: Value| {
        if receipt.exists() {
            assert_eq!(fs::read(&receipt).unwrap(), b"joined");
            fs::remove_file(&receipt).unwrap();
        }
        fs::write(
            root.join("exchanges.json"),
            serde_json::to_vec(&frames).unwrap(),
        )
        .unwrap();
    };
    let read = |path: &str, response: Value| json!([{"operation":"inventory","fact":{"action":"enrolled","path":path}}, response]);
    let init = json!([{"operation":"explicit-read-scopes"},{"Ok":null}]);
    let original = root.join("results/input");
    fs::create_dir(root.join("results")).unwrap();
    fs::write(&original, b"keep").unwrap();
    assert_eq!(plan(false), Ok((vec![], false)));
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    assert_eq!(plan(true), Ok((vec![], false)));
    // The previous attempt stopped after cache/. It cannot witness results/.
    let prefix = [json!({"path":"cache/","status":"verified-absent"})];
    assert_eq!(policy::held_cache_roots(&root, &names, &prefix), Ok(false));
    // Replay the actual unfiltered v0.3.0 request against the removal boundary.
    let refusal =
        "final-original publication overlaps fixture effect; retain until its owner retires it";
    prepare(json!([[{"operation":"open-removal","paths":["results"]},{"Err":refusal}]]));
    let mut previous = json!({"automatic_cleanup":true,"artifact_disposals":[]});
    let paths = names.each_ref().map(|p| root.join(p.trim_end_matches('/')));
    let start = std::time::Instant::now();
    let before = dispose_generations(&root, &names, &paths, &mut previous, None, || Ok(()));
    eprintln!("unfiltered disposal {:?} {before:?}", start.elapsed());
    assert_eq!(before, Err(format!("results/: {refusal}")));
    assert_eq!(
        previous["artifact_disposals"][0]["status"],
        "already-absent"
    );
    assert_eq!(previous["artifact_disposals"][1]["status"], "preserved");
    assert_eq!(previous["artifact_disposals"][1]["error"], refusal);
    let enrolled = read("results/input", json!({"Ok":true}));
    for _ in 0..2 {
        prepare(json!([init, enrolled]));
        let start = std::time::Instant::now();
        let observed = plan(false);
        eprintln!(
            "two roots, one current original: {:?}, {observed:?}",
            start.elapsed()
        );
        assert_eq!(
            observed,
            Ok((held.clone(), true)),
            "no cache intent is eligible"
        );
        assert!(receipt.exists());
    }
    fs::create_dir(root.join("cache")).unwrap();
    fs::write(root.join("cache/free"), b"release").unwrap();
    let free = read("cache/free", json!({"Ok":false}));
    prepare(json!([init, free, enrolled]));
    assert_eq!(plan(false), Ok((held.clone(), false)));
    prepare(json!([init, enrolled, free]));
    let reverse = [names[1].clone(), names[0].clone()];
    let (protected, defer) = policy::idle_cache_plan(&root, &reverse, false).unwrap();
    assert!(!defer);
    assert_eq!(protected, held);
    let selected = policy::cache_targets(&reverse, &protected);
    assert_eq!(selected, ["cache/"]);
    assert_eq!(policy::cache_targets(&names, &protected), selected);
    let mut report = json!({"automatic_cleanup":true,"artifact_disposals":[]});
    prepare(json!([
        [{"operation":"open-removal","paths":["cache"]},{"Ok":true}],
        [{"operation":"scoped-descriptors","offset":0},
            {"response":{"Ok":1},"marker":1,"rights":["results/input"]}],
        [{"operation":"check-removal"},{"Ok":null}]
    ]));
    assert_eq!(
        dispose_generations(
            &root,
            &selected,
            &[root.join("cache")],
            &mut report,
            None,
            || Ok(())
        ),
        Ok(())
    );
    assert!(!root.join("cache").exists());
    assert_eq!(report["artifact_disposals"][0]["status"], "verified-absent");
    prepare(json!([
        init,
        read("results/input", json!({"Err":"inventory unavailable"}))
    ]));
    assert_eq!(plan(false), Err("inventory unavailable".into()));
    prepare(json!([init, read("results/input", json!({"Ok":false}))]));
    assert_eq!(plan(false), Ok((vec![], false)));
    // A release observation never grants removal. A later refusal is still a failure.
    prepare(json!([[{"operation":"open-removal","paths":["results"]},{"Err":"protected again"}]]));
    let mut report = json!({"automatic_cleanup":true,"artifact_disposals":[]});
    assert_eq!(
        dispose_generations(
            &root,
            &names[1..],
            &[root.join("results")],
            &mut report,
            None,
            || Ok(())
        ),
        Err("results/: protected again".into())
    );
    assert_eq!(report["artifact_disposals"][0]["status"], "preserved");
    assert_eq!(fs::read(&original).unwrap(), b"keep");
    prepare(json!([init]));
    fs::rename(&original, root.join("outside")).unwrap();
    symlink("../outside", &original).unwrap();
    assert_eq!(plan(false), Ok((vec![], false)));
    assert_eq!(fs::read(root.join("outside")).unwrap(), b"keep");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn idle_cache_retry_needs_a_fresh_original_in_every_remaining_root() {
    use serde_json::json;
    let Some(root) =
        retention_child("idle_cache_retry_needs_a_fresh_original_in_every_remaining_root")
    else {
        return;
    };
    let names = ["other/", "result/"].map(String::from);
    let effects = [
        json!({"path":"other/","status":"verified-absent"}),
        json!({"path":"result/","status":"preserved","error":"original protected"}),
    ];
    let probe = || policy::held_cache_roots(&root, &names, &effects);
    fs::create_dir(root.join("result")).unwrap();
    let path = root.join("result/item");
    fs::write(&path, b"keep").unwrap();
    assert_eq!(probe(), Ok(false));
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    assert_eq!(
        policy::held_cache_roots(&root, &names, &effects[..1]),
        Ok(false)
    );
    let mut damaged = effects.clone();
    damaged[0]["status"] = json!("failed-partial-effects-possible");
    assert_eq!(policy::held_cache_roots(&root, &names, &damaged), Ok(false));
    damaged.reverse();
    assert_eq!(policy::held_cache_roots(&root, &names, &damaged), Ok(false));
    let exchange = |response| {
        let mut frames = vec![json!([{"operation":"explicit-read-scopes"},{"Ok":null}])];
        if let Some(reply) = response {
            frames.push(json!([{"operation":"inventory","fact":{"action":"enrolled","path":"result/item"}},reply]));
        }
        fs::write(
            root.join("exchanges.json"),
            serde_json::to_vec(&frames).unwrap(),
        )
        .unwrap();
    };
    let done = root.join("exchanges-complete");
    let joined = || {
        assert_eq!(fs::read(&done).unwrap(), b"joined");
        fs::remove_file(&done).unwrap();
    };
    for retained in [true, true, false] {
        exchange(Some(json!({"Ok":retained})));
        assert_eq!(probe(), Ok(retained));
        joined();
    }
    exchange(Some(json!({"Err":"inventory unavailable"})));
    assert_eq!(probe(), Err("inventory unavailable".into()));
    joined();
    exchange(None);
    fs::create_dir(root.join("other")).unwrap();
    fs::write(root.join("other/cache"), b"eligible").unwrap();
    assert_eq!(probe(), Ok(false));
    joined();
    let mut reversed_names = names.clone();
    let mut reversed_effects = effects.clone();
    reversed_names.reverse();
    reversed_effects.reverse();
    exchange(Some(json!({"Ok":true})));
    assert_eq!(
        policy::held_cache_roots(&root, &reversed_names, &reversed_effects),
        Ok(false)
    );
    joined();
    exchange(Some(json!({"Err":"inventory unavailable"})));
    assert_eq!(
        policy::held_cache_roots(&root, &reversed_names, &reversed_effects),
        Err("inventory unavailable".into())
    );
    joined();
    fs::remove_dir_all(root.join("other")).unwrap();
    exchange(None);
    fs::rename(&path, root.join("outside")).unwrap();
    symlink("../outside", &path).unwrap();
    assert_eq!(probe(), Ok(false));
    joined();
    fs::remove_file(&path).unwrap();
    assert_eq!(fs::read(root.join("outside")).unwrap(), b"keep");
    exchange(None);
    assert_eq!(probe(), Ok(false));
    joined();
    fs::remove_dir(root.join("result")).unwrap();
    exchange(None);
    assert_eq!(probe(), Ok(false));
    joined();
    symlink(".", root.join("result")).unwrap();
    exchange(None);
    assert!(probe().is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_effect_stops_at_disposal_or_error_and_rechecks_settled_ownership() {
    use policy::{clear_observation, confirm_settled, no_age_effect};
    assert_eq!(no_age_effect(true, 1, |_| panic!()), Ok(false));
    assert_eq!(no_age_effect(false, 0, |_| panic!()), Ok(false));
    assert_eq!(no_age_effect(false, 2, |i| Ok(Some(i == 1))), Ok(true));
    for result in [Ok(None), Err("no metadata".to_string())] {
        let out = no_age_effect(false, 3, |i| match i {
            0 => Ok(Some(true)),
            1 => result.clone(),
            _ => panic!("visited later root"),
        });
        assert_eq!(out, result.map(|_| false));
    }
    assert_eq!(clear_observation(true, || panic!()), Ok(()));
    assert_eq!(
        clear_observation(false, || Err("save".into())),
        Err("save".into())
    );
    assert_eq!(
        confirm_settled(false, 0, |_| panic!(), |_| panic!()),
        Ok(false)
    );
    assert_eq!(
        confirm_settled(true, 1, |s| Ok((s, false)), |_| panic!()),
        Ok(false)
    );
    assert_eq!(
        confirm_settled(
            true,
            1,
            |s| Ok((s + 1, true)),
            |s| {
                assert_eq!(s, 2);
                Err("lease".into())
            }
        ),
        Err("lease".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_snapshot_keeps_deleted_index_entries_out_and_never_rewrites_preserved_data() {
    use chrono_worktree::{read_index, snapshot};
    let root = tempfile::tempdir().unwrap();
    let patterns = [
        "a/[x]*/", "no-slash", "a//b/", "b/./c/", "../", "/x/", "z/", "z/",
    ]
    .map(|path| serde_json::json!({"path":path}));
    let mut visits = 0;
    snapshot(
        root.path(),
        &serde_json::json!({"artifacts":patterns}),
        &Default::default(),
        None,
        |args, input| {
            assert!(input.is_none());
            let mut expected = vec![
                "ls-files",
                "--others",
                "-z",
                "--",
                ".",
                ":(top,exclude,literal)a/[x]*/",
                ":(top,exclude,literal)z/",
                ":(top,exclude,literal)z/",
            ];
            if visits == 1 {
                expected.insert(2, "--exclude-standard");
            }
            assert_eq!(args, expected);
            visits += 1;
            Ok(Vec::new())
        },
    )
    .unwrap();
    assert_eq!(visits, 2);
    let oid = "a".repeat(40);
    let row = format!("100644 {oid} 0\tfile\0");
    assert!(read_index(row.repeat(2).as_bytes()).is_err());
    assert!(read_index(format!("160000 {oid} 0\tfile\0").as_bytes()).is_err());
    let staged = read_index(row.as_bytes()).unwrap();
    let config = serde_json::json!({"artifacts":[]});
    let inventory = |args: &[&str], input: Option<&[u8]>| {
        assert!(input.is_none());
        assert_eq!(args[0], "ls-files");
        Ok(Vec::new())
    };
    let saved = snapshot(root.path(), &config, &staged, None, inventory).unwrap();
    assert!(saved.is_empty());
    fs::write(root.path().join("file"), b"changed").unwrap();
    assert_eq!(
        snapshot(root.path(), &config, &staged, Some(&saved), inventory).unwrap_err(),
        "working file changed after preservation at \"file\""
    );
    assert!(policy::same_open_file(true, 1, 2, 1, 2));
    assert!(!policy::same_open_file(true, 1, 2, 1, 3));
    assert!(!policy::same_open_file(true, 1, 2, 3, 2));
    assert_eq!(
        policy::blob_output(1, vec![7], || "write".into()),
        Err("write".into())
    );
    assert_eq!(
        policy::verify_snapshot(false, || panic!()),
        Err("original index changed after preservation".into())
    );
    assert_eq!(
        policy::verify_snapshot(true, || Ok(false)),
        Err("working source changed after preservation".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn idle_snapshot_keeps_exact_ignored_artifacts_out_of_source_and_in_the_checkout() {
    use chrono_worktree::snapshot;
    use serde_json::json;
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("record");
    fs::write(&file, b"protected").unwrap();
    let declared = json!({"artifacts":[{"path":"record","tracked":false}]});
    let disposable = json!({"artifacts":[]});
    let observe = |config: &serde_json::Value, all: &[u8], visible: &[u8]| {
        snapshot(
            dir.path(),
            config,
            &Default::default(),
            None,
            |args, input| {
                assert!(
                    input.is_none(),
                    "an artifact must never be written as a blob"
                );
                match args {
                    ["ls-files", "--others", "-z", "--", "."] => Ok(all.to_vec()),
                    [
                        "ls-files",
                        "--others",
                        "--exclude-standard",
                        "-z",
                        "--",
                        ".",
                    ] => Ok(visible.to_vec()),
                    _ => panic!("unexpected snapshot command {args:?}"),
                }
            },
        )
    };
    let ignored = b"record\0";
    assert!(observe(&declared, ignored, b"").unwrap().is_empty());
    // Retirement verifies again with only the disposable subset.
    assert!(observe(&disposable, ignored, b"").is_err());
    assert_eq!(fs::read(&file).unwrap(), b"protected");
    let tracked = json!({"artifacts":[{"path":"record","tracked":true}]});
    assert!(observe(&tracked, ignored, b"").is_err());
    assert!(observe(&declared, b"record\0record.tmp\0", b"").is_err());
    assert!(observe(&declared, b"", ignored).is_err());
    fs::remove_file(&file).unwrap();
    assert!(observe(&declared, ignored, b"").is_err());
    std::os::unix::fs::symlink("elsewhere", &file).unwrap();
    assert!(observe(&declared, ignored, b"").is_err());
    fs::remove_file(&file).unwrap();
    fs::create_dir(&file).unwrap();
    fs::write(file.join("child"), b"original").unwrap();
    assert!(observe(&declared, b"record/child\0", b"").is_err());
    assert!(observe(&declared, ignored, b"").is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_retained_ref_creation_requires_direct_absence() {
    use policy::{branch_lookup, direct_commit, retained_identity, store_snapshot};
    assert!(branch_lookup(0, || panic!(), |_| panic!()).is_err());
    assert_eq!(branch_lookup(1, || Ok(0), |_| panic!()), Ok(false));
    assert_eq!(branch_lookup(1, || Ok(1), |_| panic!()), Ok(true));
    assert_eq!(
        branch_lookup(1, || Ok(128), |n| n.to_string()),
        Err("128".into())
    );
    assert_eq!(
        branch_lookup(1, || Err("lookup".into()), |_| panic!()),
        Err("lookup".into())
    );
    assert_eq!(direct_commit(0, || panic!()), Ok(false));
    assert_eq!(direct_commit(1, || Err("oid".into())), Err("oid".into()));
    assert!(!retained_identity("abc", "abd"));
    assert!(retained_identity("abc", "abc"));
    assert_eq!(
        store_snapshot("head", true, |s| Ok(s.into()), |_| panic!()),
        Ok("head".into())
    );
    assert_eq!(
        store_snapshot("index", false, |_| panic!(), |s| Err(s.into())),
        Err("index".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn separate_idle_index_and_working_bytes_and_refuse_unreadable_custody() {
    use chrono_worktree::{read_index, snapshot};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("file"), b"B").unwrap();
    fs::write(root.join("new"), b"C").unwrap();
    let blob = |byte: u8| {
        hex::encode(Sha256::digest([
            b'b', b'l', b'o', b'b', b' ', b'1', 0, byte,
        ]))
    };
    let index = read_index(format!("100644 {} 0\tfile\0", blob(b'A')).as_bytes()).unwrap();
    assert!(read_index(format!("100644 {} 2\tfile\0", blob(b'A')).as_bytes()).is_err());
    let config = serde_json::json!({"artifacts":[]});
    let mut git = |args: &[&str], input: Option<&[u8]>| match (args, input) {
        (["ls-files", "--others", "-z", "--", "."], None)
        | (
            [
                "ls-files",
                "--others",
                "--exclude-standard",
                "-z",
                "--",
                ".",
            ],
            None,
        ) => Ok(b"new\0".to_vec()),
        (["hash-object", "-w", "--no-filters", "--stdin"], Some([c @ (b'B' | b'C')])) => {
            Ok(blob(*c).into_bytes())
        }
        (["cat-file", "blob", oid], None) if *oid == blob(b'B') => Ok(vec![b'B']),
        (["cat-file", "blob", oid], None) if *oid == blob(b'C') => Ok(vec![b'C']),
        _ => panic!("unexpected git call {args:?} {input:?}"),
    };
    let source = snapshot(root, &config, &index, None, &mut git).unwrap();
    let visible = serde_json::json!({"artifacts":[{"path":"new","tracked":false}]});
    assert_eq!(
        snapshot(root, &visible, &index, None, &mut git).unwrap(),
        source
    );
    assert_eq!(
        source,
        read_index(
            format!(
                "100644 {} 0\tfile\0100644 {} 0\tnew\0",
                blob(b'B'),
                blob(b'C')
            )
            .as_bytes()
        )
        .unwrap()
    );
    assert_eq!(
        snapshot(root, &config, &index, Some(&source), &mut git).unwrap(),
        source
    );
    for fail in ["hash-object", "cat-file", "ignored"] {
        let result = snapshot(root, &config, &index, None, |args, input| {
            if args[0] == fail {
                if fail == "hash-object" {
                    return Err("write failed".into());
                }
                return Ok(vec![0]);
            }
            if fail == "ignored" && args.contains(&"--exclude-standard") {
                return Ok(vec![]);
            }
            git(args, input)
        });
        assert!(result.is_err());
    }
    fs::write(root.join("file"), b"D").unwrap();
    assert!(snapshot(root, &config, &index, Some(&source), git).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_policy_routes_first_error_before_reuse_or_deletion() {
    use policy::{AgePolicy, age_decision};
    use serde_json::json;
    let created:AgePolicy=serde_json::from_value(json!({"reuse_after_seconds":3,"delete_after_seconds":7,"preserved_branch_prefix":"history/"})).unwrap();
    let idle: AgePolicy =
        serde_json::from_value(json!({"idle_after_seconds":9,"preserved_branch_prefix":"idle/"}))
            .unwrap();
    assert_eq!(created.prefix(), "history/");
    assert_eq!(idle.prefix(), "idle/");
    for policy in [&created, &idle] {
        policy.validate(true).unwrap();
        assert!(policy.validate(false).is_err());
        assert_eq!(
            age_decision(
                Some(policy),
                true,
                false,
                || Err("marker".into()),
                |_| panic!(),
                || panic!()
            ),
            Err("marker".into())
        );
    }
    for (seconds, deleting) in [(3u128, false), (7, true)] {
        for offset in [0, 1] {
            assert_eq!(
                age_decision(
                    Some(&created),
                    true,
                    deleting,
                    || Ok(()),
                    |_| panic!(),
                    || Ok(seconds * 1_000_000_000 + offset)
                ),
                Ok(offset == 1)
            );
        }
    }
    assert_eq!(
        age_decision(
            Some(&created),
            true,
            true,
            || Ok(()),
            |_| panic!(),
            || Err("creation unknown".into())
        ),
        Err("creation unknown".into())
    );
    assert_eq!(
        age_decision(
            Some(&idle),
            true,
            true,
            || Ok(()),
            |s| Ok(s == 9),
            || panic!()
        ),
        Ok(true)
    );
    assert_eq!(
        age_decision(None, true, true, || panic!(), |_| panic!(), || panic!()),
        Ok(false)
    );
    assert_eq!(
        age_decision(
            Some(&idle),
            false,
            true,
            || panic!(),
            |_| panic!(),
            || panic!()
        ),
        Ok(false)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn age_rows_stop_before_reading_past_the_first_error() {
    let mut input = ["first", "second", "unread"].into_iter();
    let result = policy::walk_directory(policy::AgeRows(&mut input), 0, |n, row| {
        if n == 0 {
            assert_eq!(row, "first");
            Ok(1)
        } else {
            assert_eq!(row, "second");
            Err("unreadable".into())
        }
    });
    assert_eq!(result, Err("unreadable".into()));
    assert_eq!(input.next(), Some("unread"));
    let values: Vec<_> = (0..257).collect();
    let sizes = policy::walk_directory(
        policy::AgeRows(values.chunks(128)),
        Vec::new(),
        |mut sizes, rows| {
            sizes.push(rows.len());
            Ok(sizes)
        },
    )
    .unwrap();
    assert_eq!(sizes, [128, 128, 1]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn idle_observes_in_place_writes_below_an_old_directory_without_following_links() {
    use chrono_worktree::last_write;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("sub")).unwrap();
    symlink(root, root.join("loop")).unwrap();
    for n in 0..512 {
        fs::write(root.join(format!("sub/{n}")), b"A").unwrap();
    }
    let file = fs::File::open(root.join("sub/0")).unwrap();
    let future = std::time::SystemTime::now() + std::time::Duration::from_secs(3600);
    file.set_modified(future).unwrap();
    let start = std::time::Instant::now();
    let last = last_write(root).unwrap();
    use std::io::Write;
    writeln!(
        std::io::stderr(),
        "idle scan 512 files, two directories, one symlink in {:?}",
        start.elapsed()
    )
    .unwrap();
    assert_eq!(
        last as u128,
        file.metadata()
            .unwrap()
            .modified()
            .unwrap()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    assert!(last_write(&root.join("missing")).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn manifest_locks_only_for_apply_and_preserves_each_error() {
    use policy::{Decision, manifest_dispatch, manifest_input, registered_entry};
    assert_eq!(
        manifest_input(false, || panic!(), || Ok(7)),
        Ok((None::<u8>, 7))
    );
    assert_eq!(
        manifest_input(true, || Err::<u8, _>("lock".into()), || panic!()),
        Err::<(Option<u8>, u8), _>((74, "lock".into()))
    );
    assert_eq!(
        manifest_input(true, || Ok(3), || Err::<u8, _>("read".into())),
        Err((64, "read".into()))
    );
    let preview = registered_entry(false, || Ok(()), || panic!(), |_: (), _: ()| panic!());
    assert!(matches!(preview, Ok(Decision::Selected)));
    let busy = registered_entry(true, || panic!(), || Ok(None), |_: (), _: ()| panic!());
    assert!(matches!(busy,Ok(Decision::Keep(s)) if s=="initialization_in_progress"));
    for reason in [
        "repository_identity",
        "nested_worktree",
        "foreign_repository",
        "git_backlink",
        "registration_changed",
        "disk",
    ] {
        let outcome = registered_entry(
            true,
            || panic!(),
            || Ok(Some((1, 2))),
            |a, b| {
                assert_eq!((a, b), (1, 2));
                Err(reason.into())
            },
        );
        if reason == "disk" {
            assert!(matches!(outcome,Err(s) if s==reason));
        } else {
            assert!(matches!(outcome,Ok(Decision::Keep(s)) if s==reason));
        }
    }
    for (nested, main, old, reason) in [
        (true, true, true, "nested_worktree"),
        (false, true, true, "main_worktree"),
        (false, false, false, "too_recent"),
    ] {
        assert!(
            matches!(manifest_dispatch(nested,main,None::<()>,old,true,|_,_|panic!(),||panic!()),Ok(Decision::Keep(s)) if s==reason)
        );
    }
    assert!(matches!(
        manifest_dispatch(
            false,
            false,
            None::<()>,
            true,
            false,
            |_, _| panic!(),
            || panic!()
        ),
        Ok(Decision::Selected)
    ));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn manifest_rejects_path_and_timestamp_changes_before_unlink() {
    use policy::{manifest_root, remove_entry};
    let original = (1, 2, 3, 4);
    for observed in [(0, 2, 3, 4), (1, 0, 3, 4), (1, 2, 0, 4), (1, 2, 3, 0)] {
        assert_eq!(
            remove_entry(
                true,
                false,
                original,
                observed,
                false,
                || panic!(),
                || panic!()
            ),
            Err("temporary entry changed before removal".into())
        );
    }
    for (same, link) in [(false, false), (true, true)] {
        assert!(
            remove_entry(
                same,
                link,
                original,
                original,
                true,
                || panic!(),
                || panic!()
            )
            .is_err()
        );
    }
    assert_eq!(
        remove_entry(
            true,
            false,
            original,
            original,
            true,
            || Err("tree".into()),
            || panic!()
        ),
        Err("tree".into())
    );
    assert_eq!(
        remove_entry(
            true,
            false,
            original,
            original,
            false,
            || panic!(),
            || Err("file".into())
        ),
        Err("file".into())
    );
    assert_eq!(
        manifest_root(None, true, false, || Ok((1, false))),
        Err("resolved root must be /tmp or under it".into())
    );
    assert_eq!(
        manifest_root::<u8, _>(Some("--root"), false, false, || panic!()),
        Err("missing value for --root".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn legacy_disposal_stops_before_git_on_lease_identity_or_repair_failure() {
    use policy::{guarded_disposal, legacy_delete, legacy_due, removal_confirmed, repair_pointer};
    use std::cell::RefCell;
    for stop in 0..=5 {
        let visits = RefCell::new(Vec::new());
        let call = |i: i32| {
            visits.borrow_mut().push(i);
            if stop == i {
                Err(i.to_string())
            } else {
                Ok(())
            }
        };
        let out = guarded_disposal(
            true,
            || call(0),
            || call(1),
            || call(2),
            || call(3),
            || call(4).map(|_| ("removed", "ok")),
        );
        assert_eq!(visits.into_inner(), (0..=stop.min(4)).collect::<Vec<_>>());
        assert_eq!(
            out,
            if stop == 5 {
                Ok(("removed", "ok"))
            } else {
                Err(stop.to_string())
            }
        );
    }
    assert_eq!(
        guarded_disposal(
            false,
            || panic!(),
            || panic!(),
            || panic!(),
            || panic!(),
            || panic!()
        ),
        Ok(("retained", "head_not_older_than_6h"))
    );
    assert_eq!(
        repair_pointer(false, || panic!(), || panic!(), || panic!()),
        Ok(())
    );
    assert_eq!(
        repair_pointer(true, || Ok(true), || panic!(), || panic!()),
        Ok(())
    );
    assert_eq!(
        repair_pointer(true, || Ok(false), || Err("create".into()), || panic!()),
        Err("create".into())
    );
    assert_eq!(
        repair_pointer(true, || Ok(false), || Ok(()), || Err("changed".into())),
        Err("changed".into())
    );
    assert_eq!(
        legacy_delete(
            true,
            false,
            |n| {
                assert_eq!(n, 1800);
                Ok(())
            },
            || panic!()
        ),
        Ok(())
    );
    for (named, force) in [(true, true), (false, false)] {
        assert_eq!(
            legacy_delete(named, force, |_| panic!(), || Err("git".into())),
            Err("git".into())
        );
    }
    assert!(removal_confirmed(false, true, || panic!()).is_err());
    assert!(removal_confirmed(true, false, || Ok(true)).is_err());
    assert_eq!(legacy_due(None, 10, || panic!()), Ok(true));
    assert_eq!(legacy_due(Some((20, false)), 10, || Ok(10)), Ok(false));
    assert_eq!(legacy_due(Some((20, true)), 10, || Ok(10)), Ok(true));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn legacy_queue_consumes_only_matching_requests_after_success() {
    use policy::{consume_request, explicit_item, maintenance_output, settle_requests};
    assert_eq!(consume_request(1, 2, Ok(None), || panic!()), Ok(()));
    for observed in [(2, 2), (1, 3)] {
        assert_eq!(
            consume_request(1, 2, Ok(Some(observed)), || panic!()),
            Err("queued event identity changed".into())
        );
    }
    assert_eq!(
        consume_request(1, 2, Ok(Some((1, 2))), || Err("unlink".into())),
        Err("unlink".into())
    );
    assert_eq!(
        settle_requests(74, 2, || Ok(()), || panic!()),
        Ok(("failed", 0))
    );
    assert_eq!(
        settle_requests(0, 2, || Err("lease".into()), || panic!()),
        Err("lease".into())
    );
    assert_eq!(
        settle_requests(0, 2, || Ok(()), || Err("unlink".into())),
        Err("unlink".into())
    );
    assert_eq!(
        settle_requests(0, 2, || Ok(()), || Ok(())),
        Ok(("succeeded", 2))
    );
    assert_eq!(
        maintenance_output(Ok((true, "report")), ""),
        (1, "report", "")
    );
    assert_eq!(maintenance_output(Err("error"), ""), (1, "", "error"));
    assert_eq!(
        explicit_item(true, Err("nested_worktree".into())).0,
        "identity_refused"
    );
    assert_eq!(
        explicit_item(false, Err("nested_worktree".into())).0,
        "failed"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn physical_segments_follow_only_missing_links_with_remaining_depth() {
    use policy::{checked_component, path_segment, relative_input};
    assert!(relative_input(b"a/b", || true));
    assert!(!relative_input(b"../a", || false));
    for value in [b"".as_slice(), b"a\nb", b"a\0b", b"a\rb", b"a\\b"] {
        assert!(!relative_input(value, || panic!()));
    }
    assert_eq!(
        checked_component(Err((true, "absent".into())), || panic!()),
        Ok(())
    );
    assert_eq!(
        checked_component(Ok(true), || "link".into()),
        Err("link".into())
    );
    assert_eq!(
        path_segment(
            1,
            Err((false, "io")),
            0,
            |_| panic!(),
            |_, _| panic!(),
            || panic!()
        ),
        Err("io")
    );
    assert_eq!(
        path_segment(
            1,
            Err((true, "missing")),
            40,
            |_| false,
            |_, _| panic!(),
            || panic!()
        ),
        Ok(1)
    );
    assert_eq!(
        path_segment(
            1,
            Err((true, "missing")),
            40,
            |_| true,
            |_, _| panic!(),
            || "depth"
        ),
        Err("depth")
    );
    assert_eq!(
        path_segment(
            1,
            Err((true, "missing")),
            39,
            |_| true,
            |_, n| Ok(n),
            || panic!()
        ),
        Ok(40)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn ignored_custody_rejects_unsafe_entries_and_incomplete_trees() {
    use policy::{
        blob_count, custody_identity, ignored_mode, metadata_copy, stored_tree, tree_insert,
        verify_ignored_ref,
    };
    assert!(ignored_mode("outside", false, || panic!()).is_err());
    assert!(ignored_mode("link", true, || Ok((false, 0o777))).is_err());
    assert_eq!(ignored_mode("a", true, || Ok((true, 0o600))), Ok("100644"));
    for bit in [0o100, 0o010, 0o001] {
        assert_eq!(ignored_mode("x", true, || Ok((true, bit))), Ok("100755"));
    }
    assert!(custody_identity(false, || panic!()).is_err());
    assert!(custody_identity(true, || Ok(false)).is_err());
    assert_eq!(custody_identity(true, || Ok(true)), Ok(()));
    assert!(blob_count(64, 63).is_err());
    assert!(blob_count(1, 2).is_err());
    assert_eq!(blob_count(64, 64), Ok(()));
    assert_eq!(
        tree_insert((), None::<u8>, |_, _| panic!(), |_| true),
        Err("duplicate retained file".into())
    );
    assert_eq!(
        tree_insert((), Some(1), |_, _| Err("child".into()), |_| panic!()),
        Err("child".into())
    );
    assert_eq!(
        stored_tree(128, "git", "", |_| panic!()),
        Err("could not store retained file tree: git".into())
    );
    assert_eq!(
        stored_tree(0, "", "bad", |s| Err(s.into())),
        Err("bad".into())
    );
    assert!(metadata_copy(false, false, || panic!(), || panic!()).is_err());
    assert_eq!(
        metadata_copy(true, false, || panic!(), || Err("recurse".into())),
        Err("recurse".into())
    );
    assert!(verify_ignored_ref("changed", "saved").is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recovery_stops_at_first_failure_before_relocating_source() {
    use policy::{intent_matches, move_residue, preserve_residue, recovery_path};
    use std::cell::RefCell;
    assert_eq!(
        recovery_path(Err((true, "missing".into()))),
        Ok(Some(false))
    );
    assert_eq!(
        recovery_path(Err((false, "denied".into()))),
        Err("denied".into())
    );
    assert_eq!(recovery_path(Ok(false)), Ok(None));
    assert_eq!(
        intent_matches(false, true, || panic!(), || panic!()),
        Ok(false)
    );
    assert_eq!(
        intent_matches(true, true, || Ok(false), || panic!()),
        Ok(false)
    );
    assert_eq!(
        intent_matches(true, false, || Ok(true), || panic!()),
        Ok(true)
    );
    for stop in 0..=5 {
        let seen = RefCell::new(Vec::new());
        let step = |i| {
            seen.borrow_mut().push(i);
            if stop == i {
                Err(format!("stage {i}"))
            } else {
                Ok(())
            }
        };
        let out = preserve_residue(
            true,
            || step(0),
            || step(1).map(|_| true),
            || step(2),
            || step(3),
            || step(4),
        );
        assert_eq!(seen.into_inner(), (0..=stop.min(4)).collect::<Vec<_>>());
        assert_eq!(
            out,
            if stop < 5 {
                Err(format!("stage {stop}"))
            } else {
                Ok(())
            }
        );
    }
    assert!(
        preserve_residue(
            true,
            || Ok(()),
            || Ok(false),
            || panic!(),
            || panic!(),
            || panic!()
        )
        .is_err()
    );
    assert_eq!(
        preserve_residue(
            false,
            || Ok(()),
            || Ok(true),
            || Ok(()),
            || Ok(()),
            || panic!()
        ),
        Ok(())
    );
    assert!(move_residue(false, || panic!(), || panic!()).is_err());
    assert!(move_residue(true, || Ok(false), || panic!()).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn deletion_is_unreachable_on_drift_or_failed_intent_and_needs_confirmation() {
    use policy::{
        confirm_removal, preview_or_store, recorded_removal, unchanged_source, unregister_checkout,
    };
    for (leased, attached, pending) in [
        (false, true, false),
        (true, false, false),
        (true, true, true),
    ] {
        assert!(unregister_checkout(leased, attached, pending, || panic!()).is_err());
    }
    assert_eq!(
        unregister_checkout(true, true, false, || Err("git".into())),
        Err("git".into())
    );
    assert_eq!(
        recorded_removal(|| Err("sync".into()), || panic!()),
        Err("sync".into())
    );
    assert_eq!(
        recorded_removal(|| Ok(()), || Err("git".into())),
        Err("git".into())
    );
    assert_eq!(
        preview_or_store(true, || Ok(()), || Ok(()), || panic!()),
        Ok(None::<u8>)
    );
    assert_eq!(
        preview_or_store(false, || panic!(), || panic!(), || Ok(7)),
        Ok(Some(7))
    );
    assert_eq!(
        unchanged_source("h", "h", "b", "b", true, Some("old"), None),
        (true, true)
    );
    assert_eq!(
        unchanged_source("h", "h", "b", "c", true, Some("a"), Some("a")),
        (false, false)
    );
    assert!(confirm_removal((), false, true, |_| panic!(), |_| panic!()).is_err());
    assert!(confirm_removal((), true, false, |s| Ok((s, true)), |_| panic!()).is_err());
    assert!(confirm_removal((), true, false, |s| Ok((s, false)), |_| Ok(false)).is_err());
    assert_eq!(
        confirm_removal(1, false, false, |s| Ok((s + 1, false)), |s| Ok(s == 2)),
        Ok(())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cleanup_checks_the_first_marker_and_each_index_record() {
    use policy::{
        age_retention, observation_limit, preview_admin, preview_item, source_status, unfinished,
    };
    let names = ["lock", "merge", "later"];
    assert_eq!(
        unfinished(&names, |s| match s {
            "lock" => Ok(false),
            "merge" => Ok(true),
            _ => panic!(),
        }),
        Ok(Some("merge"))
    );
    assert_eq!(
        unfinished(&names, |s| match s {
            "lock" => Err("read".into()),
            _ => panic!(),
        }),
        Err("read".into())
    );
    assert_eq!(
        source_status(b"H a\0s b\0", || panic!()),
        Ok(Some("index contains hidden, unmerged, or sparse paths"))
    );
    assert_eq!(
        source_status(b"\0H a\0H b\0", || Ok(true)),
        Ok(Some("pending tracked or untracked source"))
    );
    assert_eq!(source_status(b"H h\0", || Ok(false)), Ok(None));
    assert!(observation_limit(0).is_err());
    assert!(observation_limit(67108865).is_err());
    assert_eq!(observation_limit(67108864), Ok(67108864));
    assert_eq!(
        age_retention(16, 10, 5, 7),
        Some("HEAD age below configured host removal threshold")
    );
    assert_eq!(age_retention(18, 10, 5, 7), None);
    assert_eq!(
        preview_item(false, 16, false, 6, || Ok(10)).unwrap().0,
        "retained"
    );
    assert_eq!(
        preview_item(false, 16, true, 6, || Ok(10)).unwrap().0,
        "would_remove"
    );
    assert!(preview_item(true, 16, true, 6, || panic!()).is_err());
    assert!(preview_admin::<(), _>(true, || panic!()).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn force_and_legacy_require_the_requested_scope_and_keep_display_labels_separate() {
    use policy::{lane_action, lane_dispatch, lane_request, legacy_request, receipt_error};
    let args = [
        "--legacy",
        "--host-root",
        "root",
        "--base",
        "HEAD",
        "--report-base",
        "label",
        "--force",
    ]
    .map(String::from);
    assert_eq!(
        lane_request(&args),
        Some(("root", "HEAD", "label", true, true))
    );
    assert!(lane_request(&args[..7]).is_none());
    assert_eq!(
        lane_request(&args[1..7]),
        Some(("root", "HEAD", "label", false, false))
    );
    assert_eq!(
        lane_dispatch(false, false, || panic!(), || panic!(), || Ok(1)),
        Ok(1)
    );
    assert_eq!(
        lane_dispatch(false, true, || panic!(), || Ok(2), || panic!()),
        Ok(2)
    );
    assert_eq!(
        lane_dispatch(true, true, || Ok(3), || panic!(), || panic!()),
        Ok(3)
    );
    let words = [
        "sweep-expired",
        "--legacy",
        "--host-root",
        "root",
        "--base",
        "HEAD",
        "--report-base",
        "label",
    ]
    .map(String::from);
    assert_eq!(
        legacy_request(&words),
        Ok(("root", None, Some("HEAD"), false))
    );
    assert!(legacy_request(&words[..7]).is_err());
    assert_eq!(
        receipt_error(Err::<String, _>("bad".into()), true, false, |_| panic!()),
        Err("bad".into())
    );
    assert_eq!(
        receipt_error(Err("bad".into()), true, true, |s| s),
        Ok("bad".to_string())
    );
    assert_eq!(
        lane_action(Some("retained"), Some("HEAD age below removal threshold")),
        ("skipped", Some("head_not_older_than_6h"))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn request_acknowledgement_requires_complete_verification_and_deletion() {
    use policy::{event_candidate, event_identity, event_name, event_pass, finish_events};
    use std::cell::RefCell;
    assert!(event_name(b"ABCDEF1234567890abcdef0123456789"));
    for bytes in [&[b'0'; 31][..], &[b'0'; 33], &[b'G'; 32], &[0xff; 32]] {
        assert!(!event_name(bytes));
    }
    assert!(event_candidate(true, 0, 1));
    assert!(!event_candidate(false, 0, 1));
    assert!(!event_candidate(true, 1, 1));
    assert!(!event_candidate(true, 0, 2));
    for (dev, ino, file, len) in [
        (2, 7, true, 0),
        (1, 8, true, 0),
        (1, 7, false, 0),
        (1, 7, true, 1),
    ] {
        assert_eq!(
            event_identity(1, 7, dev, ino, file, len),
            Err("queued event identity changed".into())
        );
    }
    let attempt = |fail: &str| {
        let log = RefCell::new(Vec::new());
        let entries = [1u64, 2, 3];
        let result = finish_events(
            fail != "round",
            entries.len(),
            |count| {
                log.borrow_mut().push(count as i32);
                if (count == 0 && fail == "start") || (count > 0 && fail == "end") {
                    Err("status".into())
                } else {
                    Ok(())
                }
            },
            || {
                event_pass(&entries, |&i| {
                    log.borrow_mut().push(10 + i as i32);
                    let observed = if fail == "identity" && i == 2 { 4 } else { i };
                    event_identity(1, i, 1, observed, true, 0)
                })
            },
            || {
                event_pass(&entries, |&i| {
                    log.borrow_mut().push(20 + i as i32);
                    if fail == "unlink" && i == 2 {
                        Err("unlink".into())
                    } else {
                        Ok(())
                    }
                })
            },
        );
        (result, log.into_inner())
    };
    assert_eq!(attempt("round"), (Ok(0), vec![0]));
    assert_eq!(attempt("start"), (Err("status".into()), vec![0]));
    assert_eq!(
        attempt("identity"),
        (Err("queued event identity changed".into()), vec![0, 11, 12])
    );
    assert_eq!(
        attempt("unlink"),
        (Err("unlink".into()), vec![0, 11, 12, 13, 21, 22])
    );
    assert_eq!(
        attempt("end"),
        (Err("status".into()), vec![0, 11, 12, 13, 21, 22, 23, 3])
    );
    assert_eq!(attempt("none"), (Ok(3), vec![0, 11, 12, 13, 21, 22, 23, 3]));
    assert_eq!(
        finish_events(
            true,
            0,
            |n| {
                assert_eq!(n, 0);
                Ok(())
            },
            || panic!(),
            || panic!()
        ),
        Ok(0)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn only_workers_consume_requests_after_a_stable_round() {
    use policy::{
        Selection, cleanup_modes, cleanup_request, complete_round, open_queue, round_items,
    };
    let args = ["host-maintenance", "--host-root", "/primary"].map(String::from);
    let (op, root, selection, base) = cleanup_request(&args).unwrap();
    assert_eq!((root, base), ("/primary", Some("HEAD")));
    assert_eq!(cleanup_modes(op, selection, 21600), (true, false, false, 0));
    assert_eq!(
        cleanup_modes("clean-lanes", Selection::Expired, 21600),
        (false, false, false, 21600)
    );
    assert_eq!(
        cleanup_modes("preview-expired", Selection::Expired, 21600),
        (false, false, true, 0)
    );
    assert_eq!(
        cleanup_modes("remove-named", Selection::Names("x"), 21600),
        (false, true, false, 0)
    );
    assert!(cleanup_request(&args[..2]).is_err());
    assert_eq!(open_queue(false, || panic!()), Ok(None::<u8>));
    let queue = open_queue(true, || Ok(5)).unwrap();
    assert_eq!(
        complete_round(None::<u8>, 0, || panic!(), |_, _| panic!()),
        Ok(None)
    );
    assert_eq!(
        complete_round(queue, 0, || Err("lease".into()), |_, _| panic!()),
        Err("lease".into())
    );
    for (explicit, fail, expected) in [(true, true, 74), (true, false, 73), (false, false, 0)] {
        let (items, code) = round_items(10, 3, explicit, |state, i| {
            (state + i, (state, i), i != 1, fail && i == 1)
        });
        assert_eq!(items, [(10, 0), (10, 1), (11, 2)]);
        assert_eq!(code, expected);
        assert_eq!(
            complete_round(
                queue,
                code,
                || Ok(()),
                |n, success| {
                    assert_eq!(success, expected == 0);
                    Ok(if success { n } else { 0 })
                }
            ),
            Ok(Some(if expected == 0 { 5 } else { 0 }))
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn named_batch_keeps_the_first_refusal_and_all_observations() {
    use policy::{name_batch, name_outcome};
    assert_eq!(
        name_batch(0, |_| panic!()),
        (Err::<Vec<usize>, _>(64), Vec::<usize>::new())
    );
    assert_eq!(
        name_batch(2, |i| (Ok(i + 1), i)),
        (Ok(vec![1, 2]), vec![0, 1])
    );
    let observed = [
        (1, false, false),
        (2, false, false),
        (0, false, false),
        (1, true, true),
        (1, false, true),
    ];
    let (targets, items) = name_batch(observed.len(), |i| {
        let (count, main, caller) = observed[i];
        let (code, _, reason) = name_outcome(count, main, caller);
        ((code == 0).then_some(i).ok_or(code), (code, reason))
    });
    assert_eq!(targets, Err(66));
    assert_eq!(
        items.iter().map(|item| item.0).collect::<Vec<_>>(),
        [0, 66, 65, 67, 67]
    );
    assert_eq!(items[3].1, "the main checkout cannot be removed");
    assert_eq!(items[4].1, "the invoking checkout cannot be removed");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cleanup_rechecks_identity_before_resolving_or_writing() {
    use policy::{
        bare_directories, bare_fields, check_retained, cleanup_policy, physical_directory,
        prepare_retained, saved_ancestry,
    };
    assert_eq!(
        bare_fields(&["true", "/main", "/metadata"]),
        Ok(("/main", "/metadata"))
    );
    assert!(bare_fields(&["true", "/main"]).is_err());
    assert!(bare_fields(&["false", "/main", "/metadata"]).is_err());
    assert!(bare_directories::<u8, _>(false, true, || panic!()).is_err());
    assert!(bare_directories(true, true, || Ok((1, false))).is_err());
    assert_eq!(
        cleanup_policy(b"v2", b"v1", Some("main"), |_| panic!()),
        Err("cleanup checkout or committed policy changed".into())
    );
    assert_eq!(cleanup_policy(b"v1", b"v1", None, |_| panic!()), Ok(()));
    assert_eq!(
        cleanup_policy(b"v1", b"v1", Some("main"), |b| Err(b.into())),
        Err("main".into())
    );
    assert_eq!(saved_ancestry(Some("old"), "head", || panic!()), Ok(false));
    for (code, expected) in [
        (0, Ok(true)),
        (1, Ok(false)),
        (
            128,
            Err("cannot verify saved allocation ancestry: bad".into()),
        ),
    ] {
        assert_eq!(
            saved_ancestry(Some("head"), "head", || Ok((code, "bad".into()))),
            expected
        );
    }
    assert_eq!(physical_directory(true, 3, 7), Ok((3, 7)));
    assert!(physical_directory(false, 3, 7).is_err());
    assert_eq!(prepare_retained(0, || panic!()), Ok(()));
    assert_eq!(
        prepare_retained(1, || Err("conflict".into())),
        Err("conflict".into())
    );
    assert!(prepare_retained(128, || panic!()).is_err());
    assert!(check_retained(0, "head", || panic!()).is_err());
    assert!(check_retained(1, "head", || Ok("other".into())).is_err());
    assert_eq!(check_retained(1, "head", || Ok("head".into())), Ok(()));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn removal_keeps_the_clock_and_first_observation_error_before_intent() {
    use policy::{intent_directories, persist_intent, removal_age};
    use std::time::{SystemTime, UNIX_EPOCH};
    let seconds = || {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs()
    };
    let before = seconds();
    let now = policy::now_seconds().unwrap();
    assert!((before..=seconds()).contains(&now));
    assert_eq!(removal_age(true, || panic!(), || panic!(), 2, 7), Ok(None));
    assert_eq!(
        removal_age(false, || Err("clock".into()), || panic!(), 2, 7),
        Err("clock".into())
    );
    assert_eq!(
        removal_age(false, || Ok(12), || Err("git".into()), 2, 7),
        Err("git".into())
    );
    let age = |n| removal_age(false, || Ok(n), || Ok(10), 2, 7).unwrap();
    assert_eq!(age(12), Some("HEAD age below removal threshold"));
    assert_eq!(
        age(17),
        Some("HEAD age below configured host removal threshold")
    );
    assert_eq!(age(18), None);
    assert_eq!(
        intent_directories(Err::<usize, _>("checkout"), || panic!()),
        Err("checkout")
    );
    assert_eq!(intent_directories(Ok(1), || Err("admin")), Err("admin"));
    assert_eq!(
        persist_intent(Err::<u8, _>("write"), |_| panic!(), |_| panic!()),
        Err("write")
    );
    assert_eq!(
        persist_intent(
            Ok(4),
            |f| {
                assert_eq!(*f, 4);
                Err("sync")
            },
            |_| panic!()
        ),
        Err("sync")
    );
    assert_eq!(
        persist_intent(
            Ok(3),
            |_| Ok(()),
            |f| {
                assert_eq!(f, 3);
                Err("publish")
            }
        ),
        Err("publish")
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn removal_intent_publishes_both_physical_identities_before_any_disposal() {
    use serde_json::{Value, json};
    use std::os::unix::fs::MetadataExt;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let path = root.join("checkout");
    let admin = root.join("registration");
    fs::create_dir(&path).unwrap();
    fs::create_dir(&admin).unwrap();
    let intent = admin.join("chrono-worktree-host-removal.json");
    let id = |p: &std::path::Path| {
        let meta = p.metadata().unwrap();
        [meta.dev(), meta.ino()]
    };
    let capture = || policy::RemovalIntent::new(&path, &admin, COMMIT, "kept", Some("ignored"));
    let saved = capture().unwrap();
    let expected = json!({"path":path,"head":COMMIT,"retained_head":"kept","ignored_ref":"ignored",
                        "checkout_identity":id(&path),"registration_identity":id(&admin)});
    policy::recorded_removal(
        || saved.save(&admin),
        || {
            assert_eq!(
                serde_json::from_slice::<Value>(&fs::read(&intent).unwrap()).unwrap(),
                expected
            );
            Err("remove".into())
        },
    )
    .unwrap_err();
    let before = fs::read(&intent).unwrap();
    let retained = admin.join("retained");
    fs::rename(&intent, &retained).unwrap();
    symlink(&retained, &intent).unwrap();
    assert!(policy::recorded_removal(|| saved.save(&admin), || panic!()).is_err());
    assert_eq!(fs::read(&retained).unwrap(), before);
    fs::remove_file(&intent).unwrap();
    fs::create_dir(&intent).unwrap();
    assert!(policy::recorded_removal(|| saved.save(&admin), || panic!()).is_err());
    assert_eq!(fs::read_dir(&admin).unwrap().count(), 2);
    fs::rename(&path, root.join("old")).unwrap();
    fs::create_dir(&path).unwrap();
    assert_ne!(expected["checkout_identity"], json!(id(&path)));
    assert!(capture().is_ok());
    assert!(policy::RemovalIntent::new(&retained, &admin, COMMIT, "kept", None).is_err());
    assert!(policy::RemovalIntent::new(&path, &retained, COMMIT, "kept", None).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn exact_removal_never_falls_back_to_another_directory_or_commit() {
    use chrono_worktree::select_exact;
    use std::collections::BTreeMap;
    use std::path::Path;
    let main = Path::new("/main");
    let caller = Path::new("/invoking");
    let target = "/one with spaces/tree";
    let row = |path: &str| {
        BTreeMap::from([
            ("worktree".into(), path.to_owned()),
            ("HEAD".into(), COMMIT.to_owned()),
        ])
    };
    let mut rows = vec![
        row("/main"),
        row("/invoking"),
        row("/other/tree"),
        row(target),
    ];
    assert_eq!(
        select_exact(&rows, caller, main, target, COMMIT).unwrap(),
        &rows[3]
    );
    for path in [
        "tree",
        "/main",
        "/invoking",
        "/missing/tree",
        "/one with spaces/./tree",
    ] {
        assert!(select_exact(&rows, caller, main, path, COMMIT).is_err());
    }
    for head in [&COMMIT[..7], "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"] {
        assert!(select_exact(&rows, caller, main, target, head).is_err());
    }
    for marker in ["prunable", "locked"] {
        rows[3].insert(marker.into(), String::new());
        assert!(select_exact(&rows, caller, main, target, COMMIT).is_err());
        rows[3].remove(marker);
    }
    rows.push(row(target));
    assert!(select_exact(&rows, caller, main, target, COMMIT).is_err());
}
#[cfg(not(verus_keep_ghost))]
const EMPTY: &str = "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391";
#[cfg(not(verus_keep_ghost))]
const CONTENT: &str = "ce013625030ba8dba906f756967f9e9ca394464a";

#[test]
#[cfg(not(verus_keep_ghost))]
fn allocation_admission_preserves_first_error_and_defers_reuse_without_writes() {
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path().canonicalize().unwrap();
    let args = [
        "allocation-admission",
        "--host-root",
        root.to_str().unwrap(),
        "--kind",
        "math",
        "--name",
        "task",
        "--path",
        "new",
        "--base",
        "dev",
        "--selection",
        "exact",
        "--allow-low-disk",
        "0",
        "--minimum-available-percent",
        "0",
        "--low-disk-remedy",
        "free space",
    ]
    .map(String::from);
    for (index, code, label) in [
        (4, 64, "KIND"),
        (6, 65, "NAME"),
        (8, 66, "TARGET"),
        (10, 67, "BASE"),
    ] {
        let mut input = args.clone();
        for field in (index..=10).step_by(2) {
            input[field].clear();
        }
        input[14] = "invalid".into();
        let result = chrono_worktree::run(&input);
        assert_eq!(result.exit_code, code);
        assert_eq!(result.stderr, format!("WORKTREE_INIT_MISSING_{label}\n"));
        assert!(result.stdout.is_empty());
    }
    for (selection, path, allow, minimum) in [
        ("exact", "new", "0", "0"),
        ("any", "new", "0", "100"),
        ("exact", ".", "0", "100"),
        ("exact", "new", "1", "100"),
    ] {
        let mut input = args.clone();
        input[12] = selection.into();
        input[8] = path.into();
        input[14] = allow.into();
        input[16] = minimum.into();
        let result = chrono_worktree::run(&input);
        assert_eq!(result.exit_code, 0, "{}", result.stderr);
        assert!(result.stdout.is_empty() && result.stderr.is_empty());
    }
    assert_eq!(fs::read_dir(&root).unwrap().count(), 0);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn disk_backend_keeps_the_first_failure_without_partial_output() {
    let scratch = tempfile::tempdir().unwrap();
    for (percent, code, prefix) in [
        ("100", 73, "WORKTREE_LOW_DISK "),
        ("0", 64, "invalid check-disk options"),
    ] {
        let input = [
            "check-disk",
            "--minimum-available-percent",
            percent,
            "--low-disk-remedy",
            "free space",
            "--allow-low-disk",
            "0",
            "--path",
            scratch.path().to_str().unwrap(),
            "--bad",
            "ignored",
        ]
        .map(String::from);
        let result = chrono_worktree::run(&input);
        assert_eq!(result.exit_code, code);
        assert!(result.stderr.starts_with(prefix));
        assert!(result.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(scratch.path()).unwrap().count(), 0);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn unknown_space_is_not_an_override_and_the_first_failed_sample_stops_admission() {
    use policy::{disk_capacity, disk_pair, new_space, notify_refusal};
    use std::cell::Cell;
    assert_eq!(disk_capacity(0, 0, 4096), Err(false));
    assert_eq!(disk_capacity(4, 5, 4096), Err(false));
    assert_eq!(disk_capacity(4, 3, 0), Err(false));
    assert_eq!(disk_capacity(u64::MAX, 1, 2), Err(true));
    assert_eq!(disk_capacity(u64::MAX, 1, 1), Ok((u64::MAX, 1)));
    assert_eq!(disk_capacity(16, 3, 512), Ok((8192, 1536)));
    assert_eq!(new_space(Err("unknown".into()), 0), Err("unknown".into()));
    assert!(new_space(Ok((0, 0)), 0).is_err());
    assert!(new_space(Ok((100, 19)), 20).is_err());
    new_space(Ok((100, 20)), 20).unwrap();
    let notified = Cell::new(0);
    for failing in [false, true] {
        let visits = Cell::new(0);
        let decision = disk_pair(|second| {
            assert_eq!(visits.get(), usize::from(second));
            visits.set(visits.get() + 1);
            if second == failing {
                Err("first")
            } else {
                Ok(())
            }
        });
        assert_eq!(
            notify_refusal(decision, || notified.set(notified.get() + 1)),
            Err("first")
        );
        assert_eq!(visits.get(), if failing { 2 } else { 1 });
    }
    assert_eq!(notified.get(), 2);
    notify_refusal::<(), _>(Ok(()), || panic!()).unwrap();
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn pool_retains_reservations_and_distinguishes_fallback_from_refusal() {
    let rows = (0..4)
        .map(|i| policy::candidate_at(&[2, 4], &[1], i))
        .collect::<Vec<_>>();
    assert_eq!(rows, [Some(2), Some(4), Some(1), None]);
    assert_eq!(policy::candidate_at(&[], &[1], 0), Some(1));
    use policy::{Rejection, fresh_route, pool_busy, pool_entry, rejection};
    assert_eq!(pool_entry(true, true, true, Some(true), false, true), None);
    assert_eq!(
        pool_entry(false, true, true, Some(false), false, true),
        None
    );
    assert_eq!(
        pool_entry(false, false, false, Some(true), false, false),
        Some(false)
    );
    assert_eq!(pool_entry(false, true, false, None, true, false), None);
    assert_eq!(pool_entry(false, true, false, None, true, true), Some(true));
    assert!(pool_busy(true, true, true).is_err());
    assert_eq!(pool_busy(false, false, true), Ok(true));
    assert_eq!(pool_busy(false, true, false), Ok(true));
    assert_eq!(pool_busy(false, false, false), Ok(false));
    assert!(matches!(
        rejection(true, true, false, false, false),
        Rejection::Named
    ));
    assert!(matches!(
        rejection(true, false, true, false, false),
        Rejection::CheckBranch
    ));
    assert!(matches!(
        rejection(false, false, false, true, true),
        Rejection::Abort
    ));
    assert!(matches!(
        rejection(false, false, false, true, false),
        Rejection::Skip
    ));
    assert_eq!(fresh_route(false, false, false, true, false), Ok(false));
    assert_eq!(fresh_route(true, false, false, true, false), Ok(true));
    assert!(fresh_route(true, true, false, true, false).is_err());
    assert!(fresh_route(true, false, true, false, true).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn switch_and_creation_propagate_failures_without_falling_through() {
    use policy::{create_directory, switch_checkout, vacant_target};
    for missing in 0..4 {
        let result = switch_checkout::<(), _>(
            missing != 0,
            missing != 1,
            missing != 2,
            missing != 3,
            || panic!(),
        );
        assert_eq!(
            result.unwrap_err(),
            "allocation lost its lease, identity or clean checkout"
        );
    }
    assert_eq!(
        switch_checkout::<(), _>(true, true, true, true, || Err("switch".into())),
        Err("switch".into())
    );
    assert_eq!(
        vacant_target(Some("dirty".into()), true),
        Err("dirty".into())
    );
    assert_eq!(
        create_directory(128, "query".into(), || panic!(), || panic!()),
        Err("query".into())
    );
    assert_eq!(
        create_directory(0, String::new(), || "exists".into(), || panic!()),
        Err("exists".into())
    );
    assert_eq!(
        create_directory(1, String::new(), || panic!(), || Err("mkdir".into())),
        Err("mkdir".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn disk_receipts_keep_paths_and_cover_refusal_and_override_without_side_effects() {
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path().canonicalize().unwrap();
    let future = root.join("future checkout").join("nested");
    let check = |minimum: &str, allow: &str, last: &str| {
        chrono_worktree::run(&[
            "check-disk".into(),
            "--minimum-available-percent".into(),
            minimum.into(),
            "--low-disk-remedy".into(),
            "host remedy".into(),
            "--allow-low-disk".into(),
            allow.into(),
            "--path".into(),
            root.to_string_lossy().into_owned(),
            "--path".into(),
            last.into(),
        ])
    };
    let last = future.to_str().unwrap();
    for destination in [root.to_str().unwrap(), last] {
        for reuse in ["0", "1"] {
            for allow in ["0", "1"] {
                let result = chrono_worktree::run(&[
                    "check-disk".into(),
                    "--minimum-available-percent".into(),
                    "0".into(),
                    "--low-disk-remedy".into(),
                    "host remedy".into(),
                    "--allow-low-disk".into(),
                    allow.into(),
                    "--reuse-any".into(),
                    reuse.into(),
                    "--path".into(),
                    root.to_string_lossy().into_owned(),
                    "--path".into(),
                    destination.into(),
                ]);
                let deferred = allow == "0" && (reuse == "1" || destination != last);
                assert_eq!(result.exit_code, if deferred { 78 } else { 0 });
                assert_eq!(result.stdout.lines().count(), if deferred { 0 } else { 2 });
                assert!(result.stderr.is_empty());
            }
        }
    }
    for (minimum, allow, overridden) in [("0", "0", false), ("100", "1", true)] {
        let result = check(minimum, allow, last);
        assert_eq!(result.exit_code, 0, "{}", result.stderr);
        let rows: Vec<serde_json::Value> = result
            .stdout
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(rows.len(), 2);
        for (row, path) in rows.iter().zip([root.to_str().unwrap(), last]) {
            assert_eq!(row["event"], "worktree_disk");
            assert_eq!(row["path"], path);
            assert_eq!(row["measured_path"], root.to_str().unwrap());
            assert_eq!(row["overridden"], overridden);
            assert!(
                row["total_bytes"].as_u64().unwrap() > row["available_bytes"].as_u64().unwrap()
            );
        }
    }
    let refusal = check("100", "0", last);
    assert_eq!(refusal.exit_code, 73);
    assert!(refusal.stderr.starts_with("WORKTREE_LOW_DISK "));
    assert!(refusal.stderr.contains("host remedy"));
    assert!(refusal.stdout.is_empty());
    for invalid in [
        check("0", "0", ""),
        check("101", "0", last),
        check("0", "2", last),
    ] {
        assert_eq!(invalid.exit_code, 64);
        assert!(invalid.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(root).unwrap().count(), 0);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn require_common_dir_checks_unregistered_checkouts_from_an_independent_anchor() {
    use serde_json::json;
    use std::{env, path::Path, process::Command};
    const CASE: &str =
        "require_common_dir_checks_unregistered_checkouts_from_an_independent_anchor";
    let Some(dir) = env::var_os("WORKTREE_COMMON_DIR_CASE") else {
        let scratch = tempfile::tempdir().unwrap();
        let root = scratch.path().canonicalize().unwrap();
        symlink(env!("CARGO_BIN_EXE_mock-worktree-child"), root.join("git")).unwrap();
        let child = Command::new(env::current_exe().unwrap())
            .args(["--exact", CASE, "--nocapture"])
            .env_clear()
            .env("PATH", &root)
            .env("WORKTREE_COMMON_DIR_CASE", &root)
            .output()
            .unwrap();
        assert!(
            child.status.success() && String::from_utf8_lossy(&child.stdout).contains("1 passed;"),
            "{child:?}"
        );
        assert!(!root.join("unexpected").exists());
        return;
    };
    let root = Path::new(&dir);
    assert_eq!(env::var_os("PATH").as_deref(), Some(root.as_os_str()));
    let anchor = root.join("primary checkout");
    let linked = root.join("linked checkout");
    let foreign = root.join("other clone");
    let alias = root.join("physical alias");
    let missing = root.join("missing");
    let plain = root.join("plain directory");
    fs::create_dir(&plain).unwrap();
    fs::create_dir(&linked).unwrap();
    fs::create_dir_all(anchor.join(".git")).unwrap();
    fs::create_dir_all(foreign.join(".git")).unwrap();
    symlink(&anchor, &alias).unwrap();
    let common = anchor.join(".git");
    let lookup = |cwd: &Path, target: Option<&Path>, result: Option<&Path>| {
        let mut args = Vec::new();
        if let Some(path) = target {
            args.extend(["-C", path.to_str().unwrap()]);
        }
        args.extend(["rev-parse", "--path-format=absolute", "--git-common-dir"]);
        let stdout = result.map_or_else(String::new, |dir| format!("{}\n", dir.display()));
        json!({"cwd":cwd, "args":args, "code":if result.is_some() {0} else {128}, "stdout":stdout})
    };
    let replies = [
        lookup(&anchor, None, Some(&common)),
        lookup(&linked, None, Some(&common)),
        lookup(&plain, None, None),
        lookup(&anchor, Some(&anchor), Some(&common)),
        lookup(&linked, Some(&alias), Some(&alias.join(".git"))),
        lookup(&common, Some(&linked), Some(&common)),
        lookup(&linked, Some(&foreign), Some(&foreign.join(".git"))),
        lookup(&common, Some(&foreign), Some(&foreign.join(".git"))),
        lookup(&anchor, Some(&plain), None),
    ];
    fs::write(
        root.join("replies.json"),
        serde_json::to_vec(&replies).unwrap(),
    )
    .unwrap();
    let call = |mode: &str, source: &Path, target: &Path| {
        chrono_worktree::run(
            &[
                "require-common-dir",
                mode,
                source.to_str().unwrap(),
                "--path",
                target.to_str().unwrap(),
            ]
            .map(str::to_owned),
        )
    };
    for (mode, source, target, status, actual) in [
        ("--anchor", &anchor, &anchor, 0, common.clone()),
        ("--anchor", &linked, &alias, 0, common.clone()),
        (
            "--common-dir",
            &alias.join(".git"),
            &linked,
            0,
            common.clone(),
        ),
        ("--anchor", &linked, &foreign, 1, foreign.join(".git")),
        ("--common-dir", &common, &foreign, 1, foreign.join(".git")),
    ] {
        let observed = call(mode, source, target);
        assert_eq!(observed.exit_code, status, "{observed:?}");
        assert!(observed.stderr.is_empty());
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&observed.stdout).unwrap(),
            serde_json::json!({"common_dir":actual,"expected_common_dir":common})
        );
    }
    for (mode, source, target, reason) in [
        ("--anchor", &anchor, &missing, "path"),
        ("--anchor", &anchor, &plain, "repository"),
        ("--anchor", &plain, &missing, "anchor"),
        ("--common-dir", &missing, &linked, "anchor"),
        ("--unspecified", &anchor, &anchor, "usage"),
    ] {
        let observed = call(mode, source, target);
        assert_eq!(observed.exit_code, 2, "{observed:?}");
        assert!(observed.stdout.is_empty());
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&observed.stderr).unwrap()["reason"],
            reason
        );
    }
    for checkout in [anchor, linked, foreign] {
        assert!(!checkout.join(".chrono-harness").exists());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn maintenance_validates_arguments_and_original_receipt_bytes() {
    use policy::{
        discard_directory, maintenance_artifacts, maintenance_option, maintenance_status,
        receipt_digest, resume_publication, stable_inputs,
    };
    for key in ["--host-root", "--config", "--plan"] {
        assert!(maintenance_option(key, "x", || true));
        assert!(!maintenance_option(key, "x", || false));
        assert!(!maintenance_option(key, "", || panic!()));
    }
    assert!(!maintenance_option("--other", "x", || panic!()));
    assert!(receipt_digest(&[b'F'; 64]));
    assert!(!receipt_digest(&[b'0'; 63]));
    let mut bad = [b'0'; 64];
    bad[63] = b'G';
    assert!(!receipt_digest(&bad));
    let schema = "chrono-worktree-maintenance/v1";
    assert_eq!(
        maintenance_status(schema, "recover", "recover"),
        Ok("recovered")
    );
    assert_eq!(
        maintenance_status(schema, "resume-rebind", "resume-rebind"),
        Ok("rebound")
    );
    assert_eq!(
        maintenance_status(schema, "cleanup-fetch", "cleanup-fetch"),
        Ok("cleaned")
    );
    assert!(maintenance_status(schema, "resume-start", "cleanup").is_err());
    assert!(maintenance_status("other", "cleanup", "cleanup").is_err());
    assert!(resume_publication("resume-start", Some("created")));
    assert!(!resume_publication("resume-start", Some("failed")));
    assert!(!resume_publication("start", Some("created")));
    assert!(!discard_directory(b"src", || panic!()));
    assert!(!discard_directory(b"out/", || false));
    assert!(discard_directory(b"out/", || true));
    assert_eq!(
        maintenance_artifacts(Err("registration".into())),
        Err("registration".into())
    );
    assert!(maintenance_artifacts(Ok(1)).is_err());
    assert_eq!(maintenance_artifacts(Ok(0)), Ok(()));
    assert_eq!(
        stable_inputs(Ok(vec![0]), &[1], || panic!(), &[], "changed"),
        Err("changed".into())
    );
    assert_eq!(
        stable_inputs(Ok(vec![1]), &[1], || Err("read".into()), &[], "changed"),
        Err("read".into())
    );
    assert_eq!(
        stable_inputs(Ok(vec![1]), &[1], || Ok(vec![2]), &[3], "changed"),
        Err("changed".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn maintenance_bindings_and_effects_reject_every_missing_premise() {
    let bound = |f: [bool; 8]| {
        policy::explicit_binding(
            "chrono-worktree-maintenance/v1",
            f[0],
            f[1],
            f[2],
            f[3],
            f[4],
            f[5],
            f[6],
            f[7],
        )
    };
    assert!(bound([true; 8]));
    for i in 0..8 {
        let mut f = [true; 8];
        f[i] = false;
        assert!(!bound(f));
    }
    let checked = std::cell::RefCell::new(Vec::new());
    assert!(policy::checkout_effects(5, |i, unlock| {
        checked.borrow_mut().push((i, unlock));
        matches!((i, unlock), (1, false) | (3, true))
    }));
    assert_eq!(
        *checked.borrow(),
        [(0, false), (1, false), (2, true), (3, true)]
    );
    assert!(!policy::checkout_effects(1, |_, _| true));
    assert!(!policy::checkout_effects(2, |i, unlock| matches!(
        (i, unlock),
        (0, true) | (1, false)
    )));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn maintenance_cleanup_stops_on_failed_recheck_and_requires_verified_absence() {
    use policy::{cleanup_preflight, cleanup_reference};
    let branch = "refs/heads/feature/task";
    assert_eq!(
        cleanup_reference(Err("git".into()), false, branch, branch),
        Err("git".into())
    );
    assert!(cleanup_reference(Ok(()), true, branch, branch).is_err());
    assert!(cleanup_reference(Ok(()), false, "refs/tags/save", branch).is_err());
    assert_eq!(
        cleanup_reference(Ok(()), true, "refs/heads/dev", branch),
        Ok(())
    );
    assert_eq!(
        cleanup_preflight(
            Err("source".into()),
            || panic!(),
            || -> Result<(), String> { panic!() }
        ),
        Err("source".into())
    );
    assert_eq!(
        cleanup_preflight(
            Ok(()),
            || Err("paths".into()),
            || -> Result<(), String> { panic!() }
        ),
        Err("paths".into())
    );
    assert_eq!(
        cleanup_preflight(Ok(()), || Ok(()), || Err::<(), _>("write".into())),
        Err("write".into())
    );
    assert_eq!(cleanup_preflight(Ok(()), || Ok(()), || Ok(7)), Ok(7));
    use policy::{CleanupStep::*, cleanup_steps, detached_cleanup, target_present};
    assert!(detached_cleanup("HEAD", "explicit").is_err());
    assert_eq!(detached_cleanup("HEAD", "import"), Ok(true));
    assert_eq!(detached_cleanup("feature/a", "explicit"), Ok(false));
    assert_eq!(
        target_present(Err((true, "missing".into())), true),
        Ok(false)
    );
    assert_eq!(
        target_present(Err((true, "missing".into())), false),
        Err("missing".into())
    );
    assert_eq!(
        target_present(Err((false, "io".into())), true),
        Err("io".into())
    );
    for failed in [
        Some(1),
        Some(5),
        Some(6),
        Some(8),
        Some(11),
        Some(12),
        Some(13),
        Some(14),
        None,
    ] {
        let mut seen = Vec::new();
        let outcome = cleanup_steps(&mut seen, |seen, step| {
            let i = seen.len();
            seen.push(step);
            if Some(i) == failed {
                Err(step)
            } else {
                Ok(seen)
            }
        });
        assert_eq!(outcome, failed.map_or(Ok(()), |i| Err(seen[i])));
        assert_eq!(seen.len(), failed.map_or(15, |i| i + 1));
        if failed.is_some_and(|i| i < 13) {
            assert!(!seen.contains(&Remove));
        }
        if failed.is_some_and(|i| i < 14) {
            assert!(!seen.contains(&Absent));
        }
        if failed.is_none() {
            assert_eq!(
                seen,
                [
                    Guard,
                    Lock,
                    LockedIdentity,
                    Saved,
                    Source,
                    Dispose,
                    Source,
                    Saved,
                    Unlock,
                    UnlockedIdentity,
                    Saved,
                    Source,
                    Guard,
                    Remove,
                    Absent
                ]
            );
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn maintenance_ref_removal_requires_live_identity_guard_and_final_absence() {
    use policy::{delete_matching_ref, fetch_absence};
    assert_eq!(
        delete_matching_ref(
            0,
            "new",
            "old",
            "drift",
            |_| panic!(),
            |_| panic!(),
            |_| panic!()
        ),
        Err("drift".into())
    );
    assert_eq!(
        delete_matching_ref(
            0,
            "a",
            "a",
            "drift",
            |_| Err("receipt".into()),
            |_| panic!(),
            |_| panic!()
        ),
        Err("receipt".into())
    );
    assert_eq!(
        delete_matching_ref(
            0,
            "a",
            "a",
            "drift",
            Ok,
            |_| Err("delete".into()),
            |_| panic!()
        ),
        Err("delete".into())
    );
    assert_eq!(
        delete_matching_ref(
            0,
            "a",
            "a",
            "drift",
            |s| Ok(s + 1),
            |s| Ok(s + 1),
            |s| {
                assert_eq!(s, 2);
                Err("still present".into())
            }
        ),
        Err("still present".into())
    );
    assert_eq!(
        delete_matching_ref(
            1,
            "a",
            "a",
            "drift",
            |s| Ok(s + 1),
            |s| Ok(s * 2),
            |s| Ok(s + 3)
        ),
        Ok(7)
    );
    for code in [0, 128] {
        assert_eq!(fetch_absence(code, || panic!()), Ok(false));
    }
    assert_eq!(fetch_absence(1, || Ok(0)), Ok(false));
    assert_eq!(fetch_absence(1, || Ok(1)), Ok(true));
    assert_eq!(
        fetch_absence(1, || Err("symbolic-ref".into())),
        Err("symbolic-ref".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn resume_requires_the_original_checkout_and_joined_git_effects_in_order() {
    use chrono_worktree::verify_completed_checkout;
    use serde_json::json;
    use std::path::Path;

    let path = Path::new("/task");
    let branch = "integration/42-repair";
    let started = "2026-12-03T08:09:10Z";
    let git = "/tools/git";
    let digest = "a".repeat(64);
    let process = |argv: serde_json::Value| {
        let mut actual = vec![json!(git)];
        actual.extend_from_slice(argv.as_array().unwrap());
        json!({"root":"/source","argv":argv,
        "process":{"exit_code":0,"failure":null,"owned_work_joined":true,
            "cwd":"/source","executable":git,"sha256":digest,"argv":actual}})
    };
    let add = process(json!([
        "--no-replace-objects",
        "worktree",
        "add",
        "--lock",
        "--reason",
        "token",
        "--no-track",
        "-b",
        branch,
        "--",
        path,
        COMMIT
    ]));
    let unlock = process(json!(["--no-replace-objects", "worktree", "unlock", path]));
    let original = json!({"tool":{"path":git,"sha256":digest},"base":COMMIT,"destination":path,"source_root":"/source","branch_ref":branch,
        "branch_started_at":started,"lock_reason":"token","processes":[add,unlock],
        "context":{"base":COMMIT,"candidate":COMMIT,"dev_tip":COMMIT,"fork_point":COMMIT,
            "branch_ref":branch,"branch_started_at":started}});
    assert!(verify_completed_checkout(&original, path, branch).is_ok());
    assert!(verify_completed_checkout(&original, path, "feature/other").is_err());
    assert!(verify_completed_checkout(&original, Path::new("/other"), branch).is_err());
    for (pointer, changed) in [
        ("/context/fork_point", json!(EMPTY)),
        ("/processes/0/root", json!("/other")),
        ("/processes/0/process/exit_code", json!(1)),
        ("/processes/1/process/owned_work_joined", json!(false)),
        ("/processes/1/process/failure", json!("timeout")),
        ("/processes", json!([unlock, add])),
    ] {
        let mut v = original.clone();
        *v.pointer_mut(pointer).unwrap() = changed;
        assert!(
            verify_completed_checkout(&v, path, branch).is_err(),
            "{pointer}"
        );
    }
    // Keep the completed pair even when other Git calls are present.
    let mut other = original.clone();
    let mut failed = add.clone();
    failed["process"]["exit_code"] = json!(1);
    other["processes"] = json!([unlock, failed, add, failed, unlock]);
    assert_eq!(verify_completed_checkout(&other, path, branch), Ok(()));

    let mut accepted = Vec::new();
    let mut reject = |v, label: String| match verify_completed_checkout(&v, path, branch) {
        Err(error) => assert_eq!(
            error, "start receipt has no completed Git creation and unlock",
            "{label}"
        ),
        Ok(()) => accepted.push(label),
    };
    for i in 0..2 {
        for key in ["failure", "cwd", "executable", "sha256", "argv"] {
            let mut v = original.clone();
            v["processes"][i]["process"]
                .as_object_mut()
                .unwrap()
                .remove(key)
                .unwrap();
            reject(v, format!("row {i} missing {key}"));
        }
        for (key, bad) in [
            ("failure", json!(false)),
            ("cwd", json!("/other")),
            ("executable", json!("/other/git")),
            ("sha256", json!("b".repeat(64))),
            ("argv", json!([git, "status"])),
        ] {
            let mut v = original.clone();
            v["processes"][i]["process"][key] = bad;
            reject(v, format!("row {i} wrong {key}"));
        }
        for index in [0, 3] {
            let mut v = original.clone();
            v["processes"][i]["process"]["argv"][index] = json!("other");
            reject(v, format!("row {i} changed argv {index}"));
        }
    }
    for (key, value) in [("path", json!("git")), ("sha256", json!("a".repeat(63)))] {
        let mut v = original.clone();
        v["tool"][key] = value.clone();
        for row in v["processes"].as_array_mut().unwrap() {
            if key == "path" {
                row["process"]["executable"] = value.clone();
                row["process"]["argv"][0] = value.clone();
            } else {
                row["process"][key] = value.clone();
            }
        }
        reject(v, format!("invalid matching {key}"));
    }
    for key in ["path", "sha256"] {
        let mut v = original.clone();
        v["tool"].as_object_mut().unwrap().remove(key).unwrap();
        reject(v, format!("missing tool {key}"));
    }
    assert!(
        accepted.is_empty(),
        "accepted incomplete start evidence {accepted:?}"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn immutable_blob_receipts_isolate_roots_and_only_cache_verified_bytes() {
    if run_lease_test_in_child(
        "immutable_blob_receipts_isolate_roots_and_only_cache_verified_bytes",
    ) {
        return;
    }
    use serde_json::{Value, json};
    use std::path::Path;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let other = root.join("other");
    fs::create_dir(root.join(".git")).unwrap();
    fs::create_dir(&other).unwrap();
    let git = env!("CARGO_BIN_EXE_mock-publication-git");
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":"entry","remote":"origin",
        "git":{"program":git},"environment":{"inherit":[],"values":{"HOME":root}},
        "immutable_input_limits":{"a file":6},"timeout_seconds":30,
        "output_limit_bytes":4096,"report_directory":"reports/"});
    let next = "b".repeat(40);
    let metadata = |cwd: &Path, oid: &str, len: usize| {
        json!({"call":{"cwd":cwd,
        "argv":["--no-replace-objects","cat-file","--batch-check","-z"],
        "stdin":format!("{oid}:a file\0")},"stdout":format!("{CONTENT} blob {len}\n"),"exit":0})
    };
    let payload = |cwd: &Path, data: &str| {
        json!({"call":{"cwd":cwd,
        "argv":["--no-replace-objects","cat-file","blob",CONTENT],"stdin":""},
        "stdout":data,"stderr":"note","exit":0})
    };
    let plan = [
        json!({"call":{"cwd":root,"argv":["--version"],"stdin":""},"stdout":"git version 2.49.0\n","exit":0}),
        metadata(&root, COMMIT, 7),
        metadata(&root, COMMIT, 6),
        payload(&root, "hello\n!"),
        metadata(&root, COMMIT, 6),
        payload(&root, "HELLO\n"),
        metadata(&root, COMMIT, 6),
        payload(&root, "hello\n"),
        metadata(&other, COMMIT, 6),
        payload(&other, "hello\n"),
        metadata(&root, &next, 6),
        payload(&root, "hello\n"),
        json!({"call":{"cwd":root,"argv":["--no-replace-objects","show",format!("{COMMIT}:other")],
            "stdin":""},"stdout":"unbounded path","exit":0}),
    ];
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    let report = policy::with_report(
        &root,
        ".chrono-harness/worktree.json",
        serde_json::from_value(settings.clone()).unwrap(),
        &serde_json::to_vec(&settings).unwrap(),
        "inspect",
        "observed",
        |runner, _, _| {
            assert_eq!(
                runner.blob(&root, COMMIT, "a file").unwrap_err(),
                "immutable input a file has 7 bytes; declared limit is 6"
            );
            assert!(
                runner
                    .blob(&root, COMMIT, "a file")
                    .unwrap_err()
                    .contains("stdout bound (6 B)")
            );
            assert!(runner.blob(&root, COMMIT, "a file").is_err());
            for (cwd, oid) in [
                (&root, COMMIT),
                (&root, COMMIT),
                (&other, COMMIT),
                (&root, next.as_str()),
                (&root, COMMIT),
            ] {
                assert_eq!(runner.blob(cwd, oid, "a file")?, b"hello\n");
            }
            assert_eq!(runner.blob(&root, COMMIT, "other")?, b"unbounded path");
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(report["status"], "observed", "{report}");
    let calls = fs::read_to_string(root.join("git-trace")).unwrap();
    let actual: Vec<Value> = calls
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(
        actual,
        plan.iter()
            .map(|row| row["call"].clone())
            .collect::<Vec<_>>()
    );
    let records = report["processes"].as_array().unwrap();
    assert_eq!(records.len(), plan.len() - 1);
    for (i, record) in records.iter().enumerate() {
        let call = &plan[i + 1]["call"];
        assert_eq!(record["root"], call["cwd"]);
        assert_eq!(record["argv"], call["argv"]);
        assert_eq!(
            record["process"]["stdin_sha256"],
            hex::encode(Sha256::digest(call["stdin"].as_str().unwrap().as_bytes()))
        );
        assert!(record.get("index_observation_transport").is_none());
        if [2, 4, 6, 8, 10].contains(&i) {
            assert_eq!(
                record["immutable_input_transport"],
                json!({"stdout_limit_bytes":6,"stderr_limit_bytes":4096})
            );
            assert_eq!(record["process"]["stdout_length"], 6);
            assert_eq!(record["process"]["stderr_length"], 4);
            assert_eq!(record["process"]["stdout_complete"], i != 2);
            assert_eq!(record["process"]["failure"].is_string(), i == 2);
        } else {
            assert!(record.get("immutable_input_transport").is_none());
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn immutable_reads_verify_exact_git_identity_and_keep_data_limit_separate() {
    let mut calls = 0;
    let run = acquire_immutable_input(COMMIT, "a file", 6, |argv, stdin, limit| {
        calls += 1;
        if calls == 1 {
            assert_eq!(argv, ["cat-file", "--batch-check", "-z"]);
            assert_eq!(stdin, format!("{COMMIT}:a file\0").as_bytes());
            assert_eq!(limit, None);
            Ok(format!("{CONTENT} blob 6\n").into_bytes())
        } else {
            assert_eq!(argv, ["cat-file", "blob", CONTENT]);
            assert!(stdin.is_empty());
            assert_eq!(limit, Some(6));
            Ok(b"hello\n".to_vec())
        }
    });
    assert_eq!(calls, 2);
    assert_eq!(run.unwrap(), b"hello\n");
    for (metadata, data, limit, expected_calls) in [
        (format!("{CONTENT} blob 6\n"), b"HELLO\n".as_slice(), 6, 2),
        (format!("{CONTENT} blob 6\n"), b"".as_slice(), 5, 1),
        (format!("{CONTENT} blob 06\n"), b"".as_slice(), 6, 1),
        (format!("{CONTENT} tree 6\n"), b"".as_slice(), 6, 1),
    ] {
        let mut calls = 0;
        assert!(
            acquire_immutable_input(COMMIT, "a file", limit, |_, _, _| {
                calls += 1;
                Ok(if calls == 1 {
                    metadata.as_bytes()
                } else {
                    data
                }
                .to_vec())
            })
            .is_err()
        );
        assert_eq!(calls, expected_calls);
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn immutable_input_rejects_bad_metadata_before_payload_and_checks_empty_blobs() {
    for limit in [0, 67_108_865] {
        assert_eq!(
            acquire_immutable_input(COMMIT, "doc", limit, |_, _, _| panic!(
                "read despite invalid limit"
            )),
            Err("invalid immutable input limit".into())
        );
    }
    let width_error = "invalid Git object metadata width or byte count";
    for (raw, error) in [
        (vec![0xff], "invalid Git blob metadata"),
        (Vec::new(), "incomplete Git blob metadata"),
        (
            format!("{CONTENT} blob 6").into_bytes(),
            "incomplete Git blob metadata",
        ),
        (
            format!("{CONTENT} blob 6 extra\n").into_bytes(),
            "expected Git blob metadata",
        ),
        (b"bad tree x\n".to_vec(), "expected Git blob metadata"),
        (
            b"bad blob x\n".to_vec(),
            "expected full nonzero lowercase commit OID",
        ),
        (
            format!("{CONTENT} blob x\n").into_bytes(),
            "invalid blob byte count",
        ),
        (
            format!("{} blob 6\n", "b".repeat(64)).into_bytes(),
            width_error,
        ),
        (format!("{CONTENT} blob 06\n").into_bytes(), width_error),
        (
            format!("{CONTENT} blob 6\n").into_bytes(),
            "immutable input doc has 6 bytes; declared limit is 5",
        ),
    ] {
        let mut response = Some(raw);
        let result = acquire_immutable_input(COMMIT, "doc", 5, |args, input, limit| {
            assert_eq!(args, ["cat-file", "--batch-check", "-z"]);
            assert_eq!(input, format!("{COMMIT}:doc\0").as_bytes());
            assert_eq!(limit, None);
            Ok(response.take().unwrap())
        });
        assert_eq!(result.unwrap_err(), error);
        assert!(response.is_none());
    }
    for (payload, expected) in [
        (Ok(vec![]), Ok(vec![])),
        (
            Ok(vec![0]),
            Err("Git blob content differs from metadata".into()),
        ),
        (Err("payload failed".into()), Err("payload failed".into())),
    ] {
        let mut replies = [Ok(format!("{EMPTY} blob 0\n").into_bytes()), payload].into_iter();
        let result = acquire_immutable_input(COMMIT, "doc", 67_108_864, |args, input, bound| {
            if replies.len() == 1 {
                assert_eq!(args, ["cat-file", "blob", EMPTY]);
                assert!(input.is_empty());
                assert_eq!(bound, Some(1));
            }
            replies.next().unwrap()
        });
        assert_eq!(replies.len(), 0);
        assert_eq!(result, expected);
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registry_metadata_stops_on_first_error_before_count_or_frame_reads() {
    let paths = ["one", "two", "three"].map(String::from);
    for (response, error) in [
        (Err("metadata unavailable".into()), "metadata unavailable"),
        (Ok(vec![0xff]), "invalid Git batch metadata"),
        (
            Ok(format!("{EMPTY} blob 0").into_bytes()),
            "incomplete Git batch metadata",
        ),
        (
            Ok(format!("{EMPTY} blob 0\n\n").into_bytes()),
            "expected Git blob metadata",
        ),
        (
            Ok(format!("{EMPTY} blob x\nbad tree 0\n").into_bytes()),
            "invalid blob byte count",
        ),
    ] {
        let mut response = Some(response);
        let result = acquire_registry_blobs(COMMIT, &paths, 273, |args, input| {
            assert_eq!(args, ["cat-file", "--batch-check"]);
            assert_eq!(
                input,
                format!("{COMMIT}:one\n{COMMIT}:two\n{COMMIT}:three\n").as_bytes()
            );
            response.take().unwrap()
        });
        assert_eq!(result.unwrap_err(), error);
        assert!(response.is_none());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn snapshot_projection_follows_selected_filemap_and_marker_presence() {
    use chrono_worktree::registered_snapshot_request;
    use serde_json::json;
    use std::{collections::BTreeMap, sync::Arc};

    let mut docs = BTreeMap::from([
        ("other".into(), json!({"reserved_files": []})),
        ("blank".into(), json!({})),
        ("cfg".into(), json!({"registries":{"filemap":"own"}})),
    ]);
    for selected in ["missing", "blank", "cfg"] {
        let request = registered_snapshot_request("entry", selected, &docs, || {
            panic!("unselected tree read")
        })
        .unwrap();
        assert_eq!(
            request,
            json!({"operation":"snapshot","entry":"entry","documents":docs})
        );
    }
    for marker in [json!(null), json!(false)] {
        docs.insert("own".into(), json!({"reserved_files":marker}));
        let request = registered_snapshot_request("entry", "cfg", &docs, || {
            Ok(Arc::new(parse_tree(
                format!("100755 blob {CONTENT}\ta file\0").as_bytes(),
            )?))
        })
        .unwrap();
        assert_eq!(
            request,
            json!({"operation":"snapshot","entry":"entry","documents":docs,"tree":{"a file":"100755"}})
        );
        assert_eq!(
            registered_snapshot_request("entry", "cfg", &docs, || Err("read failed".into())),
            Err("read failed".into())
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn cleanup_reuses_only_successful_ref_syntax_and_always_checks_live_branches() {
    use serde_json::{Value, json};
    if run_lease_test_in_child(
        "cleanup_reuses_only_successful_ref_syntax_and_always_checks_live_branches",
    ) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let other = root.join("other");
    fs::create_dir(root.join(".git")).unwrap();
    fs::create_dir(&other).unwrap();
    let git = root.join("git");
    fs::copy(env!("CARGO_BIN_EXE_mock-publication-git"), &git).unwrap();
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":"entry","remote":"origin",
        "git":{"program":git},"environment":{"inherit":[],"values":{"HOME":root}},
        "timeout_seconds":30,"output_limit_bytes":4096,"report_directory":"reports/"});
    let policy = |reference: &str| {
        serde_json::to_vec(&json!({
            "schema":"chrono-worktree-automatic-cleanup/v2","coordinator_root":root,
            "state_directory":".chrono-harness/state/cleanup/","retained_ref":reference,
            "retention":"ancestor","remove_branch":false,"allow_evidence_disposal":false,
            "artifacts":[]
        }))
        .unwrap()
    };
    let dev = policy("refs/heads/dev");
    let next = policy("refs/heads/next");
    let format = |name: &str, exit| {
        json!({"call":{"cwd":root,"argv":[
        "--no-replace-objects","check-ref-format",name],"stdin":""},
        "stdout":"","stderr":if exit == 0 { "" } else { "bad name" },"exit":exit})
    };
    let live = |cwd: &std::path::Path, name: &str, exit: i32| {
        json!({"call":{"cwd":cwd,"argv":[
        "--no-replace-objects","symbolic-ref","--quiet",name],"stdin":""},"stdout":"","exit":exit})
    };
    let plan = [
        json!({"call":{"cwd":root,"argv":["--version"],"stdin":""},"stdout":"git version 2.49.0\n","exit":0}),
        format("refs/heads/dev", 0),
        live(&root, "refs/heads/dev", 1),
        live(&other, "refs/heads/dev", 0),
        format("refs/heads/next", 1),
        format("refs/heads/next", 0),
        live(&root, "refs/heads/next", 1),
    ];
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    let report = policy::with_report(
        &root,
        ".chrono-harness/worktree.json",
        serde_json::from_value(settings.clone()).unwrap(),
        &serde_json::to_vec(&settings).unwrap(),
        "inspect",
        "observed",
        |r, _, _| {
            policy::parse_policy(r, &root, &dev)?;
            assert_eq!(
                policy::parse_policy(r, &other, &dev).err().as_deref(),
                Some("automatic retention requires a direct registered local branch")
            );
            assert_eq!(
                policy::parse_policy(r, &root, &next).err().as_deref(),
                Some("Git check-ref-format exited 1: bad name")
            );
            policy::parse_policy(r, &root, &next)?;

            // A syntax hit still needs a live branch query under the original Git binding.
            let replacement = root.join("replacement");
            fs::copy(env!("CARGO_BIN_EXE_mock-allocation-git"), &replacement).unwrap();
            fs::rename(replacement, &git).unwrap();
            assert_eq!(
                policy::parse_policy(r, &root, &next).err().as_deref(),
                Some("prelaunch executable digest mismatch")
            );
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(report["status"], "observed", "{report}");
    let trace = fs::read_to_string(root.join("git-trace")).unwrap();
    assert_eq!(
        trace
            .lines()
            .map(|l| serde_json::from_str::<Value>(l).unwrap())
            .collect::<Vec<_>>(),
        plan.iter()
            .map(|row| row["call"].clone())
            .collect::<Vec<_>>()
    );
    let records = report["processes"].as_array().unwrap();
    let (rejected, records) = records.split_last().unwrap();
    assert_eq!(
        rejected,
        &json!({
            "root": root,
            "argv": ["--no-replace-objects", "symbolic-ref", "--quiet", "refs/heads/next"],
            "process": null,
            "error": "prelaunch executable digest mismatch"
        })
    );
    assert_eq!(records.len(), plan.len() - 1);
    for (record, step) in records.iter().zip(&plan[1..]) {
        assert_eq!(record["process"]["exit_code"], step["exit"]);
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn checkout_cache_never_publishes_a_failed_read_or_reopens_a_hit() {
    use policy::{cached_input, select_blob};
    assert_eq!(
        cached_input((), Some(3), |_| panic!("read"), |_, _| panic!("write")),
        Ok(3)
    );
    let failed = cached_input::<_, u8, _, _>(
        (),
        None,
        |_| Err("read failure".into()),
        |_, _| panic!("write"),
    );
    assert_eq!(failed, Err("read failure".into()));
    let mut saved = Vec::new();
    let observed = cached_input(
        &mut saved,
        None,
        |cache| {
            cache.push(1);
            Ok((cache, 2))
        },
        |cache, n| cache.push(*n),
    );
    assert_eq!(observed, Ok(2));
    assert_eq!(saved, [1, 2]);
    assert_eq!(
        select_blob((), Some(8), |_, limit| Ok(limit), |_| panic!("show")),
        Ok(8)
    );
    assert_eq!(
        select_blob((), None, |_, _| panic!("bounded"), |_| Ok(9)),
        Ok(9)
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn git_transport_keeps_capture_failure_and_literal_overrides_separate() {
    use policy::{GitRead, git_environment, transport_receipt};
    let overrides = |mode: &GitRead| {
        git_environment(mode, Vec::new(), |mut env, key, value| {
            env.push((key, value));
            env
        })
    };
    assert_eq!(
        overrides(&GitRead::Literal),
        [
            ("GIT_LITERAL_PATHSPECS", "0"),
            ("GIT_GLOB_PATHSPECS", "0"),
            ("GIT_NOGLOB_PATHSPECS", "0"),
            ("GIT_ICASE_PATHSPECS", "0"),
        ]
    );
    for mode in [
        GitRead::Standard,
        GitRead::Index(17),
        GitRead::Immutable(Some(7)),
    ] {
        assert!(overrides(&mode).is_empty());
    }
    for failed in [false, true] {
        for mode in [
            GitRead::Standard,
            GitRead::Literal,
            GitRead::Immutable(None),
        ] {
            assert_eq!(transport_receipt(&mode, failed), None);
        }
        assert_eq!(
            transport_receipt(&GitRead::Immutable(Some(7)), failed),
            Some(("immutable_input_transport", 7))
        );
    }
    assert_eq!(
        transport_receipt(&GitRead::Index(17), false),
        Some(("index_observation_transport", 17))
    );
    assert_eq!(
        transport_receipt(&GitRead::Index(17), true),
        Some(("immutable_input_transport", 17))
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registry_rechecks_after_explicit_reads_and_preserves_request_order() {
    use policy::{pending_paths, registry_order};
    let paths = ["z", "cached", "explicit", "z"].map(String::from);
    let first = pending_paths(&paths, |path| path == "cached");
    assert_eq!(first, ["z", "explicit", "z"]);
    let second = pending_paths(&first, |path| path == "explicit");
    assert_eq!(second, ["z", "z"]);
    assert_eq!(
        registry_order(&paths, |p| match p.as_str() {
            "z" => Some(1),
            "cached" => None,
            _ => panic!("read beyond first cache miss"),
        }),
        Err(1)
    );
    assert_eq!(
        registry_order::<u8, _>(&[], |_| panic!("empty read")),
        Ok(vec![])
    );
    assert_eq!(
        registry_order(&paths, |p| Some(p.len())).unwrap(),
        [
            ("z".to_string(), 1),
            ("cached".to_string(), 6),
            ("explicit".to_string(), 8),
            ("z".to_string(), 1),
        ]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn checkout_identity_stops_before_later_git_and_filesystem_reads() {
    let fields = ["root", "common", "git", COMMIT, "HEAD"];
    assert_eq!(policy::check_identity_fields(&fields), Ok(()));
    for i in 0..5 {
        let mut bad = fields;
        bad[3] = "bad";
        bad[i] = "";
        assert_eq!(
            policy::check_identity_fields(&bad).unwrap_err(),
            "invalid Git checkout identity observation"
        );
    }
    assert_eq!(
        policy::check_identity_fields(&fields[..4]).unwrap_err(),
        "invalid Git checkout identity observation"
    );
    assert_eq!(
        policy::check_identity_fields(&["r", "c", "g", "bad", "HEAD"]).unwrap_err(),
        "expected full nonzero lowercase commit OID"
    );
    use policy::{check_untracked, checkout_lock, live_checkout};
    assert!(checkout_lock(1, true, true, true, false));
    assert!(!checkout_lock(2, true, true, true, false));
    assert!(!checkout_lock(1, true, true, false, false));
    assert!(!checkout_lock(1, true, true, true, true));
    assert_eq!(
        live_checkout((), false, |_| panic!("branch"), |_| panic!("top")),
        Ok(false)
    );
    assert_eq!(
        live_checkout((), true, |_| Ok(((), false)), |_| panic!("top")),
        Ok(false)
    );
    assert_eq!(
        live_checkout((), true, |_| Err("branch".into()), |_| panic!("top")),
        Err("branch".into())
    );
    assert_eq!(
        live_checkout((), true, |_| Ok(((), true)), |_| Err("top".into())),
        Err("top".into())
    );
    assert_eq!(
        check_untracked(Err("snapshot".into()), || panic!("untracked")),
        Err("snapshot".into())
    );
    assert_eq!(
        check_untracked(Ok(()), || Err("outside".into())),
        Err("outside".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registry_budget_and_fallback_preserve_path_order_and_first_error() {
    let paths = ["first", "middle", "last"].map(String::from);
    let mut calls = Vec::new();
    let result = acquire_registry_blobs(COMMIT, &paths, 272, |args, input| {
        assert!(input.is_empty());
        calls.push(args.join(" "));
        if calls.len() == 2 {
            Err("missing original".into())
        } else {
            Ok(vec![])
        }
    });
    assert_eq!(result.unwrap_err(), "missing original");
    assert_eq!(
        calls,
        [
            format!("show {COMMIT}:first"),
            format!("show {COMMIT}:middle")
        ]
    );
    let mut calls = 0;
    let large = vec![b'x'; 230];
    let mut bytes = b"blob 230\0".to_vec();
    bytes.extend_from_slice(&large);
    let id = hex::encode(Sha256::digest(&bytes));
    let commit = "a".repeat(64);
    let empty = hex::encode(Sha256::digest(b"blob 0\0"));
    let result = acquire_registry_blobs(&commit, &paths, 273, |args, input| {
        calls += 1;
        match calls {
            1 => {
                assert_eq!(args, ["cat-file", "--batch-check"]);
                Ok(format!("{id} blob 230\n{empty} blob 0\n{empty} blob 0\n").into_bytes())
            }
            2 => {
                assert_eq!(args, ["show", &format!("{commit}:first")]);
                Ok(large.clone())
            }
            3 => {
                assert_eq!(args, ["cat-file", "--batch"]);
                assert_eq!(input, format!("{empty}\n{empty}\n").as_bytes());
                Ok(format!("{empty} blob 0\n\n").repeat(2).into_bytes())
            }
            _ => panic!("unexpected read"),
        }
    })
    .unwrap();
    assert_eq!(
        result,
        vec![
            ("first".into(), large),
            ("middle".into(), vec![]),
            ("last".into(), vec![])
        ]
    );
    assert_eq!(
        acquire_registry_blobs(COMMIT, &["x".into(), "x".into()], 273, |_, _| panic!(
            "read"
        )),
        Err("duplicate registered blob path".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn checkout_records_preserve_literal_paths_and_reject_ambiguous_input() {
    let rows = policy::parse_inventory("worktree /a b\0locked\0\0worktree /b\0\0").unwrap();
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0]["worktree"], "/a b");
    assert_eq!(rows[0]["locked"], "");
    let extra =
        policy::parse_inventory("\0\0worktree /caf\u{e9}\0\0\0worktree /b c\0locked why now")
            .unwrap();
    assert_eq!(extra[0]["worktree"], "/caf\u{e9}");
    assert_eq!(extra[1]["locked"], "why now");
    assert_eq!(
        policy::parse_inventory("\0\0worktree one\0\0HEAD x\0\0worktree a\0worktree b")
            .unwrap_err(),
        "missing Git worktree inventory path"
    );
    assert_eq!(
        policy::parse_inventory("worktree a\0worktree b\0\0HEAD x").unwrap_err(),
        "duplicate Git worktree inventory field"
    );
    assert_eq!(
        policy::parse_inventory("worktree a\0worktree b").unwrap_err(),
        "duplicate Git worktree inventory field"
    );
    assert_eq!(
        policy::parse_inventory("HEAD x").unwrap_err(),
        "missing Git worktree inventory path"
    );
    assert_eq!(
        policy::git_paths(vec![255]).unwrap_err(),
        "Git path is not UTF-8"
    );
    assert_eq!(
        policy::git_paths(b"file".to_vec()).unwrap_err(),
        "incomplete Git path inventory"
    );
    assert_eq!(
        policy::git_paths(b"a\0a\0".to_vec()).unwrap_err(),
        "duplicate Git path"
    );
    assert_eq!(policy::git_paths(b"a\0\0b c\0".to_vec()).unwrap().len(), 2);
    assert!(policy::git_paths(vec![]).unwrap().is_empty());
    assert_eq!(
        policy::git_paths("\0z\0\0a b\0é\0".as_bytes().to_vec())
            .unwrap()
            .into_iter()
            .collect::<Vec<_>>(),
        ["a b", "z", "é"]
    );
    for (raw, error) in [
        ("../bad\0tail", "incomplete Git path inventory"),
        ("../bad\0a\0a\0", "invalid relative path: \"../bad\""),
        ("a\0a\0../bad\0", "duplicate Git path"),
    ] {
        assert_eq!(
            policy::git_paths(raw.as_bytes().to_vec()).unwrap_err(),
            error
        );
    }
    let line = format!("100644 blob {CONTENT}\talias/f\0");
    assert_eq!(
        parse_tree(line.repeat(2).as_bytes()).unwrap_err(),
        "duplicate Git tree path"
    );
    let root = tempfile::tempdir().unwrap();
    let physical_dir = root.path().join("dir");
    fs::create_dir(&physical_dir).unwrap();
    fs::write(physical_dir.join("f"), b"hello\n").unwrap();
    symlink(&physical_dir, root.path().join("alias")).unwrap();
    let tree = parse_tree(line.as_bytes()).unwrap();
    let index = format!("100644 {CONTENT} 0\talias/f\0");
    assert_eq!(
        checkout_changes(root.path(), &tree, index.as_bytes()).unwrap(),
        ["alias/f"]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registration_batches_reject_wrong_count_body_and_framing() {
    let paths = ["one", "two", "three"].map(String::from);
    let header = format!("{EMPTY} blob 0\n");
    let body = format!("{header}\n").repeat(3);
    for (metadata, response, ok) in [
        (header.repeat(3), body.clone(), true),
        (header.repeat(2), body.clone(), false),
        (header.repeat(3), format!("{body}x"), false),
        (header.repeat(3), body.trim_end().into(), false),
        (
            header.replace(EMPTY, CONTENT).repeat(3),
            body.clone(),
            false,
        ),
    ] {
        let mut calls = 0;
        let result = acquire_registry_blobs(COMMIT, &paths, 1024, |argv, input| {
            calls += 1;
            if calls == 1 {
                assert_eq!(argv, ["cat-file", "--batch-check"]);
                assert_eq!(
                    input,
                    paths
                        .iter()
                        .map(|p| format!("{COMMIT}:{p}\n"))
                        .collect::<String>()
                        .as_bytes()
                );
                Ok(metadata.as_bytes().to_vec())
            } else {
                assert_eq!(argv, ["cat-file", "--batch"]);
                Ok(response.as_bytes().to_vec())
            }
        });
        assert_eq!(result.is_ok(), ok);
        if ok {
            assert_eq!(
                result.unwrap(),
                paths
                    .iter()
                    .cloned()
                    .map(|p| (p, vec![]))
                    .collect::<Vec<_>>()
            );
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn commit_header_stops_at_body_and_preserves_order_and_first_error() {
    use chrono_worktree::facts::commit_parents;
    let long = "b".repeat(64);
    let mut raw = format!(
        "tree x\nparent {COMMIT}\n parent ignored\nparent {long}\nparent {COMMIT}\n\nparent bad\n"
    )
    .into_bytes();
    raw.push(255);
    assert_eq!(
        commit_parents(&raw).unwrap(),
        [COMMIT, long.as_str(), COMMIT]
    );
    assert_eq!(
        commit_parents(format!("parent {long}").as_bytes()).unwrap(),
        [long]
    );
    for bytes in [b"".as_slice(), b"\nparent bad", b"parent", b"tree \xff\n"] {
        assert!(commit_parents(bytes).unwrap().is_empty());
    }
    assert_eq!(
        commit_parents(b"parent \xff\nparent BAD\n").unwrap_err(),
        "invalid parent OID"
    );
    assert_eq!(
        commit_parents(b"parent BAD\nparent \xff\n").unwrap_err(),
        "expected full nonzero lowercase commit OID"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn ordered_declarations_reject_duplicates_and_preserve_validation_order() {
    use chrono_worktree::facts::{artifact_directories, gitmodule_paths};
    let config = serde_json::json!({"artifacts":[{"path":"z/"},{"path":"a/"},{"path":"z/"}]});
    assert_eq!(artifact_directories(&config).unwrap(), ["z/", "a/", "z/"]);
    assert!(
        artifact_directories(&serde_json::json!({"artifacts":[]}))
            .unwrap()
            .is_empty()
    );
    assert_eq!(
        artifact_directories(&serde_json::json!({})).unwrap_err(),
        "missing artifact declarations"
    );
    assert_eq!(
        artifact_directories(&serde_json::json!({"artifacts":[{"path":"ok/"},{"path":1}]}))
            .unwrap_err(),
        "missing artifact path"
    );
    let paths = gitmodule_paths(b"b\nvendor/two\0a\nvendor/one\0").unwrap();
    assert_eq!(
        paths.into_iter().collect::<Vec<_>>(),
        ["vendor/one", "vendor/two"]
    );
    assert!(gitmodule_paths(b"").unwrap().is_empty());
    for (input, error) in [
        (
            b"a\nfoo\0a\nbar\0bad\0".as_slice(),
            "duplicate Git submodule declaration",
        ),
        (
            b"a\nfoo\0b\nfoo\0bad\0",
            "duplicate Git submodule declaration",
        ),
        (b"a\nfoo\0a\n../bar\0", "invalid relative path: \"../bar\""),
        (
            b"bad\0a\nfoo\0a\nbar\0",
            "invalid Git submodule declaration",
        ),
        (b"bad\0\xff\0", "non-UTF8 Git inventory"),
        (b"bad\0\xff", "incomplete Git inventory"),
    ] {
        assert_eq!(gitmodule_paths(input).unwrap_err(), error);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn git_tree_framing_precedes_rows_and_filemap_stops_in_git_order() {
    use chrono_worktree::read_index;
    let valid = format!("100644 {COMMIT} 0\tfile\0");
    for row in [
        valid.clone(),
        format!("100755 {COMMIT} 2\tconflict\0"),
        format!("160000 {COMMIT} 0\tmodule\0"),
    ] {
        assert_eq!(
            read_index(format!("{valid}{row}bad\0").as_bytes()).unwrap_err(),
            "unresolved or unsupported index; preserve original checkout"
        );
    }
    assert_eq!(
        read_index(b"bad\0\xff\0").unwrap_err(),
        "non-UTF8 Git inventory"
    );
    assert_eq!(
        read_index(b"bad\0\xff").unwrap_err(),
        "incomplete Git inventory"
    );
    assert_eq!(
        read_index(format!("{valid}120000 {COMMIT} 0\tlink\0").as_bytes())
            .unwrap()
            .len(),
        2
    );
    use chrono_worktree::facts::filemap_siblings;
    let row = format!("100644  blob   {COMMIT}\tfile with spaces\0");
    assert!(parse_tree(b"").unwrap().is_empty());
    assert!(
        parse_tree(row.as_bytes())
            .unwrap()
            .contains_key("file with spaces")
    );
    for (suffix, error) in [
        ("malformed\0", "invalid Git tree row"),
        ("a b\t../x\0", "invalid Git tree metadata"),
        ("a b c d\t../x\0", "invalid Git tree metadata"),
        ("a b c\t../x\0", "invalid relative path: \"../x\""),
        (
            "a b c\tfile with spaces\0",
            "expected full nonzero lowercase commit OID",
        ),
        ("\0", "invalid Git tree row"),
    ] {
        assert_eq!(
            parse_tree(format!("{row}{suffix}").as_bytes()).unwrap_err(),
            error
        );
    }
    assert_eq!(
        parse_tree(format!("{row}{row}bad\0").as_bytes()).unwrap_err(),
        "duplicate Git tree path"
    );
    assert_eq!(
        parse_tree(b"bad\0\xff").unwrap_err(),
        "incomplete Git inventory"
    );
    assert_eq!(
        parse_tree(b"bad\0\xff\0").unwrap_err(),
        "non-UTF8 Git inventory"
    );
    let tree = parse_tree(
        format!(
            "120000 blob {COMMIT}\td/filemap.z.json\x00160000 commit {COMMIT}\td/filemap.a.json\0"
        )
        .as_bytes(),
    )
    .unwrap();
    assert_eq!(
        filemap_siblings("d/filemap.root.json", &tree).unwrap_err(),
        "FILEMAP sibling is not a regular file: d/filemap.a.json"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn path_walk_checks_each_parent_and_leaves_checkout_links_literal() {
    use policy::no_symlink_parents;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir_all(root.join("top/real")).unwrap();
    fs::write(root.join("top/real/file"), b"hello\n").unwrap();
    symlink("real", root.join("top/alias")).unwrap();
    symlink("file", root.join("top/real/leaf")).unwrap();
    assert_eq!(
        no_symlink_parents(root, "top/missing/item"),
        Ok(root.join("top/missing/item"))
    );
    assert!(no_symlink_parents(root, "top/../file").is_err());
    for (path, first) in [
        ("top/alias/leaf", "top/alias"),
        ("top/real/leaf", "top/real/leaf"),
    ] {
        assert_eq!(
            no_symlink_parents(root, path),
            Err(format!(
                "symlink path is not allowed: {}",
                root.join(first).display()
            ))
        );
    }
    let invalid = "top/real/file/nested";
    assert_eq!(
        no_symlink_parents(root, invalid),
        Err(fs::symlink_metadata(root.join(invalid))
            .unwrap_err()
            .to_string())
    );
    let link_id = hex::encode(Sha256::digest(b"blob 4\0file"));
    for (name, mode, oid, clean) in [
        ("top/real/file", "100644", CONTENT, true),
        ("top/real/leaf", "120000", link_id.as_str(), true),
        ("top/alias/file", "100644", CONTENT, false),
        ("top/alias/leaf", "120000", link_id.as_str(), false),
        ("top/real/file/nested", "100644", CONTENT, false),
        ("top/missing/file", "100644", CONTENT, false),
        ("top/real/missing", "100644", CONTENT, false),
    ] {
        let tree = parse_tree(format!("{mode} blob {oid}\t{name}\0").as_bytes()).unwrap();
        let index = format!("{mode} {oid} 0\t{name}\0");
        let result = checkout_changes(root, &tree, index.as_bytes()).unwrap();
        if clean {
            assert!(result.is_empty());
        } else {
            assert_eq!(result, [name]);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_leaf_preserves_first_error_before_hashing() {
    use chrono_worktree::facts::checkout_leaf;
    let id = (1u64, 2u64, 3u64, 4u32);
    let observed = Ok((id, true, false, false));
    let link = || -> Result<bool, String> { panic!("regular files cannot read links") };
    let hash = |_: (), _: u64| -> Result<bool, String> {
        panic!("identity mismatch or error must stop before hashing")
    };
    for (actual, regular) in [
        ((5, 2, 3, 4), true),
        ((1, 5, 3, 4), true),
        ((1, 2, 5, 4), true),
        ((1, 2, 3, 5), true),
        (id, false),
    ] {
        assert_eq!(
            checkout_leaf(
                "100644",
                observed.clone(),
                link,
                || Ok(((), actual, regular)),
                hash,
                || "changed".into()
            ),
            Err("changed".into())
        );
    }
    assert_eq!(
        checkout_leaf(
            "100644",
            Err((false, "metadata".into())),
            link,
            || panic!("opened after failed metadata"),
            hash,
            || panic!()
        ),
        Err("metadata".into())
    );
    assert_eq!(
        checkout_leaf(
            "100644",
            observed.clone(),
            link,
            || Err("open".into()),
            hash,
            || panic!()
        ),
        Err("open".into())
    );
    assert_eq!(
        checkout_leaf(
            "100644",
            observed,
            link,
            || Ok(((), id, true)),
            |(), n| {
                assert_eq!(n, 3);
                Err("digest".into())
            },
            || panic!()
        ),
        Err("digest".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn gitlink_observation_stops_at_the_first_dirty_or_invalid_record() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let name = "vendor/lib";
    let path = root.join(name);
    fs::create_dir_all(path.join(".git")).unwrap();
    symlink("vendor", root.join("alias")).unwrap();
    symlink("lib", root.join("vendor/link")).unwrap();
    for other in ["alias/lib", "vendor/link", "missing/lib", "vendor/none"] {
        assert_eq!(
            gitlink_checkout_matches(&root, other, COMMIT, |_, _| panic!(
                "Git before directory admission"
            )),
            Ok(false)
        );
    }
    let identity = format!("{}\n{COMMIT}\n", path.display()).into_bytes();
    let row = format!("H 100644 {CONTENT} 0\ta\0");
    let run = |responses: Vec<Result<Vec<u8>, String>>| {
        let total = responses.len();
        let mut replies = responses.into_iter();
        let answer = gitlink_checkout_matches(&root, name, COMMIT, |dir, argv| {
            assert_eq!(dir, path);
            assert_eq!(
                argv[0],
                ["rev-parse", "ls-files", "--no-optional-locks"][total - replies.len()]
            );
            replies.next().expect("queried Git past first stop")
        });
        assert_eq!(replies.len(), 0);
        answer
    };
    assert_eq!(run(vec![Err("identity".into())]), Err("identity".into()));
    assert_eq!(
        run(vec![Ok(vec![255])]),
        Err("invalid Git submodule identity".into())
    );
    assert_eq!(
        run(vec![Ok(b"incomplete".to_vec())]),
        Err("incomplete Git submodule identity".into())
    );
    assert_eq!(
        run(vec![Ok(b"wrong\nbad\n".to_vec())]),
        Err("expected full nonzero lowercase commit OID".into())
    );
    assert_eq!(
        run(vec![Ok(identity.clone()), Err("index".into())]),
        Err("index".into())
    );
    for (suffix, result) in [
        ("h ignored\0H malformed\0", Ok(false)),
        (
            "H malformed\0h ignored\0",
            Err("invalid Git submodule index row".into()),
        ),
        ("H 100644 abc 2\tb\0H malformed\0", Ok(false)),
        ("H 160000 abc 0\tb\0H malformed\0", Ok(false)),
        (
            "h ignored\0incomplete",
            Err("incomplete Git inventory".into()),
        ),
    ] {
        assert_eq!(
            run(vec![
                Ok(identity.clone()),
                Ok(format!("{row}{suffix}").into_bytes())
            ]),
            result
        );
    }
    assert_eq!(
        run(vec![
            Ok(identity.clone()),
            Ok(row.repeat(2).into_bytes()),
            Err("status".into())
        ]),
        Err("status".into())
    );
    assert_eq!(
        run(vec![Ok(identity), Ok(Vec::new()), Ok(Vec::new())]),
        Ok(true)
    );
    fs::remove_dir(path.join(".git")).unwrap();
    symlink("other", path.join(".git")).unwrap();
    assert_eq!(
        gitlink_checkout_matches(&root, name, COMMIT, |_, _| panic!("followed marker link")),
        Ok(false)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_protects_unmerged_staged_and_changed_physical_objects() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("file with spaces");
    fs::write(&path, b"hello\n").unwrap();
    let tree = parse_tree(format!("100644 blob {CONTENT}\tfile with spaces\0").as_bytes()).unwrap();
    let original = format!("100644 {CONTENT} 0\tfile with spaces\0");
    let changes = |index: &str| checkout_changes(root.path(), &tree, index.as_bytes());
    assert!(changes(&original).unwrap().is_empty());
    for changed in [
        "".into(),
        original.replace(CONTENT, EMPTY),
        original.replace(" 0\t", " 1\t"),
    ] {
        assert_eq!(changes(&changed).unwrap(), ["file with spaces"]);
    }
    for invalid in [
        original.trim_end_matches('\0').to_owned(),
        original.repeat(2),
        original.replace(" 0\t", " 9\t"),
    ] {
        assert!(changes(&invalid).is_err());
    }
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    assert_eq!(changes(&original).unwrap(), ["file with spaces"]);
    fs::remove_file(&path).unwrap();
    symlink("outside", &path).unwrap();
    assert_eq!(changes(&original).unwrap(), ["file with spaces"]);
    let target_hash = hex::encode(Sha256::digest(b"blob 7\0outside"));
    let links =
        parse_tree(format!("120000 blob {target_hash}\tfile with spaces\0").as_bytes()).unwrap();
    let index = format!("120000 {target_hash} 0\tfile with spaces\0");
    assert!(
        checkout_changes(root.path(), &links, index.as_bytes())
            .unwrap()
            .is_empty()
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn creation_overrides_enabled_fsmonitor_and_preserves_checkout_index_errors() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let target = root.join("new");
    fs::create_dir(&target).unwrap();
    let enabled = "'core.fsmonitor'='true'";
    let guarded = "'core.fsmonitor'='true' 'core.fsmonitor'='false'";
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":"entry",
        "git":{"program":env!("CARGO_BIN_EXE_mock-publication-git")},"remote":"origin",
        "environment":{"inherit":[],"values":{"HOME":root,"GIT_CONFIG_PARAMETERS":enabled}},
        "timeout_seconds":10,"output_limit_bytes":4096,"report_directory":"reports/"});
    let git = |args: &[&str], stdout: &str| {
        let argv = [&["--no-replace-objects"][..], args].concat();
        json!({"call":{"cwd":target,"argv":argv,"stdin":""},"stdout":stdout,"exit":0})
    };
    for operation in ["start", "reconstruct"] {
        let mut index = git(&["ls-files", "--stage", "-z"], "");
        index["environment"] = json!({"GIT_CONFIG_PARAMETERS":guarded});
        index["stderr"] = json!("index unavailable");
        index["exit"] = json!(128);
        let plan = [
            json!({"call":{"cwd":root,"argv":["--version"],"stdin":""},"stdout":"git version 2.49.0\n","exit":0}),
            git(
                &["rev-parse", "--verify", "--end-of-options", "HEAD"],
                COMMIT,
            ),
            git(&["ls-tree", "-rz", "--full-tree", COMMIT], ""),
            index,
        ];
        fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
        fs::write(root.join("git-trace"), []).unwrap();
        let result = policy::with_report(
            &root,
            ".chrono-harness/worktree.json",
            serde_json::from_value(settings.clone()).unwrap(),
            &serde_json::to_vec(&settings).unwrap(),
            operation,
            "created",
            |runner, _, _| policy::cleanliness(runner, &target, &json!({})),
        )
        .unwrap();
        assert_eq!(result["status"], "failed");
        assert_eq!(
            result["error"], "Git ls-files exited 128: index unavailable",
            "{operation}"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn reconstruction_keeps_each_index_and_only_reuses_verified_same_root_trees() {
    check_reconstruction_inventory(false, false);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn reconstruction_retries_only_a_delta_stdout_overflow_with_a_bounded_listing() {
    check_reconstruction_inventory(true, false);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn reconstruction_checks_explicit_empty_subtrees_before_caching_leaves() {
    check_reconstruction_inventory(false, true);
}

#[cfg(not(verus_keep_ghost))]
fn check_reconstruction_inventory(overflow: bool, empty_dirs: bool) {
    use serde_json::{Value, json};
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let first = "a".repeat(64);
    let second = "b".repeat(64);
    let empty = "0".repeat(64);
    let (initial, mut listing) = if empty_dirs {
        ("dir/new", format!("100755 blob {second}\tdir/new\0"))
    } else {
        ("old", format!("100644 blob {first}\told\0"))
    };
    let mut modifications = String::new();
    let mut children = Vec::new();
    for i in 0..8192 {
        let path = format!("z{i:06}-{}", "file".repeat(12));
        listing.push_str(&format!("100644 blob {first}\t{path}\0"));
        let mode = if overflow {
            modifications.push_str(&format!(":100644 100755 {first} {first} M\0{path}\0"));
            "100755"
        } else {
            "100644"
        };
        children.extend_from_slice(format!("{mode} {path}\0").as_bytes());
        children.extend_from_slice(&[0xaa; 32]);
    }
    assert!(listing.len() >= 1 << 20);
    let limit = listing.len() + "dir/new".len() - initial.len();
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":"entry",
        "git":{"program":env!("CARGO_BIN_EXE_mock-publication-git")},"remote":"origin",
        "environment":{"inherit":[],"values":{"HOME":root}},
        "timeout_seconds":10,"output_limit_bytes":limit,"report_directory":"reports/"});
    let git = |args: &[&str], out: &str| {
        let argv = [&["--no-replace-objects"][..], args].concat();
        json!({"call":{"cwd":root,"argv":argv,"stdin":""},"stdout":out,"exit":0})
    };
    let delta = format!(
        ":100644 000000 {first} {empty} D\0old\0:000000 100755 {empty} {second} A\0dir/new\0"
    );
    let tree_id =
        |data: &[u8]| Sha256::digest([format!("tree {}\0", data.len()).as_bytes(), data].concat());
    let dir = tree_id(&[b"100755 new\0".as_slice(), &[0xbb; 32]].concat());
    let mut root_entries = [b"40000 dir\0".as_slice(), dir.as_slice()].concat();
    let empty_id = tree_id(b"");
    let nested = tree_id(&[b"40000 inner\0".as_slice(), empty_id.as_slice()].concat());
    if empty_dirs {
        root_entries.extend_from_slice(b"40000 nested\0");
        root_entries.extend_from_slice(&nested);
    }
    root_entries.extend_from_slice(&children);
    let expected = hex::encode(tree_id(&root_entries));
    let directories = |out: &str| git(&["ls-tree", "-rd", "-z", "--full-tree", &second], out);
    let index = git(&["ls-files", "--stage", "-z"], "");
    let changes = |out: &str| {
        git(
            &[
                "diff-tree",
                "--raw",
                "-r",
                "-z",
                "--no-commit-id",
                "--no-abbrev",
                "--no-renames",
                "--no-ext-diff",
                "--no-textconv",
                "--ignore-submodules=none",
                "--no-relative",
                &first,
                &second,
                "--",
            ],
            out,
        )
    };
    let resolve = git(
        &[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{second}^{{tree}}"),
        ],
        &expected,
    );
    let mut failed = index.clone();
    failed["exit"] = json!(128);
    failed["stderr"] = json!("live index unavailable");
    let mut plan = vec![
        json!({"call":{"cwd":root,"argv":["--version"],"stdin":""},"stdout":"git version 2.49.0\n","exit":0}),
        git(&["ls-tree", "-rz", "--full-tree", &first], &listing),
        index.clone(),
    ];
    if overflow {
        let large = format!("{delta}{modifications}");
        let full = format!(
            "100755 blob {second}\tdir/new\0{}",
            listing
                .split_once('\0')
                .unwrap()
                .1
                .replace("100644 blob", "100755 blob")
        );
        assert!(large.len() > limit);
        assert_eq!(full.len(), limit);
        let file = root.join("delta");
        fs::write(&file, &large).unwrap();
        let mut excess = changes("");
        excess["stdout_file"] = json!(file);
        let fallback = |text| git(&["ls-tree", "-rz", "--full-tree", &second], text);
        let mut refused = changes("");
        refused["exit"] = json!(128);
        refused["stderr"] = json!(format!(
            "worktree command exceeded its stdout bound ({limit} B)"
        ));
        let mut noisy = changes("");
        noisy["stderr"] = json!("x".repeat(limit + 1));
        plan.extend([
            resolve.clone(),
            refused,
            resolve.clone(),
            noisy,
            resolve.clone(),
            changes(&"x".repeat(limit)),
            resolve.clone(),
            excess.clone(),
            fallback(&format!("{full}x")),
            resolve.clone(),
            excess.clone(),
            fallback(&listing),
            directories(""),
            resolve,
            excess,
            fallback(&full),
        ]);
    } else if empty_dirs {
        let row = |name: &str, oid: &[u8]| format!("040000 tree {}\t{name}\0", hex::encode(oid));
        let listed = [
            row("dir", &dir),
            row("nested", &nested),
            row("nested/inner", &empty_id),
        ]
        .concat();
        let mut unavailable = directories("");
        unavailable["exit"] = json!(128);
        unavailable["stderr"] = json!("directory listing unavailable");
        plan.extend([resolve.clone(), changes(""), unavailable]);
        for output in [
            listed.replacen("040000 tree", "100644 blob", 1),
            listed.replace(&hex::encode(nested), &first),
            listed.split_once('\0').unwrap().1.to_owned(),
            listed.clone() + &row("dir/new", &empty_id),
            listed.trim_end_matches('\0').to_owned(),
            "x".repeat(limit + 1),
            listed.clone() + &row("other", &empty_id),
            listed,
        ] {
            plan.extend([resolve.clone(), changes(""), directories(&output)]);
        }
    } else {
        plan.extend([
            resolve.clone(),
            changes(""),
            directories(""),
            resolve.clone(),
            changes(delta.trim_end_matches('\0')),
            resolve.clone(),
            changes(&delta.replace("dir/new", "dir/newx")),
            resolve.clone(),
            changes(&delta.replace("100644 000000", "100755 000000")),
            resolve.clone(),
            changes(&format!("{delta}{delta}")),
            resolve,
            changes(&delta),
        ]);
    }
    plan.extend([index, failed]);
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    let report = policy::with_report(
        &root,
        ".chrono-harness/worktree.json",
        serde_json::from_value(settings.clone()).unwrap(),
        &serde_json::to_vec(&settings).unwrap(),
        "reconstruct",
        "reconstructed",
        |runner, _, _| {
            let mut check = |oid: &str| {
                policy::check_input_cleanliness(runner, &root, oid, &json!({})).unwrap_err()
            };
            assert!(check(&first).contains(&format!("at \"{initial}\"")));
            if overflow {
                assert!(check(&second).starts_with("Git diff-tree exited 128:"));
                assert!(check(&second).starts_with("worktree command exceeded its stderr bound"));
                assert_eq!(check(&second), "incomplete Git inventory");
                assert!(check(&second).starts_with("worktree command exceeded its stdout bound"));
                assert_eq!(check(&second), "reconstructed Git tree identity mismatch");
            } else if empty_dirs {
                assert_eq!(
                    check(&second),
                    "Git ls-tree exited 128: directory listing unavailable"
                );
                for _ in 0..4 {
                    assert_eq!(check(&second), "inconsistent Git directory evidence");
                }
                assert_eq!(check(&second), "incomplete Git inventory");
                assert!(check(&second).starts_with("worktree command exceeded its stdout bound"));
                assert_eq!(check(&second), "reconstructed Git tree identity mismatch");
            } else {
                assert_eq!(check(&second), "reconstructed Git tree identity mismatch");
                assert_eq!(check(&second), "incomplete Git inventory");
                assert_eq!(
                    check(&second),
                    "reconstructed Git tree exceeds output limit"
                );
                assert_eq!(check(&second), "Git tree delta source mismatch");
                assert_eq!(check(&second), "duplicate Git tree delta path");
            }
            assert!(check(&second).contains("at \"dir/new\""));
            Err(check(&second))
        },
    )
    .unwrap();
    assert_eq!(
        report["error"],
        "Git ls-files exited 128: live index unavailable"
    );
    assert_eq!(
        report["processes"].as_array().unwrap().len(),
        plan.len() - 1
    );
    for (action, row) in report["processes"]
        .as_array()
        .unwrap()
        .iter()
        .zip(&plan[1..])
    {
        assert_eq!(action["argv"], row["call"]["argv"]);
        let p = &action["process"];
        assert_eq!(p["encoding"], "chrono-retained-process/v2");
        assert!(p.get("stdout_bound_only").is_none());
        assert_eq!(p["output_limit_bytes"], limit);
        if p["failure"].is_null() {
            assert_eq!(p["exit_code"], row["exit"]);
        } else {
            assert_eq!(p["owned_work_joined"], true);
            assert_eq!(p["failure_record"]["error"]["code"], "E_PROCESS_BOUND");
        }
        for stream in ["stdout", "stderr"] {
            let file = row["stdout_file"]
                .as_str()
                .filter(|_| stream == "stdout")
                .map(|f| fs::read(f).unwrap());
            let bytes = file
                .as_deref()
                .unwrap_or_else(|| row[stream].as_str().unwrap_or_default().as_bytes());
            assert_eq!(p[format!("{stream}_complete")], bytes.len() <= limit);
            if bytes.len() > limit {
                assert!(p["failure"].as_str().unwrap().starts_with(&format!(
                    "worktree command exceeded its {stream} bound ({limit} B)"
                )));
            }
            let bytes = &bytes[..bytes.len().min(limit)];
            let packed = hex::decode(p[format!("{stream}_zlib_hex")].as_str().unwrap()).unwrap();
            assert_eq!(p[format!("{stream}_length")], bytes.len());
            assert_eq!(
                p[format!("{stream}_sha256")],
                hex::encode(Sha256::digest(bytes))
            );
            assert_eq!(
                policy::decompress_to_vec_zlib_with_limit(&packed, bytes.len()).unwrap(),
                bytes
            );
        }
    }
    let stored: Value = serde_json::from_slice(
        &fs::read(root.join(report["report_path"].as_str().unwrap())).unwrap(),
    )
    .unwrap();
    assert_eq!(stored, report);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn checkout_observes_each_live_index_and_admits_only_declared_gitlinks() {
    if run_lease_test_in_child(
        "checkout_observes_each_live_index_and_admits_only_declared_gitlinks",
    ) {
        return;
    }
    use serde_json::{Value, json};
    use std::path::Path;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let other = root.join("other");
    for name in [".git", "one", "two", "other"] {
        fs::create_dir(root.join(name)).unwrap();
    }
    fs::write(root.join(".gitmodules"), []).unwrap();
    let program = env!("CARGO_BIN_EXE_mock-publication-git");
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":"entry",
        "git":{"program":program},"remote":"origin","environment":{"inherit":[],"values":{"HOME":root}},
        "registration_program":"./registration","timeout_seconds":30,"output_limit_bytes":1048576,
        "report_directory":"reports/"});
    let config = json!({"artifacts":[{"path":"out[1]/","tracked":false}]});
    let next = "b".repeat(40);
    let contents = format!(
        "100644 blob {EMPTY}\t.gitmodules\x00160000 commit {COMMIT}\tone\x00160000 commit {COMMIT}\ttwo\0"
    );
    let stages = format!(
        "100644 {EMPTY} 0\t.gitmodules\x00160000 {COMMIT} 0\tone\x00160000 {COMMIT} 0\ttwo\0"
    );
    let git = |cwd: &Path, args: &[&str], out: &str| {
        let mut argv = vec!["--no-replace-objects"];
        argv.extend_from_slice(args);
        json!({"call":{"cwd":cwd,"argv":argv,"stdin":""},"stdout":out,"exit":0})
    };
    let tree =
        |cwd: &Path, oid: &str, rows: &str| git(cwd, &["ls-tree", "-rz", "--full-tree", oid], rows);
    let index = |cwd: &Path, rows: &str| git(cwd, &["ls-files", "--stage", "-z"], rows);
    let modules = |stdout: &str, stderr: &str, code: i32| {
        let mut row = git(
            &root,
            &[
                "config",
                "--no-includes",
                "--null",
                "--blob",
                &format!("{COMMIT}:.gitmodules"),
                "--get-regexp",
                r"^submodule\..*\.path$",
            ],
            stdout,
        );
        row["stderr"] = json!(stderr);
        row["exit"] = json!(code);
        row
    };
    let declared = modules(
        "submodule.first.path\none\0submodule.second.path\ntwo\0",
        "",
        0,
    );
    let inventory = |cwd: &Path, rows: &str| {
        let mut step = git(
            cwd,
            &[
                "ls-files",
                "--others",
                "--directory",
                "--no-empty-directory",
                "-z",
                "--",
                ".",
                ":(top,exclude,literal)out[1]/",
            ],
            rows,
        );
        step["pathspec_controls"] = json!("0");
        step
    };
    let query = |paths: &[&str], remaining: &[&str]| {
        let input = json!({"operation":"nonartifact-paths","config":config,"paths":paths});
        json!({"call":{"cwd":root,"argv":["worktree-inputs-v1"],"stdin":input.to_string()},
            "stdout":json!({"paths":remaining}).to_string(),"exit":0})
    };
    let resolve = git(
        &root,
        &["rev-parse", "--verify", "--end-of-options", "HEAD"],
        COMMIT,
    );
    let plan = [
        json!({"call":{"cwd":root,"argv":["--version"],"stdin":""},"stdout":"git version 2.49.0\n","exit":0}),
        tree(&root, COMMIT, &contents),
        index(&root, &stages),
        modules("", "", 1),
        index(&root, &stages),
        modules("", "broken", 1),
        index(&root, &stages),
        modules("submodule.first.path\none\0", "", 0),
        index(&root, &stages),
        declared.clone(),
        inventory(&root, "z\0\0out[1]/data\0a\0"),
        query(&["a", "out[1]/data", "z"], &["a", "z"]),
        resolve.clone(),
        index(&root, &stages),
        index(&root, &stages),
        declared,
        inventory(&root, ""),
        query(&[], &[]),
        tree(&other, COMMIT, ""),
        index(&other, ""),
        inventory(&other, "a\0"),
        query(&["a"], &["extra"]),
        tree(&root, &next, ""),
        index(&root, ""),
        inventory(&root, "a\0a\0"),
        index(&root, &format!("100644 {EMPTY} 0\tnew\0")),
        resolve,
        index(&root, &stages),
        git(
            &root,
            &["rev-parse", "--verify", "--end-of-options", "HEAD"],
            &next,
        ),
        index(&root, ""),
        inventory(&root, "out[1]/file\0"),
        query(&["out[1]/file"], &[]),
    ];
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    let report = policy::with_report(&root,".chrono-harness/worktree.json",
        serde_json::from_value(settings.clone()).unwrap(),&serde_json::to_vec(&settings).unwrap(),
        "inspect","observed",|runner,_,_| {
            let dirty = |name:&str| format!("E_SNAPSHOT_DIRTY: index or working tree differs from the requested snapshot at {name:?}; preserve it for recovery");
            let check = |r:&mut policy::Runner| policy::check_input_cleanliness(r,&root,COMMIT,&config);
            assert_eq!(check(runner).unwrap_err(),dirty("one"));
            assert_eq!(check(runner).unwrap_err(),"E_SNAPSHOT_DIRTY: cannot verify submodule \"one\": Git config exited 1: broken");
            assert_eq!(check(runner).unwrap_err(),dirty("two"));
            assert_eq!(runner.registration().err().unwrap(),"executable not found: ./registration");
            symlink(program,root.join("registration")).unwrap();
            let client=runner.registration()?;
            assert_eq!(check(runner).unwrap_err(),"E_SNAPSHOT_DIRTY: untracked path \"a\" is outside the registered artifact directories; preserve it for recovery");
            assert_eq!(policy::cleanliness(runner,&root,&config).unwrap_err(),dirty("one"));
            check(runner)?;
            assert_eq!(policy::check_input_cleanliness(runner,&other,COMMIT,&config).unwrap_err(),
                "registration returned paths outside the queried batch");
            assert_eq!(policy::check_input_cleanliness(runner,&root,&next,&config).unwrap_err(),"duplicate Git path");
            assert_eq!(policy::check_input_cleanliness(runner,&root,&next,&config).unwrap_err(),dirty("new"));
            assert_eq!(policy::cleanliness(runner,&root,&config).unwrap_err(),dirty("one"));
            policy::cleanliness(runner,&root,&config)?;
            assert!(std::sync::Arc::ptr_eq(&client,&runner.registration()?));
            Ok(())
        }).unwrap();
    assert_eq!(report["status"], "observed", "{report}");
    let calls = fs::read_to_string(root.join("git-trace")).unwrap();
    let actual: Vec<Value> = calls
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(
        actual,
        plan.iter()
            .map(|row| row["call"].clone())
            .collect::<Vec<_>>()
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn gitlink_admission_requires_authority_and_a_loaded_declaration() {
    use policy::{admit_gitlink, module_source};
    let forbidden = |_| -> Result<((), bool), String> { panic!("disabled declaration read") };
    let observe = |_| -> Result<bool, String> { panic!("unapproved checkout observation") };
    assert_eq!(
        admit_gitlink(false, (), forbidden, |_| panic!("lookup"), observe),
        Ok(false)
    );
    assert_eq!(
        admit_gitlink(
            true,
            (),
            |_| Err("declaration read".to_string()),
            |_: bool| panic!("lookup"),
            observe
        ),
        Err("declaration read".into())
    );
    assert_eq!(
        admit_gitlink(true, (), |_| Ok(((), false)), |declared| declared, observe),
        Ok(false)
    );
    assert_eq!(
        admit_gitlink(
            true,
            2,
            |s| Ok((s + 1, true)),
            |declared| declared,
            |s| {
                assert_eq!(s, 3);
                Err("checkout".into())
            }
        ),
        Err("checkout".into())
    );
    let read = |_| -> Result<((), bool), String> { panic!("unnecessary Git config") };
    assert_eq!(
        module_source((), Some(true), || panic!("cached"), false, read),
        Ok(((), true))
    );
    assert_eq!(
        module_source((), None, || false, false, read),
        Ok(((), false))
    );
    assert_eq!(
        module_source((), None, || true, false, |_| Ok(((), true))),
        Ok(((), true))
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn gitlink_snapshot_requires_a_matching_index_and_an_empty_or_clean_checkout() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let name = "vendor/module with space";
    let module = root.join(name);
    let expected = parse_tree(format!("160000 commit {COMMIT}\t{name}\0").as_bytes()).unwrap();
    let index = format!("160000 {COMMIT} 0\t{name}\0");
    let rejected = |index: &str| {
        checkout_changes_with_gitlinks(&root, &expected, index.as_bytes(), |_, _| {
            panic!("read before completing index")
        })
        .unwrap_err()
    };
    assert_eq!(
        rejected(&format!("{index}{index}bad\0")),
        "duplicate Git index stage"
    );
    assert_eq!(rejected(&format!("{index}\0")), "invalid Git index row");
    assert_eq!(rejected(&format!("{index}bad")), "incomplete Git inventory");
    let multi =
        parse_tree(format!("160000 commit {COMMIT}\tb\x00160000 commit {COMMIT}\ta\0").as_bytes())
            .unwrap();
    let both = format!("160000 {COMMIT} 0\tb\x00160000 {COMMIT} 0\ta\0");
    let mut visited = Vec::new();
    assert_eq!(
        checkout_changes_with_gitlinks(&root, &multi, both.as_bytes(), |p, _| {
            visited.push(p.to_owned());
            Ok(false)
        })
        .unwrap(),
        ["a", "b"]
    );
    assert_eq!(visited, ["a", "b"]);
    assert_eq!(
        checkout_changes_with_gitlinks(&root, &multi, both.as_bytes(), |p, _| {
            assert_eq!(p, "a");
            Err("first gitlink".into())
        })
        .unwrap_err(),
        "first gitlink"
    );
    let observe_disk = |declared: bool, staged: &str| {
        checkout_changes_with_gitlinks(&root, &expected, staged.as_bytes(), |path, oid| {
            if !declared {
                return Ok(false);
            }
            gitlink_checkout_matches(&root, path, oid, |_, _| panic!("unexpected Git command"))
        })
        .unwrap()
    };
    assert_eq!(observe_disk(true, &index), [name]);
    fs::create_dir_all(&module).unwrap();
    assert!(observe_disk(true, &index).is_empty());
    assert_eq!(
        checkout_changes(&root, &expected, index.as_bytes()).unwrap(),
        [name]
    );
    assert_eq!(observe_disk(false, &index), [name]);
    for staged in [
        String::new(),
        index.replace(COMMIT, CONTENT),
        index.replace("160000", "100644"),
        index.replace(" 0\t", " 2\t"),
        format!("{index}{}", index.replace(" 0\t", " 1\t")),
    ] {
        assert_eq!(
            checkout_changes_with_gitlinks(&root, &expected, staged.as_bytes(), |_, _| {
                panic!("a dirty index must stop submodule observation")
            })
            .unwrap(),
            [name]
        );
    }
    fs::write(module.join("foreign"), b"untracked").unwrap();
    assert_eq!(observe_disk(true, &index), [name]);
    fs::remove_file(module.join("foreign")).unwrap();

    fs::write(module.join(".git"), b"gitdir: ../metadata\n").unwrap();
    let head = format!("{}\n{COMMIT}\n", module.display());
    let tracked = format!("H 100644 {CONTENT} 0\tfile\0");
    let configured = [
        "--no-optional-locks",
        "-c",
        "core.fsmonitor=false",
        "status",
        "--porcelain=v1",
        "-z",
        "--untracked-files=normal",
        "--ignored=matching",
        "--ignore-submodules=none",
    ];
    for (identity, child_index, status, matches, expected_calls) in [
        (head.clone(), tracked.clone(), "", true, 3),
        (head.replace(COMMIT, CONTENT), tracked.clone(), "", false, 1),
        (
            format!("{}\n{COMMIT}\n", root.display()),
            tracked.clone(),
            "",
            false,
            1,
        ),
        (head.clone(), tracked.replace('H', "h"), "", false, 2),
        (
            head.clone(),
            tracked.replace("100644", "160000"),
            "",
            false,
            2,
        ),
        (head.clone(), tracked.clone(), " M file\0", false, 3),
        (head, tracked, "!! ignored\0", false, 3),
    ] {
        let mut calls = 0;
        let seen = gitlink_checkout_matches(&root, name, COMMIT, |cwd, argv| {
            assert_eq!(cwd, module);
            calls += 1;
            let (arguments, bytes) = match calls {
                1 => (
                    ["rev-parse", "--show-toplevel", "HEAD^{commit}"].as_slice(),
                    identity.as_str(),
                ),
                2 => (
                    ["ls-files", "-v", "--stage", "-z"].as_slice(),
                    child_index.as_str(),
                ),
                3 => (configured.as_slice(), status),
                _ => panic!("unexpected Git command"),
            };
            assert_eq!(argv, arguments);
            Ok(bytes.as_bytes().to_vec())
        });
        assert_eq!(seen.unwrap(), matches);
        assert_eq!(calls, expected_calls);
    }
    assert_eq!(
        gitlink_checkout_matches(&root, name, COMMIT, |_, _| Err("Git failed".into())),
        Err("Git failed".into())
    );
    fs::remove_dir_all(&module).unwrap();
    symlink(temp.path(), &module).unwrap();
    assert_eq!(observe_disk(true, &index), [name]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rebind_rejects_writes_and_restores_historical_outcomes_on_failure() {
    use policy::{
        Update, apply_update, confirm_attachment, rebind_attachment_check as attachment_check,
        resume_attempt, retire_donor,
    };
    assert_eq!(
        apply_update(Update::Reject, "locked", || panic!("write")),
        Err("locked".into())
    );
    apply_update(Update::Keep, "locked", || panic!("write")).unwrap();
    assert_eq!(
        apply_update(Update::Write, "locked", || Err("disk".into())),
        Err("disk".into())
    );
    assert_eq!(
        attachment_check(Err("work".into()), || panic!("backup"), || panic!("stable")),
        Err("work".into())
    );
    assert_eq!(
        attachment_check(Ok(()), || Err("backup".into()), || panic!("stable")),
        Err("backup".into())
    );
    assert!(confirm_attachment(true, true, || panic!("index")).is_err());
    assert!(confirm_attachment(false, false, || panic!("index")).is_err());
    assert_eq!(
        confirm_attachment(true, false, || Err("index".into())),
        Err("index".into())
    );
    assert!(retire_donor(Some(false), || panic!("unlink"), || panic!("rmdir")).is_err());
    assert_eq!(
        retire_donor(Some(true), || Err("unlink".into()), || panic!("rmdir")),
        Err("unlink".into())
    );
    retire_donor(None, || panic!("unlink"), || Ok(())).unwrap();
    for result in [Ok(()), Err("resume failure".to_string())] {
        let mut history = serde_json::json!({"original_outcome":"failed"});
        let original = history["original_outcome"].clone();
        let (_, returned) = resume_attempt(
            &mut history,
            original,
            |report| {
                report["original_outcome"] = serde_json::json!("unknown");
                (report, result.clone())
            },
            |report, old| {
                report["original_outcome"] = old;
                report
            },
        );
        assert_eq!(returned, result);
        assert_eq!(history["original_outcome"], "failed");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn evidence_unlink_requires_both_identity_checks_and_observed_absence() {
    use policy::unlink_alias;
    assert_eq!(
        unlink_alias(
            Err("drift".into()),
            || panic!("unlink"),
            || panic!("stat"),
            || panic!("survivor")
        ),
        Err("drift".into())
    );
    assert_eq!(
        unlink_alias(
            Ok(()),
            || Err("unlink".into()),
            || panic!("stat"),
            || panic!("survivor")
        ),
        Err("unlink".into())
    );
    assert_eq!(
        unlink_alias(
            Ok(()),
            || Ok(()),
            || Err("stat".into()),
            || panic!("survivor")
        ),
        Err("stat".into())
    );
    assert_eq!(
        unlink_alias(Ok(()), || Ok(()), || Ok(true), || panic!("survivor")),
        Err("retired alias remains present".into())
    );
    assert_eq!(
        unlink_alias(Ok(()), || Ok(()), || Ok(false), || Ok(false)),
        Err("survivor changed after alias removal; inspect partial effects".into())
    );
    let calls = std::cell::RefCell::new(Vec::new());
    unlink_alias(
        Ok(()),
        || {
            calls.borrow_mut().push("unlink");
            Ok(())
        },
        || {
            calls.borrow_mut().push("absent");
            Ok(false)
        },
        || {
            calls.borrow_mut().push("survivor");
            Ok(true)
        },
    )
    .unwrap();
    assert_eq!(*calls.borrow(), ["unlink", "absent", "survivor"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rebind_literal_pointer_and_output_rules() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let donor = root.join("donor");
    assert_eq!(policy::new_path(&root, "donor", false), Ok(donor.clone()));
    assert_eq!(policy::rebind_digest(&donor), Ok(None));
    fs::create_dir(&donor).unwrap();
    assert!(
        policy::new_path(&root, "donor", false)
            .unwrap_err()
            .contains("already exists")
    );
    assert_eq!(policy::new_path(&root, "donor", true), Ok(donor.clone()));
    assert_eq!(policy::rebind_pointer(&donor), Ok(None));
    let pointer = donor.join(".git");
    symlink("absent", &pointer).unwrap();
    assert!(
        policy::rebind_pointer(&donor)
            .unwrap_err()
            .contains("absent or regular file")
    );
    assert!(pointer.is_symlink());
    fs::remove_file(&pointer).unwrap();
    fs::write(&pointer, b"gitdir: /../member\n").unwrap();
    assert_eq!(
        policy::rebind_pointer(&donor),
        Err("Git pointer escapes filesystem root".into())
    );
    fs::write(&pointer, b"gitdir: /a/./b/../c\n").unwrap();
    assert_eq!(policy::rebind_pointer(&donor), Ok(Some("/a/c".into())));
    fs::write(&pointer, [255]).unwrap();
    assert_eq!(
        policy::rebind_pointer(&donor),
        Err("new Git pointer is not UTF-8".into())
    );
    fs::write(&pointer, b"gitdir:no space").unwrap();
    assert_eq!(
        policy::rebind_pointer(&donor),
        Err("new Git pointer is malformed".into())
    );
    fs::write(&pointer, b"gitdir: ../member\n\n").unwrap();
    assert_eq!(
        policy::rebind_pointer(&donor),
        Ok(Some(root.join("member")))
    );
    assert_eq!(
        policy::rebind_digest(&donor).unwrap().unwrap(),
        policy::snapshot(&donor, false).unwrap()["sha256"]
    );
    symlink("missing", root.join("broken")).unwrap();
    assert!(policy::new_path(&root, "broken", false).is_err());
    assert!(policy::rebind_digest(&root.join("broken")).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rebind_foreign_lock_and_non_directory_ancestors_are_preserved() {
    use policy::RetainedDirectory::{Backup, Donor};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let retained = root.join("retained");
    policy::entries(&retained, &Backup).unwrap();
    fs::create_dir(&retained).unwrap();
    fs::write(retained.join("gitfile"), b"saved").unwrap();
    fs::create_dir(retained.join("metadata")).unwrap();
    policy::entries(&retained, &Backup).unwrap();
    assert!(policy::entries(&retained, &Donor).is_err());
    let lock = retained.join("index.lock");
    fs::write(&lock, b"busy").unwrap();
    assert_eq!(
        policy::entries(&retained, &Backup),
        Err(format!(
            "preserve unexpected recovery entry: {}",
            lock.display()
        ))
    );
    let mut selected = chrono_worktree::SelectedEntries::default();
    assert!(selected.insert(&lock.join("sub/alias")).is_err());
    assert!(selected.contains(&lock.join("sub/alias")).is_err());
    assert_eq!(fs::read(&lock).unwrap(), b"busy");
    assert_eq!(fs::read(retained.join("gitfile")).unwrap(), b"saved");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn custody_stops_at_first_parent_and_first_survivor_result() {
    use chrono_worktree::SelectedEntries;
    use std::os::unix::fs::MetadataExt;
    let root = tempfile::tempdir().unwrap();
    let mut selected = SelectedEntries::default();
    let pending = root.path().join("a/b/entry");
    assert!(!selected.contains(&pending).unwrap());
    assert!(selected.insert(&pending).unwrap());
    assert!(selected.contains(&pending).unwrap());
    fs::create_dir(root.path().join("a")).unwrap();
    assert!(!selected.contains(&pending).unwrap());
    let alias = root.path().join("alias");
    fs::write(&alias, b"preserved").unwrap();
    assert!(selected.insert(&alias).unwrap());
    let rows = [
        "absent".to_string(),
        "alias".to_string(),
        "alias/sub/file".to_string(),
    ];
    assert_eq!(selected.overlaps(root.path(), &rows[..1]), Ok(false));
    assert_eq!(selected.overlaps(root.path(), &rows), Ok(true));
    let bad = alias.join("sub");
    let expected = format!("{}: {}", bad.display(), fs::metadata(&bad).unwrap_err());
    assert_eq!(
        selected.overlaps(root.path(), rows.iter().rev()),
        Err(expected)
    );
    let m = fs::symlink_metadata(&alias).unwrap();
    let identity = policy::evidence_signature(&m).unwrap().journal_identity();
    assert_eq!(
        identity,
        format!(
            "{}:{}:{}:{}:{}:{}:{}:{}",
            m.dev(),
            m.ino(),
            m.len(),
            m.mtime(),
            m.mtime_nsec(),
            m.ctime(),
            m.ctime_nsec(),
            m.mode()
        )
    );
    assert_eq!(fs::read(&alias).unwrap(), b"preserved");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn custody_protects_actual_entries_and_keeps_distinct_hard_link_names() {
    use chrono_worktree::SelectedEntries;
    let root = tempfile::tempdir().unwrap();
    let evidence = root.path().join("Evidence");
    let other = root.path().join("Other");
    fs::create_dir(&evidence).unwrap();
    fs::create_dir(&other).unwrap();
    let alias = evidence.join("Café");
    let survivor = evidence.join("Survivor");
    let elsewhere = other.join("Café");
    fs::write(&alias, b"original").unwrap();
    fs::hard_link(&alias, &survivor).unwrap();
    fs::hard_link(&alias, &elsewhere).unwrap();

    // Each protected role uses the same actual-directory-entry lookup.
    let mut selected = SelectedEntries::default();
    assert!(selected.insert(&alias).unwrap());
    assert!(!selected.insert(&evidence.join("./Café")).unwrap());
    for name in [
        "Evidence//Café",
        "Evidence/./Café",
        "evidence/Café",
        "Evidence/Cafe\u{301}",
        "Evidence/CAFÉ",
    ] {
        let spelling = root.path().join(name);
        assert_eq!(selected.contains(&spelling).unwrap(), spelling.exists());
    }
    assert!(!selected.contains(&survivor).unwrap());
    assert!(!selected.contains(&elsewhere).unwrap());
    assert!(!selected.contains(&evidence.join("SURVIVOR")).unwrap());
    fs::remove_file(&alias).unwrap();
    assert_eq!(fs::read(&survivor).unwrap(), b"original");
    assert_eq!(fs::read(&elsewhere).unwrap(), b"original");

    // A fresh attempt can identify an already-absent name with a missing parent.
    let mut replay = SelectedEntries::default();
    assert!(replay.insert(&alias).unwrap());
    assert!(replay.contains(&evidence.join("./Café")).unwrap());
    let missing = evidence.join("missing/alias");
    assert!(replay.insert(&missing).unwrap());
    assert!(replay.contains(&evidence.join("missing/./alias")).unwrap());
    assert!(!replay.contains(&survivor).unwrap());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn separate_callers_share_reads_and_exclude_an_overlapping_write() {
    use chrono_worktree::conflicting_paths;
    use std::path::PathBuf;
    let names = |s: &[&str]| s.iter().map(PathBuf::from).collect::<Vec<_>>();
    for (left_r, left_w, right_r, right_w, expected) in [
        (
            vec!["/task/src"],
            vec![],
            vec!["/task/src/main"],
            vec![],
            false,
        ),
        (
            vec!["/task/src"],
            vec![],
            vec![],
            vec!["/task/src/main"],
            true,
        ),
        (
            vec![],
            vec!["/task/src"],
            vec![],
            vec!["/task/src/main"],
            true,
        ),
        (vec![], vec!["/task/src"], vec![], vec!["/task/src2"], false),
        (vec![], vec!["/a/x"], vec![], vec!["/b/x"], false),
        (
            vec![],
            vec!["/git/refs/heads/dev"],
            vec!["/git/refs/heads/dev"],
            vec![],
            true,
        ),
        (
            vec!["/git/index"],
            vec!["/a/x"],
            vec![],
            vec!["/git/index"],
            true,
        ),
    ] {
        let (lr, lw, rr, rw) = (
            names(&left_r),
            names(&left_w),
            names(&right_r),
            names(&right_w),
        );
        assert_eq!(conflicting_paths(&lr, &lw, &rr, &rw), expected);
        assert_eq!(conflicting_paths(&rr, &rw, &lr, &lw), expected);
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn observed_git_replies_control_dispatch_and_the_final_absence_receipt() {
    use chrono_worktree::verified_lifecycle::{RemoteCheck, RemoteSelection};
    use serde_json::json;
    const URL: &str = "https://example.invalid/team/repo.git";
    const BRANCH: &str = "refs/heads/integration/fixed";
    const TARGET: &str = "refs/heads/dev";
    let head = "a".repeat(40);
    let retained = "b".repeat(40);
    let target = format!("{retained}\t{TARGET}\n");
    let branch = format!("{head}\t{BRANCH}\n");
    let both = format!("{branch}{target}");
    let unique = format!("{URL}\n");
    let lease = format!("--force-with-lease={BRANCH}:{head}");
    let refspec = format!(":{BRANCH}");
    let test = |endpoints: &str, before: &str, after: &str, retry_absent: bool| {
        let selection = RemoteSelection {
            remote: "custom",
            endpoint: URL,
            branch_ref: BRANCH,
            retained_ref: TARGET,
            retained: &retained,
            head: &head,
            retry_absent,
        };
        let mut report =
            json!({"remote_branch_removed":false,"remote_branch_removal":"not-attempted"});
        let mut observations = 0;
        let mut pushes = 0;
        let result = selection.run(&mut report, |action| match action {
            RemoteCheck::Git(argv) if argv.first() == Some(&"remote") => {
                assert_eq!(argv, ["remote", "get-url", "--push", "--all", "custom"]);
                Ok(endpoints.as_bytes().to_vec())
            }
            RemoteCheck::Git(argv) if argv.first() == Some(&"ls-remote") => {
                assert_eq!(argv, ["ls-remote", "--symref", "--", URL, BRANCH, TARGET]);
                observations += 1;
                Ok(if observations == 1 { before } else { after }
                    .as_bytes()
                    .to_vec())
            }
            RemoteCheck::Git(argv) if argv.first() == Some(&"push") => {
                pushes += 1;
                assert_eq!(
                    argv,
                    [
                        "push",
                        "--porcelain",
                        "--no-follow-tags",
                        "--recurse-submodules=no",
                        &lease,
                        "--",
                        URL,
                        &refspec
                    ]
                );
                Ok(vec![0xff])
            }
            RemoteCheck::Git(other) => panic!("unexpected Git arguments {other:?}"),
            RemoteCheck::Saved | RemoteCheck::Stable => Ok(Vec::new()),
        });
        (result, pushes, observations, report)
    };
    for (urls, refs, expected_error) in [
        (
            format!("{URL}\n{URL}\n"),
            both.clone(),
            "remote must have exactly the expected push URL",
        ),
        (
            unique.clone(),
            format!("{both}{branch}"),
            "unexpected or duplicate remote ref observation",
        ),
        (
            unique.clone(),
            format!("{target}{head}\trefs/heads/other\n"),
            "unexpected or duplicate remote ref observation",
        ),
        (
            unique.clone(),
            format!("{branch}{head}\t{TARGET}\n"),
            "remote target does not match retained commit",
        ),
        (
            unique.clone(),
            format!("{retained}\t{BRANCH}\n{target}"),
            "remote branch changed or absent without an explicit retry plan",
        ),
        (
            unique.clone(),
            format!("{target}missing-tab\n"),
            "invalid remote ref observation",
        ),
        (
            unique.clone(),
            format!("{target}bad\t{BRANCH}\n"),
            "expected full nonzero lowercase commit OID",
        ),
    ] {
        let (result, pushes, _, report) = test(&urls, &refs, &target, false);
        assert_eq!(result.unwrap_err(), expected_error);
        assert_eq!(pushes, 0);
        assert_eq!(report["remote_branch_removal"], "not-attempted");
    }
    let (result, pushes, observations, report) = test(&unique, &both, &target, false);
    result.unwrap();
    assert_eq!((pushes, observations), (1, 2));
    assert_eq!(report["remote_branch_removed"], true);
    assert_eq!(report["remote_branch_removal"], "verified-absent");
    let (result, pushes, _, report) = test(&unique, &both, &both, false);
    assert_eq!(
        result.unwrap_err(),
        "remote branch absence was not verified"
    );
    assert_eq!(pushes, 1);
    assert_eq!(report["remote_branch_removal"], "attempted-unverified");
    let (result, pushes, _, report) = test(&unique, &target, &target, true);
    result.unwrap();
    assert_eq!(pushes, 0);
    assert_eq!(report["remote_branch_removal"], "already-absent");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn idle_restart_is_not_cleanup_authority() {
    use policy::{IdleAction, after_idle, idle_observation, observe_idle_mode, original_idle_lock};
    assert!(observe_idle_mode(false, false, true, "terminal"));
    assert!(!observe_idle_mode(true, false, true, "active"));
    assert!(!observe_idle_mode(false, true, true, "active"));
    assert!(!observe_idle_mode(false, false, true, "disposed"));
    assert!(original_idle_lock(b"owner\n", b"owner"));
    for lock in ["", "owner", "other\n", "owner\n\n"] {
        assert!(!original_idle_lock(lock.as_bytes(), b"owner"));
    }
    for (attached, head, since) in [
        (false, Some("a"), Some(1)),
        (true, Some("b"), Some(1)),
        (true, None, Some(1)),
        (true, Some("a"), None),
    ] {
        let mut saved = false;
        let result = idle_observation(
            &mut saved,
            attached,
            head,
            "a",
            since,
            |record| {
                *record = true;
                Ok::<(), &str>(())
            },
            |_| panic!("eligibility used an old observation"),
        );
        assert!(saved);
        assert_eq!(result, Ok(false));
    }
    assert_eq!(
        idle_observation(
            (),
            true,
            Some("a"),
            "b",
            Some(0),
            |_| Err("save"),
            |_| panic!("unpublished restart")
        ),
        Err("save")
    );
    assert_eq!(
        idle_observation(
            (),
            true,
            Some("a"),
            "a",
            Some(0),
            |_| panic!("unnecessary restart"),
            |_| Err("clock")
        ),
        Err("clock")
    );
    assert!(matches!(
        after_idle::<()>(Ok(true), false),
        IdleAction::Continue
    ));
    assert!(matches!(
        after_idle::<()>(Ok(false), true),
        IdleAction::BoundArtifacts
    ));
    assert!(matches!(
        after_idle::<()>(Ok(false), false),
        IdleAction::Preserve
    ));
    assert!(matches!(
        after_idle(Err("lease"), true),
        IdleAction::Reset("lease")
    ));
}

verus! {
#[cfg(verus_keep_ghost)]
fn managed_producer_requires_a_complete_operation_name() {
    proof {
        reveal_strlit("test.ok");
        reveal_strlit("test.ok.extra");
        reveal_strlit("Test.ok");
        assert("test.ok"@.len() != "test.ok.extra"@.len());
        assert("test.ok"@[0] != "Test.ok"@[0]);
    }
    let mut ops = Vec::<String>::new();
    let absent = policy::declares_operation(&ops,"test.ok");
    assert(!absent);
    ops.push("test.ok.extra".to_string());
    ops.push("Test.ok".to_string());
    let nearby = policy::declares_operation(&ops,"test.ok");
    assert(!nearby);
    ops.push("test.ok".to_string());
    assert(ops@[2]@ == "test.ok"@);
    assert(policy::declares(ops@,"test.ok"@));
    let exact = policy::declares_operation(&ops,"test.ok");
    assert(exact);
}

#[cfg(verus_keep_ghost)]
fn managed_producer_uses_the_declared_owner(rows:&Vec<policy::ProducerPolicy>, op:&str)
    requires rows.len() == 2,
        !policy::declares(policy::operation_names(rows@[0]), op@),
        policy::declares(policy::operation_names(rows@[1]), op@),
{
    use policy::ProducerDeclarations;
    let owner = policy::operation_producer(rows,op);
    assert(owner matches Some(id) && id@ == rows.name_at(1));
}

#[cfg(verus_keep_ghost)]
fn unclaimed_operation_has_no_directory(rows:&Vec<policy::ProducerPolicy>, op:&str)
    requires forall|i:int| 0 <= i < rows.len() ==>
        !policy::declares(#[trigger] policy::operation_names(rows@[i]), op@),
{
    let owner = policy::operation_producer(rows,op);
    assert(owner.is_none());
}

#[cfg(verus_keep_ghost)]
fn managed_scope_requires_the_original_checkout(index:usize, path:&str) {
    use policy::{managed_request,managed_entry,managed_command};
    let never = |_:&str| -> u8 requires false, { panic!() };
    let no_check = || -> u8 requires false, { panic!() };
    let (check,scope)=managed_request("check",None,None).unwrap();
    assert(scope@=="validate.delta"@);
    let result=managed_entry(&check,None,true);
    assert(result==Ok::<Option<usize>,&str>(None));
    let result=managed_entry(&check,None,false);
    assert(result.is_err());
    let built=managed_command(&check,|| -> (v:u8) ensures v==8, { 8 },never,never);
    assert(built==8);
    let (boot,claim)=managed_request("bootstrap",Some(path),None).unwrap();
    assert(claim@=="bootstrap.build"@);
    let result=managed_entry(&boot,None,true);
    assert(result==Ok::<Option<usize>,&str>(None));
    let result=managed_entry(&boot,Some(index),false);
    assert(result==Ok::<Option<usize>,&str>(Some(index)));
    let r=managed_command(&boot,no_check,
        |p:&str| -> (v:u8) requires p==path, ensures v==9, { 9 },never);
    assert(r==9);
}

#[cfg(verus_keep_ghost)]
fn named_operation_never_inherits_main_exemption(index:usize, main:bool, id:&str, reason:u8) {
    use policy::{managed_request,managed_entry,managed_command};
    let (request,scope)=managed_request("use",None,Some(id)).unwrap();
    assert(scope==id);
    let denied=managed_entry(&request,None,main);
    assert(denied matches Err(msg) && msg@=="managed use requires an enrolled worktree"@);
    let accepted=managed_entry(&request,Some(index),main);
    assert(accepted==Ok::<Option<usize>,&str>(Some(index)));
    let result=managed_command(&request,
        || -> Result<(),u8> requires false, { panic!() },
        |_:&str| -> Result<(),u8> requires false, { panic!() },
        |name:&str| -> (r:Result<(),u8>) requires name==id, ensures r==Err(reason), { Err(reason) });
    assert(result==Err::<(),u8>(reason));
    let result=managed_request("use",None,None);
    assert(result.is_none());
    let result=managed_request("bootstrap",None,None);
    assert(result.is_none());
}

#[cfg(verus_keep_ghost)]
fn selection_is_not_the_participation_declaration(unit:&str, command:u64, prior:String, reason:String) {
    let plain=policy::check_arguments(false,None);
    let collect=policy::check_arguments(true,None);
    let selected=policy::check_arguments(false,Some(unit));
    assert(plain@.len()==1 && plain@[0]@=="check"@);
    assert(collect@.len()==2 && collect@[0]@=="check"@ && collect@[1]@=="--collect"@);
    assert(selected@.len()==3 && selected@[0]@=="check"@ && selected@[1]@=="--unit"@ && selected@[2]@==unit@);

    let early=policy::participating_check(Err::<u64,String>(prior),
        |_:&u64| -> Result<Option<(String,Vec<String>)>,String> requires false {panic!();});
    assert(early==Err::<u64,String>(prior));
    let refused=policy::participating_check(Ok(command),
        |c:&u64| -> (r:Result<Option<(String,Vec<String>)>,String>)
            requires *c==command, ensures r==Err::<Option<(String,Vec<String>)>,String>(reason),
        {Err(reason)});
    assert(refused==Err::<u64,String>(reason));
    let missing=policy::participating_check(Ok(command),
        |_:&u64| -> (r:Result<Option<(String,Vec<String>)>,String>) ensures r==Ok::<Option<(String,Vec<String>)>,String>(None),
        {Ok(None)});
    assert(missing.is_err() && missing->Err_0@=="canonical check has not adopted worktree participation"@);

    let adopted=policy::participating_check(Ok(command),
        |c:&u64| -> (r:Result<Option<(String,Vec<String>)>,String>)
            requires *c==command, ensures r.is_ok() && r->Ok_0.is_some()
                && r->Ok_0.unwrap().0@=="worktree.check"@ && r->Ok_0.unwrap().1==plain,
        {Ok(Some(("worktree.check".to_string(),plain)))});
    assert(adopted==Ok::<u64,String>(command));
    let extra=policy::participating_check(Ok(command),
        |_:&u64| -> (r:Result<Option<(String,Vec<String>)>,String>)
            ensures r.is_ok() && r->Ok_0.is_some() && r->Ok_0.unwrap().1==selected,
        {Ok(Some(("worktree.check".to_string(),selected)))});
    assert(extra.is_err() && extra->Err_0@=="canonical participation must declare worktree.check with check argv"@);
}

#[cfg(verus_keep_ghost)]
fn selected_program_precedes_argument_decoding(path:&str,args:Result<Vec<String>,String>) {
    let absent = policy::selected_inputs(None, || -> (r:Result<Vec<String>,String>)
        requires false,
        { panic!(); });
    assert(absent.is_err() && absent->Err_0@ == "registered program"@);
    let actual = policy::selected_inputs(Some(path), || -> (r:Result<Vec<String>,String>)
        ensures r == args,
        { args });
    assert(match args {
        Ok(argv) => actual == Ok::<(&str,Vec<String>),String>((path,argv)),
        Err(error) => actual == Err::<(&str,Vec<String>),String>(error),
    });
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn settled_age_requires_a_live_owner_and_completed_receipts() {
    use policy::CleanupStage::*;
    use policy::settled_age_candidate as settled;
    expect(policy::age_candidate(false, false));
    expect(!policy::age_candidate(true, false));
    expect(!policy::age_candidate(false, true));
    expect(settled("active", Some(false), Some(&CachesReleased), false));
    expect(settled("retained", Some(false), Some(&Retained), false));
    expect(!settled("disposed", Some(false), Some(&Retained), false));
    expect(!settled("active", None, Some(&Retained), false));
    expect(!settled("active", Some(true), Some(&Retained), false));
    expect(!settled("active", Some(false), None, false));
    expect(!settled("active", Some(false), Some(&WaitingForConsumers), false));
    expect(!settled("active", Some(false), Some(&CachesReleased), true));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn main_ownership_and_snapshot_identity_are_independent() {
    use policy::{enrollment_owner_error, valid_main_ownership, same_main_checkout, same_registry_snapshot};
    expect(enrollment_owner_error(true, None).is_some());
    expect(enrollment_owner_error(false, None).is_none());
    expect(enrollment_owner_error(false, Some(true)).is_some());
    expect(enrollment_owner_error(true, Some(false)).is_some());
    expect(enrollment_owner_error(true, Some(true)).is_none());
    expect(valid_main_ownership(1, 1, true, false));
    expect(valid_main_ownership(1, 1, false, true));
    expect(!valid_main_ownership(2, 1, true, true));
    expect(!valid_main_ownership(1, 1, false, false));
    expect(same_main_checkout(true, true, "ab", "ab"));
    expect(!same_main_checkout(false, true, "ab", "ab"));
    expect(!same_main_checkout(true, false, "ab", "ab"));
    expect(!same_main_checkout(true, true, "ab", "ac"));
    expect(same_registry_snapshot("ab", "ab", "a", "a"));
    expect(!same_registry_snapshot("ab", "ac", "a", "a"));
    expect(!same_registry_snapshot("ab", "ab", "a", "b"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_requires_the_recorded_attachment_and_current_generation() {
    use policy::release_generation as release;
    let schema = Some("chrono-main-cache-release/v1");
    expect(release(None, true, true, Some(7)).is_err());
    expect(release(Some("chrono-main-cache-release/v10"), true, true, Some(7)).is_err());
    expect(release(schema, false, true, Some(7)).is_err());
    expect(release(schema, true, false, Some(7)).is_err());
    expect(release(schema, true, true, None).is_err());
    match release(schema, true, true, Some(7)) {
        Ok(generation) => {
            expect(policy::reusable_release(false, false, 7, Some(generation)));
            expect(!policy::reusable_release(false, false, 8, Some(generation)));
        },
        Err(_) => expect(false),
    }
}

fn expect(value: bool) requires value { if !value { panic!(); } }

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_unavailable_contributor_providers_advance() {
    use policy::{provider_outcome, ProviderOutcome};
    expect(matches!(provider_outcome(0), ProviderOutcome::Accepted));
    expect(matches!(provider_outcome(78), ProviderOutcome::Unavailable));
    expect(matches!(provider_outcome(2), ProviderOutcome::Failed));
    expect(matches!(provider_outcome(124), ProviderOutcome::Failed));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn manifest_protection_precedes_registration_and_age() {
    expect(!policy::manifest_eligible(true, true, true));
    expect(!policy::manifest_eligible(true, false, true));
    expect(policy::manifest_eligible(false, true, false));
    expect(policy::manifest_eligible(false, false, true));
    expect(!policy::manifest_eligible(false, false, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn named_worktree_batch_keeps_the_first_refusal() {
    expect(policy::host_name_batch_exit(0, 0) == 0);
    expect(policy::host_name_batch_exit(0, 65) == 65);
    expect(policy::host_name_batch_exit(65, 0) == 65);
    expect(policy::host_name_batch_exit(66, 67) == 66);
    expect(policy::host_name_batch_exit(67, 66) == 67);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn host_allocation_observes_both_age_boundaries_and_the_head_marker() {
    use policy::{allocatable_head, allocation_can_switch};
    let read = policy::host_status_stream(Ok::<u8,u8>(17), 0);
    expect(read.0 == 0 && read.1 == 17 && read.2 == 0);
    let bad = policy::host_status_stream(Err::<u8,u8>(29), 0);
    expect(bad.0 == 1 && bad.1 == 0 && bad.2 == 29);
    let busy = policy::host_round_outcome(true, false);
    expect(busy.0 == 0);
    assert(busy.1@ == "busy"@);
    let completed = policy::host_round_outcome(true, true);
    expect(completed.0 == 0);
    assert(completed.1@ == "succeeded"@);
    let failed = policy::host_round_outcome(false, true);
    expect(failed.0 == 1);
    assert(failed.1@ == "failed"@);
    expect(policy::service_update_allowed(true, true));
    expect(policy::service_update_allowed(false, false));
    expect(!policy::service_update_allowed(false, true));
    expect(policy::service_record_matches(true,true,true));
    expect(!policy::service_record_matches(false,true,true));
    expect(!policy::service_record_matches(true,false,true));
    expect(!policy::service_record_matches(true,true,false));
    let queued = policy::host_notification_outcome(true);
    expect(queued.0 == 0);
    assert(queued.1@ == "queued"@);
    let unavailable = policy::host_notification_outcome(false);
    expect(unavailable.0 == 1);
    assert(unavailable.1@ == "unavailable"@);
    expect(!policy::clean_lanes_expired(21_599, 0, 21_600));
    expect(!policy::clean_lanes_expired(21_600, 0, 21_600));
    expect(policy::clean_lanes_expired(21_601, 0, 21_600));
    expect(!policy::clean_lanes_expired(0, 1, 21_600));
    expect(!policy::preview_lanes_expired(21_599, true, 0, 21_600));
    expect(!policy::preview_lanes_expired(21_600, false, 0, 21_600));
    expect(policy::preview_lanes_expired(21_600, true, 0, 21_600));
    expect(!policy::preview_lanes_expired(0, true, 1, 0));
    expect(policy::host_removal_allowed(true,true,true,false));
    expect(!policy::host_removal_allowed(false,true,true,false));
    expect(!policy::host_removal_allowed(true,false,true,false));
    expect(!policy::host_removal_allowed(true,true,false,false));
    expect(!policy::host_removal_allowed(true,true,true,true));
    let equal = policy::retained_relation(true);
    let ancestor = policy::retained_relation(false);
    assert(equal@ == "equal"@);
    assert(ancestor@ == "ancestor"@);
    expect(policy::checkpoint_change(0) == Some(false));
    expect(policy::checkpoint_change(1) == Some(true));
    expect(policy::checkpoint_change(2).is_none());
    expect(policy::checkpoint_change(-1).is_none());
    expect(policy::finalize_checkpoint_allowed(true,false,true));
    expect(!policy::finalize_checkpoint_allowed(false,false,true));
    expect(!policy::finalize_checkpoint_allowed(false,true,true));
    expect(!policy::finalize_checkpoint_allowed(true,false,false));
    expect(policy::finalize_checkpoint_allowed(true,true,false));
    expect(policy::finalization_allowed(true,true));
    expect(!policy::finalization_allowed(false,true));
    expect(!policy::finalization_allowed(true,false));
    expect(!policy::finalization_allowed(false,false));
    expect(policy::unregistered_destination(true, true, false, true));
    expect(!policy::unregistered_destination(false, true, false, true));
    expect(!policy::unregistered_destination(true, false, false, true));
    expect(!policy::unregistered_destination(true, true, true, true));
    expect(!policy::unregistered_destination(true, true, false, false));
    expect(policy::contributor_base_preflight(false, false, true, false));
    expect(policy::contributor_base_preflight(true, false, false, false));
    expect(!policy::contributor_base_preflight(false, false, false, false));
    expect(!policy::contributor_base_preflight(false, true, true, false));
    expect(!policy::contributor_base_preflight(false, false, true, true));
    expect(policy::registered_preflight(true, false, false));
    expect(!policy::registered_preflight(false, false, false));
    expect(!policy::registered_preflight(true, true, false));
    expect(!policy::registered_preflight(true, false, true));
    expect(policy::incompatible_resume(true, 1));
    expect(!policy::incompatible_resume(false, 1));
    expect(!policy::incompatible_resume(true, 0));
    expect(!policy::incompatible_resume(true, 128));
    expect(policy::candidate_path(true,false,None));
    expect(policy::candidate_path(false,true,None));
    expect(!policy::candidate_path(false,false,None));
    expect(!policy::candidate_path(true,true,Some(false)));
    expect(policy::candidate_path(false,false,Some(true)));
    expect(policy::fresh_selection(false,0,false));
    expect(!policy::fresh_selection(false,1,false));
    expect(!policy::fresh_selection(false,2,false));
    expect(policy::fresh_selection(false,3,true));
    expect(policy::fresh_selection(true,3,false));
    expect(policy::prepared_destination(true,true,true,false));
    expect(policy::prepared_destination(true,true,false,true));
    expect(!policy::prepared_destination(true,true,false,false));
    expect(!policy::prepared_destination(false,true,true,true));
    expect(!policy::prepared_destination(true,false,true,true));
    expect(policy::resume_selection(false,true,1,false));
    expect(!policy::resume_selection(false,false,1,false));
    expect(policy::resume_selection(true,false,1,false));
    expect(!policy::resume_selection(true,true,2,false));
    expect(!policy::resume_selection(true,false,0,false));
    expect(policy::resume_selection(true,false,2,true));
    expect(policy::resume_selection(true,false,1,true));
    expect(!policy::resume_selection(true,false,0,true));
    expect(policy::registered_resume(true,true,true,false));
    expect(!policy::registered_resume(false,true,true,false));
    expect(!policy::registered_resume(true,false,true,false));
    expect(!policy::registered_resume(true,true,false,false));
    expect(!policy::registered_resume(true,true,true,true));
    expect(policy::immediate_disk_check(false,false,false));
    expect(!policy::immediate_disk_check(true,false,false));
    expect(!policy::immediate_disk_check(false,true,false));
    expect(!policy::immediate_disk_check(false,false,true));
    expect(policy::defer_backend_disk(false,false,true));
    expect(policy::defer_backend_disk(false,true,false));
    expect(!policy::defer_backend_disk(false,false,false));
    expect(!policy::defer_backend_disk(true,true,true));
    expect(policy::insufficient_disk(4,100,5));
    expect(!policy::insufficient_disk(5,100,5));
    expect(!policy::insufficient_disk(6,100,5));
    expect(!policy::insufficient_disk(u64::MAX,u64::MAX,100));
    let refused = policy::disk_decision(4,100,5,false);
    let allowed = policy::disk_decision(4,100,5,true);
    let enough = policy::disk_decision(5,100,5,true);
    expect(refused.0 && !refused.1);
    expect(!allowed.0 && allowed.1);
    expect(!enough.0 && !enough.1);
    expect(allocation_can_switch(true, true, true, true));
    expect(!allocation_can_switch(false, true, true, true));
    expect(!allocation_can_switch(true, false, true, true));
    expect(!allocation_can_switch(true, true, false, true));
    expect(!allocation_can_switch(true, true, true, false));
    expect(allocatable_head(true, false, 0, 4, 6));
    expect(allocatable_head(false, true, 0, 4, 6));
    expect(!allocatable_head(false, false, 4, 4, 6));
    expect(allocatable_head(false, false, 5, 4, 6));
    expect(allocatable_head(true, true, 6, 4, 6));
    expect(!allocatable_head(true, true, 7, 4, 6));
    expect(!allocatable_head(true, true, 0, 6, 6));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn detached_checkout_requires_the_requested_commit_and_unique_detached_registration() {
    use policy::detached_checkout_matches;
    broadcast use vstd::string::group_string_axioms;
    proof { reveal_strlit("commit"); reveal_strlit("other"); assert("commit"@.len() != "other"@.len()); }
    expect(detached_checkout_matches("commit", "commit", true, true));
    expect(!detached_checkout_matches("commit", "other", true, true));
    expect(!detached_checkout_matches("commit", "commit", false, true));
    expect(!detached_checkout_matches("commit", "commit", true, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn rebind_rejects_changed_source_and_preserves_each_original_error() {
    use policy::{RebindIdentity, check_rebind_identity};
    expect(check_rebind_identity(RebindIdentity::Plan, true).is_ok());
    let err = check_rebind_identity(RebindIdentity::Plan, false).unwrap_err();
    expect(err == "rebind plan changed");
    let err = check_rebind_identity(RebindIdentity::Source, false).unwrap_err();
    expect(err == "rebind source or branch changed");
    let err = check_rebind_identity(RebindIdentity::Config, false).unwrap_err();
    expect(err == "rebind configuration changed");
    let err = check_rebind_identity(RebindIdentity::BranchIndex, false).unwrap_err();
    expect(err == "rebind branch HEAD or explicit index tree mismatch");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn rebind_selects_backup_lock_and_index_by_their_actual_state() {
    use policy::{BackupPointer, RebindLockCheck, rebind_backup_pointer, rebind_lock_check,
        rebind_index, rebind_unlocked_attachment, rebind_can_verify_index};
    expect(matches!(rebind_backup_pointer(true, true, true), BackupPointer::Preserved));
    expect(matches!(rebind_backup_pointer(false, false, false), BackupPointer::CheckOriginal));
    expect(matches!(rebind_backup_pointer(false, true, false), BackupPointer::Reject));
    expect(matches!(rebind_backup_pointer(false, false, true), BackupPointer::Reject));
    expect(matches!(rebind_lock_check(true, false), RebindLockCheck::VerifyOwner));
    expect(matches!(rebind_lock_check(false, true), RebindLockCheck::VerifyCompleted));
    expect(matches!(rebind_lock_check(false, false), RebindLockCheck::Reject));
    expect(rebind_unlocked_attachment(false, true));
    expect(!rebind_unlocked_attachment(true, true));
    expect(!rebind_unlocked_attachment(false, false));
    expect(rebind_can_verify_index(true, false));
    expect(!rebind_can_verify_index(true, true));
    expect(!rebind_can_verify_index(false, false));
    broadcast use vstd::string::group_string_axioms;
    proof { reveal_strlit("index"); reveal_strlit("bad"); assert("index"@.len() != "bad"@.len()); }
    expect(matches!(rebind_index(None, "index"), Ok(false)));
    expect(matches!(rebind_index(Some("index"), "index"), Ok(true)));
    expect(rebind_index(Some("bad"), "index").is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn rebind_checks_retained_field_priority_and_previous_outcome() {
    use policy::{first_rebind_mismatch, recovery_result, RecoveryResult, rebind_intent_header,
        rebind_intent_source, rebind_intent_paths};
    expect(first_rebind_mismatch(&[]).is_none());
    expect(first_rebind_mismatch(&[true, true]).is_none());
    expect(matches!(first_rebind_mismatch(&[false, true, false]), Some(0)));
    expect(matches!(first_rebind_mismatch(&[true, false, false]), Some(1)));
    expect(matches!(first_rebind_mismatch(&[true, true, false]), Some(2)));
    let report = Some("chrono-worktree-report/v1");
    let failed = Some("failed");
    let rebind = Some("rebind");
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("failed"); reveal_strlit("rebound"); reveal_strlit("rebind");
        reveal_strlit("wrong"); reveal_strlit("chrono-worktree-rebind-intent/v1");
        assert("failed"@.len() != "rebound"@.len());
        assert("wrong"@.len() != "rebind"@.len());
        assert("wrong"@.len() != "chrono-worktree-rebind-intent/v1"@.len());
    }
    expect(matches!(recovery_result(report, failed, rebind, true), RecoveryResult::FailedRebind));
    expect(matches!(recovery_result(report, failed, rebind, false), RecoveryResult::Terminal));
    expect(matches!(recovery_result(report, failed, Some("wrong"), true), RecoveryResult::Terminal));
    expect(matches!(recovery_result(report, Some("rebound"), rebind, true), RecoveryResult::Terminal));
    expect(matches!(recovery_result(None, failed, rebind, true), RecoveryResult::Unknown));
    expect(matches!(recovery_result(report, None, rebind, true), RecoveryResult::Unknown));
    expect(rebind_intent_header("chrono-worktree-rebind-intent/v1", "rebind"));
    expect(!rebind_intent_header("wrong", "rebind"));
    expect(!rebind_intent_header("chrono-worktree-rebind-intent/v1", "wrong"));
    expect(rebind_intent_source(true, true, true, true, true, true));
    expect(!rebind_intent_source(true, false, true, true, true, true));
    expect(!rebind_intent_source(true, true, true, false, true, true));
    expect(!rebind_intent_source(true, true, true, true, false, true));
    expect(rebind_intent_paths(true, true, true, true, true, true, true, true));
    expect(!rebind_intent_paths(false, true, true, true, true, true, true, true));
    expect(!rebind_intent_paths(true, false, false, true, true, true, true, true));
    expect(!rebind_intent_paths(true, true, true, true, true, false, true, true));
    expect(!rebind_intent_paths(true, true, true, true, true, true, false, true));
    expect(!rebind_intent_paths(true, true, true, true, true, true, true, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn explicit_rebind_observation_and_checkout_inventory() {
    use policy::{rebind_inventory_conflict, rebind_observation_mode_invalid, rebind_observation_matches};
    expect(!rebind_observation_mode_invalid(true, false));
    expect(!rebind_observation_mode_invalid(false, true));
    expect(rebind_observation_mode_invalid(true, true));
    expect(rebind_observation_mode_invalid(false, false));
    expect(rebind_observation_matches(true, true, true));
    expect(!rebind_observation_matches(false, true, true));
    expect(!rebind_observation_matches(true, false, true));
    expect(!rebind_observation_matches(true, true, false));
    // The original checkout can own its own branch. A second checkout cannot.
    expect(!rebind_inventory_conflict(false, true, false, true, false, true));
    expect(rebind_inventory_conflict(false, false, false, false, false, true));
    expect(rebind_inventory_conflict(true, false, false, true, false, false));
    // Only an explicit continuation admits its own existing donor.
    expect(!rebind_inventory_conflict(true, false, true, false, true, true));
    expect(rebind_inventory_conflict(false, false, true, false, true, true));
    expect(rebind_inventory_conflict(true, false, false, false, true, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_metadata_is_moved_once_and_attachment_is_verified() {
    use policy::{rebind_attachment_matches, rebind_metadata_preserved};
    // Already moved, still in place, duplicated, changed or missing.
    expect(rebind_metadata_preserved(true, true, true, false, false));
    expect(rebind_metadata_preserved(false, false, false, true, true));
    expect(!rebind_metadata_preserved(true, false, false, true, true));
    expect(!rebind_metadata_preserved(false, true, false, false, true));
    expect(!rebind_metadata_preserved(true, false, true, false, false));
    expect(!rebind_metadata_preserved(false, false, true, true, false));
    // An originally absent metadata directory is preserved by continued absence.
    expect(rebind_metadata_preserved(true, true, true, true, true));
    expect(rebind_attachment_matches(true, true, true, false, false));
    expect(!rebind_attachment_matches(false, true, true, false, false));
    expect(!rebind_attachment_matches(true, false, true, false, false));
    expect(!rebind_attachment_matches(true, true, false, false, false));
    expect(!rebind_attachment_matches(true, true, true, true, false));
    expect(!rebind_attachment_matches(true, true, true, false, true));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn rebind_observes_links_without_following_and_rejects_special_files() {
    use policy::{RebindEntry, rebind_entry};
    expect(matches!(rebind_entry(true, false, false), RebindEntry::Symlink));
    expect(matches!(rebind_entry(false, true, false), RebindEntry::File));
    expect(matches!(rebind_entry(false, false, true), RebindEntry::Directory));
    expect(matches!(rebind_entry(false, false, false), RebindEntry::Unsupported));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn resume_requires_the_bound_original_plan_and_a_separate_invocation() {
    use policy::{rebind_original_plan_matches, rebind_resume_path_distinct};
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("chrono-worktree-maintenance/v1"); reveal_strlit("rebind");
        reveal_strlit("a"); reveal_strlit("bb"); reveal_strlit("ccc"); reveal_strlit("dddd");
        assert("a"@.len() < "bb"@.len() < "ccc"@.len() < "dddd"@.len());
        assert("a"@.len() < "rebind"@.len() < "chrono-worktree-maintenance/v1"@.len());
    }
    let schema = "chrono-worktree-maintenance/v1";
    expect(rebind_original_plan_matches(schema, "rebind", "a", "a", "bb", "bb"));
    expect(!rebind_original_plan_matches("a", "rebind", "a", "a", "bb", "bb"));
    expect(!rebind_original_plan_matches(schema, "a", "a", "a", "bb", "bb"));
    expect(!rebind_original_plan_matches(schema, "rebind", "bb", "a", "bb", "bb"));
    expect(!rebind_original_plan_matches(schema, "rebind", "a", "a", "a", "bb"));
    expect(rebind_resume_path_distinct("a", "bb", "ccc", "dddd"));
    expect(!rebind_resume_path_distinct("bb", "bb", "ccc", "dddd"));
    expect(!rebind_resume_path_distinct("ccc", "bb", "ccc", "dddd"));
    expect(!rebind_resume_path_distinct("dddd", "bb", "ccc", "dddd"));
}


#[cfg(verus_keep_ghost)]
fn literal_rebind_scope_and_admission() {
    use policy::rebind::*;
    let f = [102u8,47u8]; let i = [105u8,47u8]; let branch = [102u8,47u8,97u8];
    expect(registered_branch(&branch, Some(&f), None));
    expect(registered_branch(&branch, None, Some(&f)));
    expect(!registered_branch(&branch, None, None)); expect(!registered_branch(&branch, Some(&i), Some(&i)));
    let parent = [47u8,97u8]; let child = [47u8,97u8,47u8,98u8]; let sibling = [47u8,97u8,98u8];
    expect(rebind_overlap(&parent,&child)); expect(rebind_overlap(&child,&parent));
    expect(rebind_overlap(&parent,&parent)); expect(!rebind_overlap(&parent,&sibling));
    expect(registered_backup(&[46u8,99u8,104u8,114u8,111u8,110u8,111u8,45u8,104u8,97u8,114u8,110u8,101u8,115u8,115u8,47u8,115u8,116u8,97u8,116u8,101u8,47u8,98u8]));
    expect(!registered_backup(&parent));
    expect(!separate_allocation(&branch,&f)); expect(separate_allocation(&branch,&i));
    expect(one_member(1)); expect(!one_member(0)); expect(!one_member(2));
    expect(main_target(0,true)); expect(!main_target(1,true)); expect(!main_target(0,false));
    expect(!protected_areas(false,false,false,false,false));
    expect(protected_areas(true,false,false,false,false)); expect(protected_areas(false,true,false,false,false));
    expect(protected_areas(false,false,true,false,false)); expect(protected_areas(false,false,false,true,false)); expect(protected_areas(false,false,false,false,true));
}
#[cfg(verus_keep_ghost)]
fn rebind_usable_checkout_and_available_links(err: String) {
    use policy::rebind::*;
    let failed = usable_checkout(2,true,|| -> Result<bool,String> requires false {Ok(true)});
    let unrelated = usable_checkout(0,false,|| -> Result<bool,String> requires false {Ok(true)});
    let index = usable_checkout(0,true,|| -> (r: Result<bool,String>) ensures r == Err::<bool,String>(err) {Err(err)});
    assert(failed == Ok::<bool,String>(false) && unrelated == Ok::<bool,String>(false) && index == Err::<bool,String>(err));
    let unlinked = original_link(None,false,"mismatch"); let inherited = original_link(None,true,"mismatch");
    let confirmed = original_link(Some(true),false,"mismatch"); let wrong = original_link(Some(false),true,"mismatch");
    assert(unlinked == Ok::<bool,&str>(false) && inherited == Ok::<bool,&str>(true) && confirmed == Ok::<bool,&str>(true));
    assert(wrong == Err::<bool,&str>("mismatch"));
    expect(!original_metadata_owned(true,false)); expect(original_metadata_owned(true,true)); expect(original_metadata_owned(false,false));
}
#[cfg(verus_keep_ghost)]
fn allocation_checkout_and_pointer_root(donor: u64, target: u64, a: u8, b: u8)
    requires donor != target, a != b,
{
    use policy::rebind_inputs::pop_pointer_parent;
    use policy::rebind_steps::allocated_checkout;
    let member = [a,b]; let foreign = [b,a];
    let actual = allocated_checkout(Some(&member), &member, donor, target);
    let missing = allocated_checkout(None, &member, donor, target);
    let other = allocated_checkout(Some(&foreign), &member, donor, target);
    assert(actual == donor && missing == target && other == target);
    let mut parts = Vec::<u8>::new();
    parts.push(a); parts.push(b);
    let first = pop_pointer_parent(&mut parts); assert(first.is_ok() && parts@ =~= seq![a]);
    let to_root = pop_pointer_parent(&mut parts); assert(to_root.is_ok() && parts@.len() == 0);
    let over_root = pop_pointer_parent(&mut parts);
    assert(over_root == Err::<(), &str>("Git pointer escapes filesystem root") && parts@.len() == 0);
}

#[cfg(verus_keep_ghost)]
fn retained_directories_and_physical_inputs() {
    use policy::rebind_inputs::*;
    use policy::rebind_steps::{retained_name,RetainedDirectory};
    let backup = RetainedDirectory::Backup; let donor = RetainedDirectory::Donor;
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit(".git"); reveal_strlit("gitfile"); reveal_strlit("metadata");
        assert(".git"@.len() < "gitfile"@.len() < "metadata"@.len());
    }
    expect(retained_name(&backup,Some("gitfile"))); expect(retained_name(&backup,Some("metadata")));
    expect(!retained_name(&backup,None)); expect(!retained_name(&backup,Some(".git")));
    expect(retained_name(&donor,Some(".git"))); expect(!retained_name(&donor,Some("metadata")));
    expect(matches!(admit_physical(PhysicalRole::Target,None),PhysicalInput::Reject));
    expect(matches!(admit_physical(PhysicalRole::Metadata,None),PhysicalInput::Missing));
    expect(matches!(admit_physical(PhysicalRole::Gitfile,None),PhysicalInput::Missing));
    expect(matches!(admit_physical(PhysicalRole::Target,Some(RebindEntry::Directory)),PhysicalInput::Use));
    expect(matches!(admit_physical(PhysicalRole::Gitfile,Some(RebindEntry::File)),PhysicalInput::Use));
    expect(matches!(admit_physical(PhysicalRole::Metadata,Some(RebindEntry::Symlink)),PhysicalInput::Reject));
    expect(matches!(admit_physical(PhysicalRole::Gitfile,Some(RebindEntry::Directory)),PhysicalInput::Reject));
    expect(matches!(admit_physical(PhysicalRole::Target,Some(RebindEntry::Unsupported)),PhysicalInput::Reject));
}

#[cfg(verus_keep_ghost)]
fn physical_rebind_observations(digest: String, other: String, mode: u32, size: u64, io_error: u8)
    requires digest@ != other@, mode != 0, size != 0,
{
    use policy::rebind_inputs::*;
    expect(exclude_git_entry(true,&[46u8,103u8,105u8,116u8]));
    let nested = [46u8,103u8,105u8,116u8,47u8];
    proof { assert(nested@.len() == 5 && seq![46u8,103u8,105u8,116u8].len() == 4); }
    expect(!exclude_git_entry(false,&[46u8,103u8,105u8,116u8])); expect(!exclude_git_entry(true,&nested));
    let missing = physical_observation::<u8,u8>(Err(io_error),true); let failed = physical_observation::<u8,u8>(Err(io_error),false);
    let present = physical_observation::<u8,u8>(Ok(io_error),false);
    assert(missing == Ok::<Option<u8>,u8>(None) && failed == Err::<Option<u8>,u8>(io_error) && present == Ok::<Option<u8>,u8>(Some(io_error)));
    let original = Some(FileIdentity {sha256: digest, size, mode});
    let changed = Some(FileIdentity {sha256: other, size, mode});
    expect(!same_file_input(&original,&changed)); expect(!same_file_input(&original,&None));
    expect(same_file_input(&original,&original)); expect(same_file_input(&None,&None));
}
#[cfg(verus_keep_ghost)]
fn rebind_owned_writes_and_preservation(err: String) {
    use policy::rebind_steps::*;
    expect(matches!(allocation_pointers(true,true,false,false),PointerState::Original));
    expect(matches!(allocation_pointers(false,true,false,true),PointerState::Missing));
    expect(matches!(allocation_pointers(false,true,true,false),PointerState::Disagreement));
    expect(matches!(allocation_pointers(false,true,true,true),PointerState::Attached));
    expect(matches!(allocation_pointers(false,false,true,false),PointerState::Attached));
    let skip = distinct_member(false,false,|| -> Result<bool,String> requires false { Ok(true) });
    let skip_old = distinct_member(true,true,|| -> Result<bool,String> requires false { Ok(true) });
    let read = distinct_member(true,false,|| -> (r: Result<bool,String>) ensures r == Err::<bool,String>(err) {Err(err)});
    assert(skip == Ok::<bool,String>(false) && skip_old == Ok::<bool,String>(false) && read == Err::<bool,String>(err));
    expect(allowed_backlink(false,true)); expect(allowed_backlink(true,false)); expect(!allowed_backlink(false,false));
    expect(head_state(false,true)); expect(head_state(true,false)); expect(!head_state(false,false));
    expect(matches!(metadata_update(false,true),Update::Keep)); expect(matches!(metadata_update(true,false),Update::Write));
    expect(matches!(metadata_update(false,false),Update::Reject));
    expect(!save_original(true,true)); expect(!save_original(false,false)); expect(save_original(false,true));
    let held = incomplete_allocation(true,|| -> Result<bool,String> requires false {Ok(true)});
    let discovered = incomplete_allocation(false,|| -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(true) {Ok(true)});
    assert(held == Ok::<bool,String>(false) && discovered == Ok::<bool,String>(true));
    expect(matches!(pointer_publication(true,false),Update::Write)); expect(matches!(pointer_publication(false,true),Update::Keep));
    expect(matches!(pointer_publication(false,false),Update::Reject));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn digest_stream_size_counts_the_last_bytes_without_wrapping() {
    expect(matches!(policy::add_stream_bytes(7, 8), Some(15)));
    expect(matches!(policy::add_stream_bytes(u64::MAX - 8, 8), Some(n) if n == u64::MAX));
    expect(policy::add_stream_bytes(u64::MAX - 8, 9).is_none());
}
}

#[cfg(not(verus_keep_ghost))]
#[path = "fixtures/allocation.rs"]
mod allocation_fixture;

#[test]
#[cfg(not(verus_keep_ghost))]
fn contributor_dispatch_runs_the_selected_providers_and_preserves_terminal_outcomes() {
    use allocation_fixture::Host;
    use serde_json::json;
    let host = Host::new("contributor_dispatch", json!({}));
    let root = host.base.join("source");
    let trace = root.join("calls");
    let command = |label: &str, exit: u8| {
        json!([
            "/bin/sh",
            "-c",
            "echo \"$0\" >> calls; echo \"$1\"; echo \"$0\" >&2; exit \"$2\"",
            label,
            "{name}",
            exit.to_string()
        ])
    };
    let presenter = json!(["/bin/sh", "-c", "echo present >> calls; /bin/cat"]);
    let mut routes = json!({
        "exact": [{"command":command("declined",78)}, {"command":command("accepted",0),"present":presenter}],
        "any": [{"command":command("busy",73)}],
        "pending": command("advisory",1), "fallback":command("fallback",5), "timeout_seconds":10
    });
    let call = |routes: &serde_json::Value, selection, name, code, labels, stdout| {
        fs::write(
            root.join("routes.json"),
            serde_json::to_vec(routes).unwrap(),
        )
        .unwrap();
        fs::write(&trace, "").unwrap();
        let args = [
            "allocate-contributor",
            "--host-root",
            root.to_str().unwrap(),
            "--routes",
            "routes.json",
            "--kind",
            "math",
            "--name",
            name,
            "--path",
            "../elsewhere",
            "--base",
            "HEAD",
            "--selection",
            selection,
            "--allow-low-disk",
            "0",
        ]
        .map(str::to_owned);
        let outcome = chrono_worktree::run(&args);
        assert_eq!(outcome.exit_code, code, "{outcome:?}");
        assert_eq!(outcome.stdout, stdout);
        assert_eq!(fs::read_to_string(&trace).unwrap(), labels);
        outcome.stderr
    };
    assert_eq!(
        call(
            &routes,
            "exact",
            "two words",
            0,
            "declined\naccepted\npresent\nadvisory\n",
            "two words\n"
        ),
        "declined\naccepted\nadvisory\n"
    );
    call(&routes, "any", "one", 73, "busy\n", "one\n");
    call(&routes, "any", "bad/name", 5, "fallback\n", "bad/name\n");
    routes["any"][0]["command"] = command("absent", 78);
    call(&routes, "any", "one", 5, "absent\nfallback\n", "one\n");
    routes["exact"][1]["present"] = command("broken", 78);
    call(
        &routes,
        "exact",
        "one",
        78,
        "declined\naccepted\nbroken\n",
        "one\n",
    );
    routes["exact"][1]["present"] = json!([]);
    assert!(call(&routes, "exact", "one", 2, "", "").contains("empty contributor command"));
    routes["any"][0]["command"] = json!(["{host}/missing-executable"]);
    assert!(call(&routes, "any", "one", 2, "", "").contains("executable not found"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn external_selector_owns_the_maintenance_lease_after_the_component_exits() {
    use rustix::net::{RecvAncillaryBuffer, RecvAncillaryMessage, RecvFlags, recvmsg};
    use std::{io::IoSliceMut, mem::MaybeUninit};
    use std::{os::fd::OwnedFd, os::unix::net::UnixStream, process::Command};

    let name = "external_selector_owns_the_maintenance_lease_after_the_component_exits";
    if let Ok(root) = std::env::var("CHRONO_MAINTENANCE_LEASE_TEST") {
        let result = chrono_worktree::run(&[
            "acquire-maintenance-lease".into(),
            "--host-root".into(),
            root,
        ]);
        std::process::exit(i32::from(result.exit_code));
    }
    if std::env::var_os("CHRONO_MAINTENANCE_SELECTOR").is_none() {
        // Isolate this selector from unrelated concurrent test processes at fork time.
        let result = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", name, "--nocapture"])
            .env("CHRONO_MAINTENANCE_SELECTOR", "1")
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        return;
    }
    let host = allocation_fixture::Host::new(name, serde_json::json!({}));
    let invoke = || {
        let (receiver, sender) = UnixStream::pair().unwrap();
        let status = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", name, "--nocapture"])
            .env("CHRONO_MAINTENANCE_LEASE_TEST", host.base.join("source"))
            .env("PATH", host.base.join("bin"))
            .stdout(OwnedFd::from(sender))
            .status()
            .unwrap();
        (status.code().unwrap(), receiver)
    };
    let (code, socket) = invoke();
    assert_eq!(code, 0);
    // The Rust test harness can write its test name before the separate descriptor message.
    let lease = loop {
        let mut bytes = [0u8; 512];
        let mut space = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(1))];
        let mut control = RecvAncillaryBuffer::new(&mut space);
        let part = recvmsg(
            &socket,
            &mut [IoSliceMut::new(&mut bytes)],
            &mut control,
            RecvFlags::empty(),
        )
        .unwrap();
        assert_ne!(part.bytes, 0);
        if let Some(RecvAncillaryMessage::ScmRights(mut fds)) = control.drain().next() {
            assert_eq!(bytes[part.bytes - 1], b'L');
            let fd = fds.next().unwrap();
            rustix::io::fcntl_setfd(&fd, rustix::io::FdFlags::CLOEXEC).unwrap();
            break fd;
        }
    };
    let lock = host.common.join("worktree-maintenance/lock");
    use std::os::unix::fs::PermissionsExt;
    assert_eq!(
        lock.parent()
            .unwrap()
            .metadata()
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o700
    );
    assert_eq!(lock.metadata().unwrap().permissions().mode() & 0o777, 0o600);
    assert!(fs::File::open(&lock).unwrap().try_lock().is_err());
    assert_eq!(invoke().0, 75);
    drop(lease);
    fs::File::open(&lock).unwrap().try_lock().unwrap();
    fs::hard_link(&lock, host.base.join("linked lock")).unwrap();
    assert_eq!(invoke().0, 73);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn observation_scope_and_recovery_fail_closed() {
    use policy::{
        complete_status, open_records, pending_action, reminder, row_status, status_pass,
    };
    assert!(complete_status(true, 0, 0, false, 0, false));
    assert!(!complete_status(true, 0, 0, false, 0, true));
    assert!(!complete_status(true, 1, 0, false, 0, false));
    assert_eq!(row_status(true, false, false, true), "blocked");
    assert_eq!(row_status(true, true, false, true), "preserved");
    assert_eq!(pending_action(true, true, "none"), "recover-result-handoff");
    assert_eq!(pending_action(false, true, "none"), "maintain-metadata");
    assert_eq!(reminder(true, false, true, 0), (false, false));
    assert_eq!(reminder(false, false, true, 63), (true, true));
    assert_eq!(reminder(true, true, false, 64), (true, false));
    assert_eq!(
        status_pass((), Ok, |_| Err("inventory".into()), |_| panic!()),
        Err("inventory".into())
    );
    assert_eq!(
        open_records(1, true, true, |n| Ok(n + 1), |n| Ok(n * 3)),
        Ok(6)
    );
    assert_eq!(
        open_records(1, false, true, |_| panic!(), |n| Ok(n + 1)),
        Ok(2)
    );
    assert_eq!(
        open_records(1, true, true, |_| Err("publication".into()), |_| panic!()),
        Err("publication".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn enrollment_and_cache_rotation_respect_generation_and_limits() {
    use policy::{
        DrainAction, drain_action, exceeds_history, expiry_check, gate_retry, generation_valid,
        main_admission,
    };
    assert!(gate_retry(true, false));
    assert!(!gate_retry(true, true));
    assert!(generation_valid(Some("disposed"), "active", false, 1));
    assert!(!generation_valid(Some("retained"), "active", false, 0));
    assert!(!generation_valid(None, "disposed", true, 1));
    assert!(!generation_valid(None, "active", true, 0));
    assert!(!main_admission(true, true, false, true));
    assert_eq!(drain_action(true, true), DrainAction::Age);
    assert_eq!(drain_action(false, true), DrainAction::Cache);
    assert_eq!(drain_action(false, false), DrainAction::Terminal);
    assert!(!exceeds_history(2, 2, 12, 12));
    assert!(exceeds_history(2, 2, 13, 12));
    assert!(exceeds_history(3, 2, 12, 12));
    expiry_check(false, || panic!(), "expired").unwrap();
    assert_eq!(
        expiry_check(true, || Ok(false), "changed"),
        Err("changed".into())
    );
    assert_eq!(
        expiry_check(true, || Err("clock".into()), "changed"),
        Err("clock".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn explicit_cleanup_requires_ordered_observations_and_preserves_unknowns() {
    use policy::{
        RemovalAction, explicit_generation, probe_evidence, removal_action, removal_trace,
    };
    assert!(!explicit_generation(false, false, true, false, 0, false));
    assert!(!explicit_generation(true, false, true, false, 1, false));
    assert_eq!(
        probe_evidence(3, |i| match i {
            0 => Ok(false),
            1 => Err("permission".into()),
            _ => panic!(),
        }),
        Err("permission".into())
    );
    assert_eq!(
        probe_evidence(2, |i| {
            assert_eq!(i, 0);
            Ok(true)
        }),
        Ok(true)
    );
    assert_eq!(removal_trace(2, |i| Ok((i == 1, i == 0))), Ok(false));
    assert_eq!(removal_trace(1, |_| Ok((true, true))), Ok(false));
    assert_eq!(
        removal_trace(4, |i| {
            assert!(i < 3);
            Ok((i == 0, i == 2))
        }),
        Ok(true)
    );
    assert_eq!(
        removal_trace(3, |i| match i {
            0 => Ok((true, false)),
            1 => Err("argv".into()),
            _ => panic!(),
        }),
        Err("argv".into())
    );
    assert_eq!(
        removal_action(true, true, true, false),
        RemovalAction::Dispose
    );
    assert_eq!(
        removal_action(true, true, false, false),
        RemovalAction::KeepPending
    );
    assert_eq!(
        removal_action(false, false, false, true),
        RemovalAction::ClearPending
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn registered_use_needs_one_owner_and_complete_stage_inputs() {
    use policy::{bootstrap_allowed, registered_operation, scope_allowed};
    assert!(scope_allowed("maintain", true, true, false));
    assert!(!scope_allowed("maintain", false, true, false));
    assert!(!scope_allowed("status", true, false, false));
    assert!(bootstrap_allowed("deploy-owner", true, true, true, false));
    assert!(!bootstrap_allowed("deploy-owner", true, true, false, false));
    assert!(!bootstrap_allowed("bootstrap", true, true, true, false));
    assert_eq!(registered_operation(vec!["use"]), Ok("use"));
    assert!(registered_operation(vec!["use", "use"]).is_err());
    assert!(registered_operation::<&str>(vec![]).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn namespace_collision_and_durable_writes_keep_the_first_error() {
    use policy::{namespace_write, persist_record, process_stream};
    namespace_write(true, || panic!(), || panic!()).unwrap();
    namespace_write(false, || Ok(()), || panic!()).unwrap();
    namespace_write(false, || Err("collision".into()), || true).unwrap();
    assert_eq!(
        namespace_write(false, || Err("collision".into()), || false),
        Err("collision".into())
    );
    assert_eq!(
        persist_record(
            1,
            true,
            |_| Err("write".into()),
            |_| panic!(),
            |_, _| panic!()
        ),
        Err("write".into())
    );
    assert_eq!(
        persist_record(1, false, Ok, |_| Err("sync".into()), |_, _| panic!()),
        Err("sync".into())
    );
    for immutable in [true, false] {
        persist_record(
            0,
            immutable,
            |n| Ok(n + 1),
            |n| Ok(n + 1),
            |n, mode| {
                assert_eq!((n, mode), (2, immutable));
                Ok(())
            },
        )
        .unwrap();
    }
    assert!(process_stream("a", "a", 2, 2));
    assert!(!process_stream("a", "b", 2, 2));
    assert!(!process_stream("a", "a", 3, 2));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn coordinator_drift_stops_before_the_next_original() {
    use policy::{anchor_files, live_policy, policy_format};
    assert_eq!(anchor_files(false, || panic!(), || panic!()), Ok(false));
    assert_eq!(anchor_files(true, || Ok(false), || panic!()), Ok(false));
    assert_eq!(
        anchor_files(true, || Err("config".into()), || panic!()),
        Err("config".into())
    );
    assert_eq!(
        anchor_files(true, || Ok(true), || Err("policy".into())),
        Err("policy".into())
    );
    for (schema, kernel) in [
        ("chrono-worktree-automatic-cleanup/v1", false),
        ("chrono-worktree-automatic-cleanup/v2", true),
    ] {
        assert_eq!(policy_format(schema, true, true, true), Ok(kernel));
        assert!(policy_format(schema, true, false, true).is_err());
    }
    assert!(policy_format("unknown", true, true, true).is_err());
    assert_eq!(live_policy(true, true), (true, true));
    assert_eq!(live_policy(true, false), (false, true));
    assert_eq!(live_policy(false, true), (true, false));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn owner_stage_replays_registration_and_binds_the_first_diagnostic() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    let git = env!("CARGO_BIN_EXE_mock-publication-git");
    let settings = json!({"schema":"chrono-worktree-config/v3","host_config":".chrono-harness/config.json",
        "remote":"origin","git":{"program":git},"environment":{"inherit":[],"values":{"HOME":root}},
        "timeout_seconds":30,"output_limit_bytes":1048576,"report_directory":"reports/"});
    let head = COMMIT;
    let tree = "b".repeat(40);
    let digest = |bytes: &[u8]| hex::encode(Sha256::digest(bytes));
    let observed = json!({"commit":head,"tree":tree,"dirty":false,"error":null});
    let binding = |path: &str| json!({"path":path,"sha256":digest(path.as_bytes()),"version":"1"});
    let policy = json!({"entrypoint":{"script":"start.sh"},"projects":"projects.json","operations":["build"],
        "rust_toolchain":"stable","tool_bindings":{"cargo":binding("cargo"),"rustc":binding("rustc")}});
    let projects = json!({"projects":[{"actions":{"build":{"tool":"cargo","operation":"build","argv":["test"]}}}],"scripts":[]});
    let step = |argv: &[&str], stdout: &str| json!({"call":{"cwd":root,"argv":argv,"stdin":""},"stdout":stdout,"exit":0});
    let rev = step(
        &[
            "--no-replace-objects",
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{head}^{{tree}}"),
        ],
        &tree,
    );
    let mut plan = vec![step(&["--version"], "git version 2.49.0\n"), rev.clone()];
    let mut registrations = json!({});
    for (path, body) in [
        ("profile.json", policy.to_string()),
        ("projects.json", projects.to_string()),
        ("start.sh", "entry".into()),
    ] {
        fs::write(root.join(path), &body).unwrap();
        registrations[path] = json!(digest(body.as_bytes()));
        plan.push(step(
            &["--no-replace-objects", "show", &format!("{head}:{path}")],
            &body,
        ));
    }
    let stream = |name: &str| {
        let path = format!(".chrono-harness/state/{name}");
        fs::write(root.join(&path), b"data").unwrap();
        json!({"path":path,"sha256":digest(b"data"),"size":4})
    };
    let cargo = root.join("cargo");
    let rustc = root.join("rustc");
    let mut stage = json!({"source":{"state":"clean","commit":head,"tree":tree,"before":observed,"after":observed},
        "installed":[],"registrations":registrations,"executables":[binding("cargo"),binding("rustc")],
        "selection":{"cargo":cargo,"rustc":rustc,"compiler":rustc,"toolchain":"stable"},
        "versions":{"cargo":"1","rustc":"1"},
        "environment":{"RUSTUP_TOOLCHAIN":"stable","RUSTC":rustc,"RUSTC_WRAPPER":"","RUSTC_WORKSPACE_WRAPPER":""},
        "operations":[{"operation":"build","tool":"cargo","argv":[cargo,"test"],"cwd":root,
            "pid":1,"exit_code":0,"executable_sha256":digest(b"cargo"),"stdout":stream("out"),"stderr":stream("err")}]});
    stage["executables"][0]["path"] = json!(cargo);
    stage["executables"][1]["path"] = json!(rustc);
    let cases = [
        "good",
        "null-path",
        "null-flag",
        "missing",
        "relocated",
        "allowed",
        "short",
        "first",
        "decode",
        "process",
        "stream-path",
        "duplicate",
        "size",
    ];
    plan.extend(cases.iter().skip(1).map(|_| rev.clone()));
    fs::write(root.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(root.join("git-trace"), []).unwrap();
    let result = policy::with_report(
        &root,
        ".chrono-harness/worktree.json",
        serde_json::from_value(settings.clone()).unwrap(),
        &serde_json::to_vec(&settings).unwrap(),
        "inspect",
        "observed",
        |runner, _, _| {
            for case in cases {
                let mut input = policy.clone();
                let mut data = stage.clone();
                let tool = &mut input["tool_bindings"]["cargo"];
                let expected = match case {
                    "good" => None,
                    "null-path" | "null-flag" | "missing" => {
                        match case {
                            "null-path" => tool["path"] = Value::Null,
                            "null-flag" => tool["allow_relocation"] = Value::Null,
                            _ => { tool.as_object_mut().unwrap().remove("path"); }
                        }
                        Some("invalid owner stage executable binding")
                    }
                    "relocated" => {
                        tool["path"] = json!("other");
                        Some("owner stage executable relocation is not permitted")
                    }
                    "allowed" => {
                        tool["path"] = json!("other");
                        tool["allow_relocation"] = json!(true);
                        None
                    }
                    "short" => {
                        data["executables"] = json!([]);
                        Some("owner stage requires exactly Cargo and rustc bindings")
                    }
                    "first" => {
                        data["source"]["state"] = json!("changed");
                        data["executables"] = json!([]);
                        Some("owner stage requires its original clean source and no installations")
                    }
                    "decode" => {
                        data["source"]["state"] = json!("changed");
                        tool["path"] = Value::Null;
                        Some("invalid owner stage executable binding")
                    }
                    "process" => {
                        data["operations"][0]["exit_code"] = json!(1);
                        data["operations"][0]["stdout"]["size"] = json!(3);
                        Some("owner stage producer operation execution differs: build")
                    }
                    "stream-path" => {
                        data["operations"][0]["exit_code"] = json!(1);
                        data["operations"][0]["stdout"]["path"] = Value::Null;
                        Some("owner stage original stream path")
                    }
                    "duplicate" => {
                        data["operations"][0]["stderr"] = data["operations"][0]["stdout"].clone();
                        Some("owner stage original process stream differs: duplicate address")
                    }
                    "size" => {
                        data["operations"][0]["stdout"]["size"] = json!(3);
                        Some("owner stage original process stream differs: .chrono-harness/state/out")
                    }
                    _ => unreachable!(),
                };
                let got = policy::validate_stage(runner, &root, head, "profile.json", &input, &data);
                assert_eq!(got.err().as_deref(), expected, "{case}");
            }
            Ok(())
        },
    ).unwrap();
    assert_eq!(result["status"], "observed", "{result}");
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
fn managed_claim_uses_exact_bytes_rejects_overlap_and_preserves_corruption() {
    if run_lease_test_in_child(
        "managed_claim_uses_exact_bytes_rejects_overlap_and_preserves_corruption",
    ) {
        return;
    }
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let scopes = std::collections::BTreeMap::from([(
        "build".into(),
        policy::CommandScope {
            reads: vec!["git:head".into()],
            writes: vec!["checkout".into()],
        },
    )]);
    let enter = |token: &str| {
        policy::enter_scope(
            &root,
            &scopes,
            || {
                Ok(policy::CheckoutIdentity {
                    top: root.clone(),
                    common: root.join("repo"),
                    metadata: root.join("meta"),
                    head: COMMIT.into(),
                    branch: "refs/heads/dev".into(),
                })
            },
            "build",
            token,
        )
    };
    let held = enter("first").unwrap().unwrap();
    let directory = root.join("operation-scopes");
    let path = fs::read_dir(&directory)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let bytes = fs::read(&path).unwrap();
    assert_eq!(
        path,
        directory.join(format!("use-{}.json", hex::encode(Sha256::digest(&bytes))))
    );
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&bytes).unwrap(),
        json!({"operation":"build","token":"first","reads":[root.join("meta/HEAD")],"writes":[root]})
    );
    assert_eq!(
        enter("second").err().unwrap(),
        "managed operation overlaps a live read/write scope held by build"
    );
    assert_eq!(policy::cleanup_scopes(&root), Ok(0));
    assert_eq!(fs::read(&path).unwrap(), bytes);
    drop(held);
    assert!(!path.exists());
    fs::write(&path, b"{").unwrap();
    assert!(
        policy::cleanup_scopes(&root)
            .unwrap_err()
            .starts_with("managed scope record identity differs")
    );
    assert_eq!(fs::read(&path).unwrap(), b"{");
    fs::write(&path, bytes).unwrap();
    assert_eq!(policy::cleanup_scopes(&root), Ok(1));
    assert!(!path.exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn owner_identity_requires_original_inode_and_file_bytes() {
    use chrono_worktree::verified_owner_publication::binding_equal;
    use std::os::unix::fs::MetadataExt;
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("selected");
    assert!(policy::owner_binding(&path).is_err());
    fs::write(&path, b"old").unwrap();
    let first = policy::owner_binding(&path).unwrap();
    let metadata = fs::metadata(&path).unwrap();
    assert_eq!(
        first.identity,
        format!("{}:{}", metadata.dev(), metadata.ino())
    );
    assert_eq!(first.size, 3);
    assert_eq!(first.sha256, hex::encode(Sha256::digest(b"old")));
    assert!(binding_equal(
        &first,
        &policy::owner_binding(&path).unwrap()
    ));
    let previous = tmp.path().join("previous");
    fs::rename(&path, &previous).unwrap();
    fs::write(&path, b"old").unwrap();
    let next = policy::owner_binding(&path).unwrap();
    assert_eq!(next.sha256, first.sha256);
    assert!(!binding_equal(&first, &next));
    fs::write(&path, b"new").unwrap();
    assert!(!binding_equal(
        &next,
        &policy::owner_binding(&path).unwrap()
    ));
    let link = tmp.path().join("link");
    symlink(&previous, &link).unwrap();
    assert_eq!(
        policy::owner_binding(&link).unwrap_err(),
        "ownership lease must be a physical regular file"
    );
    assert!(binding_equal(
        &first,
        &policy::owner_binding(&previous).unwrap()
    ));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn owner_adoption_holds_only_verified_originals() {
    use serde_json::{Value, json};
    let Some(root) = retention_child("owner_adoption_holds_only_verified_originals") else {
        return;
    };
    let path = ".chrono-harness/state/automatic-cleanup-v2/adopt.json";
    let stage = ".chrono-harness/state/stage.json";
    let slot = ".chrono-harness/state/bootstrap-owner-current.json";
    fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
    let original = json!({"schema":"chrono-worktree-owner-adoption/v1","stage_result":stage,"source_commit":"old"});
    let bytes = serde_json::to_vec(&original).unwrap();
    fs::write(root.join(path), &bytes).unwrap();
    let mut adopted = original;
    adopted["receipt"] = json!({"path":path,"sha256":hex::encode(Sha256::digest(&bytes))});
    let check = |v: &Value| policy::protect_adoption(&root, v);
    assert_eq!(
        check(&json!({})).err().unwrap(),
        "current owner adoption schema"
    );
    let mut changed = adopted.clone();
    changed["source_commit"] = json!("new");
    assert_eq!(
        check(&changed).err().unwrap(),
        "current owner adoption original changed"
    );
    let mut missing = json!({"schema":"chrono-worktree-owner-adoption/v1"});
    let raw = serde_json::to_vec(&missing).unwrap();
    fs::write(root.join(path), &raw).unwrap();
    missing["receipt"] = json!({"path":path,"sha256":hex::encode(Sha256::digest(&raw))});
    assert_eq!(check(&missing).err().unwrap(), "owner adoption stage path");
    fs::write(root.join(path), &bytes).unwrap();
    let publish = |action: Value| json!({"operation":"publication","action":action});
    let read = publish(json!({"kind":"read","path":path,"consumer":null}));
    let held = publish(json!({"kind":"reference-held","slot":slot,"path":path,"inputs":[stage]}));
    let release = |token: u64| publish(json!({"kind":"release-read","token":token}));
    let ok = json!({"Ok":null});
    let exchanges = vec![
        (json!({"operation":"explicit-read-scopes"}), ok.clone()),
        (read.clone(), json!({"Ok":1})),
        (release(1), ok.clone()),
        (read.clone(), json!({"Ok":2})),
        (release(2), ok.clone()),
        (held.clone(), json!({"Err":"cannot hold"})),
        (read, json!({"Ok":3})),
        (release(3), ok.clone()),
        (held, json!({"Ok":4})),
        (release(4), ok),
    ];
    fs::write(
        root.join("exchanges.json"),
        serde_json::to_vec(&exchanges).unwrap(),
    )
    .unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    // Keep the session live across individual read guards as the report scope does.
    let session = policy::RetentionInventory::adopted(&root).unwrap().unwrap();
    changed["receipt"]["sha256"] = json!("wrong");
    assert_eq!(
        check(&changed).err().unwrap(),
        "current owner adoption original changed"
    );
    assert_eq!(check(&adopted).err().unwrap(), "cannot hold");
    drop(check(&adopted).unwrap().unwrap());
    drop(session);
    assert_eq!(fs::read(root.join(path)).unwrap(), bytes);
    assert!(!root.join(slot).exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn deployment_refuses_drift_and_does_not_settle_partial_adoption() {
    use policy::{
        adopted_original, adoption_matches, inventory_entry, replace_prepared, selected_owner,
        settle_adoption,
    };
    assert_eq!(inventory_entry(false, true, true), Err(false));
    assert_eq!(inventory_entry(true, true, false), Err(true));
    assert_eq!(inventory_entry(true, false, true), Err(true));
    inventory_entry(true, false, false).unwrap();
    assert_eq!(selected_owner(Some(false), true, || panic!()), Ok(false));
    assert_eq!(selected_owner(None, false, || panic!()), Ok(true));
    assert_eq!(adoption_matches(false, || panic!()), Ok(false));
    assert_eq!(
        adopted_original(true, true, false, || panic!(), || panic!()),
        Ok(false)
    );
    assert_eq!(
        adopted_original(true, true, true, || Ok(false), || panic!()),
        Ok(false)
    );
    assert_eq!(
        adopted_original(true, true, true, || Ok(true), || Err("slot".into())),
        Err("slot".into())
    );
    assert!(replace_prepared(false, || panic!()).is_err());
    assert_eq!(
        replace_prepared(true, || Err("rename".into())),
        Err("rename".into())
    );
    assert_eq!(
        settle_adoption::<(), _, _>(Err("guard".into()), || panic!(), || panic!()),
        Err("guard".into())
    );
    assert_eq!(
        settle_adoption(Ok(5), || Err("save".into()), || panic!()),
        Err("save".into())
    );
    assert_eq!(
        settle_adoption(Ok(5), || Ok(()), || Err("settle".into())),
        Err("settle".into())
    );
    assert_eq!(settle_adoption(Ok(5), || Ok(()), || Ok(())), Ok(5));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn adoption_lookup_skips_other_commits_and_preserves_the_original_slot() {
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path().canonicalize().unwrap();
    let slot = root.join(".chrono-harness/state/bootstrap-owner-current.json");
    fs::create_dir_all(slot.parent().unwrap()).unwrap();
    fs::create_dir_all(root.join(".chrono-harness/bin")).unwrap();
    let lookup = |id: &str| {
        chrono_worktree::run(
            &[
                "adopted-owner-v1",
                root.to_str().unwrap(),
                ".chrono-harness/bin/owner",
                "--if-installed",
                id,
            ]
            .map(String::from),
        )
    };
    let missing = lookup("a");
    assert_eq!((missing.exit_code, missing.stdout.as_str()), (0, "null\n"));
    let original = br#"{"schema":"chrono-worktree-owner-adoption/v1","source_commit":"a"}"#;
    fs::write(&slot, original).unwrap();
    let different = lookup("b");
    assert_eq!(
        (different.exit_code, different.stdout.as_str()),
        (0, "null\n")
    );
    let matched = lookup("a");
    assert_eq!(matched.exit_code, 2);
    assert!(matched.stderr.starts_with("E_OWNER_ADOPTION: "));
    assert!(matched.stdout.is_empty());
    assert_eq!(fs::read(&slot).unwrap(), original);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn start_registration_requires_both_owners_and_keeps_the_first_failure() {
    use serde_json::json;
    let config = json!({"artifacts":[{"tracked":true,"path":"tracked/"},{"tracked":false,"path":"reports/"}]});
    let map = json!({"files":[{"path":"policy"}]});
    let check = |name, dir| policy::registered_policy_inputs(&config, &map, name, dir);
    check("policy", "reports/start/").unwrap();
    assert_eq!(
        check("different", "tracked/").unwrap_err(),
        "worktree configuration is not explicitly registered in FILEMAP"
    );
    for path in ["tracked/", "reports-other/"] {
        assert_eq!(
            check("policy", path).unwrap_err(),
            "worktree report directory lacks a registered untracked artifact owner"
        );
    }
    let malformed = json!({"artifacts":[{"path":"reports/"},{"tracked":false}]});
    assert!(policy::registered_policy_inputs(&malformed, &map, "policy", "reports/").is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn initialization_rejects_bad_arguments_before_reading_the_host() {
    for tail in [
        vec!["--path", "p", "--", ""],
        vec!["--path", "", "--", "child"],
        vec!["--path", "p", "--refusal-file", "", "--", "child"],
        vec!["--path", "p", "--refusal-file", "r", "--"],
        vec!["--path", "p", "child"],
    ] {
        let mut args = vec!["with-initialization-lease", "--host-root", "unavailable"];
        args.extend(tail);
        let result = chrono_worktree::run(&args.into_iter().map(String::from).collect::<Vec<_>>());
        assert_eq!(result.exit_code, 64);
        assert!(result.stdout.is_empty());
        assert!(
            result
                .stderr
                .starts_with("expected with-initialization-lease")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn creation_keeps_the_first_error_and_only_recovers_inventory_publication() {
    assert_eq!(
        policy::write_report(Ok(1), Ok, |_| Err("sync".into()), |_| panic!()),
        Err("sync".into())
    );
    assert_eq!(
        policy::prepare_report::<(), _, _>(Some("spawn".into()), 1, |_| panic!(), || panic!()),
        Err("spawn".into())
    );
    assert_eq!(
        policy::prepare_report::<(), _, _>(None, 7, |n| n.to_string(), || panic!()),
        Err("7".into())
    );
    assert_eq!(
        policy::publication_result("maintain", true, "save".into(), Some),
        Ok(Some("save".into()))
    );
    assert_eq!(
        policy::publication_result::<(), _>("start", true, "save".into(), |_| panic!()),
        Err("save".into())
    );
    assert_eq!(
        policy::after_intent::<(), _>(Err("intent".into()), || panic!()),
        Err("intent".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn allocation_checks_source_before_loading_config_and_lease_before_launch() {
    assert!(policy::allocation_source(false, || panic!()).is_err());
    assert!(policy::allocation_source(true, || Ok(false)).is_err());
    assert_eq!(
        policy::allocation_source(true, || Err("read".into())),
        Err("read".into())
    );
    assert_eq!(
        policy::request_mode("resume-registered", "first-registered"),
        (true, false, false, true)
    );
    assert_eq!(
        policy::request_mode("resume-prepared", "first-registered"),
        (true, true, false, false)
    );
    assert_eq!(
        policy::contributor_command(true, true, false),
        Some(("--preparation", 1800))
    );
    assert_eq!(
        policy::contributor_command(true, false, false),
        Some(("--resume-check", 120))
    );
    assert_eq!(policy::contributor_command(false, false, false), None);
    for key in ["", "abc.", "a_b", "\u{e9}", "/"] {
        assert!(!policy::valid_stale_key(key.as_bytes()));
    }
    assert!(policy::valid_stale_key(b"Az-09"));
    assert_eq!(
        policy::acquire_pair(false, || panic!(), || Ok(None::<u8>), || panic!()),
        Err("host maintenance is busy".into())
    );
    assert_eq!(
        policy::acquire_pair(true, || Ok(1), || panic!(), || Ok(None)),
        Err("checkout initialization is busy".into())
    );
    assert_eq!(
        policy::acquire_pair(true, || Ok(1), || panic!(), || Ok(Some(2))),
        Ok((1, 2))
    );
    assert!(policy::initialized::<(), _>(false, || panic!()).is_err());
    assert_eq!(
        policy::lease_result(Ok(73), Some("file"), |_, _| panic!()),
        (73, None)
    );
    assert_eq!(
        policy::lease_result(Err("busy".into()), Some("file"), |f, e| {
            assert_eq!((f, e.as_str()), ("file", "busy"));
            Err("exists".into())
        }),
        (73, Some(("busy".into(), Some("exists".into()))))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn preparation_keeps_pending_state_on_failures_and_refuses_a_changed_attachment() {
    assert_eq!(policy::preparation_result(false, 78, false), Ok(false));
    assert!(policy::preparation_result(true, 78, true).is_err());
    assert!(policy::preparation_result(false, 0, false).is_err());
    assert_eq!(policy::preparation_result(false, 0, true), Ok(true));
    assert_eq!(
        policy::validate_preparation::<()>(None, false, "declined"),
        Ok(None)
    );
    assert_eq!(
        policy::validate_preparation::<()>(None, true, "declined"),
        Err("declined")
    );
    assert_eq!(policy::owned_resume(false, true, || panic!()), Ok(false));
    assert!(policy::pending_retry(Ok(false), || panic!()).is_err());
    assert!(policy::pending_retry(Ok(true), || Ok(false)).is_err());
    assert_eq!(policy::pending_retry(Ok(true), || Ok(true)), Ok(true));
    assert_eq!(
        policy::pending_retry(Err((true, "missing".into())), || panic!()),
        Ok(false)
    );
    policy::prepare_step(false, false, || panic!()).unwrap();
    let failed = policy::prepare_step(true, false, || Err("prepare".into()));
    assert_eq!(
        policy::complete_preparation(failed, true, || panic!()),
        Err("prepare".into())
    );
    assert_eq!(
        policy::complete_preparation(Ok(()), true, || Err("unlink".into())),
        Err("unlink".into())
    );
    assert!(!policy::prepared_identity(true, true, false, true, true));
    assert_eq!(
        policy::release_reservation(|| Ok(()), || Err("lost".into()), || panic!(), || panic!()),
        Err("lost".into())
    );
    assert_eq!(
        policy::release_reservation(|| Ok(()), || Ok(()), || Err("changed".into()), || panic!()),
        Err("changed".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn initialization_child_shares_the_physical_checkout_lease() {
    use allocation_fixture::Host;
    use serde_json::json;
    use std::{env, os::unix::ffi::OsStrExt, path::Path, process::Command};

    if let Ok(request) = env::var("CHRONO_LEASE_TEST_ARGS") {
        let args: Vec<String> = serde_json::from_str(&request).unwrap();
        let result = chrono_worktree::run(&args);
        eprint!("{}", result.stderr);
        std::process::exit(result.exit_code.into());
    }
    assert_eq!(
        policy::initialization_status(Err("launch".into()), || panic!()),
        Err("launch".into())
    );
    assert_eq!(
        policy::initialization_status(Ok((Some(37), None)), || Err("changed".into())),
        Err("changed".into())
    );
    assert_eq!(
        policy::initialization_status(Ok((None, Some(15))), || Ok(())),
        Ok(241)
    );
    assert_eq!(
        policy::initialization_status(Ok((None, None)), || Ok(())),
        Err("missing initialization status".into())
    );
    let test = "initialization_child_shares_the_physical_checkout_lease";
    let host = Host::new(test, json!({}));
    let caller = host.base.join("caller");
    fs::create_dir(&caller).unwrap();
    symlink("../planned", caller.join("alias")).unwrap();
    let locks = host.common.join("worktree-initialization");
    let lock_for = |path: &Path| {
        locks.join(format!(
            "{}.lock",
            hex::encode(Sha256::digest(path.as_os_str().as_bytes()))
        ))
    };
    let first = lock_for(&host.base.join("planned"));
    let second = lock_for(&caller.join("different"));
    let marker = host.base.join("child.json");
    let invoke = |target: &str, lock: &Path| {
        let args = json!([
            "with-initialization-lease",
            "--host-root",
            host.base.join("source"),
            "--path",
            target,
            "--",
            env!("CARGO_BIN_EXE_mock-worktree-child"),
            "initialization",
            lock,
            marker,
            "",
            "one two",
            "--host-root"
        ]);
        Command::new(env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .current_dir(&caller)
            .env_clear()
            .env("CHRONO_LEASE_TEST_ARGS", args.to_string())
            .env("PATH", host.base.join("bin"))
            .env("CHRONO_TEST_CHILD_VALUE", "preserved value")
            .output()
            .unwrap()
    };
    let fresh = invoke("different", &second);
    assert_eq!(fresh.status.code(), Some(37), "{fresh:?}");
    let mode = |path: &Path| path.metadata().unwrap().permissions().mode() & 0o777;
    assert_eq!(mode(&locks), 0o700);
    assert_eq!(mode(&second), 0o600);
    fs::remove_file(&marker).unwrap();
    fs::set_permissions(&locks, fs::Permissions::from_mode(0o751)).unwrap();
    fs::set_permissions(&second, fs::Permissions::from_mode(0o640)).unwrap();
    let held = fs::File::create_new(&first).unwrap();
    held.try_lock().unwrap();
    let refusal = caller.join("guard-refusal");
    let run_with_report = |command: &str, arguments: &[&str]| {
        let mut args = vec![
            "with-initialization-lease".to_owned(),
            "--host-root".into(),
            host.base.join("source").display().to_string(),
            "--path".into(),
            host.base.join("planned").display().to_string(),
            "--refusal-file".into(),
            refusal.display().to_string(),
            "--".into(),
            command.into(),
        ];
        args.extend(arguments.iter().map(|arg| (*arg).to_owned()));
        Command::new(env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .current_dir(&caller)
            .env_clear()
            .env("CHRONO_LEASE_TEST_ARGS", json!(args).to_string())
            .env("PATH", host.base.join("bin"))
            .output()
            .unwrap()
    };
    let child_program = env!("CARGO_BIN_EXE_mock-worktree-child");
    let refused = run_with_report(child_program, &["initialization-busy"]);
    assert_eq!(refused.status.code(), Some(73));
    assert!(refused.stderr.is_empty());
    assert!(fs::read_to_string(&refusal).unwrap().contains("busy"));
    fs::remove_file(&refusal).unwrap();
    let busy = invoke("alias", &first);
    assert_eq!(busy.status.code(), Some(73), "{busy:?}");
    assert!(
        String::from_utf8_lossy(&busy.stderr).contains("busy"),
        "{busy:?}"
    );
    assert!(!marker.exists());
    let expected =
        json!({"cwd":caller, "args":["","one two","--host-root"], "value":"preserved value"});
    for (target, lock) in [("different", &second), ("alias", &first)] {
        if target == "alias" {
            held.unlock().unwrap();
        }
        let result = invoke(target, lock);
        assert_eq!(result.status.code(), Some(37), "{result:?}");
        let receipt: serde_json::Value =
            serde_json::from_slice(&fs::read(&marker).unwrap()).unwrap();
        assert_eq!(receipt, expected);
        fs::remove_file(&marker).unwrap();
        fs::File::open(lock).unwrap().try_lock().unwrap();
    }
    let child = run_with_report(child_program, &["initialization-busy"]);
    assert_eq!(child.status.code(), Some(73));
    assert_eq!(child.stderr, b"checkout initialization is busy\n");
    assert!(!refusal.exists());
    let missing = run_with_report("absent-in-fixture", &[]);
    assert_eq!(missing.status.code(), Some(73));
    assert!(missing.stderr.is_empty());
    assert!(
        fs::read_to_string(&refusal)
            .unwrap()
            .contains("absent-in-fixture")
    );
    let existing = run_with_report("also-absent", &[]);
    assert_eq!(existing.status.code(), Some(73));
    assert!(String::from_utf8_lossy(&existing.stderr).contains("could not record refusal"));
    assert!(
        !fs::read_to_string(&refusal)
            .unwrap()
            .contains("also-absent")
    );
    assert_eq!(mode(&locks), 0o751);
    assert_eq!(mode(&second), 0o640);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn live_host_allocation_creates_resumes_and_claims_only_clean_unleased_trees() {
    use allocation_fixture::{Host, run_child};
    use serde_json::json;
    use std::path::Path;

    if run_child() {
        return;
    }
    let host = Host::new(
        "live_host_allocation_creates_resumes_and_claims_only_clean_unleased_trees",
        json!({"preparation":[{
            "program":env!("CARGO_BIN_EXE_mock-publication-git"),
            "args":["prepare"],
            "timeout_seconds":10
        },{
            "program":"unused-command-when-pin-is-absent",
            "args":[],
            "timeout_seconds":1,
            "when_file":"optional.lock"
        }]}),
    );
    let topic = host.base.join("topic");
    let next = host.base.join("next");
    let home = host.base.join("home");
    let prepare = json!({"call":{"cwd":topic,"argv":["prepare"],"stdin":""},
        "environment":{"GIT_CONFIG_PARAMETERS":"'core.fsmonitor'='true' 'core.fsmonitor'='false'"},
        "stdout":"","exit":0});
    fs::write(home.join("git-plan"), json!([prepare, prepare]).to_string()).unwrap();
    fs::write(home.join("git-trace"), []).unwrap();
    let first = host.common.join("refs/heads/lane/math/first");
    let second = host.common.join("refs/heads/lane/math/second");
    let head = fs::read_to_string(host.common.join("refs/heads/dev")).unwrap();
    let invoke = |dest: &Path, name, selection, base, code| {
        host.invoke(
            dest,
            name,
            &[
                "--base",
                base,
                "--selection",
                selection,
                "--allow-low-disk",
                "0",
            ],
            None,
            code,
        )
    };
    fs::write(host.common.join("fixture-upstream"), &head).unwrap();
    assert_eq!(
        invoke(&topic, "first", "exact", "upstream/dev", 0)["status"],
        "succeeded"
    );
    let preparations = || {
        fs::read_to_string(home.join("git-trace"))
            .unwrap()
            .lines()
            .count()
    };
    assert_eq!(preparations(), 1);
    assert_eq!(
        fs::read_to_string(host.common.join("refs/remotes/upstream/dev")).unwrap(),
        head
    );
    fs::write(topic.join("local-work"), "keep").unwrap();
    assert_eq!(
        invoke(&next, "first", "any", head.trim_end(), 0)["status"],
        "reused"
    );
    host.mark_stale("lane/math/first", head.trim_end());
    let dirty = invoke(&topic, "second", "exact", "dev", 2);
    assert_eq!(dirty["status"], "failed");
    assert_eq!(dirty["error"], "reassignment requires a clean checkout");
    assert_eq!(
        fs::read_to_string(topic.join("local-work")).unwrap(),
        "keep"
    );
    assert!(!second.exists());
    fs::remove_file(topic.join("local-work")).unwrap();
    let lease = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(host.common.join("worktree-maintenance/lock"))
        .unwrap();
    lease.try_lock().unwrap();
    let leased = invoke(&topic, "second", "exact", "dev", 2);
    assert_eq!(leased["status"], "failed");
    assert_eq!(leased["error"], "occupied destination cannot be claimed");
    assert!(!second.exists());
    drop(lease);
    assert_eq!(
        invoke(&next, "second", "any", "dev", 0)["status"],
        "claimed"
    );
    assert_eq!(preparations(), 2);
    assert!(!next.exists());
    assert_eq!(
        fs::read_to_string(host.common.join("worktrees/topic/HEAD")).unwrap(),
        "ref: refs/heads/lane/math/second\n"
    );
    assert_eq!(fs::read_to_string(first).unwrap(), head);
    assert_eq!(fs::read_to_string(second).unwrap(), head);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn allocation_syncs_only_the_remote_default_and_preserves_local_work() {
    use allocation_fixture::{FETCHED, Host, run_child};

    if run_child() {
        return;
    }
    const TEST: &str = "allocation_syncs_only_the_remote_default_and_preserves_local_work";
    for (scenario, expected_status) in [
        ("behind", "fast-forwarded"),
        ("current", "up-to-date"),
        ("disabled", "disabled"),
        ("dirty", "skipped"),
        ("diverged", "skipped"),
        ("rebase", "skipped"),
        ("renamed-default", "skipped"),
        ("remote-moved", "skipped"),
        ("offline", "error"),
        ("symbolic", "skipped"),
        ("assume-unchanged", "skipped"),
        ("ignored-collision", "error"),
        ("unchecked", "fast-forwarded"),
    ] {
        let host = Host::sync_case(TEST, scenario);
        let local = host.common.join("refs/heads/dev");
        let original = fs::read_to_string(&local).unwrap();
        let pin = if scenario == "current" { "one" } else { "two" };

        let topic = host.base.join("topic");
        let report = host.invoke(
            &topic,
            "first",
            &[
                "--base",
                "upstream/dev",
                "--selection",
                "exact",
                "--allow-low-disk",
                "0",
            ],
            None,
            0,
        );
        assert_eq!(
            report["status"], "succeeded",
            "{scenario}: {}",
            report["error"]
        );
        assert_eq!(
            report["default_branch_sync"]["status"], expected_status,
            "{scenario}: {}",
            report["default_branch_sync"]
        );
        assert_eq!(fs::read_to_string(topic.join("pin")).unwrap(), pin);
        let (head, content) = match scenario {
            "behind" => (FETCHED, "two"),
            "unchecked" => {
                assert_eq!(
                    fs::read_to_string(host.common.join("refs/heads/other")).unwrap(),
                    original
                );
                assert_eq!(
                    fs::read_to_string(host.common.join("HEAD")).unwrap(),
                    "ref: refs/heads/dev\n"
                );
                (FETCHED, "two")
            }
            "dirty" | "assume-unchanged" => (original.trim_end(), "local edits"),
            _ => (original.trim_end(), "one"),
        };
        assert_eq!(
            fs::read_to_string(&local).unwrap().trim_end(),
            head,
            "{scenario}"
        );
        assert_eq!(
            fs::read_to_string(host.main.join("pin")).unwrap(),
            content,
            "{scenario}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sync_default_switches_then_fast_forwards_and_rechecks_without_refetching() {
    use allocation_fixture::{FETCHED, Host, run_child};
    if run_child() {
        return;
    }
    const TEST: &str = "sync_default_switches_then_fast_forwards_and_rechecks_without_refetching";
    fn remote_commands(report: &serde_json::Value) -> Vec<&str> {
        report["processes"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|p| p["argv"][1].as_str())
            .filter(|cmd| matches!(*cmd, "ls-remote" | "fetch"))
            .collect()
    }
    for (scenario, status, target, pin) in [
        ("unchecked", "fast-forwarded", FETCHED, "two"),
        ("matching", "switched", COMMIT, "one"),
        ("behind", "fast-forwarded", FETCHED, "two"),
    ] {
        let host = Host::sync_case(TEST, scenario);
        let report = host.sync_default(0);
        let sync = &report["default_branch_sync"];
        assert_eq!(report["status"], "succeeded", "{scenario}: {report}");
        assert_eq!(sync["status"], status, "{scenario}: {sync}");
        assert_eq!(sync["after"], target);
        assert_eq!(
            remote_commands(&report),
            ["ls-remote", "fetch", "ls-remote"]
        );
        assert_eq!(
            fs::read_to_string(host.common.join("HEAD")).unwrap(),
            "ref: refs/heads/dev\n"
        );
        assert_eq!(
            fs::read_to_string(host.common.join("refs/heads/dev"))
                .unwrap()
                .trim_end(),
            target
        );
        assert_eq!(fs::read_to_string(host.main.join("pin")).unwrap(), pin);
        if scenario != "behind" {
            assert_eq!(
                fs::read_to_string(host.common.join("refs/heads/other"))
                    .unwrap()
                    .trim_end(),
                COMMIT
            );
        }
        let repeat = host.sync_default(0);
        assert_eq!(repeat["default_branch_sync"]["status"], "up-to-date");
        assert_eq!(repeat["default_branch_sync"]["after"], target);
        assert_eq!(remote_commands(&repeat), ["ls-remote"]);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sync_default_preserves_protected_checkouts_and_reports_git_errors() {
    use allocation_fixture::{Host, run_child};
    if run_child() {
        return;
    }
    const TEST: &str = "sync_default_preserves_protected_checkouts_and_reports_git_errors";
    for (scenario, expected, exit) in [
        ("disabled", "disabled", 0),
        ("dirty-other", "skipped", 0),
        ("attached", "skipped", 0),
        ("busy", "skipped", 0),
        ("detached", "skipped", 0),
        ("diverged", "skipped", 0),
        ("renamed-default", "skipped", 0),
        ("remote-moved", "skipped", 0),
        ("offline", "error", 2),
        ("ignored-collision", "error", 2),
        ("branch-changed", "error", 2),
        ("commit-changed", "error", 2),
    ] {
        let host = Host::sync_case(TEST, scenario);
        let head = host.common.join("HEAD");
        let pin = host.main.join("pin");
        let before = fs::read(&head).unwrap();
        let content = fs::read(&pin).unwrap();
        let lease = fs::File::open(&host.main).unwrap();
        if scenario == "busy" {
            lease.try_lock().unwrap();
        }
        let report = host.sync_default(exit);
        let sync = &report["default_branch_sync"];
        assert_eq!(
            report["status"],
            if exit == 0 { "succeeded" } else { "failed" },
            "{scenario}: {report}"
        );
        assert_eq!(sync["status"], expected, "{scenario}: {sync}");
        assert!(!sync["reason"].as_str().unwrap().is_empty());
        assert_eq!(fs::read(head).unwrap(), before, "{scenario}");
        assert_eq!(fs::read(pin).unwrap(), content, "{scenario}");
        assert_eq!(
            fs::read_to_string(host.common.join("refs/heads/dev"))
                .unwrap()
                .trim_end(),
            COMMIT,
            "{scenario}"
        );
        if scenario == "attached" {
            assert_eq!(
                fs::read_to_string(host.base.join("task/pin")).unwrap(),
                "task edits"
            );
            assert_eq!(
                fs::read_to_string(host.common.join("worktrees/task/HEAD")).unwrap(),
                "ref: refs/heads/dev\n"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sync_default_preserves_edits_from_a_post_checkout_hook() {
    use allocation_fixture::{Host, run_child};
    if run_child() {
        return;
    }
    let host = Host::sync_case(
        "sync_default_preserves_edits_from_a_post_checkout_hook",
        "dirty-hook",
    );
    let report = host.sync_default(0);
    assert_eq!(report["default_branch_sync"]["status"], "skipped");
    assert_eq!(
        fs::read_to_string(host.main.join("pin")).unwrap(),
        "local edits"
    );
    assert_eq!(
        fs::read_to_string(host.common.join("refs/heads/dev"))
            .unwrap()
            .trim_end(),
        COMMIT
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn host_checkpoint_and_publication_preserve_local_and_remote_work() {
    use serde_json::{Value, json};
    use std::{env, path::Path, process::Command};

    const CHILD: &str = "host_checkpoint_and_publication_preserve_local_and_remote_work";
    const CONFIG: &str = ".chrono-harness/worktree.json";
    const REF: &str = "refs/heads/topic";
    const BASE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const HEAD: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const LANDED: &str = "cccccccccccccccccccccccccccccccccccccccc";
    const DIVERGENT: &str = "dddddddddddddddddddddddddddddddddddddddd";
    const MESSAGE: &str = "Keep the change\n\nTwo paragraphs.\n";
    const DEFAULT_MESSAGE: &str = "Checkpoint working tree before publication\n";

    // Bootstrap and configured Git both resolve through this child's PATH.
    let Some(home) = env::var_os("CHRONO_PUBLICATION_TEST_HOME") else {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().canonicalize().unwrap();
        let bin = home.join("bin");
        fs::create_dir(&bin).unwrap();
        symlink(env!("CARGO_BIN_EXE_mock-publication-git"), bin.join("git")).unwrap();
        let out = Command::new(env::current_exe().unwrap())
            .args(["--exact", CHILD, "--nocapture"])
            .env_clear()
            .env("PATH", bin)
            .env("HOME", &home)
            .env("CHRONO_PUBLICATION_TEST_HOME", &home)
            .output()
            .unwrap();
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains("1 passed;"),
            "{}\n{}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        return;
    };
    let home = Path::new(&home);
    assert_eq!(env::var_os("HOME").as_deref(), Some(home.as_os_str()));
    assert_eq!(Path::new(&env::var_os("PATH").unwrap()), home.join("bin"));
    assert_eq!(
        fs::read_link(home.join("bin/git")).unwrap(),
        Path::new(env!("CARGO_BIN_EXE_mock-publication-git"))
    );
    let main = home.join("main");
    let topic = home.join("topic");
    let other = home.join("other");
    let remote = home.join("bare");
    let common = main.join(".git");
    let metadata = common.join("worktrees/topic");
    let local_ref = common.join(REF);
    let different = common.join("refs/heads/different");
    let remote_ref = remote.join(REF);
    let index = metadata.join("index");
    let message = metadata.join("COMMIT_EDITMSG");
    let git_config = common.join("config");
    let config = json!({"schema":"chrono-worktree-config/v3","host_config":".chrono-harness/config.json","remote":"origin","git":{"program":"git"},"environment":{"inherit":["PATH","HOME"],"values":{}},"timeout_seconds":30,"output_limit_bytes":1048576,"report_directory":".chrono-harness/state/worktrees/","allocation":{"namespace":"lane","kinds":["math"],"pins":[],"stale_config_key":"worktreeStaleHead","reuse_after_seconds":4,"maximum_age_seconds":6,"minimum_available_percent":0,"maintenance_lock":"host/lock","initialization_locks":"host/init"}}).to_string();
    for root in [&main, &topic] {
        fs::create_dir_all(root.join(".chrono-harness")).unwrap();
        fs::write(root.join(CONFIG), &config).unwrap();
        fs::write(root.join(".gitignore"), ".chrono-harness/state/\n").unwrap();
    }
    for dir in [
        local_ref.parent().unwrap(),
        remote_ref.parent().unwrap(),
        &metadata,
    ] {
        fs::create_dir_all(dir).unwrap();
    }
    fs::write(common.join("HEAD"), "ref: refs/heads/main\n").unwrap();
    fs::write(common.join("refs/heads/main"), format!("{BASE}\n")).unwrap();
    fs::write(&local_ref, format!("{BASE}\n")).unwrap();
    fs::write(metadata.join("HEAD"), format!("ref: {REF}\n")).unwrap();
    fs::write(metadata.join("commondir"), "../..\n").unwrap();
    fs::write(
        metadata.join("gitdir"),
        format!("{}/.git\n", topic.display()),
    )
    .unwrap();
    fs::write(
        topic.join(".git"),
        format!("gitdir: {}\n", metadata.display()),
    )
    .unwrap();
    fs::write(main.join("source"), "base").unwrap();
    fs::write(topic.join("source"), "topic").unwrap();
    fs::write(topic.join("new"), "new file").unwrap();
    fs::write(&index, "source\0").unwrap();
    let msg = home.join("message");
    fs::write(&msg, MESSAGE).unwrap();

    let read_ref = |path: &Path| fs::read_to_string(path).unwrap().trim_end().to_owned();
    let git = |cwd: &Path, argv: &[&str], stdout: &str| {
        let argv: Vec<_> = std::iter::once("--no-replace-objects")
            .chain(argv.iter().copied())
            .collect();
        json!({"call":{"cwd":cwd,"argv":argv,"stdin":""},"stdout":stdout,"exit":0})
    };
    // Use the same bounded Runner and mock executable as the publication entry.
    let probe = home.join("observations");
    fs::create_dir(&probe).unwrap();
    fs::write(probe.join(".gitmodules"), []).unwrap();
    let mut probe_config: Value = serde_json::from_str(&config).unwrap();
    for key in [
        "GIT_LITERAL_PATHSPECS",
        "GIT_GLOB_PATHSPECS",
        "GIT_NOGLOB_PATHSPECS",
        "GIT_ICASE_PATHSPECS",
    ] {
        probe_config["environment"]["values"][key] = json!("1");
    }
    let timestamp = ["show", "-s", "--format=%ct", "HEAD"];
    let list = [
        "ls-files",
        "--others",
        "--directory",
        "--no-empty-directory",
        "-z",
        "--",
        ".",
    ];
    let resolve = ["rev-parse", "--verify", "--end-of-options", "HEAD"];
    let mut literal = git(&probe, &list, "artifact\0");
    literal["pathspec_controls"] = json!("0");
    let mut ordinary = git(&probe, &timestamp, " 18446744073709551615\n");
    ordinary["pathspec_controls"] = json!("1");
    let mut failed = git(&probe, &resolve, "");
    failed["exit"] = json!(128);
    failed["stderr"] = json!("unresolved");
    let source = "outputs/[literal]";
    let indexed = ["--literal-pathspecs", "ls-files", "-z", "--", source];
    let deleted = [
        "--literal-pathspecs",
        "diff",
        "--cached",
        "--name-only",
        "-z",
        "--no-renames",
        "--ignore-submodules=none",
        "--diff-filter=D",
        "--",
        source,
    ];
    let inventory = |args: &[&str], output: &str, code: u8, error: &str| {
        let mut command = git(&probe, args, output);
        command["pathspec_controls"] = json!("0");
        command["exit"] = json!(code);
        command["stderr"] = json!(error);
        command
    };
    let plan = [
        json!({"call":{"cwd":probe,"argv":["--version"],"stdin":""},"stdout":"git version 2.49.0\n","exit":0}),
        literal,
        ordinary,
        git(&probe, &timestamp, "-1\n"),
        git(&probe, &timestamp, "18446744073709551616\n"),
        failed,
        git(&probe, &resolve, &format!("{BASE}\n")),
        git(
            &probe,
            &["ls-tree", "-rz", "--full-tree", BASE],
            &format!("100644 blob {EMPTY}\t.gitmodules\x00160000 commit {BASE}\tmodule\0"),
        ),
        git(
            &probe,
            &["ls-files", "--stage", "-z"],
            &format!("100644 {EMPTY} 0\t.gitmodules\x00160000 {BASE} 0\tmodule\0"),
        ),
        git(&probe, &["ls-files", "-z"], "staged/é\0"),
        git(&probe, &["ls-files", "-z"], "staged/é\0"),
        git(&probe, &["ls-files", "-z"], "staged-other/é\0"),
        git(&probe, &["ls-files", "-z"], ""),
        inventory(&indexed, "outputs/[literal]/file\0", 0, ""),
        inventory(&indexed, "", 0, ""),
        inventory(&deleted, "outputs/[literal]/gone\0", 0, ""),
        inventory(&indexed, "", 0, ""),
        inventory(&deleted, "", 0, ""),
        inventory(&indexed, "partial", 37, "index read"),
        inventory(&indexed, "", 0, ""),
        inventory(&deleted, "partial", 38, "deletion read"),
    ];
    fs::write(home.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
    fs::write(home.join("git-trace"), []).unwrap();
    let result = policy::with_report(
        &probe,
        CONFIG,
        serde_json::from_value(probe_config.clone()).unwrap(),
        &serde_json::to_vec(&probe_config).unwrap(),
        "inspect",
        "observed",
        |runner, _, _| {
            assert_eq!(runner.literal_inventory(&probe, &list)?, b"artifact\0");
            assert_eq!(policy::head_timestamp(runner, &probe)?, u64::MAX);
            assert!(policy::head_timestamp(runner, &probe).is_err());
            assert!(policy::head_timestamp(runner, &probe).is_err());
            assert_eq!(
                policy::cleanliness(runner, &probe, &probe_config).unwrap_err(),
                "Git rev-parse exited 128: unresolved"
            );
            let rejected = policy::cleanliness(runner, &probe, &probe_config).unwrap_err();
            assert!(
                rejected.starts_with("E_SNAPSHOT_DIRTY:") && rejected.contains("\"module\""),
                "{rejected}"
            );
            let mut paths = |names: &[&str]| {
                let names: Vec<_> = names.iter().map(|s| s.to_string()).collect();
                policy::disposal_paths(runner, &probe, BASE, &names)
            };
            assert_eq!(paths(&[]), Ok(vec![]));
            assert_eq!(
                paths(&["module/", "staged/"]),
                Err("disposal directory contains tracked paths: module/".into())
            );
            assert_eq!(
                paths(&["staged/"]),
                Err("disposal directory contains tracked paths: staged/".into())
            );
            fs::create_dir(probe.join("folder")).unwrap();
            assert_eq!(
                paths(&["staged//", "folder/"]),
                Ok(vec![probe.join("staged"), probe.join("folder")])
            );
            fs::write(probe.join("regular"), b"preserve").unwrap();
            assert_eq!(
                paths(&["regular/"]),
                Err("disposal requires a physical directory: regular/".into())
            );
            assert_eq!(fs::read(probe.join("regular")).unwrap(), b"preserve");
            let calls = || {
                fs::read_to_string(home.join("git-trace"))
                    .unwrap()
                    .lines()
                    .count()
            };
            let start = calls();
            assert_eq!(policy::source_safe(runner, &probe, source), Ok(()));
            assert_eq!(calls(), start);
            fs::write(probe.join(".git"), b"gitdir: elsewhere").unwrap();
            let protected = format!("retained output contains committed/index source: {source}");
            assert_eq!(
                policy::source_safe(runner, &probe, source),
                Err(protected.clone())
            );
            assert_eq!(calls(), start + 1);
            assert_eq!(policy::source_safe(runner, &probe, source), Err(protected));
            assert_eq!(calls(), start + 3);
            assert_eq!(policy::source_safe(runner, &probe, source), Ok(()));
            assert_eq!(calls(), start + 5);
            assert_eq!(
                policy::source_safe(runner, &probe, source),
                Err("Git --literal-pathspecs exited 37: index read".into())
            );
            assert_eq!(calls(), start + 6);
            assert_eq!(
                policy::source_safe(runner, &probe, source),
                Err("Git --literal-pathspecs exited 38: deletion read".into())
            );
            assert_eq!(calls(), start + 8);
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(result["status"], "observed", "{result}");
    assert_eq!(
        fs::read_to_string(home.join("git-trace"))
            .unwrap()
            .lines()
            .count(),
        plan.len()
    );

    let exit = |mut step: Value, code: u8, stderr: &str| {
        step["exit"] = json!(code);
        step["stderr"] = json!(stderr);
        step
    };
    let write = |mut step: Value, path: &Path, bytes: &str| {
        step["write"] = json!({"path":path,"bytes":bytes});
        step
    };
    let identity = |root: &Path, head: &str| {
        let (gitdir, branch) = if root == main {
            (&common, "refs/heads/main")
        } else {
            assert_eq!(root, topic);
            (&metadata, REF)
        };
        git(
            root,
            &[
                "rev-parse",
                "--show-toplevel",
                "--git-common-dir",
                "--absolute-git-dir",
                "HEAD",
                "--symbolic-full-name",
                "HEAD",
            ],
            &format!(
                "{}\n{}\n{}\n{head}\n{branch}\n",
                root.display(),
                common.display(),
                gitdir.display()
            ),
        )
    };
    let invoke = |op: &str, root: &Path, target: &Path, args: &[&str], code: u8, body: &[Value]| {
        let topic_head = read_ref(&local_ref);
        let head = |path: &Path| {
            if path == main {
                BASE
            } else {
                topic_head.as_str()
            }
        };
        let mut inventory = format!(
            "worktree {}\0HEAD {BASE}\0branch refs/heads/main\0\0worktree {}\0HEAD {topic_head}\0branch {REF}\0\0",
            main.display(),
            topic.display()
        );
        if different.exists() {
            inventory.push_str(&format!(
                "worktree {}\0HEAD {}\0branch refs/heads/different\0\0",
                other.display(),
                read_ref(&different)
            ));
        }
        let mut plan = vec![
            git(
                root,
                &["cat-file", "blob", &format!("HEAD:{CONFIG}")],
                &config,
            ),
            json!({"call":{"cwd":root,"argv":["--version"],"stdin":""},"stdout":"git version 2.49.0\n","exit":0}),
            identity(root, head(root)),
            git(
                root,
                &["show", &format!("{}:{CONFIG}", head(root))],
                &config,
            ),
            git(root, &["worktree", "list", "--porcelain", "-z"], &inventory),
            identity(target, head(target)),
        ];
        plan.extend_from_slice(body);
        for step in &mut plan {
            match step["call"]["argv"][1].as_str() {
                Some("ls-files" | "add" | "commit" | "fetch") => {
                    step["environment"] =
                        json!({"GIT_CONFIG_PARAMETERS":"'core.fsmonitor'='false'"});
                }
                Some("config") => step["environment"] = json!({"GIT_CONFIG_PARAMETERS":null}),
                _ => (),
            }
        }
        fs::write(home.join("git-plan"), serde_json::to_vec(&plan).unwrap()).unwrap();
        fs::write(home.join("git-trace"), []).unwrap();
        let argv = [op, "--host-root", root.to_str().unwrap()]
            .into_iter()
            .chain(args.iter().copied())
            .map(str::to_owned)
            .collect::<Vec<_>>();
        let out = chrono_worktree::run(&argv);
        let trace = fs::read_to_string(home.join("git-trace")).unwrap();
        let actual: Vec<Value> = trace
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let expected: Vec<_> = plan
            .into_iter()
            .map(|mut step| step["call"].take())
            .collect();
        assert_eq!(actual, expected, "{op} {args:?}: {}", out.stderr);
        assert_eq!(out.exit_code, code, "{op}: {} {}", out.stdout, out.stderr);
        if args.last() == Some(&"--summary") && code != 0 {
            assert!(out.stdout.is_empty());
            if op == "checkpoint" {
                assert_eq!(out.stderr, "WORKTREE_RETAINED unmerged_index\n");
            } else {
                assert!(
                    out.stderr.starts_with("WORKTREE_RETAINED "),
                    "{}",
                    out.stderr
                );
            }
            return Value::Null;
        }
        serde_json::from_str::<Value>(&out.stdout).unwrap()
    };
    let in_topic =
        |op, args: &[&str], code, body: &[Value]| invoke(op, &topic, &topic, args, code, body);
    let unmerged = |bytes: &str| git(&topic, &["ls-files", "--unmerged", "-z"], bytes);
    let add = |staged: &str| write(git(&topic, &["add", "-A", "--", "."], ""), &index, staged);
    let diff = |code| {
        exit(
            git(&topic, &["diff", "--cached", "--quiet", "--exit-code"], ""),
            code,
            "",
        )
    };
    let commit = |stdin: &str, head: &str| {
        let mut step = write(
            git(
                &topic,
                &["commit", "-F", "-"],
                &format!("[topic {}] {}\n", &head[..7], stdin.lines().next().unwrap()),
            ),
            &local_ref,
            &format!("{head}\n"),
        );
        step["call"]["stdin"] = json!(stdin);
        step["save_stdin"] = json!(message);
        step
    };
    let verify = |rev: &str, oid: &str| {
        git(
            &topic,
            &["rev-parse", "--verify", "--end-of-options", rev],
            &format!("{oid}\n"),
        )
    };
    let ref_format = || git(&topic, &["check-ref-format", REF], "");
    let ancestor = |from, to, code| {
        exit(
            git(&topic, &["merge-base", "--is-ancestor", from, to], ""),
            code,
            "",
        )
    };
    let push_url = |path: &Path| {
        git(
            &topic,
            &["remote", "get-url", "--push", "--all", "--", "origin"],
            &format!("{}\n", path.display()),
        )
    };
    let endpoint = |path: &Path, gitdir: &Path| {
        git(
            path,
            &["rev-parse", "--path-format=absolute", "--git-common-dir"],
            &format!("{}\n", gitdir.display()),
        )
    };
    let url = remote.to_str().unwrap();
    let advertise = |tip: &str| {
        let argv = ["ls-remote", "--exit-code", "--heads", "--", url, REF];
        if tip.is_empty() {
            exit(git(&topic, &argv, ""), 2, "")
        } else {
            git(&topic, &argv, &format!("{tip}\t{REF}\n"))
        }
    };
    let fetch = |oid: &str| {
        git(
            &topic,
            &[
                "fetch",
                "--no-write-fetch-head",
                "--no-tags",
                "--",
                url,
                oid,
            ],
            "",
        )
    };
    let push = |oid: &str| git(&topic, &["push", "--", url, &format!("{oid}:{REF}")], "");
    let update_remote = |oid: &str, status: &str| {
        let pushed = exit(push(oid), 0, &format!("To {url}\n {status}\n"));
        write(pushed, &remote_ref, &format!("{oid}\n"))
    };
    let checkpoint = in_topic(
        "checkpoint",
        &[
            "--message-file",
            msg.to_str().unwrap(),
            "--wait-for-maintenance",
        ],
        0,
        &[
            unmerged(""),
            add("new\0source\0"),
            diff(1),
            commit(MESSAGE, HEAD),
            identity(&topic, HEAD),
        ],
    );
    assert_eq!(checkpoint["parent"], BASE);
    assert_eq!(checkpoint["status"], "committed");
    let head = read_ref(&local_ref);
    assert_eq!(checkpoint["commit"], head);
    assert_eq!(fs::read(&message).unwrap(), MESSAGE.as_bytes());
    assert_eq!(
        in_topic(
            "checkpoint",
            &["--message-file", ""],
            0,
            &[
                unmerged(""),
                add("new\0source\0"),
                diff(0),
                identity(&topic, &head)
            ]
        )["status"],
        "unchanged"
    );
    assert_eq!(read_ref(&local_ref), head);
    let compact = ["--message-file", msg.to_str().unwrap(), "--summary"];
    let unchanged = in_topic(
        "checkpoint",
        &compact,
        0,
        &[
            unmerged(""),
            add("new\0source\0"),
            diff(0),
            identity(&topic, &head),
        ],
    );
    assert_eq!(
        unchanged,
        json!({"event":"worktree_checkpoint", "status":"unchanged",
                                  "branch":REF, "parent":head, "commit":head})
    );
    let next = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee";
    let changed = in_topic(
        "checkpoint",
        &compact,
        0,
        &[
            unmerged(""),
            add("new\0source\0"),
            diff(1),
            commit(MESSAGE, next),
            identity(&topic, next),
        ],
    );
    assert_eq!(
        changed,
        json!({"event":"worktree_checkpoint", "status":"committed",
                                "branch":REF, "parent":head, "commit":next})
    );
    let head = read_ref(&local_ref);
    assert_eq!(head, next);

    fs::write(topic.join("later"), "pending").unwrap();
    for (branch, joined) in [("topic", "0"), ("wrong", "1")] {
        let result = in_topic(
            "finalize",
            &["--branch", branch, "--writers-joined", joined],
            2,
            &[],
        );
        assert_eq!(
            result["error"],
            "finalization requires joined writers and a matching branch"
        );
    }
    assert_eq!(read_ref(&local_ref), head);
    assert!(!remote_ref.exists());
    assert_eq!(fs::read(&index).unwrap(), b"new\0source\0");
    assert_eq!(fs::read(topic.join("later")).unwrap(), b"pending");

    let mismatched = "ffffffffffffffffffffffffffffffffffffffff";
    in_topic(
        "finalize",
        &["--branch", "wrong", "--writers-joined", "0", "--summary"],
        73,
        &[],
    );
    assert_eq!(read_ref(&local_ref), head);
    in_topic(
        "finalize",
        &["--branch", "wrong", "--writers-joined", "1", "--summary"],
        73,
        &[
            unmerged(""),
            add("new\0source\0"),
            diff(1),
            commit(DEFAULT_MESSAGE, mismatched),
            identity(&topic, mismatched),
        ],
    );
    let head = read_ref(&local_ref);
    assert_eq!(head, mismatched);
    assert!(!remote_ref.exists());

    let pub_args = ["--branch", "topic", "--commit", "HEAD"];
    // A successful push still needs a separate positive observation.
    let absent = in_topic(
        "publish",
        &pub_args,
        2,
        &[
            verify("HEAD^{commit}", &head),
            ref_format(),
            ancestor(&head, "HEAD", 0),
            push_url(&remote),
            endpoint(&remote, &remote),
            advertise(""),
            push(&head),
            advertise(""),
        ],
    );
    assert_eq!(
        absent["error"],
        "remote does not retain the published commit"
    );
    assert!(!remote_ref.exists());
    let mut malformed = advertise("");
    malformed["stdout"] = json!("unexpected output");
    malformed["stderr"] = json!("bad advertisement");
    let observation = in_topic(
        "publish",
        &pub_args,
        2,
        &[
            verify("HEAD^{commit}", &head),
            ref_format(),
            ancestor(&head, "HEAD", 0),
            push_url(&remote),
            endpoint(&remote, &remote),
            malformed,
        ],
    );
    assert_eq!(
        observation["error"],
        "remote observation failed: bad advertisement"
    );
    let bad_oid = "expected full nonzero lowercase commit OID";
    let wrong_name = "unexpected remote branch advertisement";
    let bad_revision = in_topic("publish", &pub_args, 2, &[verify("HEAD^{commit}", " abc ")]);
    assert_eq!(bad_revision["error"], bad_oid);
    for (stdout, error) in [
        (format!("{head} {REF}\n"), "invalid remote advertisement"),
        ("bad\trefs/heads/other\n".to_owned(), wrong_name),
        (format!("{head}\t{REF}\n{head}\t{REF}\n"), wrong_name),
        (format!("{head}\t{REF}\n\n"), wrong_name),
        (format!("{}\t{REF}", "0".repeat(40)), bad_oid),
        (format!("{}\t{REF}\n", "A".repeat(64)), bad_oid),
    ] {
        let mut reply = advertise(&head);
        reply["stdout"] = json!(stdout);
        let rejected = in_topic(
            "publish",
            &pub_args,
            2,
            &[
                verify("HEAD^{commit}", &head),
                ref_format(),
                ancestor(&head, "HEAD", 0),
                push_url(&remote),
                endpoint(&remote, &remote),
                reply,
            ],
        );
        assert_eq!(rejected["error"], error);
        assert!(!remote_ref.exists());
        assert_eq!(read_ref(&local_ref), head);
    }
    for (destination, error) in [
        ("file:///repo%0", "invalid file remote encoding"),
        ("file:///repo%XZ", "invalid file remote encoding"),
        ("file://other/repo", "file remote must be local"),
        ("one\ntwo", "publication requires one push endpoint"),
    ] {
        let mut urls = push_url(&remote);
        urls["stdout"] = json!(format!("{destination}\n"));
        let rejected = in_topic(
            "publish",
            &pub_args,
            2,
            &[
                verify("HEAD^{commit}", &head),
                ref_format(),
                ancestor(&head, "HEAD", 0),
                urls,
            ],
        );
        assert_eq!(rejected["error"], error);
    }
    let mut encoded = push_url(&topic);
    encoded["stdout"] = json!(format!("file://localhost{}/%74op%69c\n", home.display()));
    let alias = in_topic(
        "publish",
        &pub_args,
        2,
        &[
            verify("HEAD^{commit}", &head),
            ref_format(),
            ancestor(&head, "HEAD", 0),
            encoded,
            endpoint(&topic, &common),
        ],
    );
    assert_eq!(alias["error"], "publication remote is the local repository");
    assert_eq!(read_ref(&local_ref), head);
    assert!(!remote_ref.exists());
    assert_eq!(
        in_topic(
            "publish",
            &pub_args,
            0,
            &[
                verify("HEAD^{commit}", &head),
                ref_format(),
                ancestor(&head, "HEAD", 0),
                push_url(&remote),
                endpoint(&remote, &remote),
                advertise(""),
                update_remote(&head, &format!("* [new branch]      {head} -> topic")),
                advertise(&head),
            ]
        )["observed_tip"],
        head
    );
    for (requested, expected) in [(&head[..], "equal"), (BASE, "ancestor")] {
        let mut steps = vec![
            verify(&format!("{requested}^{{commit}}"), requested),
            ref_format(),
            ancestor(requested, "HEAD", 0),
            push_url(&remote),
            endpoint(&remote, &remote),
            advertise(&head),
        ];
        if requested == head {
            steps.last_mut().unwrap()["stdout"] = json!(format!("{head}\t{REF}"));
        } else {
            steps.push(fetch(&head));
            steps.push(ancestor(requested, &head, 0));
        }
        let receipt = in_topic(
            "publish",
            &["--branch", "topic", "--commit", requested, "--summary"],
            0,
            &steps,
        );
        assert_eq!(
            receipt,
            json!({"event":"worktree_publication","status":"confirmed","branch":"topic",
                   "required_commit":requested,"observed_tip":head,"relation":expected,"remote":"origin","endpoint":url})
        );
    }
    in_topic(
        "publish",
        &["--branch", "different", "--commit", "HEAD", "--summary"],
        73,
        &[],
    );
    assert_eq!(
        in_topic(
            "publish",
            &["--branch", "topic", "--commit", BASE],
            0,
            &[
                verify(&format!("{BASE}^{{commit}}"), BASE),
                ref_format(),
                ancestor(BASE, "HEAD", 0),
                push_url(&remote),
                endpoint(&remote, &remote),
                advertise(&head),
                fetch(&head),
                ancestor(BASE, &head, 0),
            ]
        )["relation"],
        "ancestor"
    );
    assert_eq!(
        in_topic(
            "finalize",
            &["--branch", "topic", "--writers-joined", "1"],
            0,
            &[
                unmerged(""),
                add("later\0new\0source\0"),
                diff(1),
                commit(DEFAULT_MESSAGE, LANDED),
                identity(&topic, LANDED),
                ref_format(),
                ancestor(LANDED, "HEAD", 0),
                push_url(&remote),
                endpoint(&remote, &remote),
                advertise(&head),
                fetch(&head),
                ancestor(LANDED, &head, 1),
                update_remote(
                    LANDED,
                    &format!("  {}..{}  {LANDED} -> topic", &head[..7], &LANDED[..7])
                ),
                advertise(LANDED),
            ]
        )["status"],
        "confirmed"
    );
    let no_change = in_topic(
        "finalize",
        &["--branch", "topic", "--writers-joined", "1", "--summary"],
        0,
        &[
            unmerged(""),
            add("source\0"),
            diff(0),
            identity(&topic, LANDED),
            ref_format(),
            ancestor(LANDED, "HEAD", 0),
            push_url(&remote),
            endpoint(&remote, &remote),
            advertise(LANDED),
        ],
    );
    assert_eq!(
        no_change,
        json!({"event":"worktree_publication","status":"confirmed","branch":"topic",
        "required_commit":LANDED,"observed_tip":LANDED,"relation":"equal","remote":"origin","endpoint":url})
    );
    let landed = read_ref(&remote_ref);
    assert_eq!(landed, read_ref(&local_ref));
    assert_eq!(fs::read(&message).unwrap(), DEFAULT_MESSAGE.as_bytes());

    // The alternate history descends from the first checkpoint, as does the finalized tip.
    fs::create_dir(&other).unwrap();
    fs::write(other.join("conflict"), "other history").unwrap();
    fs::write(&different, format!("{DIVERGENT}\n")).unwrap();
    let divergent = read_ref(&different);
    let outside = in_topic(
        "publish",
        &["--branch", "topic", "--commit", &divergent],
        2,
        &[
            verify(&format!("{divergent}^{{commit}}"), &divergent),
            ref_format(),
            ancestor(&divergent, "HEAD", 1),
        ],
    );
    assert_eq!(
        outside["error"],
        "publication commit is outside the current branch"
    );
    assert_eq!(read_ref(&remote_ref), landed);
    fs::write(&remote_ref, format!("{divergent}\n")).unwrap();
    let rejected = in_topic(
        "publish",
        &pub_args,
        2,
        &[
            verify("HEAD^{commit}", &landed),
            ref_format(),
            ancestor(&landed, "HEAD", 0),
            push_url(&remote),
            endpoint(&remote, &remote),
            advertise(&divergent),
            fetch(&divergent),
            ancestor(&landed, &divergent, 1),
            exit(
                push(&landed),
                1,
                &format!(
                    "To {url}\n ! [rejected]        {landed} -> topic (non-fast-forward)\nerror: failed to push some refs to '{url}'\n"
                ),
            ),
        ],
    );
    assert!(
        rejected["error"]
            .as_str()
            .unwrap()
            .contains("non-fast-forward")
    );
    assert_eq!(read_ref(&remote_ref), divergent);
    assert_eq!(read_ref(&local_ref), landed);
    let self_push = in_topic(
        "publish",
        &pub_args,
        2,
        &[
            verify("HEAD^{commit}", &landed),
            ref_format(),
            ancestor(&landed, "HEAD", 0),
            push_url(&topic),
            endpoint(&topic, &common),
        ],
    );
    assert_eq!(
        self_push["error"],
        "publication remote is the local repository"
    );
    assert_eq!(read_ref(&remote_ref), divergent);

    let stale_config = format!("[branch \"topic\"]\n\tworktreeStaleHead = {landed}\n");
    let stale = invoke(
        "mark-stale",
        &main,
        &topic,
        &["--path", topic.to_str().unwrap()],
        0,
        &[write(
            git(
                &main,
                &[
                    "config",
                    "--local",
                    "--replace-all",
                    "branch.topic.worktreeStaleHead",
                    &landed,
                ],
                "",
            ),
            &git_config,
            &stale_config,
        )],
    );
    assert_eq!(stale["head"], landed);
    assert_eq!(fs::read_to_string(&git_config).unwrap(), stale_config);
    let main_stale = invoke("mark-stale", &main, &main, &["--path", "."], 2, &[]);
    assert_eq!(main_stale["error"], "main worktree cannot be returned");
    assert_eq!(fs::read_to_string(&git_config).unwrap(), stale_config);

    // SHA-1 of the Git blob containing "topic".
    let blob = "b750dfcd4b4efc4028075b010ab2244c59b02f3a";
    let stages = (1..=3)
        .map(|stage| format!("100644 {blob} {stage}\tsource\0"))
        .collect::<String>();
    fs::write(&index, stages.as_bytes()).unwrap();
    // The ordered trace ends at the unmerged read, forbidding add, diff and commit.
    let mut read_conflict = unmerged("");
    read_conflict["stdout_file"] = json!(index);
    let conflict = in_topic("checkpoint", &["--message-file", ""], 2, &[read_conflict]);
    assert_eq!(conflict["error"], "unmerged index");
    let mut read_conflict = unmerged("");
    read_conflict["stdout_file"] = json!(index);
    in_topic(
        "checkpoint",
        &["--message-file", "", "--summary"],
        73,
        &[read_conflict],
    );
    assert_eq!(fs::read(&index).unwrap(), stages.as_bytes());
    assert_eq!(read_ref(&local_ref), landed);
    assert_eq!(fs::read(&message).unwrap(), DEFAULT_MESSAGE.as_bytes());
    assert_eq!(fs::read(topic.join("source")).unwrap(), b"topic");
    assert_eq!(fs::read(topic.join("new")).unwrap(), b"new file");
    assert_eq!(fs::read(topic.join("later")).unwrap(), b"pending");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn host_cleanup_protects_leases_and_recovers_declared_ignored_bytes() {
    use serde_json::{Value, json};
    use std::{env, path::Path, process::Command};

    const CHILD_ROOT: &str = "CHRONO_TEST_HOST_CLEANUP_ROOT";
    let Some(root) = env::var_os(CHILD_ROOT) else {
        let tmp = tempfile::tempdir_in("/tmp").unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let bin = root.join("bin");
        let home = root.join("home");
        fs::create_dir(&bin).unwrap();
        fs::create_dir(&home).unwrap();
        symlink(env!("CARGO_BIN_EXE_mock-cleanup-git"), bin.join("git")).unwrap();
        for manager in ["launchctl", "systemctl", "chrono-distribution", "cargo"] {
            symlink(env!("CARGO_BIN_EXE_mock-cleanup-git"), bin.join(manager)).unwrap();
        }
        // The committed policy lookup uses PATH before it can read git.program.
        let child = Command::new(env::current_exe().unwrap())
            .args([
                "--exact",
                "host_cleanup_protects_leases_and_recovers_declared_ignored_bytes",
                "--nocapture",
            ])
            .current_dir(&root)
            .env_clear()
            .env(CHILD_ROOT, &root)
            .env("PATH", &bin)
            .env("HOME", &home)
            .env("TMPDIR", &root)
            .output()
            .unwrap();
        assert!(
            child.status.success(),
            "{}\n{}",
            String::from_utf8_lossy(&child.stdout),
            String::from_utf8_lossy(&child.stderr)
        );
        assert!(root.join("coordinator/.git/host/status.json").is_file());
        return;
    };
    let root = Path::new(&root);
    assert_eq!(
        env::var_os("PATH").as_deref(),
        Some(root.join("bin").as_os_str())
    );
    assert_eq!(
        env::var_os("HOME").as_deref(),
        Some(root.join("home").as_os_str())
    );
    let main = root.join("coordinator");
    let task = root.join("disposable");
    let old = root.join("older");
    let common = main.join(".git");
    let shim = root.join("bin/git");
    let head = "a".repeat(64);
    let oldest = "b".repeat(64);
    let git_ref = |reference: &str| {
        fs::read_to_string(common.join(reference))
            .unwrap()
            .trim_end()
            .to_owned()
    };
    fs::create_dir_all(common.join("refs/heads")).unwrap();
    fs::write(common.join("HEAD"), b"ref: refs/heads/main\n").unwrap();
    fs::write(common.join("refs/heads/main"), format!("{head}\n")).unwrap();
    fs::create_dir_all(main.join(".chrono-harness")).unwrap();
    let config = json!({"schema":"chrono-worktree-config/v3","host_config":".chrono-harness/config.json","remote":"origin","git":{"program":shim},"environment":{"inherit":["PATH","HOME"],"values":{}},"timeout_seconds":30,"output_limit_bytes":1048576,"report_directory":".chrono-harness/state/worktrees/","allocation":{"namespace":"lane","kinds":["math"],"pins":[],"stale_config_key":"worktreeStaleHead","reuse_after_seconds":14400,"maximum_age_seconds":21600,"minimum_available_percent":0,"maintenance_lock":"host/lock","initialization_locks":"host/init","retained_ignored_directories":["generated", ".test-interrupt"],"removal_timeout_seconds":90,"index_observation_limit_bytes":16777216}});
    fs::write(
        main.join(".chrono-harness/worktree.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    fs::copy(
        main.join(".chrono-harness/worktree.json"),
        common.join("committed-worktree.json"),
    )
    .unwrap();
    fs::write(
        main.join(".gitignore"),
        ".chrono-harness/state/\ngenerated/\nunclaimed\n.test-interrupt\n",
    )
    .unwrap();
    fs::write(main.join("source"), "source").unwrap();
    let linked = |path: &Path, branch: Option<&str>, oid: &str| {
        let admin = common.join("worktrees").join(path.file_name().unwrap());
        fs::create_dir_all(&admin).unwrap();
        fs::create_dir_all(path.join(".chrono-harness")).unwrap();
        for file in [".gitignore", ".chrono-harness/worktree.json", "source"] {
            fs::copy(main.join(file), path.join(file)).unwrap();
        }
        let pointer = path.join(".git");
        fs::write(&pointer, format!("gitdir: {}\n", admin.display())).unwrap();
        fs::write(admin.join("gitdir"), format!("{}\n", pointer.display())).unwrap();
        fs::write(admin.join("commondir"), b"../..\n").unwrap();
        fs::write(admin.join("index"), b"DIRC\0fixture index").unwrap();
        let checkout_head = if let Some(branch) = branch {
            let reference = format!("refs/heads/{branch}");
            fs::write(common.join(&reference), format!("{oid}\n")).unwrap();
            format!("ref: {reference}\n")
        } else {
            format!("{oid}\n")
        };
        fs::write(admin.join("HEAD"), checkout_head).unwrap();
        admin
    };
    fs::create_dir_all(common.join("worktrees")).unwrap();
    // The manifest uses the same registered Git boundary as explicit cleanup.
    let listed = root.join("historical");
    linked(&listed, None, &head);
    let old_dir = root.join("manifest-old");
    fs::create_dir(&old_dir).unwrap();
    let recent = old_dir.join("new-child");
    fs::write(&recent, "new").unwrap();
    fs::File::open(&old_dir)
        .unwrap()
        .set_modified(std::time::UNIX_EPOCH)
        .unwrap();
    let link = root.join("manifest-link");
    symlink(&old_dir, &link).unwrap();
    let missing = root.join("missing-entry");
    let nested_link = old_dir.join("original-link");
    symlink("missing", &nested_link).unwrap();
    fs::File::open(&old_dir)
        .unwrap()
        .set_modified(std::time::UNIX_EPOCH)
        .unwrap();
    let not_directory = recent.join("child");
    let manifest = root.join("manifest.json");
    fs::write(
        &manifest,
        json!({"paths":[main, root, "/outside", missing, link, recent, old_dir, listed, listed, nested_link, not_directory]})
            .to_string(),
    )
    .unwrap();
    let run_manifest = |delete: bool, host: &Path| {
        let mut args = [
            "clean-manifest",
            "--source",
            host.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--base",
            "unused",
        ]
        .map(str::to_owned)
        .to_vec();
        if delete {
            args.push("--delete".into());
        }
        chrono_worktree::run(&args)
    };
    for (tail, reason) in [
        (vec!["--min-age-min", "NaN"], "invalid minimum age"),
        (vec!["--min-age-min", "inf"], "invalid minimum age"),
        (vec!["--min-age-min"], "missing value for --min-age-min"),
        (vec!["--unknown", "value"], "unknown option --unknown"),
        (vec!["--root", "/outside"], "root must be /tmp or under it"),
    ] {
        let mut args = vec![
            "clean-manifest",
            "--source",
            main.to_str().unwrap(),
            "--manifest",
            manifest.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--delete",
        ];
        args.extend(tail);
        let output = chrono_worktree::run(&args.into_iter().map(str::to_owned).collect::<Vec<_>>());
        assert_eq!(output.exit_code, 64);
        assert_eq!(output.stderr, format!("clean-manifest: {reason}\n"));
        assert!(output.stdout.is_empty());
        assert!(old_dir.is_dir() && listed.is_dir() && recent.is_file());
    }
    let preview = run_manifest(false, &main);
    assert_eq!(preview.exit_code, 0, "{}", preview.stdout);
    let view: Value = serde_json::from_str(&preview.stdout).unwrap();
    assert_eq!(view["would_remove"], json!([old_dir, listed, listed]));
    let entries = view["entries"].as_array().unwrap();
    let reasons: Vec<_> = entries[..6]
        .iter()
        .map(|r| r["reason"].as_str().unwrap())
        .collect();
    assert_eq!(
        reasons,
        [
            "main_worktree",
            "is_root",
            "outside_root",
            "missing",
            "symlink",
            "too_recent"
        ]
    );
    assert!(old_dir.is_dir() && listed.is_dir() && recent.is_file());
    let failed = run_manifest(false, &missing);
    assert_eq!(failed.exit_code, 74);
    let mixed: Value = serde_json::from_str(&failed.stdout).unwrap();
    assert_eq!(mixed["entries"].as_array().unwrap().len(), 11);
    assert_eq!(mixed["entries"][0]["state"], "error");
    assert_eq!(mixed["entries"][1]["reason"], "is_root");
    assert_eq!(mixed["entries"][9]["reason"], "symlink");
    assert_eq!(mixed["entries"][10]["reason"], "missing");
    assert_eq!(mixed["removed"], json!([]));
    let applied = run_manifest(true, &main);
    assert_eq!(applied.exit_code, 0, "{}", applied.stdout);
    let view: Value = serde_json::from_str(&applied.stdout).unwrap();
    assert_eq!(view["removed"], json!([old_dir, listed]));
    assert_eq!(view["entries"][8]["reason"], "missing");
    assert_eq!(view["entries"][9]["reason"], "symlink");
    assert_eq!(entries[10]["reason"], "missing");
    assert!(!listed.exists() && !common.join("worktrees/historical").exists() && link.is_symlink());
    let repeated = run_manifest(true, &main);
    assert_eq!(repeated.exit_code, 0);
    assert_eq!(
        serde_json::from_str::<Value>(&repeated.stdout).unwrap()["removed"],
        json!([])
    );
    let usage = chrono_worktree::run(&["clean-manifest".to_string(), "--delete".to_string()]);
    assert_eq!(usage.exit_code, 64);
    let sweep = |anchor, label| {
        let args = [
            "sweep-expired",
            "--host-root",
            main.to_str().unwrap(),
            "--base",
            anchor,
            "--report-base",
            label,
            "--summary",
        ]
        .map(str::to_owned);
        let result = chrono_worktree::run(&args);
        let summary: Value = serde_json::from_str(&result.stdout).unwrap();
        assert_eq!(summary["base_revision"], label);
        assert_eq!(summary["item_count"], 0);
        (result.exit_code, summary["status"].clone())
    };
    assert_eq!(sweep("HEAD", "unresolved-label"), (0, json!("succeeded")));
    assert_ne!(sweep("missing-anchor", "HEAD").0, 0);
    assert_ne!(sweep("HEAD", "").0, 0);
    // A legacy caller can name its own registered checkout, including after an
    // interrupted physical removal. The primary checkout owns the operation.
    let interrupted = root.join("interrupted");
    let admin = linked(&interrupted, Some("interrupted"), &head);
    fs::write(interrupted.join("source"), "uncommitted").unwrap();
    fs::remove_file(interrupted.join(".git")).unwrap();
    let run_named = |caller: &Path, names: &str, force: bool| {
        let mut args = [
            "remove-named",
            "--legacy",
            "--host-root",
            caller.to_str().unwrap(),
            "--names",
            names,
        ]
        .map(str::to_owned)
        .to_vec();
        if force {
            args.push("--force".into());
        }
        args.push("--summary".into());
        chrono_worktree::run(&args)
    };
    let mixed = run_named(&main, "interrupted missing", false);
    assert_eq!(mixed.exit_code, 65);
    assert!(admin.is_dir() && interrupted.is_dir());
    let retried = run_named(&main, "interrupted interrupted", false);
    assert_eq!(
        retried.exit_code, 0,
        "{} {}",
        retried.stdout, retried.stderr
    );
    assert!(
        retried
            .stdout
            .contains("exit=0 removed=1 failed=0 refused=0")
    );
    assert!(!admin.exists() && !interrupted.exists());
    let admin = linked(&interrupted, Some("interrupted"), &head);
    fs::write(admin.join("locked"), "fixture").unwrap();
    let from_linked = run_named(&interrupted, "interrupted", true);
    assert_eq!(
        from_linked.exit_code, 0,
        "{} {}",
        from_linked.stdout, from_linked.stderr
    );
    assert_eq!(git_ref("refs/heads/interrupted"), head);
    assert!(!admin.exists() && !interrupted.exists());

    let admin = linked(&old, Some("older"), &oldest);
    linked(&task, Some("task"), &head);
    fs::write(old.join("source"), "uncommitted").unwrap();
    fs::write(admin.join("locked"), "fixture").unwrap();
    let explicit = |base: &str, force: bool| {
        let mut args = [
            "clean-lanes",
            "--legacy",
            "--host-root",
            main.to_str().unwrap(),
            "--base",
            base,
            "--report-base",
            "display only",
        ]
        .map(str::to_owned)
        .to_vec();
        if force {
            args.push("--force".into());
        }
        chrono_worktree::run(&args)
    };
    assert_eq!(explicit("HEAD", false).exit_code, 64);
    assert_eq!(explicit("missing-anchor", true).exit_code, 74);
    assert!(admin.is_dir() && old.is_dir());
    for count in [2, 1] {
        let result = explicit("HEAD", true);
        assert_eq!(result.exit_code, 0, "{} {}", result.stdout, result.stderr);
        let mut rows: Vec<Value> = result
            .stdout
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(
            rows.pop().unwrap(),
            json!({"event":"clean_lanes_summary","status":"succeeded","mode":"force",
                   "scope":"full","item_count":count,"base_revision":"display only"})
        );
        assert_eq!(rows.len(), count);
        let recent = rows.iter().find(|row| row["path"] == json!(task)).unwrap();
        assert_eq!(recent["action"], "skipped");
        assert_eq!(recent["reason"], "head_not_older_than_6h");
        assert!(task.is_dir());
        if count == 2 {
            let expired = rows.iter().find(|row| row["path"] == json!(old)).unwrap();
            assert_eq!(expired["action"], "removed");
            assert_eq!(expired["reason"], "head_older_than_6h");
        }
        assert!(!admin.exists() && !old.exists());
        assert_eq!(git_ref("refs/heads/older"), oldest);
    }

    let task_admin = common.join("worktrees/disposable");
    let retained_bytes = |repo: &Value, reference: &str, path: &str| {
        assert_eq!(
            Path::new(repo.as_str().unwrap()),
            common.join("chrono-worktree-retained-files.git")
        );
        let result = Command::new("git")
            .args([
                "--no-replace-objects",
                "show",
                &format!("{reference}:{path}"),
            ])
            .current_dir(repo.as_str().unwrap())
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        result.stdout
    };
    let invoke = |op, key, value, code| {
        let args = [op, "--host-root", main.to_str().unwrap(), key, value].map(str::to_string);
        let result = chrono_worktree::run(&args);
        assert_eq!(
            result.exit_code, code,
            "{op}: {} {}",
            result.stdout, result.stderr
        );
        serde_json::from_str::<Value>(&result.stdout).unwrap()
    };
    let exact = |target: &Path, expected: &str, code| {
        let args = [
            "remove-exact",
            "--host-root",
            main.to_str().unwrap(),
            "--path",
            target.to_str().unwrap(),
            "--expected-head",
            expected,
        ]
        .map(str::to_string);
        let result = chrono_worktree::run(&args);
        assert_eq!(
            result.exit_code, code,
            "{} {}",
            result.stdout, result.stderr
        );
    };
    exact(&task, &oldest, 2);
    exact(&main, &head, 2);
    assert!(task.join(".git").is_file());
    let batch = invoke("remove-named", "--names", "disposable nonexistent", 2);
    assert_eq!(batch["items"][0]["outcome"], "batch_refused");
    assert_eq!(batch["items"][1]["outcome"], "not_found");
    assert_eq!(
        batch["items"][0]["reason"],
        "another name in the batch was refused"
    );
    assert_eq!(
        batch["items"][1]["reason"],
        "no registered worktree has this directory name"
    );
    assert!(task.is_dir());
    let coordinator = invoke("remove-named", "--names", "coordinator", 2);
    assert_eq!(
        coordinator["items"][0]["outcome"],
        "main_or_invoking_worktree"
    );
    assert_eq!(
        coordinator["items"][0]["reason"],
        "the main checkout cannot be removed"
    );
    let ordered = invoke(
        "remove-named",
        "--names",
        "nonexistent coordinator nonexistent",
        2,
    );
    assert_eq!(ordered["classified_exit"], 65);
    assert_eq!(ordered["items"].as_array().unwrap().len(), 2);
    fs::write(task.join("source"), "uncommitted").unwrap();
    let dirty = invoke("remove-named", "--names", "disposable", 2);
    exact(&task, &head, 2);
    assert_eq!(
        dirty["items"][0]["reason"],
        "pending tracked or untracked source"
    );
    assert_eq!(
        fs::read_to_string(task.join("source")).unwrap(),
        "uncommitted"
    );
    fs::copy(main.join("source"), task.join("source")).unwrap();
    fs::write(task.join("unclaimed"), "ignored work").unwrap();
    let unclaimed = invoke("remove-named", "--names", "disposable", 2);
    assert_eq!(
        unclaimed["items"][0]["reason"],
        "ignored file requires preservation in the checkout: unclaimed"
    );
    assert_eq!(
        fs::read_to_string(task.join("unclaimed")).unwrap(),
        "ignored work"
    );
    fs::remove_file(task.join("unclaimed")).unwrap();
    let lock = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(common.join("host/lock"))
        .unwrap();
    lock.try_lock().unwrap();
    let busy = invoke("remove-named", "--names", "disposable", 2);
    assert_eq!(busy["items"][0]["reason"], "host maintenance is busy");
    assert!(task.is_dir());
    drop(lock);
    fs::write(task_admin.join("locked"), b"").unwrap();
    let locked = invoke("remove-named", "--names", "disposable", 2);
    assert_eq!(locked["items"][0]["reason"], "locked registration");
    fs::remove_file(task_admin.join("locked")).unwrap();
    fs::create_dir_all(task.join("generated/data")).unwrap();
    fs::write(task.join("generated/data/bytes"), b"\0content\r\n").unwrap();
    let marker = task_admin.join("chrono-worktree-allocation-pending");
    fs::write(&marker, format!("refs/heads/task\n{oldest}\n")).unwrap();
    let retained = || {
        assert!(
            invoke("remove-named", "--names", "disposable", 2)["items"][0]["reason"]
                .as_str()
                .unwrap()
                .contains("unfinished operation")
        );
        assert!(task.is_dir() && marker.is_file());
    };
    retained();
    fs::write(root.join("explicit-stale"), &head).unwrap();
    fs::write(&marker, format!("refs/heads/other\n{oldest}\n")).unwrap();
    retained();
    fs::write(&marker, format!("refs/heads/task\n{}\n", "c".repeat(64))).unwrap();
    retained();
    fs::write(&marker, format!("refs/heads/task\n{oldest}\n")).unwrap();
    let result = invoke("remove-named", "--names", "disposable", 0);
    let ignored_observations: Vec<_> = result["processes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| {
            row["argv"]
                .as_array()
                .is_some_and(|argv| argv.contains(&json!("--ignored")))
        })
        .collect();
    assert_eq!(ignored_observations.len(), 2);
    for observation in ignored_observations {
        assert_eq!(
            observation["index_observation_transport"]["stdout_limit_bytes"],
            16777216
        );
        assert_eq!(
            observation["index_observation_transport"]["stderr_limit_bytes"],
            1048576
        );
        assert!(observation.get("immutable_input_transport").is_none());
    }
    assert!(!task.exists() && !task_admin.exists());
    let reference = result["items"][0]["retained_ignored_ref"].as_str().unwrap();
    assert_eq!(
        retained_bytes(
            &result["retained_ignored_repository"],
            reference,
            "generated/data/bytes",
        ),
        b"\0content\r\n"
    );
    assert_eq!(git_ref("refs/heads/task"), head);
    linked(&old, Some("older"), &oldest);
    let preview_args = [
        "preview-expired",
        "--host-root",
        main.to_str().unwrap(),
        "--base",
        "HEAD",
        "--report-base",
        "display only",
        "--summary",
    ]
    .map(str::to_owned);
    let preview = || {
        let out = chrono_worktree::run(&preview_args);
        assert_eq!(out.exit_code, 0, "{} {}", out.stdout, out.stderr);
        let rows: Vec<Value> = out
            .stdout
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[1]["mode"], "dry_run");
        assert_eq!(rows[1]["base_revision"], "display only");
        rows[0].clone()
    };
    let old_admin = common.join("worktrees/older");
    fs::write(old.join("source"), "pending").unwrap();
    assert_eq!(preview()["action"], "retained");
    assert_eq!(fs::read_to_string(old.join("source")).unwrap(), "pending");
    fs::copy(main.join("source"), old.join("source")).unwrap();
    fs::write(old_admin.join("index.lock"), "").unwrap();
    assert_eq!(preview()["action"], "retained");
    fs::remove_file(old_admin.join("index.lock")).unwrap();
    fs::write(old.join("unclaimed"), "old unique ignored source").unwrap();
    let rejected = preview();
    assert_eq!(rejected["action"], "retained");
    assert_eq!(
        fs::read_to_string(old.join("unclaimed")).unwrap(),
        "old unique ignored source"
    );
    fs::remove_file(old.join("unclaimed")).unwrap();
    fs::create_dir_all(old.join("generated/data")).unwrap();
    fs::write(old.join("generated/data/bytes"), "only previewed").unwrap();
    let refs_dir =
        common.join("chrono-worktree-retained-files.git/refs/chrono-worktree/retained-ignored");
    let custody_refs = || {
        fs::read_dir(&refs_dir)
            .unwrap()
            .map(|entry| {
                let entry = entry.unwrap();
                (entry.file_name(), fs::read(entry.path()).unwrap())
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let before_preview = custody_refs();
    assert!(!before_preview.is_empty());
    assert_eq!(preview()["action"], "would_remove");
    assert_eq!(custody_refs(), before_preview);
    assert_eq!(
        fs::read_to_string(old.join("generated/data/bytes")).unwrap(),
        "only previewed"
    );
    fs::remove_file(old.join("generated/data/bytes")).unwrap();
    assert!(old.join(".git").is_file());
    assert!(old_admin.is_dir());
    assert!(!old_admin.join("chrono-worktree-host-removal.json").exists());
    assert_eq!(git_ref("refs/heads/older"), oldest);
    let clean_lanes = |force: bool| {
        let mut args = [
            "clean-lanes",
            "--host-root",
            main.to_str().unwrap(),
            "--base",
            "HEAD",
            "--report-base",
            "display only",
        ]
        .map(str::to_owned)
        .to_vec();
        if force {
            args.push("--force".into());
        }
        let out = chrono_worktree::run(&args);
        let rows: Vec<Value> = out
            .stdout
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(rows[1]["scope"], "full");
        assert_eq!(rows[1]["base_revision"], "display only");
        (out, rows)
    };
    fs::write(old.join("source"), "pending").unwrap();
    fs::write(old_admin.join("locked"), b"").unwrap();
    let (out, rows) = clean_lanes(false);
    assert_eq!(out.exit_code, 0, "{}", out.stderr);
    assert_eq!(rows[0]["action"], "would_remove");
    assert_eq!(rows[0]["head"], Value::Null);
    assert_eq!(rows[1]["mode"], "dry_run");
    assert!(rows[1].get("report_path").is_none());
    let (out, rows) = clean_lanes(true);
    assert_eq!(out.exit_code, 0, "{}", out.stderr);
    assert_eq!(rows[0]["action"], "skipped");
    assert_eq!(rows[0]["reason"], "locked registration");
    assert_eq!(rows[1]["mode"], "force");
    assert!(rows[1]["report_path"].is_string());
    fs::remove_file(old_admin.join("locked")).unwrap();
    assert_eq!(
        clean_lanes(true).1[0]["reason"],
        "pending tracked or untracked source"
    );
    assert_eq!(fs::read_to_string(old.join("source")).unwrap(), "pending");
    fs::copy(main.join("source"), old.join("source")).unwrap();
    let interrupted = root.join("interrupted");
    let admin = linked(&interrupted, Some("interrupted"), &head);
    fs::write(interrupted.join(".test-interrupt"), "").unwrap();
    fs::create_dir_all(interrupted.join("generated")).unwrap();
    fs::write(interrupted.join("generated/recover-me"), b"raw\0bytes").unwrap();
    let failed = invoke("remove-named", "--names", "interrupted", 2);
    let item = &failed["items"][0];
    assert_eq!(item["outcome"], "failed");
    assert_eq!(item["git_pointer_exists"], false);
    assert!(item["registration"]["prunable"].is_string());
    assert!(interrupted.is_dir() && admin.is_dir());
    assert!(!interrupted.join(".test-interrupt").exists());
    let retained = item["retained_ignored_ref"].as_str().unwrap();
    assert_eq!(
        item["reason"],
        "Git worktree exited 75: fixture interrupted worktree removal\n"
    );
    assert_eq!(
        retained_bytes(
            &item["retained_ignored_repository"],
            retained,
            "generated/recover-me",
        ),
        b"raw\0bytes"
    );
    let intent = admin.join("chrono-worktree-host-removal.json");
    let stamp = fs::read(&intent).unwrap();
    fs::remove_file(&intent).unwrap();
    let refused = invoke("remove-named", "--names", "interrupted", 2);
    assert_eq!(refused["items"][0]["outcome"], "retained");
    assert_eq!(
        refused["items"][0]["reason"],
        "registration has no interrupted host removal"
    );
    assert!(interrupted.is_dir() && admin.is_dir());
    fs::write(interrupted.join("new-source"), b"remaining bytes").unwrap();
    let index = fs::read(admin.join("index")).unwrap();
    let verify_refusal = |outcome: &str, reason: &str| {
        let report = invoke("remove-named", "--names", "interrupted", 2);
        let row = &report["items"][0];
        assert_eq!(row["outcome"], outcome);
        assert_eq!(row["reason"], reason);
        assert_eq!(
            fs::read(interrupted.join("new-source")).unwrap(),
            b"remaining bytes"
        );
        assert_eq!(fs::read(admin.join("index")).unwrap(), index);
        assert!(intent.is_file());
        assert_eq!(git_ref("refs/heads/interrupted"), head);
    };
    let mut changed: Value = serde_json::from_slice(&stamp).unwrap();
    changed["registration_identity"][1] =
        json!(changed["registration_identity"][1].as_u64().unwrap() ^ 1);
    fs::write(&intent, serde_json::to_vec(&changed).unwrap()).unwrap();
    verify_refusal(
        "retained",
        "interrupted removal identifies a different checkout",
    );
    fs::write(&intent, &stamp).unwrap();
    fs::write(admin.join("index.lock"), b"in progress").unwrap();
    verify_refusal(
        "retained",
        "checkout metadata contains an unfinished operation",
    );
    fs::remove_file(admin.join("index.lock")).unwrap();
    let foreign = admin.join("foreign-link");
    std::os::unix::fs::symlink(interrupted.join("new-source"), &foreign).unwrap();
    verify_refusal("failed", "checkout metadata contains a non-regular path");
    fs::remove_file(foreign).unwrap();
    let recovered = invoke("remove-named", "--names", "interrupted", 0);
    let item = &recovered["items"][0];
    assert_eq!(item["retained_ignored_ref"], retained);
    let directory = Path::new(item["recovery_directory"].as_str().unwrap());
    assert_eq!(
        fs::read(directory.join("checkout/new-source")).unwrap(),
        b"remaining bytes"
    );
    assert_eq!(
        fs::read(directory.join("git-metadata/index")).unwrap(),
        index
    );
    assert!(!interrupted.exists() && !admin.exists());
    assert_eq!(git_ref("refs/heads/interrupted"), head);
    let historical = root.join("historical");
    linked(&historical, Some("task"), &head);
    exact(&historical, &head, 0);
    assert!(!historical.exists());
    assert_eq!(git_ref("refs/heads/task"), head);
    linked(&historical, None, &head);
    let historical_result = invoke("remove-named", "--names", "historical", 0);
    assert_eq!(historical_result["items"][0]["outcome"], "removed");
    assert_eq!(
        git_ref(&format!("refs/chrono-worktree/retained-head/{head}")),
        head
    );
    let read_status = |path: &Path| {
        let args = [
            "host-maintenance-status",
            "--host-root",
            path.to_str().unwrap(),
        ]
        .map(str::to_owned);
        chrono_worktree::run(&args)
    };
    let observed = |path: &Path| {
        let output = read_status(path);
        assert_eq!(output.exit_code, 0, "{}", output.stderr);
        serde_json::from_str::<Value>(&output.stdout).unwrap()
    };
    assert_eq!(
        observed(&main),
        json!({"service":null,"last_run":null,"pending":0})
    );
    let notify = |path: &Path, expected_code| {
        let args = [
            "host-maintenance-notify",
            "--host-root",
            path.to_str().unwrap(),
        ]
        .map(str::to_owned);
        let result = chrono_worktree::run(&args);
        assert_eq!(result.exit_code, expected_code, "{}", result.stdout);
        serde_json::from_str::<Value>(&result.stdout).unwrap()
    };
    let summary = |caller: &Path| {
        let args = [
            "host-maintenance",
            "--host-root",
            caller.to_str().unwrap(),
            "--summary",
        ]
        .map(str::to_owned);
        let output = chrono_worktree::run(&args);
        assert_eq!(output.exit_code, 0, "{} {}", output.stdout, output.stderr);
        let report: Value = serde_json::from_str(&output.stdout).unwrap();
        assert_eq!(report.as_object().unwrap().len(), 6);
        assert_eq!(report["event"], "worktree_maintenance");
        assert!(report["report_path"].is_string() && report["error"].is_null());
        report
    };
    let requests = main.join(".git/host/requests");
    fs::write(&requests, b"occupied").unwrap();
    assert_eq!(notify(&main, 1)["status"], "unavailable");
    fs::remove_file(&requests).unwrap();
    assert_eq!(
        notify(&main, 0),
        json!({"status":"queued","service_installed":false})
    );
    fs::write(requests.join("unrelated"), b"keep").unwrap();
    let round = || {
        let args = ["host-maintenance", "--host-root", main.to_str().unwrap()].map(str::to_owned);
        let output = chrono_worktree::run(&args);
        assert_eq!(output.exit_code, 0, "{} {}", output.stdout, output.stderr);
        serde_json::from_str::<Value>(&output.stdout).unwrap()
    };
    let lease = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(main.join(".git/host/lock"))
        .unwrap();
    lease.try_lock().unwrap();
    assert_eq!(round()["requests_consumed"], 0);
    let busy = summary(&old);
    assert_eq!(busy["status"], "busy");
    assert_eq!(busy["requests_consumed"], 0);
    assert_eq!(busy["items"], json!([]));
    fs::write(common.join("host/service.json"), b"{}").unwrap();
    std::thread::scope(|scope| {
        let from_main = scope.spawn(|| notify(&main, 0));
        let from_linked = scope.spawn(|| notify(&old, 0));
        let installed = json!({"status":"queued","service_installed":true});
        assert_eq!(from_main.join().unwrap(), installed);
        assert_eq!(from_linked.join().unwrap(), installed);
    });
    assert!(old.exists());
    let mut marker_count = 0;
    for item in fs::read_dir(&requests).unwrap() {
        let name = item.unwrap().file_name();
        if name == "unrelated" {
            continue;
        }
        let bytes = hex::decode(name.to_str().unwrap()).unwrap();
        assert_eq!(bytes.len(), 16);
        assert_eq!(bytes[6] >> 4, 4);
        assert_eq!(bytes[8] >> 6, 2);
        marker_count += 1;
    }
    assert_eq!(marker_count, 3);
    let status_from_linked = observed(&old);
    assert_eq!(status_from_linked["pending"], 4);
    assert_eq!(status_from_linked, observed(&main));
    drop(lease);
    let bare = root.join("bare-primary");
    fs::write(&bare, []).unwrap();
    let mismatch = root.join("mismatched-primary");
    fs::write(&mismatch, []).unwrap();
    let command = ["host-maintenance", "--host-root", main.to_str().unwrap()].map(str::to_owned);
    let refused = chrono_worktree::run(&command);
    assert_ne!(refused.exit_code, 0);
    assert!(
        format!("{}{}", refused.stdout, refused.stderr)
            .contains("differs from its common directory")
    );
    assert_eq!(observed(&old)["pending"], 4);
    fs::remove_file(mismatch).unwrap();
    let nonempty = requests.join("1".repeat(32));
    let linked = requests.join("2".repeat(32));
    let alias = requests.join("3".repeat(32));
    let link_source = root.join("request-link-source");
    fs::write(&nonempty, b"keep").unwrap();
    fs::write(&link_source, []).unwrap();
    fs::hard_link(&link_source, &linked).unwrap();
    std::os::unix::fs::symlink(&link_source, &alias).unwrap();
    let sweep = summary(&old);
    assert_eq!(sweep["status"], "succeeded");
    assert_eq!(sweep["requests_consumed"], 3);
    assert_eq!(sweep["items"][0]["outcome"], "removed");
    let status: Value =
        serde_json::from_slice(&fs::read(main.join(".git/host/status.json")).unwrap()).unwrap();
    assert_eq!(status["requests_consumed"], 3);
    assert_eq!(fs::read(&nonempty).unwrap(), b"keep");
    assert_eq!(fs::read_link(&alias).unwrap(), link_source);
    assert!(linked.is_file());
    assert_eq!(observed(&main)["pending"], 4);
    for entry in [nonempty, alias, linked, link_source] {
        fs::remove_file(entry).unwrap();
    }
    let snapshot = observed(&main);
    assert_eq!(snapshot["last_run"], status);
    assert_eq!(snapshot["pending"], 1);
    let service_file = main.join(".git/host/service.json");
    let service_bytes = fs::read(&service_file).unwrap();
    assert_eq!(
        snapshot["service"],
        serde_json::from_slice::<Value>(&service_bytes).unwrap()
    );
    fs::write(&service_file, b"[").unwrap();
    let failed = read_status(&main);
    assert_eq!(failed.exit_code, 1);
    assert!(failed.stdout.is_empty());
    assert_eq!(
        serde_json::from_str::<Value>(&failed.stderr).unwrap()["status"],
        "failed"
    );
    fs::write(&service_file, service_bytes).unwrap();
    assert_eq!(fs::read_dir(&requests).unwrap().count(), 1);
    assert!(requests.join("unrelated").is_file());
    notify(&main, 0);
    assert_eq!(round()["requests_consumed"], 1);
    fs::remove_file(bare).unwrap();
    assert_eq!(round()["requests_consumed"], 0);
    assert!(!old.exists());
    assert_eq!(git_ref("refs/heads/older"), oldest);
    // Existing service receipts may have been written by the aggregate installer.
    use sha2::{Digest as _, Sha256};
    use std::os::unix::{ffi::OsStrExt, fs::MetadataExt};
    let queue = common.join("host");
    let hash = hex::encode(Sha256::digest(queue.as_os_str().as_bytes()));
    let label = format!("org.fixture.worktree.{}", &hash[..16]);
    let home = Path::new(&env::var_os("HOME").unwrap()).to_owned();
    let (manager, target, files) = if cfg!(target_os = "macos") {
        let uid = fs::metadata(&home).unwrap().uid();
        (
            "launchd",
            format!("gui/{uid}/{label}"),
            vec![
                home.join("Library/LaunchAgents")
                    .join(format!("{label}.plist")),
            ],
        )
    } else {
        (
            "systemd",
            label.clone(),
            ["service", "path", "timer"]
                .map(|s| {
                    home.join(".config/systemd/user")
                        .join(format!("{label}.{s}"))
                })
                .to_vec(),
        )
    };
    for f in &files {
        fs::create_dir_all(f.parent().unwrap()).unwrap();
        fs::write(f, b"old installed configuration").unwrap();
    }
    let record = json!({"manager":manager,"target":target,"files":files,"provider":"legacy","scope":"historical"});
    let remove = || {
        let cmd = [
            "host-maintenance-uninstall",
            "--host-root",
            main.to_str().unwrap(),
            "--label-prefix",
            "org.fixture.worktree",
        ]
        .map(str::to_owned);
        chrono_worktree::run(&cmd)
    };
    for field in ["manager", "target", "files"] {
        let mut bad = record.clone();
        bad[field] = if field == "files" {
            json!([queue.join("requests/unrelated")])
        } else {
            json!("other")
        };
        fs::write(&service_file, bad.to_string()).unwrap();
        let rejected = remove();
        assert_eq!(rejected.exit_code, 1);
        assert!(rejected.stdout.is_empty());
        assert!(service_file.exists() && !root.join("service-manager.log").exists());
    }
    fs::write(&service_file, record.to_string()).unwrap();
    fs::write(root.join("reject-service-control"), b"").unwrap();
    let refused = remove();
    assert_eq!(refused.exit_code, 1, "{}", refused.stdout);
    assert!(service_file.exists() && files.iter().all(|file| file.is_file()));
    assert!(refused.stderr.contains("fixture manager refused"));
    fs::remove_file(root.join("reject-service-control")).unwrap();
    fs::write(root.join("replace-service-record"), b"").unwrap();
    let changed = remove();
    assert_eq!(changed.exit_code, 1);
    assert!(
        changed
            .stderr
            .contains("service registration changed during removal")
    );
    assert_eq!(fs::read(&service_file).unwrap(), b"replacement");
    assert!(files.iter().all(|file| file.is_file()));
    fs::remove_file(root.join("replace-service-record")).unwrap();
    fs::write(&service_file, record.to_string()).unwrap();
    let removed = remove();
    assert_eq!(removed.exit_code, 0, "{}", removed.stderr);
    assert_eq!(
        serde_json::from_str::<Value>(&removed.stdout).unwrap(),
        json!({"status":"uninstalled"})
    );
    assert!(!service_file.exists() && files.iter().all(|file| !file.exists()));
    assert!(requests.join("unrelated").exists() && queue.join("status.json").exists());
    let removal_log = fs::read_to_string(root.join("service-manager.log")).unwrap();
    let worker = root.join("fixture-worker");
    fs::write(&worker, b"first fixture worker").unwrap();
    let install = |legacy: bool| {
        let mut args = vec![
            "host-maintenance-install",
            "--host-root",
            main.to_str().unwrap(),
            "--label-prefix",
            "org.fixture.worktree",
            "--worker-pin",
            "pins/worker.toml",
        ];
        if legacy {
            args.push("--legacy");
        }
        chrono_worktree::run(&args.into_iter().map(str::to_owned).collect::<Vec<_>>())
    };
    fs::write(root.join("wrong-worker-hash"), b"").unwrap();
    let mismatched = install(false);
    assert_eq!(mismatched.exit_code, 1, "{}", mismatched.stderr);
    assert!(mismatched.stderr.contains("differs from its release"));
    assert!(!service_file.exists() && files.iter().all(|f| !f.exists()));
    assert_eq!(
        fs::read_to_string(root.join("service-manager.log")).unwrap(),
        removal_log
    );
    fs::remove_file(root.join("wrong-worker-hash")).unwrap();
    fs::write(root.join("wrong-worker-size"), b"").unwrap();
    let wrong_size = install(false);
    assert_eq!(wrong_size.exit_code, 1);
    assert!(wrong_size.stderr.contains("differs from its release"));
    assert!(!service_file.exists() && files.iter().all(|f| !f.exists()));
    assert_eq!(
        fs::read_to_string(root.join("service-manager.log")).unwrap(),
        removal_log
    );
    fs::remove_file(root.join("wrong-worker-size")).unwrap();
    fs::write(root.join("reject-service-control"), b"").unwrap();
    let refused = install(false);
    assert_eq!(refused.exit_code, 1, "{}", refused.stderr);
    assert!(!service_file.exists() && files.iter().all(|f| !f.exists()));
    fs::remove_file(root.join("reject-service-control")).unwrap();
    let request_count = || fs::read_dir(&requests).unwrap().count();
    let initial = request_count();
    for (i, (bytes, legacy)) in [
        (b"first fixture worker".as_slice(), false),
        (b"second fixture worker".as_slice(), true),
        (b"second fixture worker".as_slice(), false),
    ]
    .into_iter()
    .enumerate()
    {
        fs::write(&worker, bytes).unwrap();
        let result = install(legacy);
        assert_eq!(result.exit_code, 0, "{}", result.stderr);
        let installed: Value = serde_json::from_str(&result.stdout).unwrap();
        assert_eq!(
            installed["notification"],
            json!({"service_installed":true,"status":"queued"})
        );
        assert_eq!(installed["manager"], manager);
        assert_eq!(installed["target"], target);
        let provider = if legacy { "legacy" } else { "chrono-worktree" };
        assert_eq!(installed["provider"], provider);
        assert_eq!(observed(&main)["service"]["provider"], provider);
        let digest = hex::encode(Sha256::digest(bytes));
        let stable = queue
            .join("runtime")
            .join(format!("chrono-worktree-{digest}"));
        assert_eq!(fs::read(&stable).unwrap(), bytes);
        let service = fs::read_to_string(&files[0]).unwrap();
        assert!(service.contains(&digest));
        assert_eq!(service.contains("--legacy"), legacy);
        if manager == "launchd" {
            assert!(service.contains("<integer>7200</integer>"));
        } else {
            let timer = fs::read_to_string(&files[2]).unwrap();
            assert!(timer.lines().any(|line| line == "OnUnitActiveSec=7200"));
        }
        assert_eq!(request_count(), initial + i + 1);
        if i == 0 {
            let old = files
                .iter()
                .map(|path| fs::read(path).unwrap())
                .collect::<Vec<_>>();
            let prior = fs::read(&service_file).unwrap();
            fs::write(root.join("reject-next-activation"), b"").unwrap();
            let failed = install(true);
            assert_eq!(failed.exit_code, 1, "{}", failed.stderr);
            assert!(failed.stderr.contains("activation refused once"));
            assert!(!root.join("reject-next-activation").exists());
            assert_eq!(fs::read(&service_file).unwrap(), prior);
            for (path, bytes) in files.iter().zip(old) {
                assert_eq!(fs::read(path).unwrap(), bytes);
            }
            assert_eq!(request_count(), initial + 1);
        }
    }
    assert_eq!(remove().exit_code, 0);
    assert_eq!(request_count(), initial + 3);

    let explicit_round = || {
        let args = [
            "host-maintenance",
            "--host-root",
            main.to_str().unwrap(),
            "--legacy",
        ]
        .map(str::to_owned);
        let output = chrono_worktree::run(&args);
        assert_eq!(output.exit_code, 0, "{} {}", output.stdout, output.stderr);
        serde_json::from_str::<Value>(&output.stdout).unwrap()
    };
    let lock = fs::File::options()
        .write(true)
        .open(queue.join("lock"))
        .unwrap();
    lock.try_lock().unwrap();
    assert_eq!(explicit_round()["status"], "busy");
    assert_eq!(request_count(), initial + 3);
    drop(lock);
    let completed = explicit_round();
    assert_eq!(completed["status"], "succeeded");
    assert_eq!(completed["requests_consumed"], initial + 3);
    assert_eq!(observed(&main)["last_run"], completed);
    assert_eq!(request_count(), 0);

    let source_install = || {
        let args = [
            "host-maintenance-install",
            "--host-root",
            main.to_str().unwrap(),
            "--label-prefix",
            "org.fixture.worktree",
            "--worker-source-pin",
            "pins/source.toml",
            "--legacy",
        ];
        chrono_worktree::run(&args.map(str::to_owned))
    };
    let source_pin = r#"[tools."cargo:chrono-harness/chrono-harness-worktree"]
version = "rev:1234567890abcdef1234567890abcdef12345678"
crate = "chrono-worktree"
bin = "chrono-worktree"
locked = "true"
"#;
    let committed = root.join("committed-source-pin");
    fs::write(
        &committed,
        source_pin.replace("rev:1234567890abcdef1234567890abcdef12345678", "branch:dev"),
    )
    .unwrap();
    let invalid = source_install();
    assert_ne!(invalid.exit_code, 0);
    assert!(invalid.stderr.contains("full Worktree source revision"));
    fs::write(&committed, source_pin).unwrap();
    fs::write(root.join("reject-source-build"), b"").unwrap();
    let failed = source_install();
    assert_ne!(failed.exit_code, 0);
    assert!(failed.stderr.contains("source worker build failed"));
    assert!(!service_file.exists() && files.iter().all(|f| !f.exists()));
    assert_eq!(request_count(), 0);
    fs::remove_file(root.join("reject-source-build")).unwrap();
    let installed = source_install();
    assert_eq!(installed.exit_code, 0, "{}", installed.stderr);
    let digest = hex::encode(Sha256::digest(b"worker from pinned source"));
    assert_eq!(
        fs::read(
            queue
                .join("runtime")
                .join(format!("chrono-worktree-{digest}"))
        )
        .unwrap(),
        b"worker from pinned source"
    );
    let unit = fs::read_to_string(&files[0]).unwrap();
    assert!(unit.contains(&digest) && unit.contains("--legacy"));
    assert_eq!(remove().exit_code, 0);

    let log = fs::read_to_string(root.join("service-manager.log")).unwrap();
    if manager == "launchd" {
        assert!(log.ends_with(&format!("launchctl bootout {target}\n")));
    } else {
        assert!(log.ends_with(&format!("systemctl --user disable --now {label}.path {label}.timer\nsystemctl --user stop {label}.service\n")));
    }

    // Switching the committed owner must never schedule the HEAD-age sweep.
    let mut enrolled = config.clone();
    enrolled.as_object_mut().unwrap().remove("allocation");
    enrolled["automatic_cleanup"] = json!(".chrono-harness/cleanup.json");
    fs::write(
        common.join("committed-worktree.json"),
        serde_json::to_vec(&enrolled).unwrap(),
    )
    .unwrap();
    let refused = install(true);
    assert_eq!(refused.exit_code, 1);
    assert!(refused.stderr.contains("legacy"));
    let result = install(false);
    assert_eq!(result.exit_code, 0, "{}", result.stderr);
    let timer: Value = serde_json::from_str(&result.stdout).unwrap();
    assert_eq!(timer["interval_seconds"], 7200);
    assert_eq!(timer["operation"], "maintain");
    assert!(timer.get("notification").is_none());
    let paths: Vec<std::path::PathBuf> = serde_json::from_value(timer["files"].clone()).unwrap();
    let unit = fs::read_to_string(&paths[0]).unwrap();
    assert!(unit.contains("maintain") && !unit.contains("host-maintenance"));
    let search = format!(
        "/usr/bin:/bin:/usr/sbin:/sbin:{}/.chrono-harness/bin",
        main.display()
    );
    if manager == "launchd" {
        assert!(unit.contains("<key>EnvironmentVariables</key>"));
        assert!(unit.contains("<key>PATH</key>"));
        assert!(unit.contains(&format!("<string>{search}</string>")));
        assert!(!unit.contains("WatchPaths"));
        assert!(unit.contains("<integer>7200</integer>"));
    } else {
        assert_eq!(paths.len(), 2);
        assert!(
            unit.lines()
                .any(|s| s == format!("Environment=\"PATH={search}\""))
        );
        let timer = fs::read_to_string(&paths[1]).unwrap();
        assert!(timer.lines().any(|line| line == "OnUnitActiveSec=7200"));
    }
    assert_eq!(remove().exit_code, 0);
    assert!(paths.iter().all(|path| !path.exists()));

    // The same pinned worker must receive exactly one explicit scope on every tick.
    let scope = root.join("test scope.json");
    fs::write(
        &scope,
        json!({"schema":"chrono-worktree-scope/v1",
        "roots":[root],"owners":[]})
        .to_string(),
    )
    .unwrap();
    let scoped = chrono_worktree::run(&[
        "host-maintenance-install".into(),
        "--host-root".into(),
        main.display().to_string(),
        "--label-prefix".into(),
        "org.fixture.worktree".into(),
        "--worker-pin".into(),
        "pins/worker.toml".into(),
        "--scope".into(),
        scope.display().to_string(),
    ]);
    assert_eq!(scoped.exit_code, 0, "{}", scoped.stderr);
    let unit = fs::read_to_string(&paths[0]).unwrap();
    assert!(
        unit.contains("--scope")
            && unit.contains("test scope.json")
            && unit.contains("--scope-sha256")
            && unit.contains(
                serde_json::from_str::<Value>(&scoped.stdout).unwrap()["scope_sha256"]
                    .as_str()
                    .unwrap()
            ),
        "{unit}"
    );
    let refused = install(false);
    assert_eq!(refused.exit_code, 1);
    assert!(refused.stderr.contains("explicitly uninstall"));
    assert_eq!(fs::read_to_string(&paths[0]).unwrap(), unit);
    assert_eq!(remove().exit_code, 0);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn ledger_path_stops_before_untrusted_or_foreign_entries() {
    let schema = "chrono-worktree-automatic-cleanup/v2";
    let missing: Result<(), String> = policy::ledger_update_path(
        schema,
        false,
        1,
        |_| panic!("walk"),
        || panic!("namespace"),
        || panic!("gate"),
        || panic!("resolve"),
    );
    assert_eq!(
        missing.unwrap_err(),
        "enrollment update requires its current admission capability"
    );
    let foreign: Result<(), String> = policy::ledger_update_path(
        schema,
        true,
        3,
        |i| {
            assert!(i <= 1);
            i == 0
        },
        || panic!("namespace"),
        || panic!("gate"),
        || panic!("resolve"),
    );
    assert_eq!(
        foreign.unwrap_err(),
        "enrollment update cannot write another worktree"
    );
    let stale: Result<(), String> = policy::ledger_update_path(
        schema,
        true,
        0,
        |_| panic!("empty"),
        || Err("stale".into()),
        || panic!("gate"),
        || panic!("resolve"),
    );
    assert_eq!(stale.unwrap_err(), "stale");
    let lost: Result<(), String> = policy::ledger_update_path(
        schema,
        true,
        1,
        |_| true,
        || Ok(()),
        || Err("lost".into()),
        || panic!("resolve"),
    );
    assert_eq!(lost.unwrap_err(), "lost");
    assert_eq!(
        policy::ledger_update_path(
            "legacy",
            false,
            0,
            |_| panic!("empty"),
            || Ok(()),
            || Ok(()),
            || Ok(42)
        ),
        Ok(42)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn failed_inventory_open_cannot_fall_back_to_plain_writes() {
    let failed = policy::save_enrollment(
        Err::<Option<u8>, _>("open".into()),
        || panic!("write"),
        |_, _| panic!("retain"),
    );
    assert_eq!(failed.unwrap_err(), "open");
    let plain = policy::save_enrollment(
        Ok(None::<u8>),
        || Err("write".into()),
        |_, _| panic!("retain"),
    );
    assert_eq!(plain.unwrap_err(), "write");
    let retained = policy::save_enrollment(
        Ok(Some(7)),
        || panic!("early write"),
        |i, _| {
            assert_eq!(i, 7);
            Err("prepare".into())
        },
    );
    assert_eq!(retained.unwrap_err(), "prepare");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn enrollment_report_follows_adoption_and_source_authority() {
    let conflict = policy::enrollment_originals(
        "import",
        false,
        true,
        false,
        true,
        true,
        false,
        || panic!("foreign root lookup before validation"),
        Some("report"),
        || Err("conflicting policy".into()),
    );
    assert_eq!(conflict.unwrap_err(), "conflicting policy");
    for (kind, adopted, cache, used, pending, implicit, local, expected) in [
        ("birth", true, false, true, true, true, true, (false, None)),
        (
            "birth",
            false,
            false,
            false,
            false,
            true,
            false,
            (true, Some("report")),
        ),
        ("import", true, true, true, true, false, true, (true, None)),
        (
            "import",
            false,
            true,
            false,
            false,
            false,
            true,
            (true, Some("report")),
        ),
        (
            "import",
            false,
            false,
            true,
            true,
            false,
            false,
            (true, None),
        ),
        ("cache", false, true, false, false, true, true, (true, None)),
        (
            "cache",
            false,
            true,
            true,
            false,
            false,
            true,
            (true, Some("report")),
        ),
        (
            "cache",
            false,
            true,
            false,
            true,
            false,
            true,
            (true, Some("report")),
        ),
    ] {
        let observed = policy::enrollment_originals(
            kind,
            adopted,
            adopted,
            cache,
            used,
            pending,
            implicit,
            || {
                assert!(!implicit);
                local
            },
            Some("report"),
            || {
                assert_eq!(kind, "import");
                assert!(adopted);
                Ok(())
            },
        );
        assert_eq!(observed.unwrap(), expected);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn adopted_birth_still_keeps_cache_release_and_receipt_lists_stop_on_error() {
    for birth in [false, true] {
        let mut fields = Vec::new();
        let result = policy::recover_entries(&mut fields, policy::ORIGINAL_RECEIPTS, |set, i| {
            policy::original_receipt_slot(
                set,
                i,
                birth,
                |s, k| {
                    s.push((k, false));
                    Ok(s)
                },
                |s, k| {
                    s.push((k, true));
                    if birth && k == "completed_uses" {
                        return Err("bad list");
                    }
                    Ok(s)
                },
            )
        });
        if birth {
            assert_eq!(result, Err("bad list"));
            assert_eq!(
                fields,
                [
                    ("sealed_receipt", false),
                    ("recovered_receipt", false),
                    ("cache_release", false),
                    ("interrupted_uses", true),
                    ("completed_uses", true)
                ]
            );
        } else {
            assert_eq!(result, Ok(()));
            assert_eq!(
                fields,
                [
                    ("cache_release", false),
                    ("interrupted_uses", true),
                    ("completed_uses", true),
                    ("main_cache_releases", true),
                    ("terminal_history", true)
                ]
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn terminal_handoff_does_not_supersede_explicit_removal_inputs() {
    let absent = policy::terminal_dependency(None::<u8>, || -> Result<Option<u8>, ()> {
        panic!("no terminal")
    });
    assert_eq!(absent, Ok(None));
    for (handoff, expected) in [
        (Ok(None), Ok(Some(7))),
        (Ok(Some(3)), Ok(None)),
        (Err("changed"), Err("changed")),
    ] {
        assert_eq!(policy::terminal_dependency(Some(7), || handoff), expected);
    }
    let paths = [
        Some("cleanup"),
        Some("intent"),
        Some("terminal"),
        Some("pending"),
    ];
    let observed =
        |[a, b, c, d]: [Option<&'static str>; 4]| policy::explicit_originals(true, a, b, c, d);
    assert_eq!(observed(paths).unwrap(), paths);
    for i in 0..3 {
        let mut broken = paths;
        broken[i] = None;
        assert_eq!(
            observed(broken).unwrap_err(),
            "invalid observed cleanup reference"
        );
    }
    assert_eq!(
        policy::explicit_originals(false, None, None, None, paths[3]).unwrap(),
        [None, None, None, paths[3]]
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn pending_attempts_and_disposed_history_have_independent_readers() {
    use policy::CleanupStage;
    for (retired, last_pending, expected) in [
        (false, false, vec![1, 2]),
        (false, true, vec![0, 1, 2]),
        (true, false, vec![0, 1, 2]),
    ] {
        let retained = (0..3)
            .filter_map(|i| policy::attempt_dependency(i, retired, i == 1, last_pending, i, 3))
            .collect::<Vec<_>>();
        assert_eq!(retained, expected);
    }
    assert_eq!(
        policy::disposed_dependency(Some((&CleanupStage::Disposed, Some("report")))),
        Some("report")
    );
    for stage in [
        CleanupStage::Failed,
        CleanupStage::Pending,
        CleanupStage::CachesReleased,
    ] {
        assert_eq!(
            policy::disposed_dependency(Some((&stage, Some("report")))),
            None
        );
    }
    assert_eq!(
        policy::use_dependencies(Err("token"), |_| -> String { panic!("invalid token") }),
        Err("token")
    );
    assert_eq!(
        policy::use_dependencies(Ok::<_, ()>(()), |prefix| format!("{prefix}abc.json")).unwrap(),
        ["use-intent-abc.json", "use-abc.json"]
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn original_protection_prunes_before_admission_and_preserves_the_first_error() {
    use std::cell::Cell;
    assert_eq!(
        policy::enrollment_role(None, |_| panic!("hash")).unwrap_err(),
        "enrollment address UTF-8"
    );
    assert_eq!(
        policy::enrollment_role(Some("path"), |p| p.to_owned()).unwrap(),
        "worktree-enrollment:path"
    );
    for stop in ["absent", "paths", "role", "prune", "admit", "ok"] {
        let last = Cell::new("start");
        let step = |from, to| {
            assert_eq!(last.replace(to), from);
            if stop == to { Err(to) } else { Ok(()) }
        };
        let result = policy::protect_references(
            Ok((stop != "absent").then_some(3)),
            || {
                step("start", "paths")?;
                Ok(vec![7, 8])
            },
            || {
                step("paths", "role")?;
                Ok("owner".into())
            },
            |owner, role, paths| {
                assert_eq!(
                    (*owner, role.as_str(), paths.as_slice()),
                    (3, "owner", &[7, 8][..])
                );
                step("role", "prune")
            },
            |owner, role, paths| {
                assert_eq!(
                    (*owner, role.as_str(), paths.as_slice()),
                    (3, "owner", &[7, 8][..])
                );
                step("prune", "admit")
            },
        );
        match stop {
            "absent" => assert_eq!((result, last.get()), (Ok(()), "start")),
            "ok" => assert_eq!((result, last.get()), (Ok(()), "admit")),
            _ => assert_eq!(result, Err(stop)),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn immutable_originals_bind_the_published_bytes_and_reconcile_without_overwrite() {
    use serde_json::json;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let directory = ".chrono-harness/state/";
    fs::create_dir_all(root.join(directory)).unwrap();
    let namespace = policy::Lease::acquire(&root.join("namespace"), None, true, false, None)
        .unwrap()
        .unwrap();
    let store = policy::LifecycleOriginals {
        root,
        directory,
        scope: root,
        namespace: &namespace,
        gate: None,
    };
    let name = "use.json";
    let path = format!("{directory}{name}");
    let file = root.join(&path);
    let value = json!({"status":"held"});
    let raw = b"{\n  \"status\": \"held\"\n}\n";
    assert!(store.immutable("../escape", &value).is_err());
    assert_eq!(fs::read_dir(root.join(directory)).unwrap().count(), 0);
    let receipt = store.immutable(name, &value).unwrap();
    assert_eq!(
        json!(&receipt),
        json!({"path":path,"sha256":hex::encode(Sha256::digest(raw))})
    );
    assert_eq!(store.receipt(&receipt).unwrap(), raw);
    assert!(store.immutable(name, &value).is_err());
    assert_eq!(fs::read(&file).unwrap(), raw);
    let compact = br#"{"status":"held"}"#;
    fs::write(&file, compact).unwrap();
    assert_eq!(
        store.receipt(&receipt).unwrap_err(),
        "original lifecycle receipt changed"
    );
    let reused = store.immutable_reconciled(name, &value).unwrap();
    assert_eq!(store.receipt(&reused).unwrap(), compact);
    assert_eq!(
        json!(&reused)["sha256"],
        hex::encode(Sha256::digest(compact))
    );
    assert_eq!(
        store
            .immutable_reconciled(name, &json!(null))
            .err()
            .unwrap(),
        "interrupted use reconciliation receipt changed"
    );
    assert_eq!(fs::read(&file).unwrap(), compact);
    fs::write(&file, b"{").unwrap();
    assert!(store.immutable_reconciled(name, &value).is_err());
    assert_eq!(fs::read(&file).unwrap(), b"{");
    fs::remove_file(&file).unwrap();
    let reconstructed = store.immutable_reconciled(name, &value).unwrap();
    assert_eq!(store.receipt(&reconstructed).unwrap(), raw);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unsealed_results_preserve_unknown_and_refuse_a_changed_content_address() {
    use serde_json::json;
    use std::os::unix::fs::MetadataExt;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let directory = ".chrono-harness/state/";
    fs::create_dir_all(root.join(directory)).unwrap();
    let namespace = policy::Lease::acquire(&root.join("namespace"), None, true, false, None)
        .unwrap()
        .unwrap();
    let store = policy::LifecycleOriginals {
        root,
        directory,
        scope: root,
        namespace: &namespace,
        gate: None,
    };
    let path = ".chrono-harness/state/result";
    let file = root.join(path);
    assert_eq!(
        store.result_input(path, None).unwrap(),
        json!({"presence":"absent","original_outcome":"unknown"})
    );
    fs::create_dir(&file).unwrap();
    assert_eq!(
        store.result_input(path, None).unwrap_err(),
        fs::read(&file).unwrap_err().to_string()
    );
    fs::remove_dir(&file).unwrap();
    symlink(root.join("outside"), &file).unwrap();
    assert!(
        store
            .result_input(path, None)
            .unwrap_err()
            .starts_with("symlink path is not allowed:")
    );
    fs::remove_file(&file).unwrap();
    for raw in [&b"\xff\0partial"[..], &br#"{"exit_code":0}"#[..], &b""[..]] {
        fs::write(&file, raw).unwrap();
        let hash = hex::encode(Sha256::digest(raw));
        let address = format!("{directory}input-{hash}.bin");
        let kept = root.join(&address);
        let input = json!({"schema":"chrono-worktree-retained-input/v1","source_root":root,
            "path":address,"format":"bytes","byte_length":raw.len(),"sha256":hash});
        assert_eq!(
            store.result_input(path, None).unwrap(),
            json!({"presence":"present",
            "original_outcome":"unknown","input":input,"sha256":hash})
        );
        let inode = fs::metadata(&kept).unwrap().ino();
        assert_eq!(store.retain_bytes(raw).unwrap(), input);
        assert_eq!(fs::metadata(&kept).unwrap().ino(), inode);
        fs::write(&file, b"changed source").unwrap();
        assert_eq!(policy::retained_bytes(root, &input).unwrap(), raw);
        fs::write(&kept, b"foreign").unwrap();
        assert_eq!(
            store.retain_bytes(raw).unwrap_err(),
            "retained lifecycle input changed"
        );
        assert_eq!(fs::read(&kept).unwrap(), b"foreign");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sealed_results_verify_nested_inputs_and_stop_before_publication_on_lease_loss() {
    use serde_json::json;
    use std::{os::unix::ffi::OsStrExt, path::Path};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let directory = ".chrono-harness/state/";
    fs::create_dir_all(root.join(directory)).unwrap();
    let namespace = policy::Lease::acquire(&root.join("namespace"), None, true, false, None)
        .unwrap()
        .unwrap();
    let gate = policy::Lease::acquire(&root.join("gate"), None, true, true, None)
        .unwrap()
        .unwrap();
    let store = policy::LifecycleOriginals {
        root,
        directory,
        scope: root,
        namespace: &namespace,
        gate: Some(&gate),
    };
    let leaf = store.retain_bytes(b"partial").unwrap();
    let report = json!({"terminal_input":leaf});
    let path = ".chrono-harness/state/cache.json";
    let receipt = store.immutable("cache.json", &report).unwrap();
    let raw = fs::read(root.join(path)).unwrap();
    let hash = hex::encode(Sha256::digest(&raw));
    assert_eq!(
        store.result_input(path, Some(&receipt)).unwrap(),
        json!({
            "presence":"present","sha256":hash,"receipt":receipt,
            "input":{"schema":"chrono-worktree-retained-input/v1","source_root":root,"path":path,
                "sha256":hash,"format":"receipt","byte_length":raw.len()}
        })
    );
    let invalid = Path::new(std::ffi::OsStr::from_bytes(b"\xff"));
    let bad_scope = policy::LifecycleOriginals {
        scope: invalid,
        ..store
    };
    assert_eq!(
        bad_scope.verify_inputs(&json!({})).unwrap_err(),
        "enrollment address UTF-8"
    );
    let kept = root.join(leaf["path"].as_str().unwrap());
    fs::write(&kept, b"changed").unwrap();
    assert_eq!(
        store.result_input(path, Some(&receipt)).unwrap_err(),
        "original lifecycle receipt changed: retained input mismatch"
    );
    fs::remove_file(&kept).unwrap();
    assert_eq!(
        store.result_input(path, Some(&receipt)).unwrap_err(),
        fs::read(&kept).unwrap_err().to_string()
    );
    fs::write(root.join(path), b"{").unwrap();
    assert_eq!(
        store.result_input(path, Some(&receipt)).unwrap_err(),
        "original lifecycle receipt changed"
    );
    assert_eq!(
        store.result_input("other", Some(&receipt)).unwrap_err(),
        "original lifecycle result path changed"
    );
    fs::rename(root.join("gate"), root.join("old-gate")).unwrap();
    fs::write(root.join("gate"), b"replacement").unwrap();
    assert_eq!(
        store.immutable("blocked", &report).err().unwrap(),
        "held ownership lease identity changed"
    );
    fs::remove_file(root.join("namespace")).unwrap();
    assert_eq!(
        store.retain_bytes(b"missing namespace").unwrap_err(),
        fs::symlink_metadata(root.join("namespace"))
            .unwrap_err()
            .to_string()
    );
    assert_eq!(fs::read_dir(root.join(directory)).unwrap().count(), 1);
    assert_eq!(fs::read(root.join(path)).unwrap(), b"{");
}

#[cfg(not(verus_keep_ghost))]
fn lifecycle_row() -> serde_json::Value {
    serde_json::json!({
        "path":"/checkout","branch":"refs/heads/dev","policy_sha256":"policy","status":"active",
        "attachment":{"gitfile_sha256":"file","gitfile_id":"1","metadata":"/meta","metadata_id":"2"},
        "enrollment":{"kind":"birth","observed_head":"start","policy_inputs":["p"],
            "receipt":{"report_path":"report"}},"uses":[],"attempts":[]
    })
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn historical_removal_binds_both_original_git_processes() {
    use serde_json::json;
    let mut row = lifecycle_row();
    row["branch"] = json!("dev");
    let entry: policy::LifecycleEntry = serde_json::from_value(row).unwrap();
    let head = "a".repeat(40);
    let output = format!("/checkout\n/common\n/meta\n{head}\nrefs/heads/dev\n");
    let digest = "d".repeat(64);
    let executable = "/tools/git";
    let action = |root: &str, args: &[&str]| {
        let mut argv = vec![executable];
        argv.extend_from_slice(args);
        json!({"root":root,"argv":args,"process":{
            "exit_code":0,"failure":null,"owned_work_joined":true,
            "executable":executable,"sha256":digest,"argv":argv,"cwd":root
        }})
    };
    let mut observe = action(
        "/checkout",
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
    );
    observe["process"]["stdout_complete"] = json!(true);
    observe["process"]["stdout_sha256"] = json!(hex::encode(Sha256::digest(output.as_bytes())));
    observe["process"]["stdout_length"] = json!(output.len());
    let remove = action(
        "/root",
        &[
            "--no-replace-objects",
            "worktree",
            "remove",
            "--force",
            "--",
            "/checkout",
        ],
    );
    let original = json!({"tool":{"path":executable,"sha256":digest},"processes":[observe,remove]});
    let check = |report: &serde_json::Value| {
        policy::verify_explicit_git_removal(
            report,
            std::path::Path::new("/root"),
            &entry,
            std::path::Path::new("/common"),
            &head,
        )
    };
    assert_eq!(check(&original), Ok(()));
    let denied = Err(
        "original Git process evidence does not establish removal of this attachment".to_string(),
    );
    let mut missing = original.clone();
    missing["tool"].as_object_mut().unwrap().remove("sha256");
    for record in missing["processes"].as_array_mut().unwrap() {
        record["process"].as_object_mut().unwrap().remove("sha256");
    }
    let mut failures = Vec::new();
    let mut rejected = |label: &str, report: &serde_json::Value| {
        let actual = check(report);
        if actual != denied {
            failures.push((label.to_string(), actual));
        }
    };
    rejected("missing tool and process digests", &missing);
    for bad in [
        json!(null),
        json!(""),
        json!(7),
        json!("short"),
        json!("A".repeat(64)),
    ] {
        let mut changed = original.clone();
        changed["tool"]["sha256"] = bad.clone();
        for i in 0..2 {
            changed["processes"][i]["process"]["sha256"] = bad.clone();
        }
        rejected(&format!("digest {bad}"), &changed);
    }
    for bad in [
        json!(null),
        json!(""),
        json!(7),
        json!("relative"),
        json!("/git\0"),
    ] {
        let mut changed = original.clone();
        changed["tool"]["path"] = bad.clone();
        for i in 0..2 {
            changed["processes"][i]["process"]["executable"] = bad.clone();
            changed["processes"][i]["process"]["argv"][0] = bad.clone();
        }
        rejected(&format!("executable {bad}"), &changed);
    }
    for i in 0..2 {
        for (field, bad) in [
            ("executable", json!("/other/git")),
            ("sha256", json!("a".repeat(64))),
            ("owned_work_joined", json!(false)),
            ("failure", json!("timeout")),
            ("exit_code", json!(1)),
            ("cwd", json!("/elsewhere")),
            ("argv", json!([])),
        ] {
            let mut changed = original.clone();
            changed["processes"][i]["process"][field] = bad;
            rejected(&format!("{i} {field}"), &changed);
        }
        let mut missing_status = original.clone();
        missing_status["processes"][i]["process"]
            .as_object_mut()
            .unwrap()
            .remove("failure");
        rejected(&format!("{i} missing failure"), &missing_status);
        let mut invalid = original.clone();
        invalid["processes"][i]["argv"] = json!(null);
        assert_eq!(check(&invalid), Err("missing Git command arguments".into()));
        invalid["processes"][i]["process"]["exit_code"] = json!(1);
        rejected("failed process does not supply argv", &invalid);
    }
    for (field, bad) in [
        ("stdout_complete", json!(false)),
        ("stdout_length", json!(0)),
        ("stdout_sha256", json!("b".repeat(64))),
    ] {
        let mut changed = original.clone();
        changed["processes"][0]["process"][field] = bad;
        rejected(field, &changed);
    }
    let mut out_of_order = original.clone();
    out_of_order["processes"].as_array_mut().unwrap().reverse();
    rejected("removal first", &out_of_order);
    let mut noise = original.clone();
    let mut failed = original["processes"][0].clone();
    failed["process"]["failure"] = json!("failed");
    failed["argv"] = json!(null);
    noise["processes"].as_array_mut().unwrap().insert(1, failed);
    assert_eq!(check(&noise), Ok(()));

    let mut unreadable = original["processes"][1].clone();
    unreadable["argv"] = json!(null);
    let mut ordered = original.clone();
    ordered["processes"]
        .as_array_mut()
        .unwrap()
        .push(unreadable.clone());
    assert_eq!(check(&ordered), Ok(()));
    ordered["processes"]
        .as_array_mut()
        .unwrap()
        .insert(1, unreadable);
    assert_eq!(check(&ordered), Err("missing Git command arguments".into()));
    assert!(failures.is_empty(), "{failures:?}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn missing_explicit_owner_preserves_the_entire_terminal_entry() {
    let mut row = lifecycle_row();
    row["status"] = serde_json::json!("terminal");
    row["enrollment"]["pending_explicit_cleanup"] =
        serde_json::json!({"path":"original","token":"token","terminal":"binding"});
    let mut entry: policy::LifecycleEntry = serde_json::from_value(row).unwrap();
    let before = serde_json::to_value(&entry).unwrap();
    assert_eq!(
        policy::mark_explicit_disposed(&mut entry, "original", "token", "digest".into(), false),
        Err("missing enrollment owner".into())
    );
    assert_eq!(serde_json::to_value(&entry).unwrap(), before);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn disposal_admits_the_owner_and_single_attempt_before_reading_the_clock() {
    for (owner, enrollment, replace, expected) in [
        (None, None, true, "missing enrollment owner"),
        (Some(1), None, true, "invalid enrollment"),
        (
            Some(1),
            Some(2),
            true,
            "conflicting disposal attempt or enrollment status",
        ),
        (Some(1), Some(2), false, "clock unavailable"),
    ] {
        let (mut attempts, mut status, mut at) = (Vec::new(), String::from("terminal"), None);
        let result = policy::record_disposal(
            owner,
            enrollment,
            replace,
            &mut attempts,
            7,
            &mut status,
            &mut at,
            || {
                assert_eq!(expected, "clock unavailable");
                Err("clock unavailable".into())
            },
        );
        assert_eq!(result, Err(expected.to_string()));
        assert!(attempts.is_empty());
        assert_eq!(status, "terminal");
        assert!(at.is_none());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn explicit_disposal_replaces_only_one_admitted_receipt_and_clears_pending() {
    use serde_json::json;
    let mut row = lifecycle_row();
    row["status"] = json!("terminal");
    row["ownership"] = json!({"path":"lease","id":"id","generation":3,"cache_pending":true});
    row["enrollment"]["pending_explicit_cleanup"] =
        json!({"path":"original","token":"token","terminal":"binding"});
    for existing in [false, true] {
        let attempt = json!({"path":"original","token":"token","receipt":{"path":"original","sha256":"digest"}});
        if existing {
            row["attempts"] = json!([attempt]);
        }
        for fault in ["owner", "enrollment", "count", "none"] {
            let mut input = row.clone();
            if fault == "owner" {
                input["ownership"] = json!(null);
            }
            if fault == "enrollment" {
                input["enrollment"] = json!(null);
            }
            if fault == "count" {
                input["attempts"] = json!([attempt, attempt]);
            }
            let mut entry: policy::LifecycleEntry = serde_json::from_value(input).unwrap();
            let before = serde_json::to_value(&entry).unwrap();
            let result = policy::mark_explicit_disposed(
                &mut entry,
                "original",
                "token",
                "digest".into(),
                existing,
            );
            let after = serde_json::to_value(&entry).unwrap();
            if fault != "none" {
                assert!(result.is_err());
                assert_eq!(after, before);
                continue;
            }
            result.unwrap();
            assert_eq!(after["attempts"], json!([attempt]));
            assert_eq!(after["status"], "disposed");
            assert!(after["disposed_at"].is_u64());
            assert_eq!(after["ownership"]["cache_pending"], false);
            assert_eq!(after["ownership"]["generation"], 3);
            assert!(
                after["enrollment"]
                    .get("pending_explicit_cleanup")
                    .is_none()
            );
            assert_eq!(after["cleanup"]["stage"], "disposed");
            assert_eq!(after["cleanup"]["report_path"], "original");
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn main_cache_keeps_only_the_first_reports_own_outstanding_dependencies() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let namespace = policy::Lease::acquire(&root.join("namespace"), None, true, false, None)
        .unwrap()
        .unwrap();
    let store = policy::LifecycleOriginals {
        root,
        directory: "state/",
        scope: root,
        namespace: &namespace,
        gate: None,
    };
    let paths = |v: &Value| {
        let ledger = serde_json::from_value::<policy::LifecycleLedger>(
            json!({"schema":"ledger","coordinator_root":root,"common":root,"entries":[v]}),
        )
        .unwrap();
        store.original_paths(&ledger, |_| panic!("unexpected policy read"))
    };
    let mut row = lifecycle_row();
    row["cache_only"] = json!(true);
    row["enrollment"]["kind"] = json!("main-cache");
    let receipt = |path: &str| json!({"path":path,"sha256":"hash"});
    for operation in ["use", "check", "bootstrap", "import"] {
        let a = format!("{operation}-1-2-3");
        let b = format!("{a}0");
        let report = format!("reports/{a}.json");
        row["enrollment"]["receipt"]["report_path"] = json!(report);
        row["uses"] = json!([b, a]);
        assert!(paths(&row).unwrap().contains(&report));
        row["uses"] = json!([b]);
        let active = paths(&row).unwrap();
        assert!(!active.contains(&report), "unrelated use renewed {report}");
        assert!(active.contains(&format!("state/use-intent-{b}.json")));
        assert!(active.contains(&format!("state/use-{b}.json")));
        row["uses"] = json!([]);
        for (field, prefix) in [
            ("completed_uses", "use-"),
            ("main_cache_releases", "main-release-"),
        ] {
            let first = receipt(&format!("state/{prefix}{a}.json"));
            let later = format!("state/{prefix}{b}.json");
            row["enrollment"][field] = json!([receipt(&later), first]);
            assert!(paths(&row).unwrap().contains(&report));
            row["enrollment"][field] = json!([receipt(&later)]);
            let pending = paths(&row).unwrap();
            assert!(pending.contains(&later));
            assert!(!pending.contains(&report));
            row["enrollment"][field] = json!([{}]);
            assert!(paths(&row).is_err());
            row["enrollment"][field] = json!([]);
            assert!(paths(&row).unwrap().is_empty());
        }
    }
    row["uses"] = json!(["use-1-2-30"]);
    for unknown in ["reports/use-1-2-3.json.process", "reports/use-x-2-3.json"] {
        row["enrollment"]["receipt"]["report_path"] = json!(unknown);
        assert!(paths(&row).unwrap().contains(unknown));
    }
    row["enrollment"]["kind"] = json!("birth");
    row["enrollment"]["receipt"]["report_path"] = json!("reports/use-1-2-3.json");
    assert!(paths(&row).unwrap().contains("reports/use-1-2-3.json"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn terminal_generations_bind_handoff_and_release_only_the_terminal_reference() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let namespace = policy::Lease::acquire(&root.join("namespace"), None, true, false, None)
        .unwrap()
        .unwrap();
    let store = policy::LifecycleOriginals {
        root,
        directory: ".chrono-harness/state/",
        scope: root,
        namespace: &namespace,
        gate: None,
    };
    let entry = |v: &Value| serde_json::from_value::<policy::LifecycleEntry>(v.clone()).unwrap();
    let ledger = |v: &Value| {
        serde_json::from_value::<policy::LifecycleLedger>(
            json!({"schema":"ledger","coordinator_root":root,"common":root,"entries":[v]}),
        )
        .unwrap()
    };
    let paths = |v: &Value| store.original_paths(&ledger(v), |_| panic!("unexpected policy read"));
    let mut row = lifecycle_row();
    let source = json!({"path":"terminal","sha256":"hash"});
    row["terminal"] = json!({"head":"head","retained_commit":"retained","dispose_evidence":false,
        "artifacts_only":true,"receipt":source});
    row["enrollment"]["pending_explicit_cleanup"] = json!({"path":"explicit"});
    let mut expected = json!({"schema":"chrono-worktree-terminal-handoff/v1","path":"/checkout",
        "attachment":row["attachment"],"head":"head","retained_commit":"retained",
        "dispose_evidence":false,"artifacts_only":true,"source":source});
    assert_eq!(entry(&row).terminal_handoff().unwrap(), None);
    assert!(paths(&row).unwrap().contains("terminal"));
    for generations in [None, Some(json!({})), Some(json!({"build":"v2"}))] {
        if let Some(g) = generations {
            row["terminal"]["artifact_generations"] = g.clone();
            expected["artifact_generations"] = g;
            assert!(paths(&row).is_err());
        }
        let hash = policy::digest(&expected).unwrap();
        row["terminal"]["established"] = json!(hash);
        let mut bound = expected.clone();
        bound["established"] = json!(hash);
        assert_eq!(entry(&row).terminal_handoff().unwrap(), Some(bound));
        assert_eq!(
            paths(&row).unwrap().into_iter().collect::<Vec<_>>(),
            ["explicit", "report"]
        );
    }
    row["terminal"]["artifact_generations"]["build"] = json!("v3");
    assert_eq!(
        paths(&row).unwrap_err(),
        "terminal handoff binding changed; preserve originals"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn birth_receipts_bind_identity_and_resolve_sealed_before_recovered() {
    use serde_json::{Value, json};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let directory = ".chrono-harness/state/";
    fs::create_dir_all(root.join(directory)).unwrap();
    let namespace = policy::Lease::acquire(&root.join("namespace"), None, true, false, None)
        .unwrap()
        .unwrap();
    let store = policy::LifecycleOriginals {
        root,
        directory,
        scope: root,
        namespace: &namespace,
        gate: None,
    };
    let entry = |v: &Value| serde_json::from_value::<policy::LifecycleEntry>(v.clone()).unwrap();
    let mut row = lifecycle_row();
    let mut expected = json!({"path":"/checkout","branch":"refs/heads/dev","policy_sha256":"policy",
        "attachment":row["attachment"],"observed_head":"start","policy_inputs":["p"],
        "original_receipt":{"report_path":"report"},"ownership":null});
    assert_eq!(entry(&row).birth_binding(), expected);
    assert_eq!(
        store.birth_ready(&entry(&row)).unwrap_err(),
        "birth has no completed original receipt; preserve it"
    );
    row["ownership"] = json!({"path":"lease","id":"inode","generation":2,"cache_pending":true});
    row["creator_agent"] = json!({"id":"person","environment":"AGENT"});
    expected["ownership"] = json!({"path":"lease","id":"inode"});
    expected["creator_agent"] = row["creator_agent"].clone();
    assert_eq!(entry(&row).birth_binding(), expected);
    let recovered = store
        .immutable(
            "recovery",
            &json!({"schema":"chrono-worktree-interrupted-birth/v2",
        "binding":expected,"original_outcome":"not-established","terminal_handoff":"not-claimed"}),
        )
        .unwrap();
    row["enrollment"]["recovered_receipt"] = json!(recovered);
    row["ownership"]["generation"] = json!(3);
    row["ownership"]["cache_pending"] = json!(false);
    store.birth_ready(&entry(&row)).unwrap();
    assert!(matches!(
        store.birth_fact(&entry(&row)),
        Ok(Some(policy::AdoptedBirth::InterruptedNotEstablished))
    ));
    for (key, field) in [
        ("creator_agent", "id"),
        ("ownership", "id"),
        ("attachment", "metadata_id"),
        ("enrollment", "observed_head"),
    ] {
        let mut changed = row.clone();
        changed[key][field] = json!("changed");
        assert_eq!(
            store.birth_ready(&entry(&changed)).unwrap_err(),
            "recovered birth receipt does not establish this enrollment"
        );
    }
    row["enrollment"]["sealed_receipt"] = json!({});
    assert_eq!(
        store.birth_ready(&entry(&row)).unwrap_err(),
        "birth has no completed original receipt; preserve it"
    );
    let sealed = store
        .immutable(
            "sealed",
            &json!({"status":"created","destination":"/checkout","branch_ref":"refs/heads/dev"}),
        )
        .unwrap();
    row["enrollment"]["sealed_receipt"] = json!(sealed);
    assert!(matches!(
        store.birth_fact(&entry(&row)),
        Ok(Some(policy::AdoptedBirth::Established))
    ));
    row["branch"] = json!("refs/heads/other");
    assert_eq!(
        store.birth_ready(&entry(&row)).unwrap_err(),
        "birth receipt does not establish this enrollment"
    );
    fs::remove_file(root.join(directory).join("sealed")).unwrap();
    assert!(store.birth_ready(&entry(&row)).is_err());
    row["adopted_birth"] = json!("established");
    store.birth_ready(&entry(&row)).unwrap();
    row["enrollment"]["kind"] = json!("import");
    assert_eq!(
        store.birth_ready(&entry(&row)).unwrap_err(),
        "current birth fact belongs to another enrollment kind"
    );
    row["adopted_birth"] = Value::Null;
    assert!(matches!(store.birth_fact(&entry(&row)), Ok(None)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cleanup_publication_requires_every_identity_and_an_active_path_stays_reserved() {
    use serde_json::{Value, json};
    use std::path::Path;
    let attempt =
        serde_json::from_value::<policy::CleanupAttempt>(json!({"path":"report","token":"owner"}))
            .unwrap();
    let original = json!({"schema":"chrono-worktree-report/v1","operation":"cleanup","automatic_cleanup":true,
        "source_root":"/coordinator","config_path":"config","report_path":"report","lock_reason":"owner"});
    let accepts = |report: &Value| {
        policy::published_cleanup_receipt(
            &attempt.cleanup_receipt_identity(report, Path::new("/coordinator"), "config"),
            "cleaned",
            Some(true),
            false,
        )
    };
    assert!(accepts(&original));
    for key in original.as_object().unwrap().keys() {
        let mut changed = original.clone();
        changed[key] = if key == "automatic_cleanup" {
            json!("true")
        } else {
            json!("other")
        };
        assert!(!accepts(&changed), "{key}");
        changed.as_object_mut().unwrap().remove(key);
        assert!(!accepts(&changed), "{key}");
    }
    let mut disposed = lifecycle_row();
    disposed["status"] = json!("disposed");
    let ledger = |entries: Value| {
        serde_json::from_value::<policy::LifecycleLedger>(
        json!({"schema":"ledger","coordinator_root":"/coordinator","common":"/common","entries":entries})).unwrap()
    };
    let target = Path::new("/checkout");
    ledger(json!([disposed]))
        .enrollment_available(target)
        .unwrap();
    let active = ledger(json!([disposed, lifecycle_row()]));
    assert_eq!(
        active.enrollment_available(target).unwrap_err(),
        "path is already enrolled; preserve its original state"
    );
    active.enrollment_available(Path::new("/other")).unwrap();
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn ledger_protection_sends_the_same_complete_set_after_successful_pruning() {
    use serde_json::{Value, json};
    let Some(root) =
        retention_child("ledger_protection_sends_the_same_complete_set_after_successful_pruning")
    else {
        return;
    };
    let directory = ".chrono-harness/state/";
    fs::create_dir_all(root.join(directory)).unwrap();
    let namespace = policy::Lease::acquire(&root.join("namespace"), None, true, false, None)
        .unwrap()
        .unwrap();
    let scope = root.join("other");
    let store = policy::LifecycleOriginals {
        root: &root,
        directory,
        scope: &scope,
        namespace: &namespace,
        gate: None,
    };
    let ledger = |v: &Value| {
        serde_json::from_value::<policy::LifecycleLedger>(
            json!({"schema":"ledger","coordinator_root":root,"common":root,"entries":[v]}),
        )
        .unwrap()
    };
    let protect = |v: &Value| store.protect_originals(&ledger(v), |_| panic!("unexpected import"));
    let mut row = lifecycle_row();
    row["uses"] = json!(["live"]);
    row["enrollment"]["cache_release"] = json!({"path":"cache","sha256":"a"});
    row["enrollment"]["completed_uses"] =
        json!([{"path":"cache","sha256":"a"},{"path":"done","sha256":"b"}]);
    row["attempts"] = json!([{"path":"old","token":"old","receipt":{"path":"old","sha256":"old"}},
        {"path":"pending","token":"latest"}]);
    let mut broken = row.clone();
    broken["enrollment"]["sealed_receipt"] = json!({});
    protect(&broken).unwrap();
    let role = format!(
        "worktree-enrollment:{}",
        hex::encode(Sha256::digest(scope.as_os_str().as_encoded_bytes()))
    );
    let paths = [
        ".chrono-harness/state/use-intent-live.json",
        ".chrono-harness/state/use-live.json",
        "cache",
        "done",
        "old",
        "pending",
        "report",
    ];
    let request =
        json!({"operation":"inventory","fact":{"action":"references","role":role,"paths":paths}});
    let mut prune = request.clone();
    prune["fact"]["prune"] = json!(true);
    let ok = json!({"Ok":null});
    let exchanges = vec![
        (json!({"operation":"explicit-read-scopes"}), ok.clone()),
        (prune.clone(), json!({"Err":"prune denied"})),
        (prune.clone(), ok.clone()),
        (request.clone(), json!({"Err":"admit denied"})),
        (prune, ok.clone()),
        (request, ok),
    ];
    fs::write(
        root.join("exchanges.json"),
        serde_json::to_vec(&exchanges).unwrap(),
    )
    .unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    let owner = policy::RetentionInventory::adopted(&root).unwrap().unwrap();
    assert!(
        protect(&broken)
            .unwrap_err()
            .starts_with("invalid enrollment sealed_receipt:")
    );
    assert_eq!(protect(&row).unwrap_err(), "prune denied");
    assert_eq!(protect(&row).unwrap_err(), "admit denied");
    protect(&row).unwrap();
    drop(owner);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn result_handoffs_bind_the_reading_role_and_the_named_destination() {
    use serde_json::json;
    let Some(home) =
        retention_child("result_handoffs_bind_the_reading_role_and_the_named_destination")
    else {
        return;
    };
    let root = home.as_path();
    let path = ".chrono-harness/state/report";
    let used = ".chrono-harness/state/used";
    let process = ".chrono-harness/state/process";
    let role = "enrollment:owner";
    // The inner receipt and the enclosing report have different dependencies.
    let inner_process = ".chrono-harness/state/inner";
    let receipt = |target: &str| {
        serde_json::to_vec(&json!({
            "schema":"chrono-worktree-managed-use-result/v1", "report_path":target,
            "managed_process_original":{"path":inner_process,"joined":true}
        }))
        .unwrap()
    };
    let report = |bytes: &[u8]| {
        json!({
            "report_path":path,"managed_process_original":{"path":process,"joined":true},
            "managed_use_receipt":{"path":used,"sha256":hex::encode(Sha256::digest(bytes))}
        })
    };
    let bind = |bytes: &[u8]| {
        fs::write(root.join(used), bytes).unwrap();
        policy::BIND_REPORT_INPUTS_FOR_CONSUMER(root, &report(bytes), Some(role))
    };
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    assert!(policy::READ_SCOPE(root).unwrap().is_none());
    assert_eq!(bind(&receipt(".chrono-harness/state/other")), Ok(()));
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    let ok = json!({"Ok":null});
    let forward = json!({"operation":"dependencies","path":path,"originals":[process,used]});
    let read =
        json!({"operation":"publication","action":{"kind":"read","path":used,"consumer":role}});
    let close = |token: u64| json!({"operation":"publication","action":{"kind":"release-read","token":token}});
    let scope =
        json!({"operation":"publication","action":{"kind":"scope","path":null,"inputs":true}});
    let exchanges = [
        (json!({"operation":"explicit-read-scopes"}), ok.clone()),
        (scope.clone(), json!({"Err":"scope refused"})),
        (scope, json!({"Ok":21})),
        (forward.clone(), json!({"Err":"owner dependencies refused"})),
        (forward.clone(), ok.clone()),
        (read.clone(), json!({"Err":"role refused"})),
        (forward.clone(), ok.clone()),
        (read.clone(), json!({"Ok":22})),
        (close(22), ok.clone()),
        (forward, ok.clone()),
        (read, json!({"Ok":23})),
        (close(23), ok.clone()),
        (
            json!({"operation":"dependencies","path":used,"originals":[inner_process,path]}),
            ok.clone(),
        ),
        (
            json!({"operation":"publication","action":{"kind":"end-scope","token":21}}),
            json!({"Err":"end refused"}),
        ),
    ];
    fs::write(
        root.join("exchanges.json"),
        serde_json::to_vec(&exchanges).unwrap(),
    )
    .unwrap();
    let owner = policy::RetentionInventory::adopted(root).unwrap().unwrap();
    assert_eq!(policy::READ_SCOPE(root).err().unwrap(), "scope refused");
    let scope = policy::READ_SCOPE(root).unwrap().unwrap();
    assert_eq!(
        policy::BIND_REPORT_INPUTS_FOR_CONSUMER(root, &json!({}), Some(role)).unwrap_err(),
        "lifecycle result path"
    );
    assert_eq!(
        bind(&receipt(path)).unwrap_err(),
        "owner dependencies refused"
    );
    assert_eq!(bind(&receipt(path)).unwrap_err(), "role refused");
    // The receipt digest is correct in both cases. Only the destination changes.
    assert_eq!(
        bind(&receipt(".chrono-harness/state/other")).unwrap_err(),
        "pending result names another final report"
    );
    bind(&receipt(path)).unwrap();
    drop(scope);
    drop(owner);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn settlement_releases_only_joined_processes_and_keeps_failed_rebinds() {
    use serde_json::json;
    let Some(home) =
        retention_child("settlement_releases_only_joined_processes_and_keeps_failed_rebinds")
    else {
        return;
    };
    let root = home.as_path();
    let path = ".chrono-harness/state/report";
    let process = ".chrono-harness/state/process";
    let inventory = ".chrono-harness/state/inventory";
    let receipt = ".chrono-harness/state/receipt";
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    fs::write(root.join(".chrono-harness/retention.json"), b"{}").unwrap();
    let ok = json!({"Ok":null});
    let result = ".chrono-harness/state/result";
    let bytes = serde_json::to_vec(&json!({
        "schema":"chrono-main-cache-release/v1","report_path":path
    }))
    .unwrap();
    fs::write(root.join(result), &bytes).unwrap();
    let settle = |joined: bool, op: &str, status: &str| {
        policy::SETTLE_REPORT(
            root,
            &json!({
                "report_path":path,"operation":op,"status":status,
                "complete_inventory":{"path":inventory,"receipt":{"path":receipt}},
                "managed_process_original":{"path":process,"joined":joined}
            }),
        )
    };
    let forward = json!({"operation":"dependencies","path":path,"originals":[inventory,process]});
    let release = |p: &str| {
        json!({"operation":"inventory","fact":{
            "action":"references","role":format!("recovery:{p}"),"paths":[]
        }})
    };
    let diagnostic =
        json!({"operation":"publication","action":{"kind":"retain-diagnostic","path":path}});
    let with_result =
        json!({"operation":"dependencies","path":path,"originals":[inventory,process,result]});
    let read_result =
        json!({"operation":"publication","action":{"kind":"read","path":result,"consumer":null}});
    let reverse = json!({"operation":"dependencies","path":result,"originals":[path]});
    let exchanges = [
        (json!({"operation":"explicit-read-scopes"}), ok.clone()),
        (release(process), ok.clone()),
        (forward.clone(), json!({"Err":"dependencies refused"})),
        (forward.clone(), ok.clone()),
        (release(receipt), json!({"Err":"inventory held"})),
        (forward.clone(), ok.clone()),
        (release(receipt), ok.clone()),
        (release(process), json!({"Err":"process held"})),
        (
            json!({"operation":"dependencies","path":path,"originals":["outside"]}),
            ok.clone(),
        ),
        (with_result.clone(), ok.clone()),
        (release(receipt), ok.clone()),
        (read_result.clone(), ok.clone()),
        (reverse.clone(), json!({"Err":"reverse held"})),
        (with_result, ok.clone()),
        (release(receipt), ok.clone()),
        (read_result, ok.clone()),
        (reverse, ok.clone()),
        (release(process), ok.clone()),
        (diagnostic.clone(), json!({"Err":"diagnostic held"})),
        (forward.clone(), ok.clone()),
        (release(receipt), ok.clone()),
        (release(process), ok.clone()),
        (diagnostic.clone(), ok.clone()),
        (forward.clone(), ok.clone()),
        (release(receipt), ok.clone()),
        (diagnostic, ok.clone()),
        (release(path), ok.clone()),
        (forward, ok.clone()),
        (release(receipt), ok.clone()),
        (release(process), ok.clone()),
        (release(path), ok),
    ];
    fs::write(
        root.join("exchanges.json"),
        serde_json::to_vec(&exchanges).unwrap(),
    )
    .unwrap();
    let owner = policy::RetentionInventory::adopted(root).unwrap().unwrap();
    // Interrupted-use recovery releases the original from the intent itself.
    policy::RELEASE_MANAGED_PROCESS_ORIGINAL(
        root,
        &json!({"managed_process_original":{"path":process}}),
    )
    .unwrap();
    assert_eq!(
        settle(true, "rebind", "failed").unwrap_err(),
        "dependencies refused"
    );
    assert_eq!(
        settle(true, "rebind", "failed").unwrap_err(),
        "inventory held"
    );
    assert_eq!(
        settle(true, "rebind", "failed").unwrap_err(),
        "process held"
    );
    assert_eq!(
        policy::SETTLE_REPORT(
            root,
            &json!({
                "report_path":path, "managed_process_original":{"path":"outside","joined":true}
            })
        )
        .unwrap_err(),
        "maintenance inputs must be under .chrono-harness/state"
    );
    let settle_result = |operation: &str| {
        policy::SETTLE_REPORT(
            root,
            &json!({
                "report_path":path,"operation":operation,"status":"failed",
                "complete_inventory":{"path":inventory,"receipt":{"path":receipt}},
                "main_cache_release":{"path":result,"sha256":hex::encode(Sha256::digest(&bytes))},
                "managed_process_original":{"path":process,"joined":true}
            }),
        )
    };
    assert_eq!(settle_result("rebind").unwrap_err(), "reverse held");
    assert_eq!(settle_result("use").unwrap_err(), "diagnostic held");
    settle(true, "rebind", "failed").unwrap();
    settle(false, "use", "failed").unwrap();
    settle(true, "rebind", "rebound").unwrap();
    drop(owner);
}
