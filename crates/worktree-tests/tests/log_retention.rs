use chrono_worktree::log_retention::expire;
use std::{collections::BTreeMap, path::Path};

#[test]
fn log_owner_keeps_absence_partial_results_and_original_failures_distinct() {
    let env = BTreeMap::from([("PATH".into(), "/bin".into())]);
    for (code, bytes, err, expected) in [
        (0, "null", "", Ok(None)),
        (
            0,
            r#"{"removed":3,"legacy":0,"busy":false,"errors":[]}"#,
            "",
            Ok(Some((3, 0, false, vec![]))),
        ),
        (
            1,
            r#"{"removed":1,"legacy":2,"busy":true,"errors":["denied","other"]}"#,
            "",
            Ok(Some((1, 2, true, vec!["denied", "other"]))),
        ),
        (1, "null", "", Err("contradicts")),
        (
            0,
            r#"{"removed":3,"legacy":0,"busy":false,"errors":["denied"]}"#,
            "",
            Err("contradicts"),
        ),
        (
            1,
            r#"{"removed":3,"legacy":0,"busy":false,"errors":[]}"#,
            "",
            Err("contradicts"),
        ),
        (1, "invalid json", "owner error", Err("owner error")),
        (2, "", "unreadable\n", Err("unreadable")),
        (0, "null", "unexpected", Err("unexpected")),
    ] {
        let result = expire(
            Path::new("/repo with spaces"),
            "/tools/chrono-diagnostics",
            7,
            8192,
            &env,
            |spec| {
                assert_eq!(spec.program, "/tools/chrono-diagnostics");
                assert_eq!(spec.args, ["expire-logs-v1", "/repo with spaces"]);
                assert_eq!(spec.env, env);
                assert_eq!((spec.timeout_seconds, spec.output_limit_bytes), (7, 8192));
                Ok((code, bytes.as_bytes().to_vec(), err.as_bytes().to_vec()))
            },
        );
        match expected {
            Ok(expected) => {
                let report = result.unwrap();
                let observed = report.as_ref().map(|r| {
                    (
                        r.removed,
                        r.legacy,
                        r.busy,
                        r.errors.iter().map(String::as_str).collect::<Vec<_>>(),
                    )
                });
                assert_eq!(observed, expected);
            }
            Err(message) => assert!(result.unwrap_err().contains(message)),
        }
    }
}

mod worker {
    use chrono_worktree::verified_lifecycle::{
        copy_hashed, digest,
        enroll::worker_log::{self, rotate},
    };
    use serde_json::Value;
    use std::{
        fs::{self, File, OpenOptions},
        io::{self, Write},
        os::unix::fs::{MetadataExt, symlink},
        path::{Path, PathBuf},
        time::Instant,
    };

    const LIMIT: u64 = 16 * 1024 * 1024;
    const SERVICE: &str = "gui/500/example";

    fn fixture() -> (tempfile::TempDir, PathBuf) {
        let root = tempfile::tempdir().unwrap();
        let state = root.path().join("timer");
        fs::create_dir(&state).unwrap();
        (root, state)
    }

    fn output(path: &Path) -> File {
        OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .unwrap()
    }

    fn record(path: &Path) -> Value {
        serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
    }

    fn generation(state: &Path) -> PathBuf {
        let claim = record(&state.join("worker.log.pending/claim.json"));
        state.join(format!("worker.log.{}", digest(&claim).unwrap()))
    }

    #[test]
    fn only_current_bound_launchd_workers_rotate_and_failures_cannot_authorize_unlink() {
        for (manager, pin, bound) in [
            ("systemd", true, true),
            ("launchd", false, true),
            ("launchd", true, false),
        ] {
            worker_log::scheduled(manager, pin, bound, || panic!("unauthorized")).unwrap();
        }
        let saved = worker_log::scheduled("launchd", true, true, || Err("busy".into()));
        assert_eq!(saved.unwrap_err(), "busy");
        for (packed, expected) in [(LIMIT - 1, true), (LIMIT, false), (LIMIT + 1, false)] {
            assert_eq!(worker_log::savings(packed, LIMIT), expected);
        }
        for (verified, current, expected) in [
            (Err("short read"), Ok(()), "short read"),
            (Ok(()), Err("changed"), "changed"),
            (Ok(()), Ok(()), "unlink refused"),
        ] {
            let result = worker_log::reclaim(
                || verified.map_err(str::to_string),
                || {
                    assert!(verified.is_ok());
                    current.map_err(str::to_string)
                },
                || {
                    assert!(current.is_ok());
                    Err("unlink refused".into())
                },
            );
            assert_eq!(result.unwrap_err(), expected);
        }
        assert!(worker_log::progress(true, true, 3, 2).is_err());
        assert!(worker_log::progress(false, false, 0, 0).is_err());
        assert_eq!(worker_log::progress(false, false, 3, 0), Ok(None));
        let mut calls = 0;
        let failure = copy_hashed(&b"warning\n"[..], ShortWrite(&mut calls)).unwrap_err();
        assert!(failure.contains("disk full"));
        assert_eq!(calls, 2);
    }

    struct ShortWrite<'a>(&'a mut usize);
    impl Write for ShortWrite<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            *self.0 += 1;
            if *self.0 == 1 {
                Ok(bytes.len().min(2))
            } else {
                Err(io::Error::other("disk full"))
            }
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn last_writer_precedes_lossless_publication_and_recovery_at_both_publish_boundaries() {
        let (root, state) = fixture();
        let live = state.join("worker.log");
        let pending = state.join("worker.log.pending");
        let raw = pending.join("raw");
        let previous = state.join("worker.log.old.zst");
        fs::write(&previous, b"prior archive").unwrap();
        let mut out = output(&live);
        let mut err = output(&live);
        out.set_len(LIMIT - 1).unwrap();
        let inode = out.metadata().unwrap().ino();
        rotate(root.path(), &state, SERVICE, &out, &err).unwrap();
        assert!(!pending.exists());
        assert!(!root.path().join(".chrono-harness").exists());
        out.write_all(b"\n").unwrap();
        // The worker owns dup handles. The launcher's descriptions stay open.
        let began = Instant::now();
        rotate(
            root.path(),
            &state,
            SERVICE,
            &out.try_clone().unwrap(),
            &err.try_clone().unwrap(),
        )
        .unwrap();
        assert!(!live.exists());
        assert_eq!(fs::metadata(&raw).unwrap().ino(), inode);
        out.write_all(b"{\"status\":\"failed\"}\n").unwrap();
        err.write_all(b"W_WORKTREE_ATTENTION\n\0\xffENOSPC\n")
            .unwrap();
        let next = output(&live);
        let last = err.try_clone().unwrap();
        drop((out, err));
        let wake = || {
            rotate(
                root.path(),
                &state,
                SERVICE,
                &next,
                &next.try_clone().unwrap(),
            )
        };
        assert!(wake().unwrap_err().contains("pending worker log"));
        assert!(!pending.join("archive").exists());
        drop(last);
        let original = copy_hashed(File::open(&raw).unwrap(), io::sink()).unwrap();
        let dest = generation(&state);
        fs::create_dir(&dest).unwrap();
        assert!(wake().unwrap_err().contains("occupied"));
        fs::remove_dir(&dest).unwrap();
        let retained = state.join("observed");
        fs::rename(&raw, &retained).unwrap();
        output(&raw).set_len(original.1).unwrap();
        assert!(wake().unwrap_err().contains("prefix changed"));
        fs::remove_file(&raw).unwrap();
        fs::rename(&retained, &raw).unwrap();
        assert!(rotate(root.path(), &state, "other", &next, &next).is_err());
        assert!(raw.is_file());
        let seal = Instant::now();
        wake().unwrap();
        let elapsed = seal.elapsed();
        assert!(!pending.exists());
        assert!(!dest.join("raw").exists());
        let receipt = record(&dest.join("archive/receipt.json"));
        let packed = dest.join("archive/worker.log.deflate");
        assert_eq!(fs::metadata(&dest).unwrap().mode() & 0o077, 0);
        assert_eq!(fs::metadata(&packed).unwrap().mode() & 0o077, 0);
        let stored = copy_hashed(File::open(&packed).unwrap(), io::sink()).unwrap();
        assert_eq!(receipt["original"], serde_json::json!(original));
        assert_eq!(receipt["deflate"], serde_json::json!(stored));
        assert!(stored.1 < original.1);
        eprintln!(
            "launchd bytes {} stored {} seal {:?} through rotation and fault cases {:?}",
            original.1,
            stored.1,
            elapsed,
            began.elapsed()
        );
        // A crash after reclaiming the redundant original still leaves a fully
        // verified archive in the slot. Neither corruption nor replacement can
        // free the slot or take ownership of the new live file.
        fs::rename(&dest, &pending).unwrap();
        let archive = pending.join("archive/worker.log.deflate");
        let good = fs::read(&archive).unwrap();
        fs::write(&archive, &good[..good.len() - 1]).unwrap();
        assert!(wake().unwrap_err().contains("archive changed"));
        assert!(pending.exists());
        fs::write(&archive, &good).unwrap();
        wake().unwrap();
        assert!(dest.exists());
        assert_eq!(fs::read(&packed).unwrap(), good);
        assert_eq!(fs::read(&previous).unwrap(), b"prior archive");
        assert_eq!(fs::metadata(&live).unwrap().len(), 0);
        // Model an interruption between publication and reclaim. Reuse the
        // first generation's known good compressed bytes against an identical
        // second prefix, but change just the final byte written after detach.
        next.set_len(LIMIT - 1).unwrap();
        let mut tail = output(&live);
        tail.write_all(b"\n").unwrap();
        wake().unwrap();
        tail.write_all(b"{\"status\":\"failed\"}\nW_WORKTREE_ATTENTION\n\0\xffENOSPC!")
            .unwrap();
        drop((tail, next));
        let second = generation(&state);
        let second_claim = record(&pending.join("claim.json"));
        let mut published = receipt;
        published["claim_sha256"] = serde_json::json!(digest(&second_claim).unwrap());
        fs::create_dir(pending.join("archive")).unwrap();
        fs::write(&archive, &good).unwrap();
        fs::write(
            pending.join("archive/receipt.json"),
            serde_json::to_vec(&published).unwrap(),
        )
        .unwrap();
        let third = output(&live);
        let resume = || rotate(root.path(), &state, SERVICE, &third, &third);
        assert!(resume().unwrap_err().contains("decoded bytes differ"));
        assert_eq!(fs::metadata(&raw).unwrap().len(), original.1);
        let mut repair = output(&raw);
        repair.set_len(original.1 - 1).unwrap();
        repair.write_all(b"\n").unwrap();
        drop(repair);
        resume().unwrap();
        assert!(!pending.exists());
        assert!(second.join("archive/receipt.json").is_file());
        assert!(!second.join("raw").exists());
        assert_eq!(fs::read(&packed).unwrap(), good);
        assert_eq!(
            fs::read_dir(root.path().join(".chrono-harness/state/input-workspaces"))
                .unwrap()
                .count(),
            0
        );
    }

    #[test]
    fn resume_after_claim_and_refuse_state_or_output_replacements() {
        let (root, state) = fixture();
        let live = state.join("worker.log");
        let pending = state.join("worker.log.pending");
        let raw = pending.join("raw");
        let out = output(&live);
        let other = output(&state.join("other"));
        out.set_len(LIMIT + 1).unwrap();
        let wake = || rotate(root.path(), &state, SERVICE, &out, &out);
        assert!(rotate(root.path(), &state, SERVICE, &out, &other).is_err());
        fs::hard_link(&live, state.join("alias")).unwrap();
        assert!(wake().is_err());
        fs::remove_file(state.join("alias")).unwrap();
        symlink(state.join("missing"), &pending).unwrap();
        assert!(wake().is_err());
        assert!(pending.is_symlink());
        fs::remove_file(&pending).unwrap();
        let held = File::open(&state).unwrap();
        held.try_lock().unwrap();
        assert!(wake().unwrap_err().contains("directory busy"));
        drop(held);
        wake().unwrap();
        fs::rename(&raw, &live).unwrap();
        let mut continued = output(&live);
        continued.write_all(b"still writing").unwrap();
        fs::write(pending.join("unowned"), b"leave").unwrap();
        assert!(wake().is_err());
        assert!(live.exists());
        fs::remove_file(pending.join("unowned")).unwrap();
        wake().unwrap();
        assert_eq!(fs::metadata(&raw).unwrap().len(), LIMIT + 1 + 13);
        drop((continued, out));
        let next = output(&live);
        let retry = || rotate(root.path(), &state, SERVICE, &next, &next);
        let archive = pending.join("archive");
        fs::create_dir(&archive).unwrap();
        fs::write(archive.join("receipt.json"), b"{}").unwrap();
        fs::write(archive.join("worker.log.deflate"), b"partial").unwrap();
        assert!(retry().is_err());
        assert_eq!(
            fs::read(archive.join("worker.log.deflate")).unwrap(),
            b"partial"
        );
        assert_eq!(fs::metadata(&raw).unwrap().len(), LIMIT + 1 + 13);
        fs::rename(&archive, state.join("preserved")).unwrap();
        let dest = generation(&state);
        retry().unwrap();
        assert!(dest.join("archive/receipt.json").exists());
        assert!(live.is_file());
    }
}
