#[path = "../../../worktree/src/pool_claim.rs"]
mod pool_claim;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
verus! {
fn physical_attachment_boundaries() {
    use pool_claim::{attachment_phase, Attachment};
    let foreign_source = attachment_phase(false, true, false);
    let foreign_target = attachment_phase(false, false, true);
    let ambiguous = attachment_phase(true, true, true);
    let detached = attachment_phase(true, false, false);
    let original = attachment_phase(true, true, false);
    let switched = attachment_phase(true, false, true);
    assert(foreign_source.is_none() && foreign_target.is_none() && ambiguous.is_none() && detached.is_none());
    assert(original == Some(Attachment::Source) && switched == Some(Attachment::Target));
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::pool_claim;
    use pool_claim::{Attachment, Claim, Reservation, create, read};
    use serde_json::json;
    use std::fs;
    use std::os::unix::fs::symlink;
    use std::path::{Path, PathBuf};
    const SOURCE: &str = "refs/heads/lane/governance/previous";
    const TARGET: &str = "refs/heads/lane/governance/selected";
    const OID: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const OLD: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    struct Fixture {
        _dir: tempfile::TempDir,
        top: PathBuf,
        admin: PathBuf,
        marker: PathBuf,
        claim: Claim,
    }
    impl Fixture {
        fn new() -> Self {
            let temp = tempfile::tempdir().unwrap();
            let top = temp.path().join("contributor's pool checkout");
            let admin = temp.path().join("admin");
            for path in [&top, &admin] {
                fs::create_dir(path).unwrap();
            }
            let marker = temp.path().join("allocated.fresh");
            let claim = Claim::capture(
                TARGET,
                OID,
                &top,
                &admin,
                SOURCE,
                OLD,
                "stale",
                &[json!({"path":top,"reason":"retained"})],
            )
            .unwrap();
            Self {
                _dir: temp,
                top,
                admin,
                marker,
                claim,
            }
        }
    }
    #[test]
    fn atomic_creation_and_retry_after_source_or_target_phase() {
        let f = Fixture::new();
        assert_eq!(read(&f.marker, TARGET, OID).unwrap(), None);
        std::thread::scope(|scope| {
            let mut writers = Vec::new();
            for _ in 0..8 {
                writers.push(scope.spawn(|| create(&f.marker, &f.claim)));
            }
            assert_eq!(
                writers
                    .into_iter()
                    .map(|j| j.join().unwrap())
                    .filter(Result::is_ok)
                    .count(),
                1
            );
        });
        assert_eq!(
            read(&f.marker, TARGET, OID).unwrap(),
            Some(Reservation::Claimed(f.claim.clone()))
        );
        assert_eq!(
            f.claim.attachment(&f.top, &f.admin, SOURCE, OLD).unwrap(),
            Attachment::Source
        );
        assert_eq!(
            f.claim.attachment(&f.top, &f.admin, TARGET, OID).unwrap(),
            Attachment::Target
        );
        assert!(f.claim.attachment(&f.top, &f.admin, SOURCE, OID).is_err());
        assert!(f.claim.attachment(&f.top, &f.admin, TARGET, OLD).is_err());
        assert!(read(&f.marker, TARGET, OLD).is_err());
        assert!(read(&f.marker, SOURCE, OID).is_err());
    }
    #[test]
    fn both_historical_refusal_shapes_round_trip_and_reject_malformed_rows() {
        let f = Fixture::new();
        let expected = vec![
            json!({"path": f.top, "reason": "stale"}),
            json!({"path": f.top, "branch": SOURCE, "reason": "head_recent"}),
            json!({"path": f.top, "branch": "HEAD", "reason": "detached_head"}),
        ];
        let claim = Claim::capture(
            TARGET, OID, &f.top, &f.admin, SOURCE, OLD, "stale", &expected,
        )
        .unwrap();
        create(&f.marker, &claim).unwrap();
        let Some(Reservation::Claimed(saved)) = read(&f.marker, TARGET, OID).unwrap() else {
            panic!("missing pool claim");
        };
        assert_eq!(saved.refusals, expected);
        for invalid in [
            json!({"path": f.top, "branch": null, "reason": "dirty"}),
            json!({"path": f.top, "branch": "main", "reason": "dirty"}),
            json!({"path": f.top, "branch": "refs/heads/", "reason": "dirty"}),
            json!({"path": f.top, "branch": "refs/heads/.bad", "reason": "dirty"}),
            json!({"path": f.top, "branch": "HEAD", "reason": "dirty", "extra": true}),
            json!({"path": f.top, "branch": "HEAD"}),
        ] {
            assert!(
                Claim::capture(
                    TARGET,
                    OID,
                    &f.top,
                    &f.admin,
                    SOURCE,
                    OLD,
                    "stale",
                    &[invalid]
                )
                .is_err()
            );
        }
        let serialized = fs::read_to_string(&f.marker).unwrap();
        let duplicate =
            serialized.replace(r#""branch":"HEAD""#, r#""branch":"HEAD","branch":"HEAD""#);
        assert_ne!(serialized, duplicate);
        fs::write(&f.marker, duplicate).unwrap();
        assert!(read(&f.marker, TARGET, OID).is_err());
    }
    #[test]
    fn new_inode_at_the_same_registered_path_is_not_the_original() {
        for replace_admin in [false, true] {
            let f = Fixture::new();
            create(&f.marker, &f.claim).unwrap();
            let replaced = if replace_admin { &f.admin } else { &f.top };
            fs::rename(replaced, replaced.with_extension("kept")).unwrap();
            fs::create_dir(replaced).unwrap();
            assert!(f.claim.attachment(&f.top, &f.admin, TARGET, OID).is_err());
        }
    }
    #[test]
    fn old_exact_two_lines_and_unknown_or_duplicate_fields() {
        let f = Fixture::new();
        fs::write(&f.marker, format!("{TARGET}\n{OID}\n")).unwrap();
        assert_eq!(
            read(&f.marker, TARGET, OID).unwrap(),
            Some(Reservation::Fresh)
        );
        for content in [
            format!("{TARGET}\n{OID}"),
            format!("{TARGET}\n{OID}\nextra\n"),
            format!("{SOURCE}\n{OID}\n"),
        ] {
            fs::write(&f.marker, content).unwrap();
            assert!(read(&f.marker, TARGET, OID).is_err());
        }
        let original = serde_json::to_string(&f.claim).unwrap();
        for content in [
            original.replace("{\"schema\":", "{\"junk\":true,\"schema\":"),
            original.replace(
                "{\"schema\":",
                "{\"schema\":\"chrono-worktree-pool-claim/v1\",\"schema\":",
            ),
            original.replace(
                "\"reason\":\"retained\"",
                "\"reason\":\"retained\",\"reason\":\"other\"",
            ),
            original.replace(
                "chrono-worktree-pool-claim/v1",
                "chrono-worktree-pool-claim/v2",
            ),
            String::from("{\"schema\":\"chrono-worktree-pool-claim/v1\"}"),
        ] {
            fs::write(&f.marker, &content).unwrap();
            assert!(read(&f.marker, TARGET, OID).is_err(), "{content}");
        }
    }
    #[test]
    fn claim_branch_and_object_width_checks_run_before_publication() {
        let f = Fixture::new();
        let capture = |branch: &str, base: &str, old: &str| {
            Claim::capture(branch, base, &f.top, &f.admin, SOURCE, old, "reuse", &[])
        };
        for bad in [
            "main",
            "refs/heads/",
            "refs/heads/.hidden",
            "refs/heads/a.lock/x",
            "refs/heads/a..b",
            "refs/heads/a.",
            "refs/heads/a@{b",
            "refs/heads/a//b",
            "refs/heads/a/",
            "refs/heads/a b",
            "refs/heads/a?b",
            "refs/heads/a\\b",
            "refs/heads/a\u{7f}",
            SOURCE,
        ] {
            assert!(capture(bad, OID, OLD).is_err(), "{bad:?}");
        }
        let wide = "f".repeat(64);
        assert!(capture(TARGET, &wide, &wide).is_ok());
        assert!(capture(TARGET, &wide, OLD).is_err());
        assert!(capture(TARGET, &"F".repeat(40), OLD).is_err());
        assert!(capture(TARGET, &"b".repeat(39), OLD).is_err());
        assert!(capture(TARGET, OID, &"g".repeat(40)).is_err());
        assert!(!f.marker.exists());
    }

    #[test]
    fn claim_publication_propagates_the_first_failure_and_only_syncs_after_install() {
        use std::cell::Cell;
        for (stop, expected, last) in [
            ("write", Err("write"), 0),
            ("sync", Err("sync"), 1),
            ("occupied", Err("a pool reservation already exists"), 2),
            ("install", Err("install"), 2),
            ("directory", Err("directory"), 3),
            ("done", Ok(()), 3),
        ] {
            let phase = Cell::new(0);
            let result = pool_claim::publish_claim(
                if stop == "write" {
                    Err("write".into())
                } else {
                    Ok(7)
                },
                |item| {
                    assert_eq!((item, phase.replace(1)), (7, 0));
                    if stop == "sync" {
                        Err("sync".into())
                    } else {
                        Ok(8)
                    }
                },
                |item| {
                    assert_eq!((item, phase.replace(2)), (8, 1));
                    match stop {
                        "occupied" => Err((true, "exists".into())),
                        "install" => Err((false, "install".into())),
                        _ => Ok(()),
                    }
                },
                || {
                    assert_eq!(phase.replace(3), 2);
                    if stop == "directory" {
                        Err("directory".into())
                    } else {
                        Ok(())
                    }
                },
            );
            assert_eq!(
                (result, phase.get()),
                (expected.map_err(str::to_owned), last)
            );
        }
        assert_eq!(
            pool_claim::open_marker::<u8>(Err((false, "read".into()))),
            Err("read".into())
        );
        assert_eq!(
            pool_claim::read_regular(false, || panic!("non-regular")),
            Err("invalid pool reservation file".into())
        );
        assert_eq!(
            pool_claim::source_claim(Err("bad".into()), || panic!("invalid")),
            Err("bad".into())
        );
    }

    #[test]
    fn occupied_or_symbolic_marker_is_preserved() {
        let f = Fixture::new();
        fs::write(&f.marker, b"first writer").unwrap();
        assert!(create(&f.marker, &f.claim).is_err());
        assert_eq!(fs::read(&f.marker).unwrap(), b"first writer");
        let target = f.marker.with_extension("saved");
        fs::rename(&f.marker, &target).unwrap();
        symlink(&target, &f.marker).unwrap();
        assert!(read(&f.marker, TARGET, OID).is_err());
        let extra = f.marker.with_extension("linked-dir");
        symlink(&f.top, &extra).unwrap();
        assert!(f.claim.attachment(&extra, &f.admin, SOURCE, OLD).is_err());
        assert!(
            f.claim
                .attachment(Path::new("/"), &f.admin, SOURCE, OLD)
                .is_err()
        );
    }
}
