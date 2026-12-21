#[cfg(verus_keep_ghost)]
use super::policy as input_policy;
#[cfg(not(verus_keep_ghost))]
use chrono_worktree::verified_lifecycle as input_policy;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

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
fn a_recent_member_or_nested_checkout_blocks_only_its_own_directory() {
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
}

verus! {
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
    expect(full_check_origin(origin_schema, true, Some("integration")));
    expect(full_check_origin(origin_schema, true, Some("delivery")));
    expect(!full_check_origin(origin_schema, true, Some("feature")));
    expect(!full_check_origin(origin_schema, false, Some("delivery")));
    expect(!full_check_origin(None, true, Some("delivery")));
    expect(full_check_birth(Some("created"), true, true, true));
    expect(full_check_birth(Some("reconstructed"), true, true, true));
    expect(!full_check_birth(None, true, true, true));
    expect(!full_check_birth(Some("created"), false, true, true));
    expect(!full_check_birth(Some("created"), true, false, true));
    expect(!full_check_birth(Some("created"), true, true, false));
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
}
