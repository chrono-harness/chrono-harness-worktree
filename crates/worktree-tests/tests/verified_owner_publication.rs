//! 发布判断的独立边界；证明读取生产源码，Cargo 使用同一生产实现。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../worktree/src/verified_owner_publication.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_worktree::verified_lifecycle as disposal;
#[cfg(not(verus_keep_ghost))]
use chrono_worktree::verified_owner_publication as policy;
#[cfg(verus_keep_ghost)]
use policy::artifact_disposal as disposal;
use policy::{Binding, Intent, Stage, Staged};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[path = "../examples/release_observation.rs"]
mod release_observation;

#[cfg(verus_keep_ghost)]
#[path = "adopted_owner.rs"]
mod adopted_owner_boundaries;

#[path = "../../../.chrono-harness/ci/host_adapters.rs"]
mod host_adapters;

verus! {

/// The deployed check is an input of this proof and its native consumer.
pub fn native_check_script() -> &'static str {
    include_str!("../../../check.sh")
}

pub fn deployed_release_workflow() -> &'static str {
    include_str!("../../../.github/workflows/release.yml")
}

pub fn native_check_recipe() -> &'static str {
    include_str!("../../../.chrono-harness/ci/native-check.json")
}

fn expect_protected(value: bool)
    requires value,
{
    if !value { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn paged_registration_preserves_references_and_resumes_exact_writes() {
    broadcast use vstd::array::group_array_axioms;
    expect_protected(policy::page_bucket(&[48u8]));
    expect_protected(policy::page_bucket(&[57u8]));
    expect_protected(policy::page_bucket(&[97u8]));
    expect_protected(policy::page_bucket(&[102u8]));
    expect_protected(!policy::page_bucket(&[65u8]));
    expect_protected(!policy::page_bucket(&[103u8]));
    expect_protected(!policy::page_bucket(&[]));
    expect_protected(!policy::page_bucket(&[97u8, 97]));
    expect_protected(policy::accepts_page_record(&[97u8], &[97u8, 98], &[97u8, 98], false, true, false));
    expect_protected(policy::accepts_page_record(&[97u8], &[97u8, 98], &[97u8, 98], false, false, true));
    expect_protected(!policy::accepts_page_record(&[97u8], &[97u8, 98], &[97u8, 98], false, false, false));
    expect_protected(!policy::accepts_page_record(&[97u8], &[97u8, 98], &[97u8, 98], true, true, true));
    expect_protected(!policy::accepts_page_record(&[98u8], &[97u8, 98], &[97u8, 98], false, true, true));
    expect_protected(!policy::accepts_page_record(&[97u8], &[97u8, 99], &[97u8, 98], false, true, true));
    let original = [49u8, 50];
    let same = [49u8, 50];
    let changed = [49u8, 51];
    expect_protected(policy::prepared_registration_matches(&same, &original));
    expect_protected(!policy::prepared_registration_matches(&changed, &original));
    expect_protected(!policy::prepared_registration_matches(&[49u8], &original));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn page_members_and_owner_are_bound_to_their_store() {
    use policy::PageEntry;
    proof {
        reveal_strlit("file"); reveal_strlit("other"); reveal_strlit("binding.json"); reveal_strlit("owner.json");
        reveal_strlit("old"); reveal_strlit("chrono-retained-producer/v2");
        reveal_strlit("chrono-retained-producer-object/v1"); reveal_strlit("wrong");
        reveal_strlit("p"); reveal_strlit("q"); reveal_strlit("a"); reveal_strlit("b");
        reveal_strlit("flat"); reveal_strlit("sha256-nibble/v1");
        assert("file"@[0] != "binding.json"@[0] && "file"@[0] != "owner.json"@[0]);
        assert("other"@[0] != "binding.json"@[0] && "other"@[1] != "owner.json"@[1]);
        assert("old"@[0] != "chrono-retained-producer/v2"@[0]);
        assert("wrong"@[0] != "chrono-retained-producer-object/v1"@[0]);
        assert("p"@[0] != "q"@[0] && "a"@[0] != "b"@[0]);
        assert("flat"@[0] != "sha256-nibble/v1"@[0]);
    }
    expect_protected(matches!(policy::page_entry(true, false, false, "0"), PageEntry::Bucket));
    expect_protected(matches!(policy::page_entry(false, true, true, "file"), PageEntry::Prepared));
    expect_protected(matches!(policy::page_entry(false, false, true, "file"), PageEntry::Reject));
    expect_protected(matches!(policy::page_entry(false, false, false, "binding.json"), PageEntry::ArchiveBinding));
    expect_protected(matches!(policy::page_entry(false, false, false, "owner.json"), PageEntry::ArchiveBinding));
    expect_protected(matches!(policy::page_entry(false, true, false, "binding.json"), PageEntry::Reject));
    expect_protected(matches!(policy::page_entry(false, false, false, "other"), PageEntry::Reject));
    expect_protected(policy::page_owner_bound("chrono-retained-producer/v2", "p", "p", "sha256-nibble/v1"));
    expect_protected(!policy::page_owner_bound("old", "p", "p", "sha256-nibble/v1"));
    expect_protected(!policy::page_owner_bound("chrono-retained-producer/v2", "p", "q", "sha256-nibble/v1"));
    expect_protected(!policy::page_owner_bound("chrono-retained-producer/v2", "p", "p", "flat"));
    expect_protected(policy::page_record_bound("chrono-retained-producer-object/v1", "a", "a"));
    expect_protected(!policy::page_record_bound("wrong", "a", "a"));
    expect_protected(!policy::page_record_bound("chrono-retained-producer-object/v1", "a", "b"));
    expect_protected(policy::page_metadata(None, Some("id")).is_err());
    expect_protected(policy::page_metadata(Some("path"), None).is_err());
    let none = policy::page_metadata(None, None);
    expect_protected(matches!(none, Ok(None)));
    let pair = policy::page_metadata(Some("path"), Some("id")).unwrap().unwrap();
    expect_protected(pair.0 == "path" && pair.1 == "id");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn page_metadata_uses_the_object_address_and_each_observed_directory() {
    use policy::PageDirectory::{Allocation, Metadata};
    proof {
        reveal_strlit("producer-metadata/"); reveal_strlit("a"); reveal_strlit("b");
        reveal_strlit("producer-metadata/a"); reveal_strlit("other/a");
        assert("producer-metadata/a"@ =~= "producer-metadata/"@ + "a"@);
        assert("a"@[0] != "b"@[0]);
        assert("producer-metadata/a"@[18] != ("producer-metadata/"@ + "b"@)[18]);
    }
    expect_protected(policy::page_metadata_address("producer-metadata/a", "a").is_ok());
    let wrong_digest = policy::page_metadata_address("producer-metadata/a", "b");
    expect_protected(wrong_digest.unwrap_err() == "producer partition original metadata address differs");
    expect_protected(policy::page_metadata_address("other/a", "a").is_err());
    expect_protected(policy::page_directory_binding(Metadata, "a", "a").is_ok());
    expect_protected(policy::page_directory_binding(Allocation, "a", "a").is_ok());
    let other_metadata = policy::page_directory_binding(Metadata, "b", "a");
    expect_protected(other_metadata.unwrap_err() == "producer partition original metadata identity differs");
    let other_allocation = policy::page_directory_binding(Allocation, "b", "a");
    expect_protected(other_allocation.unwrap_err() == "producer partition original allocation identity differs");
    expect_protected(policy::unique_page_attachment(None).is_ok());
    expect_protected(policy::unique_page_attachment(Some("first".to_string())).is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn archive_binding_has_exactly_four_declared_string_members() {
    proof {
        reveal_strlit("chrono-producer-layout-source/v1"); reveal_strlit("other");
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("c");
        assert("chrono-producer-layout-source/v1"@[0] != "other"@[0]);
        assert("a"@[0] != "b"@[0] && "b"@[0] != "c"@[0] && "c"@[0] != "a"@[0]);
    }
    let mut seen = policy::PageArchive {
        members: Some(4), schema: Some("chrono-producer-layout-source/v1"),
        owner_sha256: Some("a"), records_id: Some("b"), directory_id: Some("c"),
    };
    expect_protected(policy::page_archive_matches(&seen, "a", "b", "c"));
    expect_protected(!policy::page_archive_matches(&seen, "b", "b", "c"));
    expect_protected(!policy::page_archive_matches(&seen, "a", "c", "c"));
    expect_protected(!policy::page_archive_matches(&seen, "a", "b", "a"));
    seen.members = Some(5);
    expect_protected(!policy::page_archive_matches(&seen, "a", "b", "c"));
    seen.members = Some(3);
    expect_protected(!policy::page_archive_matches(&seen, "a", "b", "c"));
    seen.members = None;
    expect_protected(!policy::page_archive_matches(&seen, "a", "b", "c"));
    seen.members = Some(4);
    seen.schema = Some("other");
    expect_protected(!policy::page_archive_matches(&seen, "a", "b", "c"));
    seen.schema = None;
    expect_protected(!policy::page_archive_matches(&seen, "a", "b", "c"));
    seen.schema = Some("chrono-producer-layout-source/v1");
    seen.owner_sha256 = None;
    expect_protected(!policy::page_archive_matches(&seen, "a", "b", "c"));
    seen.owner_sha256 = Some("a"); seen.records_id = None;
    expect_protected(!policy::page_archive_matches(&seen, "a", "b", "c"));
    seen.records_id = Some("b"); seen.directory_id = None;
    expect_protected(!policy::page_archive_matches(&seen, "a", "b", "c"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn source_identity_and_prepared_inventory_precede_activation() {
    proof {
        reveal_strlit("0/x"); reveal_strlit("1/x"); reveal_strlit("new"); reveal_strlit("inode");
        assert("0/x"@[0] != "1/x"@[0] && "new"@[0] != "inode"@[0]);
    }
    broadcast use vstd::array::group_array_axioms;
    let bytes = [1u8, 2];
    expect_protected(policy::same_page_member("0/x","0/x","inode","inode",&bytes,&bytes));
    expect_protected(!policy::same_page_member("1/x","0/x","inode","inode",&bytes,&bytes));
    expect_protected(!policy::same_page_member("0/x","0/x","new","inode",&bytes,&bytes));
    expect_protected(!policy::same_page_member("0/x","0/x","inode","inode",&[2u8,1],&bytes));
    let skip = || -> (r: Result<bool, String>)
        requires false, { panic!(); };
    let early = policy::continue_binding(false, skip);
    expect_protected(matches!(early, Ok(false)));
    let failing = || -> (r: Result<bool, String>)
        ensures r matches Err(s) && s@ == "lost"@, { Err("lost".to_string()) };
    let failed = policy::continue_binding(true, failing);
    expect_protected(failed.unwrap_err().as_str() == "lost");
    let same = |_i: usize| -> (r: bool) ensures r, { true };
    let changed = |i: usize| -> (r: bool) ensures r == (i != 2), { i != 2 };
    expect_protected(policy::source_inventory_matches(true, 7, 7, same));
    expect_protected(!policy::source_inventory_matches(false, 7, 7, same));
    expect_protected(!policy::source_inventory_matches(true, 7, 6, same));
    let matched = policy::source_inventory_matches(true, 7, 7, changed);
    proof { if matched { assert(changed.ensures((2usize,), true)); } }
    expect_protected(!matched);
    expect_protected(policy::prepared_member(None).is_err());
    let empty = Vec::<u8>::new();
    expect_protected(policy::prepared_member(Some(&empty)).is_ok());
    expect_protected(policy::complete_prepared(7, 7).is_ok());
    expect_protected(policy::complete_prepared(6, 7).is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registered_directory_matches_whole_git_components() {
    broadcast use vstd::array::group_array_axioms;
    // "a//" names the same physical directory as "a/".
    let name = policy::disposal_directory(&[97u8, 47, 47]);
    assert(name@ =~= seq![97u8]);
    let exact = policy::contains_source(name, &[97u8]);
    let member = policy::contains_source(name, &[97u8, 47, 98]);
    let similar = policy::contains_source(name, &[97u8, 98]);
    let other = policy::contains_source(name, &[98u8]);
    let shorter = policy::contains_source(&[97u8, 98], &[97u8]);
    let ordinary = policy::disposal_directory(&[97u8, 98]);
    let file = policy::contains_source(ordinary, &[97u8, 98]);
    expect_protected(exact && member && !similar && !other && !shorter && file);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn omitted_generation_still_checks_parents_but_never_requests_removal() {
    use disposal::DisposalAdmission;
    let omitted = Some(None);
    let no_lease = || -> (r: Result<Option<u8>, String>) requires false, { panic!(); };
    let stable = |_guard: &u8| -> (r: Result<(), String>) ensures r == Ok(()), { Ok(()) };
    let valid = || -> (r: Result<(), String>) ensures r == Ok(()), { Ok(()) };
    let invalid = || -> (r: Result<(), String>)
        ensures r matches Err(s) && s@ == "parent"@, { Err("parent".to_string()) };
    let absent = disposal::admit_disposal(false, omitted, no_lease, stable, invalid);
    expect_protected(matches!(absent, Ok(DisposalAdmission::Absent)));
    let unsafe_path = disposal::admit_disposal(true, omitted, no_lease, stable, invalid);
    match unsafe_path {
        Err(e) => expect_protected(e.as_str() == "parent"),
        _ => expect_protected(false),
    }
    let preserved = disposal::admit_disposal(true, omitted, no_lease, stable, valid);
    expect_protected(matches!(preserved, Ok(DisposalAdmission::Unbound)));
    let no_read = || -> (r: Result<String, String>) requires false, { panic!(); };
    let no_remove = || -> (r: Result<(), String>) requires false, { panic!(); };
    let reason = disposal::remove_generation(omitted, no_read, no_remove);
    match reason {
        Ok(Some(s)) => expect_protected(s.as_str() == "artifact absent at handoff or generation changed"),
        _ => expect_protected(false),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn removal_refusal_precedes_generation_and_parent_checks() {
    use disposal::DisposalAdmission;
    let denied = || -> (r: Result<Option<u8>, String>)
        ensures r matches Err(s) && s@ == "busy"@, { Err("busy".to_string()) };
    let stable = |_guard: &u8| -> (r: Result<(), String>) ensures r == Ok(()), { Ok(()) };
    let invalid = || -> (r: Result<(), String>)
        ensures r matches Err(s) && s@ == "parent"@, { Err("parent".to_string()) };
    let bound = disposal::admit_disposal(true, Some(Some("old")), denied, stable, invalid);
    match bound {
        Ok(DisposalAdmission::Preserve(s)) => expect_protected(s.as_str() == "busy"),
        _ => expect_protected(false),
    }
    let ordinary = disposal::admit_disposal(true, None, denied, stable, invalid);
    match ordinary {
        Ok(DisposalAdmission::Preserve(s)) => expect_protected(s.as_str() == "busy"),
        _ => expect_protected(false),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn git_inventory_preserves_source_and_original_errors() {
    let unused = || -> (data: Result<Vec<u8>, u8>)
        requires false,
    { if true { panic!(); } Err(9u8) };
    let failed_index = policy::inventory_contains_source(Err(7u8), unused);
    expect_protected(matches!(failed_index, Err(7u8)));
    let indexed = policy::inventory_contains_source(Ok(vec![0u8]), unused);
    expect_protected(matches!(indexed, Ok(true)));
    let deleted = policy::inventory_contains_source(Ok(vec![]),
        || -> (data: Result<Vec<u8>, u8>) ensures data is Ok && data->Ok_0@.len() == 1,
        { Ok(vec![0xffu8]) });
    expect_protected(matches!(deleted, Ok(true)));
    let clear = policy::inventory_contains_source(Ok(vec![]),
        || -> (data: Result<Vec<u8>, u8>) ensures data is Ok && data->Ok_0@.len() == 0,
        { Ok(vec![]) });
    expect_protected(matches!(clear, Ok(false)));
    let failed_deletion = policy::inventory_contains_source(Ok(vec![]),
        || -> (data: Result<Vec<u8>, u8>) ensures data == Err::<Vec<u8>, u8>(8u8),
        { Err(8u8) });
    expect_protected(matches!(failed_deletion, Err(8u8)));

    let skip = || -> (fact: Result<bool, u8>)
        requires false,
    { if true { panic!(); } Err(9u8) };
    let reject = || -> (diagnostic: u8) ensures diagnostic == 37u8, { 37u8 };
    let missing = disposal::protect_source(Ok(false), skip, reject);
    expect_protected(missing.is_ok());
    let unreadable = disposal::protect_source(Err(11u8), skip, reject);
    expect_protected(matches!(unreadable, Err(11u8)));
    let protected = disposal::protect_source(Ok(true),
        || -> (fact: Result<bool, u8>) ensures fact == Ok::<bool, u8>(true), { Ok(true) }, reject);
    expect_protected(matches!(protected, Err(37u8)));
    let clear = disposal::protect_source(Ok(true),
        || -> (fact: Result<bool, u8>) ensures fact == Ok::<bool, u8>(false), { Ok(false) }, reject);
    expect_protected(clear.is_ok());
    let failure = disposal::protect_source(Ok(true),
        || -> (fact: Result<bool, u8>) ensures fact == Err::<bool, u8>(12u8), { Err(12u8) }, reject);
    expect_protected(matches!(failure, Err(12u8)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_accepts_the_expected_observations_only() {
    let accepted = release_observation::accepts(true, true);
    assert(accepted);
    let refused_1 = release_observation::accepts(false, true);
    assert(!refused_1);
    let refused_2 = release_observation::accepts(true, false);
    assert(!refused_2);
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn policy_namespace_binds_protocol_and_physical_address() {
    broadcast use vstd::array::group_array_axioms;
    proof { reveal_strlit("v2"); reveal_strlit("v1"); reveal_strlit("state");
        reveal_strlit("other"); assert("v2"@[1] != "v1"@[1]);
        assert("state"@[0] != "other"@[0]); }
    let expected = policy::PolicyNamespace { schema: "v2".to_string(),
        coordinator: vec![47u8, 97], state_directory: "state".to_string() };
    let independent = policy::PolicyNamespace { schema: "v2".to_string(),
        coordinator: vec![47u8, 97], state_directory: "state".to_string() };
    let protocol = policy::PolicyNamespace { schema: "v1".to_string(),
        coordinator: vec![47u8, 97], state_directory: "state".to_string() };
    let coordinator = policy::PolicyNamespace { schema: "v2".to_string(),
        coordinator: vec![47u8, 98], state_directory: "state".to_string() };
    let directory = policy::PolicyNamespace { schema: "v2".to_string(),
        coordinator: vec![47u8, 97], state_directory: "other".to_string() };
    let same = policy::policy_namespace_matches(&expected, &independent);
    let old_protocol = policy::policy_namespace_matches(&expected, &protocol);
    let moved_owner = policy::policy_namespace_matches(&expected, &coordinator);
    let moved_state = policy::policy_namespace_matches(&expected, &directory);
    assert(same && !old_protocol && !moved_owner && !moved_state);
    if !same || old_protocol || moved_owner || moved_state { panic!(); }
    let active = policy::coordinator_history(true, &expected, &independent);
    let data = policy::coordinator_history(false, &expected, &independent);
    let wrong = policy::coordinator_history(false, &expected, &coordinator);
    let relocated = policy::coordinator_history(false, &expected, &directory);
    assert(active == Some(false) && data == Some(true) && wrong.is_none() && relocated.is_none());
    if active != Some(false) || data != Some(true) || wrong.is_some() || relocated.is_some() {
        panic!();
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn stage_report_value_drift_and_incomplete_processes_are_rejected() {
    broadcast use vstd::array::group_array_axioms;
    let same = policy::StageRequirement::Equal {
        actual: vec![0u8, 255], expected: vec![0u8, 255],
    };
    let changed = policy::StageRequirement::Equal {
        actual: vec![0u8, 254], expected: vec![0u8, 255],
    };
    let accepted = policy::valid_stage_requirement(&same);
    let rejected = policy::valid_stage_requirement(&changed);
    assert(accepted && !rejected);
    let complete = policy::valid_stage_requirement(
        &policy::StageRequirement::Process { exit: Some(0), pid: Some(1) });
    let failed = policy::valid_stage_requirement(
        &policy::StageRequirement::Process { exit: Some(1), pid: Some(1) });
    let absent_exit = policy::valid_stage_requirement(
        &policy::StageRequirement::Process { exit: None, pid: Some(1) });
    let absent_pid = policy::valid_stage_requirement(
        &policy::StageRequirement::Process { exit: Some(0), pid: None });
    let zero_pid = policy::valid_stage_requirement(
        &policy::StageRequirement::Process { exit: Some(0), pid: Some(0) });
    assert(complete && !failed && !absent_exit && !absent_pid && !zero_pid);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn stage_report_names_reject_missing_or_reused_originals() {
    broadcast use vstd::string::group_string_axioms;
    broadcast use vstd::array::group_array_axioms;
    let names = vec!["stdout".to_string(), "stderr".to_string()];
    proof {
        reveal_strlit(""); reveal_strlit("stdout"); reveal_strlit("stderr");
        assert("stdout"@[3] != "stderr"@[3]);
        assert(names[0]@ == "stdout"@);
        assert(names[1]@ == "stderr"@);
        assert("stdout"@.len() == 6 && "stderr"@.len() == 6 && ""@.len() == 0);
        assert(names[0]@.len() == 6 && names[1]@.len() == 6);
        assert forall|i: int| 0 <= i < names.len() implies names[i]@ != ""@ by {
            assert(i == 0 || i == 1);
            if i == 0 { assert(names[i]@ == names[0]@); }
            else { assert(names[i]@ == names[1]@); }
            assert(names[i]@.len() == 6);
        }
        assert forall|i: int, j: int| 0 <= i < j < names.len()
            implies names[i]@ != names[j]@ by { assert(i == 0 && j == 1); }
    }
    let unique = policy::StageRequirement::Names { names, nonempty: true };
    let duplicate = policy::StageRequirement::Names {
        names: vec!["stdout".to_string(), "stdout".to_string()], nonempty: false,
    };
    let empty = policy::StageRequirement::Names {
        names: vec!["".to_string()], nonempty: true,
    };
    proof { reveal_strlit(""); reveal_strlit("stdout"); reveal_strlit("stderr");
        assert("stdout"@[3] != "stderr"@[3]); }
    let valid = policy::valid_stage_requirement(&unique);
    let reused = policy::valid_stage_requirement(&duplicate);
    let unnamed = policy::valid_stage_requirement(&empty);
    assert(valid);
    assert(!reused);
    assert(!unnamed);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn stage_report_collects_the_first_failed_requirement() {
    let checks = vec![
        policy::StageCheck { requirement: policy::StageRequirement::Process {
            exit: Some(0), pid: Some(1) }, diagnostic: "first".to_string() },
        policy::StageCheck { requirement: policy::StageRequirement::Process {
            exit: Some(0), pid: Some(0) }, diagnostic: "second".to_string() },
        policy::StageCheck { requirement: policy::StageRequirement::Process {
            exit: Some(1), pid: Some(1) }, diagnostic: "third".to_string() },
    ];
    let first = policy::first_stage_failure(&checks);
    assert(first == Some(1usize));
    let empty = policy::first_stage_failure(&Vec::new());
    assert(empty is None);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn stage_report_digest_path_and_relocation_boundaries() {
    broadcast use vstd::array::group_array_axioms;
    let zeros = [48u8; 64];
    let uppercase = [65u8; 64];
    let short = [48u8; 63];
    assert(zeros@.len() == 64 && uppercase@.len() == 64 && short@.len() == 63);
    assert forall|i: int| 0 <= i < zeros@.len() implies zeros@[i] == 48u8 by { }
    assert(uppercase@[0] == 65u8);
    let valid = policy::valid_stage_digest(&zeros);
    let bad_case = policy::valid_stage_digest(&uppercase);
    let bad_length = policy::valid_stage_digest(&short);
    assert(valid);
    assert(!bad_case);
    assert(!bad_length);
    let absolute = policy::valid_stage_requirement(
        &policy::StageRequirement::AbsolutePath { bytes: vec![47u8, 97] });
    let relative = policy::valid_stage_requirement(
        &policy::StageRequirement::AbsolutePath { bytes: vec![97u8] });
    let missing = policy::valid_stage_requirement(
        &policy::StageRequirement::AbsolutePath { bytes: Vec::new() });
    assert(absolute && !relative && !missing);
    let registry = policy::valid_stage_requirement(
        &policy::StageRequirement::BindingPath { registry: true, has_path: false });
    let inline_missing = policy::valid_stage_requirement(
        &policy::StageRequirement::BindingPath { registry: false, has_path: false });
    assert(registry && !inline_missing);
    let fixed = policy::valid_stage_requirement(&policy::StageRequirement::Relocation {
        allowed: false, actual: vec![47u8, 97], declared: Some(vec![47u8, 97]) });
    let drift = policy::valid_stage_requirement(&policy::StageRequirement::Relocation {
        allowed: false, actual: vec![47u8, 98], declared: Some(vec![47u8, 97]) });
    let moved = policy::valid_stage_requirement(&policy::StageRequirement::Relocation {
        allowed: true, actual: vec![47u8, 98], declared: None });
    let undeclared = policy::valid_stage_requirement(&policy::StageRequirement::Relocation {
        allowed: false, actual: vec![47u8, 98], declared: None });
    assert(fixed && !drift && moved && !undeclared);
}

fn binding(identity: &str, hash: &str, size: u64) -> (out: Binding)
    ensures out.identity@ == identity@, out.sha256@ == hash@, out.size == size,
{
    Binding { identity: identity.to_string(), sha256: hash.to_string(), size }
}

fn stage() -> (out: Stage)
    ensures out.selected@ == "target"@, out.staged.path@ == "stage"@,
        out.staged.identity@ == "stage-inode"@, out.staged.sha256@ == "new-hash"@,
        out.staged.size == 2, out.previous.identity@ == "old"@,
        out.previous.sha256@ == "old-hash"@, out.previous.size == 1,
{
    Stage {
        selected: "target".to_string(),
        staged: Staged { path: "stage".to_string(), identity: "stage-inode".to_string(),
            sha256: "new-hash".to_string(), size: 2 },
        previous: binding("old", "old-hash", 1),
    }
}

proof fn distinct_names()
    ensures "old"@ != "new"@, "old-hash"@ != "new-hash"@,
        "target"@ != "other"@, "stage"@ != "other"@,
        "stage-inode"@ != "other"@, "new-hash"@ != "other"@,
        "old"@ != "other"@, "new"@ != "other"@, "old-hash"@ != "other"@,
{
    reveal_strlit("old"); reveal_strlit("new"); reveal_strlit("old-hash");
    reveal_strlit("new-hash"); reveal_strlit("target"); reveal_strlit("stage");
    reveal_strlit("stage-inode"); reveal_strlit("other");
    assert("old"@[0] != "new"@[0]);
    assert("old-hash"@[0] != "new-hash"@[0]);
    assert("target"@.len() != "other"@.len());
    assert("stage"@[0] != "other"@[0]);
    assert("stage-inode"@.len() != "other"@.len());
    assert("new-hash"@.len() != "other"@.len());
    assert("old"@.len() != "other"@.len());
    assert("new"@.len() != "other"@.len());
    assert("old-hash"@.len() != "other"@.len());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_requires_identity_hash_and_size_but_payload_allows_another_inode() {
    proof { distinct_names(); }
    let expected = stage();
    let exact = binding("stage-inode", "new-hash", 2);
    let same = policy::staged_binding_equal(&exact, &expected.staged);
    assert(same);
    let different_inode = binding("other", "new-hash", 2);
    let identity = policy::staged_binding_equal(&different_inode, &expected.staged);
    assert(!identity);
    let payload = policy::staged_bytes_equal(&different_inode, &expected.staged);
    assert(payload);
    let different_hash = binding("stage-inode", "other", 2);
    let hash = policy::staged_binding_equal(&different_hash, &expected.staged);
    let hash_bytes = policy::staged_bytes_equal(&different_hash, &expected.staged);
    assert(!hash && !hash_bytes);
    let different_size = binding("stage-inode", "new-hash", 3);
    let size = policy::staged_binding_equal(&different_size, &expected.staged);
    let size_bytes = policy::staged_bytes_equal(&different_size, &expected.staged);
    assert(!size && !size_bytes);
    let equal = policy::binding_equal(&exact, &exact);
    let changed_identity = policy::binding_equal(&exact, &different_inode);
    let changed_hash = policy::binding_equal(&exact, &different_hash);
    let changed_size = policy::binding_equal(&exact, &different_size);
    assert(equal && !changed_identity && !changed_hash && !changed_size);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn preserving_original_requires_exact_selected_binding_only_when_absent() {
    proof { distinct_names(); }
    let old = binding("old", "old-hash", 1);
    let new = binding("new", "new-hash", 2);
    let create = policy::preserve_original(false, Some(&old), &old);
    assert(create is Create);
    let keep_missing = policy::preserve_original(true, None, &old);
    assert(keep_missing is Keep);
    let keep_new = policy::preserve_original(true, Some(&new), &old);
    assert(keep_new is Keep);
    let missing = policy::preserve_original(false, None, &old);
    assert(missing is Reject);
    let drift = policy::preserve_original(false, Some(&new), &old);
    assert(drift is Reject);
    // Keep 只保留已有原件；调用方随后仍核其完整绑定。
    let retained_drift = policy::binding_equal(&new, &old);
    assert(!retained_drift);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn immutable_original_preserves_all_bytes_including_nul_and_non_utf8() {
    broadcast use vstd::array::group_array_axioms;
    let original = [0u8, 255, 97];
    let same = [0u8, 255, 97];
    let changed = [0u8, 254, 97];
    let extra = [0u8, 255, 97, 0];
    assert(original@.len() == 3);
    assert(extra@.len() == 4);
    let absent = policy::immutable_original(false, &[], &original);
    assert(absent is Create);
    let keep = policy::immutable_original(true, &same, &original);
    assert(keep is Keep);
    let reject = policy::immutable_original(true, &changed, &original);
    assert(reject is Reject);
    let reject_extra = policy::immutable_original(true, &extra, &original);
    assert(reject_extra is Reject);
    let empty = policy::immutable_original(true, &[], &[]);
    assert(empty is Keep);
    let missing_bytes = policy::immutable_original(true, &[], &original);
    assert(missing_bytes is Reject);
}



#[cfg_attr(not(verus_keep_ghost), test)]
fn selected_owner_requires_original_or_exact_published_binding() {
    proof { distinct_names(); }
    let old = binding("old", "old-hash", 1);
    let new = binding("new", "new-hash", 2);
    let alien = binding("other", "new-hash", 2);
    let replace = policy::selected_action(&old, &old, &new);
    assert(replace is Replace);
    let reentry = policy::selected_action(&new, &old, &new);
    assert(reentry is Keep);
    let drift = policy::selected_action(&alien, &old, &new);
    assert(drift is Reject);
    let same_bindings = policy::selected_action(&old, &old, &old);
    assert(same_bindings is Replace);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn complete_stage_binding_rejects_each_independent_field_change() {
    proof { distinct_names(); }
    let expected = stage();
    let exact = stage();
    let accepted = policy::stage_equal(&exact, &expected);
    assert(accepted);
    let mut changed = stage();
    changed.selected = "other".to_string();
    let selected = policy::stage_equal(&changed, &expected);
    assert(!selected);
    let mut changed = stage();
    changed.staged.path = "other".to_string();
    let path = policy::stage_equal(&changed, &expected);
    assert(!path);
    let mut changed = stage();
    changed.staged.identity = "other".to_string();
    let inode = policy::stage_equal(&changed, &expected);
    assert(!inode);
    let mut changed = stage();
    changed.staged.sha256 = "other".to_string();
    let hash = policy::stage_equal(&changed, &expected);
    assert(!hash);
    let mut changed = stage();
    changed.staged.size = 3;
    let size = policy::stage_equal(&changed, &expected);
    assert(!size);
    let mut changed = stage();
    changed.previous.identity = "other".to_string();
    let previous_inode = policy::stage_equal(&changed, &expected);
    assert(!previous_inode);
    let mut changed = stage();
    changed.previous.sha256 = "other".to_string();
    let previous_hash = policy::stage_equal(&changed, &expected);
    assert(!previous_hash);
    let mut changed = stage();
    changed.previous.size = 0;
    let previous_size = policy::stage_equal(&changed, &expected);
    assert(!previous_size);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn intent_requires_current_schema_and_complete_stage() {
    proof {
        distinct_names();
        reveal_strlit("chrono-bootstrap-owner-publication-intent/v1");
        reveal_strlit("other");
        assert("chrono-bootstrap-owner-publication-intent/v1"@.len() != "other"@.len());
    }
    let expected = stage();
    let mut intent = Intent {
        schema: "chrono-bootstrap-owner-publication-intent/v1".to_string(),
        stage: stage(), replacement: binding("new", "new-hash", 2),
    };
    let accepted = policy::valid_intent(&intent, &expected);
    assert(accepted);
    intent.stage.previous.identity = "other".to_string();
    let wrong_stage = policy::valid_intent(&intent, &expected);
    assert(!wrong_stage);
    intent.stage = stage();
    intent.schema = "other".to_string();
    let wrong_schema = policy::valid_intent(&intent, &expected);
    assert(!wrong_schema);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn observation_requires_all_metadata_fields_at_integer_boundaries() {
    proof { distinct_names(); }
    let stable = policy::stable_observation("old", "old", u64::MAX, u64::MAX,
        i64::MIN, i64::MIN, i64::MAX, i64::MAX);
    assert(stable);
    let id = policy::stable_observation("old", "new", 0, 0, 0, 0, 0, 0);
    assert(!id);
    let size = policy::stable_observation("old", "old", 0, u64::MAX, 0, 0, 0, 0);
    assert(!size);
    let seconds = policy::stable_observation("old", "old", 0, 0, i64::MIN, i64::MAX, 0, 0);
    assert(!seconds);
    let nanos = policy::stable_observation("old", "old", 0, 0, 0, 0, i64::MIN, i64::MAX);
    assert(!nanos);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn prefixes_cover_empty_short_exact_wrong_and_retained_locations() {
    let empty_prefix = policy::has_prefix(&[97u8], &[]);
    assert(empty_prefix);
    let short = policy::has_prefix(&[], &[97u8]);
    assert(!short);
    let exact = policy::has_prefix(&[97u8, 98], &[97u8, 98]);
    assert(exact);
    let longer = policy::has_prefix(&[97u8, 98, 99], &[97u8, 98]);
    assert(longer);
    let wrong = policy::has_prefix(&[97u8, 99], &[97u8, 98]);
    assert(!wrong);
    let retained = policy::retained_paths(&[46u8, 99u8, 104u8, 114u8, 111u8, 110u8, 111u8, 45u8, 104u8, 97u8, 114u8, 110u8, 101u8, 115u8, 115u8, 47u8, 98u8, 105u8, 110u8, 47u8, 111u8, 119u8, 110u8, 101u8, 114u8, 45u8, 115u8, 116u8, 97u8, 103u8, 101u8, 115u8, 47u8, 97u8, 47u8, 111u8, 119u8, 110u8, 101u8, 114u8],
        &[46u8, 99u8, 104u8, 114u8, 111u8, 110u8, 111u8, 45u8, 104u8, 97u8, 114u8, 110u8, 101u8, 115u8, 115u8, 47u8, 98u8, 105u8, 110u8, 47u8, 99u8, 104u8, 114u8, 111u8, 110u8, 111u8, 45u8, 119u8, 111u8, 114u8, 107u8, 116u8, 114u8, 101u8, 101u8]);
    assert(retained);
    let ephemeral = policy::retained_paths(&[46u8, 99u8, 104u8, 114u8, 111u8, 110u8, 111u8, 45u8, 104u8, 97u8, 114u8, 110u8, 101u8, 115u8, 115u8, 47u8, 99u8, 97u8, 99u8, 104u8, 101u8, 47u8, 111u8, 119u8, 110u8, 101u8, 114u8],
        &[46u8, 99u8, 104u8, 114u8, 111u8, 110u8, 111u8, 45u8, 104u8, 97u8, 114u8, 110u8, 101u8, 115u8, 115u8, 47u8, 98u8, 105u8, 110u8, 47u8, 99u8, 104u8, 114u8, 111u8, 110u8, 111u8, 45u8, 119u8, 111u8, 114u8, 107u8, 116u8, 114u8, 101u8, 101u8]);
    assert(!ephemeral);
    let wrong_selected = policy::retained_paths(&[46u8, 99u8, 104u8, 114u8, 111u8, 110u8, 111u8, 45u8, 104u8, 97u8, 114u8, 110u8, 101u8, 115u8, 115u8, 47u8, 98u8, 105u8, 110u8, 47u8, 111u8, 119u8, 110u8, 101u8, 114u8, 45u8, 115u8, 116u8, 97u8, 103u8, 101u8, 115u8, 47u8, 97u8, 47u8, 111u8, 119u8, 110u8, 101u8, 114u8], &[47u8, 116u8, 109u8, 112u8, 47u8, 111u8, 119u8, 110u8, 101u8, 114u8]);
    assert(!wrong_selected);
    let missing = policy::retained_paths(&[], &[]);
    assert(!missing);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn final_publication_requires_exact_installed_payload_and_retained_original() {
    proof { distinct_names(); }
    let expected = stage();
    let replacement = binding("new", "new-hash", 2);
    let installed = binding("new", "new-hash", 2);
    let old = binding("old", "old-hash", 1);
    let accepted = policy::valid_publication(&installed, &replacement, &old, &expected);
    assert(accepted);
    let alien = binding("other", "new-hash", 2);
    let inode = policy::valid_publication(&alien, &replacement, &old, &expected);
    assert(!inode);
    let wrong_payload = binding("new", "other", 2);
    let hash = policy::valid_publication(&wrong_payload, &wrong_payload, &old, &expected);
    assert(!hash);
    let wrong_size = binding("new", "new-hash", 3);
    let size = policy::valid_publication(&wrong_size, &wrong_size, &old, &expected);
    assert(!size);
    let retained = policy::valid_publication(&installed, &replacement, &alien, &expected);
    assert(!retained);
}

}

#[cfg(not(verus_keep_ghost))]
#[test]
fn deployed_tool_selection_matches_the_host_template() {
    use sha2::{Digest, Sha256};
    let selection = host_adapters::installed_config();
    assert_eq!(
        hex::encode(Sha256::digest(selection.as_bytes())),
        "90a0c2214b2c71581559a35f13e4b8ee2fb0dca68f5b832cde4637b6f0777811"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_check_matches_the_compiled_host_input() {
    let deployed = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../check.sh");
    assert_eq!(
        std::fs::read(&deployed)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", deployed.display())),
        native_check_script().as_bytes()
    );
    let request = deployed.with_file_name(".chrono-harness/ci/native-check.json");
    assert_eq!(
        std::fs::read(&request)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", request.display())),
        native_check_recipe().as_bytes()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn migration_retains_the_original_records_when_resumed_after_archiving() {
    use chrono_worktree::RetainedArtifact;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::fs;

    let test = tempfile::tempdir().unwrap();
    let directory = test.path().canonicalize().unwrap().join("producer");
    fs::create_dir(&directory).unwrap();
    let producer = "example-records";
    let candidate = "b71029b26d9b4cbdec5bd7a0e9bfe047f0ecc95a";
    let owner = directory.join("objects.json");
    let records = directory.join("producer-records");
    let mut originals = Vec::new();
    for i in 0..7 {
        let object = format!("output-{i}");
        let allocation = directory.join(&object);
        fs::create_dir(&allocation).unwrap();
        let artifact = RetainedArtifact::begin(
            &directory,
            producer,
            &allocation,
            &["target/".into()],
            "reader",
            "checks the result",
        )
        .unwrap();
        fs::write(allocation.join("stdout.bin"), format!("output {i}")).unwrap();
        fs::write(allocation.join("stderr.bin"), b"").unwrap();
        fs::write(
            allocation.join("binding.json"),
            serde_json::to_vec(&json!({"output": i})).unwrap(),
        )
        .unwrap();
        artifact.seal().unwrap();
        if i >= 4 {
            artifact.release("reader", "result received").unwrap();
        }
        let file = format!("{}.json", hex::encode(Sha256::digest(object.as_bytes())));
        let record: Value =
            serde_json::from_slice(&fs::read(records.join(&file)).unwrap()).unwrap();
        originals.push((file, record));
    }
    let mut paged_owner: Value = serde_json::from_slice(&fs::read(&owner).unwrap()).unwrap();
    paged_owner["record_layout"] = json!("sha256-nibble/v1");
    let owner_bytes = serde_json::to_vec(&paged_owner).unwrap();
    fs::write(&owner, &owner_bytes).unwrap();
    let owner_sha = hex::encode(Sha256::digest(&owner_bytes));
    for (file, record) in &mut originals {
        record["owner_sha256"] = json!(owner_sha);
        record["object"]["disposable_directory"] = json!(true);
        let bucket = records.join(&file[..1]);
        fs::create_dir_all(&bucket).unwrap();
        fs::write(bucket.join(&*file), serde_json::to_vec(record).unwrap()).unwrap();
        fs::remove_file(records.join(&*file)).unwrap();
    }

    let stopped =
        RetainedArtifact::partition_with_observer(&directory, producer, candidate, |stage| {
            if stage == "paged-buckets-archived" {
                return Err("stop after archiving".into());
            }
            Ok(())
        });
    assert_eq!(stopped.unwrap_err(), "stop after archiving");
    assert_eq!(fs::read(&owner).unwrap(), owner_bytes);

    // An independently changed prepared file must survive the failed resume.
    let prepared = records.join(&originals[0].0);
    let expected = fs::read(&prepared).unwrap();
    fs::write(&prepared, b"foreign write").unwrap();
    let retry =
        || RetainedArtifact::partition_with_observer(&directory, producer, candidate, |_| Ok(()));
    assert_eq!(
        retry().unwrap_err(),
        "producer partition cannot replace an unknown registration"
    );
    assert_eq!(fs::read(&prepared).unwrap(), b"foreign write");
    assert_eq!(fs::read(&owner).unwrap(), owner_bytes);
    fs::write(&prepared, expected).unwrap();

    let result = retry().unwrap();
    assert_eq!(result["status"], "partitioned");
    assert_eq!(result["objects"], 7);
    let receipt: Value = serde_json::from_slice(
        &fs::read(directory.join(result["receipt"]["path"].as_str().unwrap())).unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["registrations"].as_array().unwrap().len(), 7);
    assert_eq!(receipt["disposal"], "not-performed");
    assert_eq!(
        fs::read(directory.join(receipt["source"]["path"].as_str().unwrap())).unwrap(),
        owner_bytes
    );
    let mut unreleased = 0;
    for (file, mut old) in originals {
        let entry = receipt["registrations"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["path"] == format!("producer-records/{file}"))
            .unwrap();
        let retained =
            fs::read(directory.join(entry["original"]["path"].as_str().unwrap())).unwrap();
        assert_eq!(retained, serde_json::to_vec(&old).unwrap());
        let active: Value = serde_json::from_slice(&fs::read(records.join(file)).unwrap()).unwrap();
        let old_fields = old["object"].as_object_mut().unwrap();
        assert_eq!(old_fields.remove("disposable_directory"), Some(json!(true)));
        assert_eq!(active["object"], old["object"]);
        if active["object"]["consumers"]["reader"]["released"] == false {
            unreleased += 1;
        }
    }
    assert_eq!(unreleased, 4);
    assert_eq!(retry().unwrap()["status"], "already-current");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_exercises_the_binary_it_uploads() {
    let workflow: serde_yaml::Value = serde_yaml::from_str(deployed_release_workflow()).unwrap();
    let steps = workflow["jobs"]["build"]["steps"].as_sequence().unwrap();
    let build = steps.iter().position(|s| s["run"].is_string()).unwrap();
    let observer = &steps[build];
    assert_eq!(observer["shell"], "bash");
    assert_eq!(observer["env"]["PLATFORM"], "${{ matrix.platform }}");
    assert_eq!(
        observer["env"]["CARGO_TARGET_DIR"],
        "${{ runner.temp }}/target"
    );
    assert_eq!(
        observer["run"]
            .as_str()
            .unwrap()
            .lines()
            .collect::<Vec<_>>(),
        [
            "set -euo pipefail",
            "cargo build --release --locked --manifest-path crates/worktree/Cargo.toml",
            "cargo run --quiet --release --locked --manifest-path crates/worktree-tests/Cargo.toml --example release_observation -- --build",
        ]
    );
    let upload = &steps[build + 1];
    assert!(
        upload["uses"]
            .as_str()
            .unwrap()
            .starts_with("actions/upload-artifact@")
    );
    assert_eq!(upload["with"]["name"], "${{ matrix.platform }}");
    assert_eq!(upload["with"]["path"], "${{ runner.temp }}/dist/");
    assert_eq!(upload["with"]["if-no-files-found"], "error");
}
