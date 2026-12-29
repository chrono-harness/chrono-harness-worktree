#[cfg(verus_keep_ghost)]
use super::policy;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
fn expect(actual: bool) requires actual { if !actual { panic!(); } }

fn companion_only_changes_pinned_managed_exit(
    selected:bool, pinned:bool, missing:bool, present:bool, same:bool,
    prior:bool, errors:usize, expected:usize, matched:usize, joined:bool,
    maintained:bool, published:bool, before:bool, after:bool,
) {
    let enabled = policy::companion_mode(selected,pinned);
    let attachment = policy::unowned_attachment(missing,false,present,true,same);
    let eligible = policy::companion_gaps(attachment,prior,true,errors,expected,matched);
    let status = if maintained { "maintained" } else { "failed" };
    let success = policy::managed_owner(false,true,joined,status,published,"incomplete",matched,eligible);
    let stable = policy::stable_companion(true,true,true,true,after);
    let result = policy::managed_scope(false,enabled,before,stable,1,success);
    expect(result == (selected && pinned && missing && present && same && prior && errors == 0
        && expected > 0 && expected == matched && joined && maintained && published && before && after));
    expect(!policy::managed_scope(false,enabled,true,true,0,true));
    expect(!policy::managed_owner(false,true,true,"maintained",true,"",1,true));
    expect(!policy::unowned_attachment(true,true,true,true,true));
    expect(!policy::owner_completed(true,joined,maintained,false));
}

fn cleanup_checks_every_published_field(
    left:Option<&'static str>, right:Option<&'static str>,
) {
    let field = |key:&'static str| -> (out:(Option<&'static str>,Option<&'static str>))
        ensures out == (left,right),
    { (left,right) };
    let valid = policy::cleanup_intent(Some("chrono-worktree-recovery-intent/v1"),field);
    let wrong = policy::cleanup_intent(Some("other"),field);
    let missing = policy::cleanup_intent(None,field);
    assert(!wrong && !missing);
    proof {
        if valid { assert(policy::intent_read(&field,0,true)); }
        else {
            let i = choose|i:usize| i < 11 && #[trigger] policy::intent_read(&field,i,false);
            assert(policy::intent_read(&field,i,false));
        }
    }
    assert(valid == (left is Some && right is Some && left.unwrap()@.len() > 0
        && left.unwrap()@ == right.unwrap()@));
}

fn a_single_conflicting_field_is_not_hidden(i:usize)
    requires i < 11,
{
    let names = ["operation","source_root","source_commit","config_path","config_sha256",
        "registry_digest","base","destination","branch_ref","lock_reason","report_path"];
    let bad = names[i];
    let field = |key:&'static str| -> (out:(Option<&'static str>,Option<&'static str>))
        ensures out.0 == Some("expected") &&
            out.1 == (if key@ == bad@ { Some("different") } else { Some("expected") }),
    { (Some("expected"),Some(if key == bad { "different" } else { "expected" })) };
    let accepted = policy::cleanup_intent(Some("chrono-worktree-recovery-intent/v1"),field);
    proof {
        assert(names@ =~= policy::intent_keys());
        if accepted { assert(policy::intent_read(&field,i,true)); }
    }
    assert(!accepted);
}

fn report_custody_precedes_intent_custody() {
    let stop = || -> Result<bool,String> requires false { panic!(); };
    let lost = || -> (v:Result<bool,String>) ensures v matches Err(e) && e@ == "intent"@
        { Err("intent".to_string()) };
    let absent = || -> (v:Result<bool,String>) ensures v == Ok::<bool,String>(false) { Ok(false) };
    let present = || -> (v:Result<bool,String>) ensures v == Ok::<bool,String>(true) { Ok(true) };
    let a = policy::cleanup_custody(Err("report".to_string()),stop,"missing");
    let b = policy::cleanup_custody(Ok(false),stop,"missing");
    let c = policy::cleanup_custody(Ok(true),lost,"missing");
    let d = policy::cleanup_custody(Ok(true),absent,"missing");
    let e = policy::cleanup_custody(Ok(true),present,"missing");
    assert(a matches Err(s) && s@ == "report"@);
    assert(b matches Err(s) && s@ == "missing"@);
    assert(c matches Err(s) && s@ == "intent"@);
    assert(d matches Err(s) && s@ == "missing"@);
    assert(e is Ok);
}

fn handoff_compares_exact_bytes_before_and_after_publication(staged:bool, retired:bool) {
    let read = || -> (v:Result<Vec<u8>,String>) ensures v matches Ok(x) && x@ == seq![10u8,32u8]
        { Ok(vec![10u8,32]) };
    let changed = || -> (v:Result<Vec<u8>,String>) ensures v matches Ok(x) && x@ == seq![32u8,10u8]
        { Ok(vec![32u8,10]) };
    let missing = || -> (v:Result<Vec<u8>,String>) ensures v matches Err(e) && e@ == "read"@
        { Err("read".to_string()) };
    let bad = || -> (v:Result<Vec<u8>,String>) ensures v matches Err(e) && e@ == "encode"@
        { Err("encode".to_string()) };
    let never = || -> Result<Vec<u8>,String> requires false { panic!(); };
    let new_record = policy::history_handoff(false,false,never,never);
    let same = policy::history_handoff(staged,retired,read,read);
    let different = policy::history_handoff(staged,retired,read,changed);
    let absent = policy::history_handoff(false,true,missing,bad);
    let invalid = policy::history_handoff(true,false,read,bad);
    assert(new_record is Ok && same is Ok);
    assert(seq![10u8,32u8][0] != seq![32u8,10u8][0]);
    assert(different.is_ok() == (!staged && !retired));
    assert(different is Err ==> different->Err_0@ == "historical handoff changed"@);
    assert(absent matches Err(e) && e@ == "read"@);
    assert(invalid matches Err(e) && e@ == "encode"@);
}

fn historical_guards_survive_only_as_a_pair(adopted:bool) {
    let pair = policy::history_custody(Some(5u8),Some(9u8),adopted);
    let none = policy::history_custody::<u8>(None,None,adopted);
    let first = policy::history_custody(Some(5u8),None,adopted);
    let second = policy::history_custody(None,Some(9u8),adopted);
    assert(pair.is_ok() == adopted && none.is_ok() == !adopted);
    assert(pair is Ok ==> pair->Ok_0 == (Some(5u8),Some(9u8)));
    assert(first matches Err(e) && e@ == "historical original custody unavailable"@);
    assert(second matches Err(e) && e@ == "historical original custody unavailable"@);
}

fn a_conflict_never_overwrites_an_original(archived:bool) {
    let expected:&[u8] = &[0,255];
    let never = || -> Result<(),u8> requires false { panic!(); };
    let write = || -> (r:Result<(),u8>) ensures r == Err::<(),u8>(9u8) { Err(9) };
    let same = policy::prepare_history(archived,Some(vec![0u8,255]),expected,1u8,never);
    let bad = policy::prepare_history(archived,Some(vec![0u8,254]),expected,1u8,never);
    let lost = policy::prepare_history(true,None,expected,1u8,never);
    let failed = policy::prepare_history(false,None,expected,1u8,write);
    assert(same is Ok);
    assert(bad == Err::<(),u8>(1u8) && lost == Err::<(),u8>(1u8));
    assert(failed == Err::<(),u8>(9u8));
}

fn the_first_change_blocks_moving_an_enrollment() {
    let same = || -> (v:Result<bool,String>) ensures v == Ok::<bool,String>(true) { Ok(true) };
    let moved = || -> (v:Result<bool,String>) ensures v == Ok::<bool,String>(false) { Ok(false) };
    let stop = || -> Result<bool,String> requires false { panic!(); };
    let missing = || -> (v:Result<bool,String>) ensures v matches Err(e) && e@ == "archive"@
        { Err("archive".to_string()) };
    let never = || -> Result<Vec<u8>,String> requires false { panic!(); };
    let failed = || -> (v:Result<Vec<u8>,String>) ensures v matches Err(e) && e@ == "file"@
        { Err("file".to_string()) };
    let read = || -> (v:Result<Vec<u8>,String>) ensures v matches Ok(x) && x@ == seq![7u8]
        { let bytes = vec![7u8]; assert(bytes@ =~= seq![7u8]); Ok(bytes) };
    let a = policy::history_recheck(false,stop,never,&[]);
    let b = policy::history_recheck(true,moved,never,&[]);
    let c = policy::history_recheck(true,missing,never,&[]);
    let d = policy::history_recheck(true,same,failed,&[]);
    let e = policy::history_recheck(true,same,read,&[8]);
    let expected:&[u8] = &[7];
    assert(expected@ =~= seq![7u8]);
    let f = policy::history_recheck(true,same,read,expected);
    assert(a is Err && b is Err);
    assert(c matches Err(err) && err@ == "archive"@);
    assert(d matches Err(err) && err@ == "file"@);
    assert(e matches Err(err) && err@ == "historical registration changed before transfer"@);
    assert(f is Ok);
}

fn pinned_history_never_infers_retirement(uses: usize, attempts: usize, attached: bool) {
    expect(policy::history_address(true,true,true,true,true).is_ok());
    expect(policy::history_address(true,false,true,true,true).is_err());
    expect(policy::history_address(true,true,true,false,true).is_err());
    expect(policy::history_address(true,true,true,true,false).is_err());
    expect(policy::history_record(true,true,0,0,true,false));
    expect(!policy::history_record(true,false,1,0,true,false));
    expect(!policy::history_record(true,true,2,0,true,false));
    expect(!policy::history_record(true,true,0,1,true,false));
    expect(!policy::history_record(true,true,1,0,false,false));
    expect(policy::history_record(true,true,1,0,true,attached) == !attached);
    expect(policy::history_generation("active",false,true,uses,false,true,0,false) == (uses==0));
    expect(!policy::history_generation("active",true,true,0,false,true,0,false));
    expect(!policy::history_generation("terminal",false,true,0,false,true,0,false));
    expect(!policy::history_generation("terminal",true,true,0,true,true,0,false));
    expect(!policy::history_generation("terminal",true,true,0,false,false,0,false));
    expect(policy::history_generation("terminal",true,true,0,false,true,attempts,true) == (attempts==1));
}


fn history_lists_and_each_outstanding_obligation_block_retirement(
    n: usize, reports: bool, cache: bool, clean: bool, removed: bool, age: bool, release: bool,
) {
    use policy::history_obligations;
    expect(!history_obligations(false,false,0,0,0,false,false,false,false,false,
        true,None,false,Some(0)));
    expect(history_obligations(false,false,0,0,0,false,false,false,false,false,
        false,None,true,None));
    expect(history_obligations(false,false,0,0,0,false,false,false,false,false,
        false,Some(0),false,None));
    expect(history_obligations(false,false,0,0,0,false,false,false,false,false,
        false,Some(n),true,None) == (n != 0));
    expect(history_obligations(false,false,0,0,0,false,false,false,false,false,
        true,None,false,Some(n)) == (n != 0));
    expect(history_obligations(reports,cache,0,0,0,false,clean,removed,age,release,
        true,None,true,None) == (reports || cache || clean || removed || age || release));
    expect(history_obligations(false,false,0,0,n,false,false,false,false,false,
        true,None,true,None) == (n != 0));
    expect(history_obligations(false,false,n,0,0,false,false,false,false,false,
        true,None,true,None) == (n != 0));
    expect(history_obligations(false,false,0,n,0,false,false,false,false,false,
        true,None,true,None) == (n != 0));
    expect(history_obligations(false,false,0,0,0,true,false,false,false,false,
        true,None,true,None));
}

fn history_takes_exclusive_use_only_after_stage_handoff_and_tail() {
    use policy::{CleanupStage,history_use};
    let bound = || -> (r:Result<bool,String>) ensures r == Ok(true), { Ok(true) };
    let active = || -> (r:Result<bool,String>) ensures r == Ok(false), { Ok(false) };
    let invalid = || -> (r:Result<bool,String>) ensures r matches Err(e) && e@ == "handoff"@,
        { Err("handoff".to_string()) };
    let grant = |exclusive:bool| -> (r:Result<Option<bool>,String>)
        ensures r == Ok(Some(exclusive)), { Ok(Some(exclusive)) };
    let busy = |_:bool| -> (r:Result<Option<bool>,String>) ensures r == Ok(None), { Ok(None) };
    let error = |_:bool| -> (r:Result<Option<bool>,String>)
        ensures r matches Err(e) && e@ == "lease"@, { Err("lease".to_string()) };
    let stage = history_use(Some(&CleanupStage::Retained),"terminal",true,true,0,true,
        true,true,true,0,Some("other"),None,invalid,error);
    let handoff = history_use(Some(&CleanupStage::Pending),"terminal",true,true,0,true,
        true,true,true,0,Some("other"),None,invalid,error);
    let pending = history_use(None,"active",true,true,0,true,
        true,true,true,0,Some("other"),None,active,error);
    let wrong = history_use(Some(&CleanupStage::Failed),"terminal",true,true,0,false,
        true,true,true,1,Some("first"),Some("last"),bound,error);
    let missing = history_use(Some(&CleanupStage::Failed),"terminal",true,true,0,false,
        true,true,true,1,None,Some("last"),bound,error);
    let held = history_use(None,"active",true,true,0,false,
        true,true,true,0,None,None,active,busy);
    let failed = history_use(None,"active",true,true,0,false,
        true,true,true,0,None,None,active,error);
    let terminal = history_use(Some(&CleanupStage::Failed),"terminal",true,true,0,false,
        true,true,true,1,Some("last"),Some("last"),bound,grant);
    let live = history_use(None,"active",true,true,0,false,
        true,true,true,0,None,None,active,grant);
    proof {
        reveal_strlit("first"); reveal_strlit("last");
        assert(stage matches Err(e) && e@ == "unresolved historical cleanup stage"@);
        assert(handoff matches Err(e) && e@ == "handoff"@);
        assert(pending matches Err(e) && e@ == "unknown or busy historical generation"@);
        assert(wrong matches Err(e) && e@ == "historical cleanup record mismatch"@);
        assert(missing matches Err(e) && e@ == "historical cleanup record mismatch"@);
        assert(held matches Err(e) && e@ == "historical enrollment is busy"@);
        assert(failed matches Err(e) && e@ == "lease"@);
        assert(terminal == Ok(true));
        assert(live == Ok(true));
    }
}

fn maintenance_wakes_keep_the_boundaries_and_the_original_failure(length: usize, error: u64) {
    use policy::maintenance_signal::{valid_hint_length, wake_receipt};
    let allowed = valid_hint_length(length);
    if length == 0 || length > 64 { expect(!allowed); } else { expect(allowed); }
    let absent = wake_receipt(Ok::<bool,u64>(false));
    let delivered = wake_receipt(Ok::<bool,u64>(true));
    let failed = wake_receipt(Err::<bool,u64>(error));
    expect(absent.is_none());
    assert(delivered matches Some((status, None)) && status@ == "requested"@);
    assert(failed matches Some((status, Some(original))) && status@ == "wake-failed"@ && original == error);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn scope_requires_bound_authority_and_original_completion() {
    expect(policy::authorized_owner(true,false,true,true,true));
    expect(policy::authorized_owner(false,true,true,true,true));
    expect(!policy::authorized_owner(false,false,true,true,true));
    expect(!policy::authorized_owner(true,true,false,true,true));
    expect(!policy::authorized_owner(true,true,true,false,true));
    expect(!policy::authorized_owner(true,true,true,true,false));
    expect(policy::owner_completed(true,true,true,true));
    expect(!policy::owner_completed(false,true,true,true));
    expect(!policy::owner_completed(true,false,true,true));
    expect(!policy::owner_completed(true,true,false,true));
    expect(!policy::owner_completed(true,true,true,false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn maintenance_keeps_coordinator_and_invoking_roots_in_order() {
    let roots = policy::maintenance_exclusions(17u64, u64::MAX);
    expect(roots.len() == 2);
    expect(roots[0] == 17);
    expect(roots[1] == u64::MAX);
    let same = policy::maintenance_exclusions(0u64, 0u64);
    expect(same.len() == 2);
    expect(same[0] == 0 && same[1] == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn maintenance_keeps_complete_root_text_and_repeated_values() {
    let roots = policy::maintenance_exclusions(
        "/coordinator λ/source\n".to_string(), "/caller λ/source\0\n".to_string());
    expect(roots.len() == 2);
    expect(roots[0].as_str() == "/coordinator λ/source\n");
    expect(roots[1].as_str() == "/caller λ/source\0\n");
    let same = policy::maintenance_exclusions("".to_string(), "".to_string());
    expect(same.len() == 2);
    expect(same[0].as_str() == "");
    expect(same[1].as_str() == "");
}

fn retention_terminal_shape_and_original(error: String, original: u64, summary: u64) {
    let failed = policy::retention_receipt::<u64,u64,_>(Err(error), |_v: &u64| None);
    assert(failed == Err::<(u64,u64),String>(error));
    let missing = policy::retention_receipt(Ok(original),
        |_v: &u64| -> (out: Option<u64>) ensures out == None::<u64> { None });
    assert(missing.is_err());
    assert((missing->Err_0)@ == "maintenance retention response is not an object"@);
    let present = policy::retention_receipt(Ok(original),
        |v: &u64| -> (out: Option<u64>) ensures out == Some(if *v == original { summary } else { 0u64 })
        { Some(if *v == original { summary } else { 0u64 }) });
    assert(present == Ok::<(u64,u64),String>((original,summary)));
}

fn retention_phase_case(complete: bool, unprotected: usize, succeeds: bool,
    payload: Option<u64>, message: &str, expected_stage: u8, expected_code: u64)
    requires if complete && unprotected == 0 {
        if succeeds { expected_stage == 2 && expected_code == 22 }
        else { expected_stage == 3 && expected_code == 23 }
    } else { expected_stage == 4 && expected_code == 24 },
{
    let attempt = |state: (u8, bool)| -> (out: ((u8, bool), Result<Option<u64>, String>))
        ensures out.0 == (1u8, state.1 && state.0 == 0u8),
            match out.1 {
                Ok(value) => succeeds && value == payload,
                Err(error) => !succeeds && error@ == message@,
            },
    {
        ((1, state.1 && state.0 == 0),
            if succeeds { Ok(payload) } else { Err(message.to_string()) })
    };
    let completed = |state: (u8, bool), value: Option<u64>| -> (out: ((u8, bool), u64))
        ensures out == ((2u8, state.1 && state.0 == 1u8 && value == payload), 22u64),
    { ((2, state.1 && state.0 == 1 && value == payload), 22) };
    let failed = |state: (u8, bool), error: String| -> (out: ((u8, bool), u64))
        ensures out == ((3u8, state.1 && state.0 == 1u8 && error@ == message@), 23u64),
    { ((3, state.1 && state.0 == 1 && error.as_str() == message), 23) };
    let deferred = |state: (u8, bool)| -> (out: ((u8, bool), u64))
        ensures out == ((4u8, state.1 && state.0 == 0u8), 24u64),
    { ((4, state.1 && state.0 == 0), 24) };
    let (state, code) = policy::maintenance_retention_phase(
        (0u8, true), complete, unprotected, attempt, completed, failed, deferred);
    expect(state.1);
    expect(state.0 == expected_stage);
    expect(code == expected_code);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn maintenance_retention_defers_before_access_when_original_protection_is_unknown() {
    retention_phase_case(false, 0, true, None, "unused", 4, 24);
    retention_phase_case(false, 0, false, Some(0), "unused error", 4, 24);
    retention_phase_case(false, 1, true, Some(u64::MAX), "unused", 4, 24);
    retention_phase_case(false, usize::MAX, false, None, "unused error", 4, 24);
    retention_phase_case(true, 1, true, None, "unused", 4, 24);
    retention_phase_case(true, usize::MAX, false, Some(u64::MAX), "unused error", 4, 24);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn maintenance_retention_preserves_observed_values_and_complete_errors() {
    retention_phase_case(true, 0, true, None, "unused", 2, 22);
    retention_phase_case(true, 0, true, Some(0), "unused", 2, 22);
    retention_phase_case(true, 0, true, Some(u64::MAX), "unused", 2, 22);
    retention_phase_case(true, 0, false, None, "", 3, 23);
    retention_phase_case(true, 0, false, Some(0), "read λ failed\0\n", 3, 23);
    retention_phase_case(true, 0, false, Some(u64::MAX), "second error", 3, 23);
}

// Each row specifies its own final observation, independent of the production predicates.
// Stages also record that every observation received its exact predecessor and address.
fn activation_case(query_result: (i32, i32), path: (bool, bool, bool, u32, u32),
    binding_result: (bool, bool, u64), message: &str, expected: (u8, bool, &str))
    requires match expected.0 {
        1 => query_result.0 == 0 && query_result.1 != 2 && !expected.1
            && expected.2@ == "OS activation requires a Unix datagram socket"@,
        2 => query_result.0 != 0 && !expected.1 && expected.2@ == message@,
        3 => query_result == (0i32, 2i32) && !path.0 && !expected.1
            && expected.2@ == message@,
        4 => query_result == (0i32, 2i32) && path.0 && !expected.1
            && ((!path.1 && expected.2@ == message@)
                || (path.1 && !path.2
                    && expected.2@ == "adopted activation path is not an owned socket"@)),
        5 => query_result == (0i32, 2i32) && path.0 && path.1 && path.2
            && ((path.3 != path.4 && !expected.1
                    && expected.2@ == "adopted activation path is not an owned socket"@)
                || (path.3 == path.4 && binding_result.0 && expected.1)),
        6 => query_result == (0i32, 2i32) && path.0 && path.1 && path.2 && path.3 == path.4
            && !binding_result.0 && binding_result.1 && expected.1,
        7 => query_result == (0i32, 2i32) && path.0 && path.1 && path.2 && path.3 == path.4
            && !binding_result.0 && !binding_result.1 && !expected.1
            && expected.2@ == message@,
        _ => false,
    },
{
    let query = |state: (u8, bool)| -> (out: ((u8, bool), (i32, i32)))
        ensures out == ((1u8, state.1 && state.0 == 0u8), query_result),
    { ((1, state.1 && state.0 == 0), query_result) };
    let last_error = |state: (u8, bool)| -> (out: ((u8, bool), String))
        ensures out.0 == (2u8, state.1 && state.0 == 1u8), out.1@ == message@,
    { ((2, state.1 && state.0 == 1), message.to_string()) };
    let address = |state: (u8, bool)| -> (out: ((u8, bool), Result<u64, String>))
        ensures out.0 == (3u8, state.1 && state.0 == 1u8),
            match out.1 {
                Ok(value) => path.0 && value == binding_result.2,
                Err(error) => !path.0 && error@ == message@,
            },
    {
        ((3, state.1 && state.0 == 1),
            if path.0 { Ok(binding_result.2) } else { Err(message.to_string()) })
    };
    let metadata = |state: (u8, bool)| -> (out: ((u8, bool), Result<(bool, u32), String>))
        ensures out.0 == (4u8, state.1 && state.0 == 3u8),
            match out.1 {
                Ok(fields) => path.1 && fields == (path.2, path.3),
                Err(error) => !path.1 && error@ == message@,
            },
    {
        ((4, state.1 && state.0 == 3),
            if path.1 { Ok((path.2, path.3)) } else { Err(message.to_string()) })
    };
    let user = |state: (u8, bool)| -> (out: ((u8, bool), u32))
        ensures out == ((5u8, state.1 && state.0 == 4u8), path.4),
    { ((5, state.1 && state.0 == 4), path.4) };
    let binding = |state: (u8, bool), address: &u64| -> (out: ((u8, bool), bool))
        ensures out == ((6u8, state.1 && state.0 == 5u8 && *address == binding_result.2),
            binding_result.1),
    { ((6, state.1 && state.0 == 5 && *address == binding_result.2), binding_result.1) };
    let describe = |state: (u8, bool), address: u64| -> (out: ((u8, bool), String))
        ensures out.0 == (7u8, state.1 && state.0 == 6u8 && address == binding_result.2),
            out.1@ == message@,
    { ((7, state.1 && state.0 == 6 && address == binding_result.2), message.to_string()) };
    let (state, result) = policy::validate_activation_sequence(
        (0u8, true), binding_result.0, 2i32, query, last_error,
        address, metadata, user, binding, describe);
    expect(state.1);
    expect(state.0 == expected.0);
    match result {
        Ok(()) => expect(expected.1),
        Err(error) => {
            expect(!expected.1);
            expect(error.as_str() == expected.2);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn activation_query_errors_keep_errno_text_and_stop() {
    activation_case((-1, 2), (false, false, false, 0, 1), (true, false, 0),
        "errno", (2, false, "errno"));
    activation_case((1, 1), (true, true, true, 0, 0), (false, true, u64::MAX),
        "", (2, false, ""));
    activation_case((i32::MIN, 2), (true, true, true, 0, 0), (true, true, 0),
        "原始\0错误\n", (2, false, "原始\0错误\n"));
    activation_case((i32::MAX, i32::MIN), (true, true, true, 0, 0), (false, true, 0),
        "query\n", (2, false, "query\n"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn activation_requires_the_exact_datagram_kind_before_paths() {
    activation_case((0, 1), (false, false, false, 0, 1), (true, false, 0),
        "later", (1, false, "OS activation requires a Unix datagram socket"));
    activation_case((0, 0), (true, true, true, 0, 0), (false, true, 0),
        "later", (1, false, "OS activation requires a Unix datagram socket"));
    activation_case((0, -1), (true, true, true, 0, 0), (true, true, 0),
        "later", (1, false, "OS activation requires a Unix datagram socket"));
    activation_case((0, i32::MIN), (true, true, true, 0, 0), (false, true, 0),
        "later", (1, false, "OS activation requires a Unix datagram socket"));
    activation_case((0, i32::MAX), (true, true, true, 0, 0), (true, true, 0),
        "later", (1, false, "OS activation requires a Unix datagram socket"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn activation_path_failures_preserve_order_and_complete_errors() {
    activation_case((0, 2), (false, false, false, 0, 1), (true, false, 0),
        "地址\0错误\n", (3, false, "地址\0错误\n"));
    activation_case((0, 2), (false, true, true, 0, 0), (false, true, u64::MAX),
        "", (3, false, ""));
    activation_case((0, 2), (true, false, false, 0, 1), (true, false, 0),
        "元数据\0错误\n", (4, false, "元数据\0错误\n"));
    activation_case((0, 2), (true, false, true, 0, 0), (false, true, u64::MAX),
        "", (4, false, ""));
    activation_case((0, 2), (true, true, false, 0, 0), (true, true, 0),
        "later", (4, false, "adopted activation path is not an owned socket"));
    activation_case((0, 2), (true, true, false, u32::MAX, 0), (false, true, 0),
        "later", (4, false, "adopted activation path is not an owned socket"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn activation_named_sockets_still_require_exact_ownership() {
    activation_case((0, 2), (true, true, true, 0, u32::MAX), (true, true, 0),
        "later", (5, false, "adopted activation path is not an owned socket"));
    activation_case((0, 2), (true, true, true, u32::MAX, 0), (false, true, u64::MAX),
        "later", (5, false, "adopted activation path is not an owned socket"));
    activation_case((0, 2), (true, true, true, 0, 0), (true, false, 0),
        "must not describe", (5, true, ""));
    activation_case((0, 2), (true, true, true, u32::MAX, u32::MAX), (true, false, u64::MAX),
        "must not describe", (5, true, ""));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn activation_direct_binding_keeps_the_original_address_and_error() {
    activation_case((0, 2), (true, true, true, 0, 0), (false, true, 0),
        "must not describe", (6, true, ""));
    activation_case((0, 2), (true, true, true, u32::MAX, u32::MAX), (false, true, u64::MAX),
        "must not describe", (6, true, ""));
    activation_case((0, 2), (true, true, true, 7, 7), (false, false, u64::MAX),
        "原地址\0不匹配\n", (7, false, "原地址\0不匹配\n"));
    activation_case((0, 2), (true, true, true, 0, 0), (false, false, 0),
        "", (7, false, ""));
}

}
