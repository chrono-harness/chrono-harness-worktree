#[cfg(verus_keep_ghost)]
use super::expect_stage;

#[cfg(verus_keep_ghost)]
use super::{expect, policy};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
#[cfg(verus_keep_ghost)]
fn a_checkout_uses_the_actual_invocation() {
    let same = |a:&u8,b:&u8| -> (r:bool) ensures r == (*a == *b) { *a == *b };
    let git = 7u8;
    let args = [4u8,3,4];
    let actual = [7u8,4,3,4];
    let exchanged = [7u8,4,4,3];
    let shorter = [7u8,4,3];
    let longer = [7u8,4,3,4,0];
    let cmd:Option<&[u8]> = Some(&args);
    let valid = policy::git_invocation(&git,cmd,Some(&actual),same);
    let no_command = policy::git_invocation(&git,None,Some(&actual),same);
    let no_process = policy::git_invocation(&git,cmd,None,same);
    let reordered = policy::git_invocation(&git,cmd,Some(&exchanged),same);
    let truncated = policy::git_invocation(&git,cmd,Some(&shorter),same);
    let extra = policy::git_invocation(&git,cmd,Some(&longer),same);
    let other = policy::git_invocation(&9u8,cmd,Some(&actual),same);
    assert(actual@ =~= seq![git] + args@);
    assert(valid == Some(true) && no_command.is_none() && no_process == Some(false));
    assert(exchanged@[2] != (seq![git] + args@)[2]);
    assert(reordered == Some(false) && truncated == Some(false) && extra == Some(false));
    assert(other == Some(false));
}

#[cfg(verus_keep_ghost)]
fn only_the_requested_role_in_the_coordinator_counts(release:bool,add:bool,unlock:bool,
    root:bool,cwd:bool,argv:Option<bool>) {
    use policy::maintenance_verification::checkout_process;
    let mut p = policy::GitProcess { exit:Some(0), failure_is_null:Some(true),
        joined:Some(true), executable:Some("git"), digest:Some("sha") };
    let allowed = checkout_process(Some("git"),Some("sha"),&p,root,cwd,argv,release,add,unlock);
    assert(allowed == (root && cwd && argv == Some(true) && ((release && unlock) || (!release && add))));
    let missing = checkout_process(None,Some("sha"),&p,true,true,Some(true),release,true,true);
    assert(!missing);
    p.failure_is_null = None;
    let omitted = checkout_process(Some("git"),Some("sha"),&p,true,true,Some(true),release,true,true);
    assert(!omitted);
    p.failure_is_null = Some(true);
    p.joined = Some(false);
    let unjoined = checkout_process(Some("git"),Some("sha"),&p,true,true,Some(true),release,true,true);
    assert(!unjoined);
}


#[cfg(verus_keep_ghost)]
fn an_earlier_error_beats_a_pair_and_a_later_error_cannot_undo_it(early:bool) {
    let read = |i:usize| -> (r:Result<(bool,bool),String>)
        ensures if i == 0 { r == Ok::<_,String>((true,false)) }
            else if i == 1 && !early { r == Ok::<_,String>((false,true)) }
            else { r matches Err(s) && s@ == "unreadable"@ },
    {
        if i == 0 { Ok((true,false)) }
        else if i == 1 && !early { Ok((false,true)) }
        else { Err("unreadable".to_string()) }
    };
    let result = policy::removal_trace(3,read);
    proof {
        match &result {
            Err(e) => {
                let (i,steps) = choose|i:usize,steps:Seq<(bool,bool)>| i < 3 &&
                    #[trigger] policy::incomplete_removal(read,steps,i) && read.ensures((i,),Err(*e));
                if i == 2 {
                    assert(read.ensures((0usize,),Ok(steps[0])));
                    assert(read.ensures((1usize,),Ok(steps[1])));
                    assert(steps[0].0 && steps[1].1);
                    assert(false);
                }
                assert(early && e@ == "unreadable"@);
            },
            Ok(true) => { assert(!early); },
            Ok(false) => {
                let steps = choose|steps:Seq<(bool,bool)>| #[trigger] policy::incomplete_removal(read,steps,3);
                assert(read.ensures((2usize,),Ok(steps[2])));
                assert(false);
            },
        }
    }
}

#[cfg(verus_keep_ghost)]
fn a_partial_tool_or_process_cannot_supply_arguments(abs:bool, name:bool, nul:bool, valid:bool) {
    let (path,hash) = policy::recorded_tool(Some(("git",abs,name,nul)),Some(("sha",valid)));
    assert(path.is_some() == (abs && name && !nul));
    assert(hash.is_some() == valid);
    let never = || -> Option<policy::RemovalArguments> requires false { panic!(); };
    let mut p = policy::GitProcess { exit:Some(0), failure_is_null:Some(true),
        joined:Some(true), executable:Some("git"), digest:Some("sha") };
    if !abs || !name || nul || !valid {
        let skip = policy::removal_step(path,hash,&p,never);
        assert(skip == Ok::<_,String>((false,false)));
    }
    p.digest = None;
    let missing = policy::removal_step(Some("git"),None,&p,never);
    assert(missing == Ok::<_,String>((false,false)));
    p.digest = Some("sha");
    p.failure_is_null = None;
    let omitted = policy::removal_step(Some("git"),Some("sha"),&p,never);
    assert(omitted == Ok::<_,String>((false,false)));
}

#[cfg(verus_keep_ghost)]
fn only_exact_arguments_can_witness_either_role(exact:bool, complete:bool, observe:bool) {
    let p = policy::GitProcess { exit:Some(0), failure_is_null:Some(true),
        joined:Some(true), executable:Some("git"), digest:Some("sha") };
    let absent = || -> (out:Option<policy::RemovalArguments>) ensures out is None { None };
    let error = policy::removal_step(Some("git"),Some("sha"),&p,absent);
    assert(error matches Err(e) && e@ == "missing Git command arguments"@);
    let get = || -> (out:Option<policy::RemovalArguments>)
        ensures out matches Some(a) && a.exact == exact && a.complete == complete &&
            a.checkout && a.checkout_cwd && a.observed == observe && a.digest && a.length &&
            a.coordinator && a.coordinator_cwd && a.remove == !observe,
    {
        Some(policy::RemovalArguments { exact, checkout:true, checkout_cwd:true, observed:observe,
            complete, digest:true, length:true, coordinator:true, coordinator_cwd:true, remove:!observe })
    };
    let result = policy::removal_step(Some("git"),Some("sha"),&p,get);
    assert(result == Ok::<_,String>((observe && exact && complete,!observe && exact)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn explicit_cleanup_requires_the_same_claimed_physical_generation() {
    use policy::ExplicitRemovalBinding::*;
    expect(matches!(policy::explicit_removal_binding(true, Some(true)), Physical));
    expect(matches!(policy::explicit_removal_binding(false, None), Historical));
    expect(matches!(policy::explicit_removal_binding(true, Some(false)), Reject));
    expect(matches!(policy::explicit_removal_binding(true, None), Reject));
    expect(matches!(policy::explicit_removal_binding(false, Some(true)), Reject));
    expect(matches!(policy::explicit_removal_binding(false, Some(false)), Reject));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn published_and_preserved_receipts_keep_their_distinct_authorities() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("cleaned"); assert("cleaned"@.len() == 7);
        reveal_strlit("failed"); assert("failed"@.len() == 6);
        reveal_strlit("unknown-status"); assert("unknown-status"@.len() == 14);
        reveal_strlit("preserved"); assert("preserved"@.len() == 9);
        reveal_strlit("verified-absent"); assert("verified-absent"@.len() == 15);
        reveal_strlit("disposed"); assert("disposed"@.len() == 8);
        reveal_strlit("active"); assert("active"@.len() == 6);
    }
    let valid = policy::AutomaticCleanupReceipt { schema_matches: true, cleanup_operation: true, automatic: true, host_matches: true, config_matches: true, attempt_matches: true, token_matches: true };
    expect(policy::published_cleanup_receipt(&valid,"cleaned", Some(true), false));
    expect(policy::published_cleanup_receipt(&valid,"failed", None, true));
    expect(!policy::published_cleanup_receipt(&valid,"cleaned", Some(false), true));
    expect(!policy::published_cleanup_receipt(&valid,"failed", None, false));
    expect(!policy::published_cleanup_receipt(&valid,"unknown-status", Some(true), true));
    expect(policy::artifacts_only_terminal("disposed", true, false));
    expect(!policy::artifacts_only_terminal("active", true, false));
    expect(!policy::artifacts_only_terminal("disposed", false, false));
    expect(!policy::artifacts_only_terminal("disposed", true, true));
    expect(policy::preserved_cleanup_consumed_terminal(&valid,true,true,true,"cleaned","preserved",true,true));
    expect(!policy::preserved_cleanup_consumed_terminal(&valid,true,true,true,"failed","preserved",true,true));
    expect(!policy::preserved_cleanup_consumed_terminal(&valid,true,true,true,"cleaned","verified-absent",true,true));
    let wrong = policy::AutomaticCleanupReceipt { schema_matches: false, ..valid };
    expect(!policy::automatic_receipt_matches(&wrong));
    let wrong = policy::AutomaticCleanupReceipt { cleanup_operation: false, ..valid };
    expect(!policy::automatic_receipt_matches(&wrong));
    let wrong = policy::AutomaticCleanupReceipt { automatic: false, ..valid };
    expect(!policy::automatic_receipt_matches(&wrong));
    let wrong = policy::AutomaticCleanupReceipt { host_matches: false, ..valid };
    expect(!policy::automatic_receipt_matches(&wrong));
    let wrong = policy::AutomaticCleanupReceipt { config_matches: false, ..valid };
    expect(!policy::automatic_receipt_matches(&wrong));
    let wrong = policy::AutomaticCleanupReceipt { attempt_matches: false, ..valid };
    expect(!policy::automatic_receipt_matches(&wrong));
    let wrong = policy::AutomaticCleanupReceipt { token_matches: false, ..valid };
    expect(!policy::automatic_receipt_matches(&wrong));
    expect(!policy::preserved_cleanup_consumed_terminal(&valid,false,true,true,"cleaned","preserved",true,true));
    expect(!policy::preserved_cleanup_consumed_terminal(&valid,true,false,true,"cleaned","preserved",true,true));
    expect(!policy::preserved_cleanup_consumed_terminal(&valid,true,true,false,"cleaned","preserved",true,true));
    expect(!policy::preserved_cleanup_consumed_terminal(&valid,true,true,true,"cleaned","preserved",false,true));
    expect(!policy::preserved_cleanup_consumed_terminal(&valid,true,true,true,"cleaned","preserved",true,false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn interrupted_cleanup_requires_each_original_identity() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("cleanup"); assert("cleanup"@.len() == 7);
        reveal_strlit("other-op"); assert("other-op"@.len() == 8);
        reveal_strlit("different"); assert("different"@.len() == 9);
        reveal_strlit("token"); assert("token"@.len() == 5);
        reveal_strlit("path"); assert("path"@.len() == 4);
        reveal_strlit("checkout"); assert("checkout"@.len() == 8);
        reveal_strlit("branch"); assert("branch"@.len() == 6);
        reveal_strlit("head"); assert("head"@.len() == 4);
        reveal_strlit("registry"); assert("registry"@.len() == 8);
    }
    let expected = policy::CleanupBinding { token:"token", report_path:"path", checkout:"checkout",
        branch:"branch", head:"head", registry_digest:"registry" };
    expect(policy::binds_interrupted_cleanup("cleanup", &expected, &expected));
    expect(!policy::binds_interrupted_cleanup("other-op", &expected, &expected));
    let changed = policy::CleanupBinding { token:"different", ..expected };
    expect(!policy::binds_interrupted_cleanup("cleanup", &changed, &expected));
    let changed = policy::CleanupBinding { report_path:"different", ..expected };
    expect(!policy::binds_interrupted_cleanup("cleanup", &changed, &expected));
    let changed = policy::CleanupBinding { checkout:"different", ..expected };
    expect(!policy::binds_interrupted_cleanup("cleanup", &changed, &expected));
    let changed = policy::CleanupBinding { branch:"different", ..expected };
    expect(!policy::binds_interrupted_cleanup("cleanup", &changed, &expected));
    let changed = policy::CleanupBinding { head:"different", ..expected };
    expect(!policy::binds_interrupted_cleanup("cleanup", &changed, &expected));
    let changed = policy::CleanupBinding { registry_digest:"different", ..expected };
    expect(!policy::binds_interrupted_cleanup("cleanup", &changed, &expected));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_a_successful_original_with_absence_verification_establishes_disposal() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("cleaned"); reveal_strlit("failed");
        reveal_strlit("verified-absent"); reveal_strlit("already-absent");
        reveal_strlit("preserved"); reveal_strlit("");
        assert("cleaned"@.len() == 7 && "failed"@.len() == 6);
        assert("preserved"@.len() == 9 && "verified-absent"@.len() == 15
            && "already-absent"@.len() == 14 && ""@.len() == 0);
    }
    let removed = policy::cleanup_result(false, "cleaned", "verified-absent");
    let recovered = policy::cleanup_result(false, "cleaned", "already-absent");
    let failed = policy::cleanup_result(false, "failed", "verified-absent");
    let retained = policy::cleanup_result(false, "cleaned", "preserved");
    let missing = policy::cleanup_result(false, "cleaned", "");
    let cache = policy::cleanup_result(true, "cleaned", "verified-absent");
    expect_stage(removed, policy::CleanupStage::Disposed);
    expect_stage(recovered, policy::CleanupStage::Disposed);
    expect_stage(failed, policy::CleanupStage::Failed);
    expect_stage(retained, policy::CleanupStage::Retained);
    expect_stage(missing, policy::CleanupStage::Retained);
    expect_stage(cache, policy::CleanupStage::CachesReleased);
}
}
