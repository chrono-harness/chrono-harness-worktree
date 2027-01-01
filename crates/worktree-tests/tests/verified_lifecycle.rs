#[cfg(verus_keep_ghost)]
#[path = "../../worktree/src/verified_lifecycle.rs"]
mod policy;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/check_inputs.rs"]
mod local_input_boundaries;

#[cfg(verus_keep_ghost)]
mod observation_age;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/automatic.rs"]
mod automatic_boundaries;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/complete_inventory.rs"]
mod inventory_boundaries;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/unified_maintenance.rs"]
mod maintenance_boundaries;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/temporary.rs"]
#[rustfmt::skip]
mod rolling_boundaries;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/age.rs"]
#[rustfmt::skip]
mod source_boundaries_0;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/bounded_cleanup.rs"]
#[rustfmt::skip]
mod source_boundaries_1;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/creation.rs"]
#[rustfmt::skip]
mod source_boundaries_2;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/interrupted_cleanup.rs"]
#[rustfmt::skip]
mod source_boundaries_3;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/policy_migration.rs"]
#[rustfmt::skip]
mod source_boundaries_4;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/ci/behavior.rs"]
#[rustfmt::skip]
mod source_boundaries_5;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/fixture_body.rs"]
#[rustfmt::skip]
mod fixture_body_boundaries;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/worktree/support/git_fault.rs"]
#[rustfmt::skip]
mod inventory_failure_owner;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/allocation.rs"]
mod allocation_fixture;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/allocation_git.rs"]
mod allocation_git_fixture;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/cleanup_git.rs"]
mod cleanup_git_fixture;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/process.rs"]
mod process_fixture;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/publication_git.rs"]
mod publication_git_fixture;

#[cfg(verus_keep_ghost)]
#[path = "git_checkout.rs"]
mod git_checkout_boundaries;

#[cfg(verus_keep_ghost)]
#[path = "process.rs"]
mod process_boundaries;

verus! {
#[cfg(verus_keep_ghost)]
fn invalid_paths_and_unowned_checkouts_cannot_reach_later_probes() {
    use policy::{canonical_step, check_owner, attachment_matches};
    let io = canonical_step(Err(9u8), || -> (r: Result<bool,u8>) requires false { Ok(true) });
    let mismatch = canonical_step(Ok(false), || -> (r: Result<bool,u8>) requires false { Ok(true) });
    assert(io == Err(9u8) && mismatch == Ok(false));
    let foreign = check_owner("chrono-worktree-automatic-cleanup/v2",
        Some((false,"id",|| -> (r:Result<String,String>) requires false { Ok(String::new()) })));
    let legacy = check_owner("legacy",
        Some((true,"id",|| -> (r:Result<String,String>) requires false { Ok(String::new()) })));
    assert(foreign.is_err() && legacy.is_err());
    let wrong = attachment_matches(true,"hash","git","changed","hash","git","meta");
    assert(!wrong);
}

#[cfg(verus_keep_ghost)]
fn missing_or_retired_evidence_never_dispatches_an_unnecessary_read() {
    let absent = policy::terminal_payload(None, || -> (r:u8) requires false { 1 });
    assert(absent.is_none());
    let unbound = policy::terminal_handoff(Some(absent), false,
        |id:&u8| -> (r:Result<String,String>) requires false { Ok(String::new()) });
    let retired = policy::terminal_handoff(Some(Some((7u8, "binding"))), true,
        |id:&u8| -> (r:Result<String,String>) requires false { Ok(String::new()) });
    let guarded = policy::established_publication(false,true,
        || -> (r:Result<bool,u8>) requires false { Ok(true) });
    let published = policy::established_publication(true,false,
        || -> (r:Result<bool,u8>) requires false { Ok(false) });
    let failed = policy::established_publication(false,false,
        || -> (r:Result<bool,u8>) ensures r == Err(7u8) { Err(7) });
    assert(unbound == Ok(None) && retired.is_err());
    assert(guarded == Ok(false) && published == Ok(true) && failed == Err(7u8));
}

#[cfg(verus_keep_ghost)]
fn recovery_short_circuits_history_and_stale_bindings() {
    let handed = policy::pending_terminal(Ok::<_,u8>(Some(4u8)), false, Some(1u8));
    let retired = policy::pending_terminal(Ok::<_,u8>(None::<u8>), true, Some(1u8));
    let bad = policy::pending_terminal(Err::<Option<u8>,_>(7u8), true, Some(1u8));
    assert(handed == Ok(None) && retired == Ok(None) && bad == Err(7u8));
    let history = policy::recover_original(policy::TerminalOriginal::Absent,
        || -> (r:bool) ensures r { true },
        || -> (r:bool) requires false { false });
    assert(history == Ok(false));
    let missing = policy::recover_original(policy::TerminalOriginal::Unknown,
        || -> (r:bool) requires false { true }, || -> (r:bool) requires false { true });
    assert(missing.is_err());
    let pending = policy::completion_binding(history.unwrap(), 9u8,
        || -> (r:Result<String,u8>) requires false { Err(1u8) });
    assert(pending == Ok(None));
    let saved = policy::persist_handoff(2u8, pending.unwrap(),
        |s:u8, d:String| -> (r:Result<u8,u8>) requires false { Err(7u8) });
    assert(saved == Ok(2u8));
    let failed = policy::completion_binding(true, 3u8,
        || -> (r:Result<String,u8>) ensures r == Err(8u8) { Err(8u8) });
    assert(failed == Err(8u8));
}

#[cfg(verus_keep_ghost)]
fn cleanup_requires_a_bound_last_receipt_and_one_sealed_producer() {
    let skipped = policy::cleanup_candidate(false,Some((1u8,Some(2u8))),
        |a:&u8,r:&u8| -> (v:Result<bool,u8>) requires false { Ok(true) });
    let absent = policy::cleanup_candidate(true,Some((1u8,None::<u8>)),
        |a:&u8,r:&u8| -> (v:Result<bool,u8>) requires false { Ok(true) });
    assert(skipped == Ok(None) && absent == Ok(None));
    let denied = policy::with_pending(absent.unwrap(), false,
        |p:(u8,u8)| -> (v:Result<bool,u8>) requires false { Ok(true) });
    assert(denied == Ok(false));
    let valid = policy::cleanup_path("r","r","r");
    let wrong = policy::cleanup_path("r","r","x");
    let single = policy::released_record(1,Some("released"),Some(true));
    let multiple = policy::released_record(2,Some("released"),Some(true));
    let incomplete = policy::released_record(1,Some("released"),None);
    assert(valid && !wrong && single && !multiple && !incomplete);
}

#[cfg(verus_keep_ghost)]
fn absence_is_not_completion() {
    use policy::{terminal_original, absence_original, completion_original};
    let history = terminal_original(Some("chrono-worktree-absent-adoption-receipt/v1"));
    let terminal = terminal_original(Some("chrono-worktree-terminal/v1"));
    let missing = terminal_original(None);
    assert(history is Absent && terminal is Completion && missing is Unknown);
    let observed = absence_original("disposed", true, true, Some("h"), "h", "h", false, false,
        Some("already-absent"), Some("unchanged"), Some("not-claimed"));
    let claimed = absence_original("disposed", true, true, Some("h"), "h", "h", false, false,
        Some("already-absent"), Some("unchanged"), Some("claimed"));
    let missing_flag = completion_original(true,true,Some("h"),"h",Some("r"),"r",None,false,
        Some(true),true,Some("caller-joined-owned-jobs-and-established-completion"));
    let finished = completion_original(true,true,Some("h"),"h",Some("r"),"r",Some(false),false,
        Some(true),true,Some("caller-joined-owned-jobs-and-established-completion"));
    assert(observed && !claimed && !missing_flag && finished);
}

#[cfg(verus_keep_ghost)]
fn recovery_cannot_claim_an_established_creation() {
    use policy::{AdoptedBirth, BirthSource, birth_source, birth_guard_field, sealed_birth, recovered_birth};
    let forged = birth_source(Some("import"), true, false, false);
    let both = birth_source(Some("birth"), false, true, true);
    let recovery = birth_source(Some("birth"), false, false, true);
    let protected = birth_guard_field(Some("birth"), false, false);
    assert(forged is Invalid && both is Sealed && recovery is Recovered);
    assert(protected == Some("recovered_receipt"));
    let partial = recovered_birth(Some("chrono-worktree-interrupted-birth/v2"), true,
        Some("not-established"), Some("not-claimed"));
    let claimed = recovered_birth(Some("chrono-worktree-interrupted-birth/v2"), true,
        Some("created"), Some("not-claimed"));
    let wrong = sealed_birth(Some("created"), true, Some("x"), "y");
    let reconstructed = sealed_birth(Some("reconstructed"), true, Some("x"), "x");
    assert(partial == Ok(Some(AdoptedBirth::InterruptedNotEstablished)));
    assert(claimed.is_err() && wrong.is_err());
    assert(reconstructed == Ok(Some(AdoptedBirth::Established)));
}

#[cfg(verus_keep_ghost)]
fn maintenance_checks_the_exact_target_and_reference() {
    use policy::{InventoryPath::*,maintenance_target,checkout_reference_matches,physical_checkout};
    let main = maintenance_target(false, &[Target,Other]);
    let source = maintenance_target(true, &[Other,Target]);
    let twice = maintenance_target(false, &[Other,Target,Target]);
    let nested = maintenance_target(false, &[Other,Target,Overlap]);
    let missing = maintenance_target(false, &[Other,Missing]);
    let rows = [Other,Target,Other];
    let slice: &[policy::InventoryPath] = &rows;
    let eligible = maintenance_target(false, slice);
    assert(policy::unique_target(slice, slice.len() as int, 1)) by {
        assert forall|i:int| 0 <= i < 3 && i != 1 implies rows@[i] is Other by {
            assert(i == 0 || i == 2);
        }
    }
    assert(main.is_err() && source.is_err() && twice.is_err() && nested.is_err() && missing.is_err());
    assert(eligible == Ok(1usize));
    let detached = checkout_reference_matches(true, None, "HEAD");
    let ambiguous = checkout_reference_matches(true, Some("refs/heads/dev"), "HEAD");
    let moved = physical_checkout(true,true,true,"a","b","HEAD","HEAD");
    assert(detached && !ambiguous && !moved);
}

#[cfg(verus_keep_ghost)]
fn handoffs_and_birth_fail_closed() {
    use policy::{AgentCheck,agent_check,creator_matches,after_check,pending_handoff,birth_admission};
    let imported = agent_check(Some(true), None, false);
    let invalid = agent_check(Some(true),Some(false),true);
    let check = agent_check(None,None,true);
    let changed = creator_matches(Some(("id","caller")),Some(("id","other")));
    assert(imported is ImportedCreator && invalid is Invalid && check is CheckReceipt && !changed);
    let malformed = pending_handoff(false,None,true,None);
    let released = pending_handoff(false,Some(0),true,None);
    assert(malformed && !released);
    let denied = after_check(Err(4u8), || -> (r: Result<(),u8>) requires false { Ok(()) });
    let occupied = birth_admission(Ok(true), || -> (r:Result<bool,u8>) requires false { Ok(false) }, 1, 2);
    let attached = birth_admission(Ok(false), || -> (r:Result<bool,u8>) ensures r == Ok(true) { Ok(true) }, 1, 2);
    assert(denied == Err(4u8) && occupied == Err(1u8) && attached == Err(2u8));
    let retained = policy::release_gate(true,&[7u8],
        || -> (v:Option<Vec<u8>>) requires false { None },
        || -> (v:bool) requires false { true });
    let retired = policy::handoff_matches(true,"id",
        || -> (r:Result<String,u8>) requires false { Err(2u8) });
    assert(!retained && retired == Ok(false));
}


#[cfg(verus_keep_ghost)]
fn enrollment_identity_checks_use_recorded_fields() {
    use policy::{check_enrollment_agents, retired_creator};

    proof {
        reveal_strlit("");
    }
    let active = check_enrollment_agents(Some(("", "AGENT")), None, true);
    let custodian = check_enrollment_agents(None, Some(("", "AGENT")), true);
    let absent_at_birth = check_enrollment_agents(None, None, true);
    let absent_at_import = check_enrollment_agents(None, None, false);
    assert(active is Invalid && custodian is Invalid);
    assert(absent_at_birth is CheckReceipt && absent_at_import is Accept);

    let empty_retired = retired_creator(Some(("", "AGENT")));
    let no_retired_creator = retired_creator(None);
    assert(empty_retired matches Err(error) &&
        error@ == "invalid retired capability creator identity"@);
    assert(no_retired_creator == Ok(()));
}

#[cfg(verus_keep_ghost)]
fn pending_uses_keep_other_owners() {
    use policy::{authorize_completion, attach_completion};
    let mut pending: Vec<String> = Vec::new();
    let empty = authorize_completion(true, true, &pending, "op");
    assert(empty == Err::<(),&str>("managed use identity disappeared"));
    pending.push("op2".to_string());
    pending.push("other".to_string());
    let missing = authorize_completion(true, true, &pending, "op");
    assert(missing.is_err());
    pending.push("op".to_string());
    assert(pending@[2]@ == "op"@);
    let found = authorize_completion(true, true, &pending, "op");
    let stale = authorize_completion(false, true, &pending, "op");
    let changed = authorize_completion(true, false, &pending, "op");
    assert(found.is_ok() && stale.is_err() && changed.is_err());
    pending.push("last".to_string());
    pending.push("op".to_string());
    pending.push("other".to_string());
    let mut history = Vec::new();
    history.push(8u8);
    attach_completion(&mut history, 13u8, &mut pending, "op");
    assert(history@ == seq![8u8,13u8]);
    proof {
        broadcast use Seq::lemma_filter_push;
        assert(pending.len() == 4);
        assert(pending@[0]@ == "op2"@ && pending@[1]@ == "other"@);
        assert(pending@[2]@ == "last"@ && pending@[3]@ == "other"@);
    }
    let mut solo = Vec::new();
    solo.push("op".to_string());
    attach_completion(&mut history, 21u8, &mut solo, "op");
    proof {
        broadcast use Seq::lemma_filter_push;
        assert(solo.len() == 0 && history@ == seq![8u8,13u8,21u8]);
    }
}

#[cfg(verus_keep_ghost)]
fn finish_managed_artifacts(detail: &str, exit: i32)
    requires exit != 0,
{
    use policy::{complete_managed_use, ManagedUseOutcome};
    let plain = complete_managed_use(None::<u8>, 0, None::<u8>,
        |_:u8, _:bool| -> (r:Result<(String,String),String>) requires false { Err(String::new()) });
    assert(plain == ManagedUseOutcome::<String>::Succeeded);
    let finished = complete_managed_use(None::<u8>, 0, Some(3u8),
        |id:u8, failed:bool| -> (r:Result<(String,String),String>)
            requires id == 3 && !failed,
            ensures r is Ok && r->Ok_0.0@ == "finished"@,
        { Ok(("finished".to_string(), detail.to_string())) });
    assert(finished == ManagedUseOutcome::<String>::Succeeded);
    let reported = complete_managed_use(None::<u8>, 0, Some(4u8),
        |id:u8, failed:bool| -> (r:Result<(String,String),String>)
            requires id == 4 && !failed,
            ensures r is Ok && r->Ok_0.0@ == "failed"@ && r->Ok_0.1@ == detail@,
        { Ok(("failed".to_string(),detail.to_string())) });
    proof {
        reveal_strlit("finished");
        reveal_strlit("failed");
        assert("failed"@.len() != "finished"@.len());
    }
    assert(reported matches ManagedUseOutcome::HandoffFailed(e)
        && e@ == "artifact directory handoff failed: "@ + detail@);
    let unavailable = complete_managed_use(None::<u8>, 0, Some(5u8),
        |id:u8, failed:bool| -> (r:Result<(String,String),String>)
            requires id == 5 && !failed,
            ensures r is Err && r->Err_0@ == detail@,
        { Err(detail.to_string()) });
    assert(unavailable matches ManagedUseOutcome::HandoffFailed(e) && e@ == detail@);
    let supervised = complete_managed_use(Some(7u8), 0, Some(6u8),
        |id:u8, failed:bool| -> (r:Result<(String,String),String>)
            requires id == 6 && failed,
        { Err(detail.to_string()) });
    assert(supervised == ManagedUseOutcome::<String>::CommandFailed);
    let both = complete_managed_use(None::<u8>, exit, Some(7u8),
        |id:u8, failed:bool| -> (r:Result<(String,String),String>)
            requires id == 7 && failed,
        { Ok(("failed".to_string(),detail.to_string())) });
    assert(both == ManagedUseOutcome::<String>::CommandFailed);
}

#[cfg(verus_keep_ghost)]
fn managed_use_and_finish_boundaries(original: &str, handoff: &str, exit: i32)
    requires exit != 0,
{
    use policy::{ManagedUseOutcome, ProcessOutcome};
    proof {
        reveal_strlit("active");
        reveal_strlit("retained");
        reveal_strlit("terminal");
        assert("active"@.len() != "retained"@.len());
        assert("active"@.len() != "terminal"@.len());
    }

    let outcome = policy::process_outcome(Some(original), exit);
    assert(outcome == ProcessOutcome::Failed(original));
    let outcome = policy::process_outcome(None::<&str>, exit);
    assert(outcome == ProcessOutcome::<&str>::NonzeroExit);
    let outcome = policy::process_outcome(None::<&str>, 0);
    assert(outcome == ProcessOutcome::<&str>::Succeeded);
    let outcome = policy::managed_use_outcome(true, Some(handoff));
    assert(outcome == ManagedUseOutcome::<&str>::CommandFailed);
    let outcome = policy::managed_use_outcome(false, Some(handoff));
    assert(outcome == ManagedUseOutcome::HandoffFailed(handoff));
    let outcome = policy::managed_use_outcome(false, None::<&str>);
    assert(outcome == ManagedUseOutcome::<&str>::Succeeded);

    let error = policy::finish_error(true, true, true, "terminal", 1, false);
    assert(error.unwrap()@
        == "main finish only releases caches; evidence/landing disposal is not authorized"@);
    let outcome = policy::finish_error(true, false, false, "terminal", 1, false);
    assert(outcome.is_none());
    let error = policy::finish_error(false, true, true, "terminal", 1, false);
    assert(error.unwrap()@
        == "worktree is terminal or has active/unknown managed use; preserve it"@);
    let error = policy::finish_error(false, true, false, "active", 1, false);
    assert(error.unwrap()@
        == "worktree is terminal or has active/unknown managed use; preserve it"@);
    let outcome = policy::finish_error(false, true, false, "retained", 0, false);
    assert(outcome.unwrap()@
        == "policy does not authorize terminal evidence disposal"@);
    let outcome = policy::finish_error(false, true, true, "retained", 0, true);
    assert(outcome.is_none());
    let outcome = policy::finish_error(false, false, false, "active", 0, false);
    assert(outcome.is_none());
    let outcome = policy::may_start_managed_use("active");
    assert(outcome);
    let outcome = policy::may_start_managed_use("retained");
    assert(!outcome);
    let outcome = policy::may_start_managed_use("terminal");
    assert(!outcome);
    let outcome = policy::binds_completed_use(true, true, true);
    assert(outcome);
    let outcome = policy::binds_completed_use(false, true, true);
    assert(!outcome);
    let outcome = policy::binds_completed_use(true, false, true);
    assert(!outcome);
    let outcome = policy::binds_completed_use(true, true, false);
    assert(!outcome);
}

#[cfg(verus_keep_ghost)]
fn original_presence_and_contents_are_independent(a: &[u8], b: &[u8]) {
    let absent = policy::same_original(None, None);
    let appeared = policy::same_original(Some(a), None);
    let disappeared = policy::same_original(None, Some(b));
    let unchanged = policy::same_original(Some(a), Some(a));
    let compared = policy::same_original(Some(a), Some(b));
    assert(absent && !appeared && !disappeared && unchanged);
    assert(compared == (a@ == b@));
}

#[cfg(verus_keep_ghost)]
fn recovery_and_maintenance_boundaries()
{
    proof {
        reveal_strlit("owner");
        reveal_strlit("other");
        reveal_strlit("chrono-worktree-config/v2");
        reveal_strlit("chrono-worktree-config/v3");
        assert("owner"@[1] != "other"@[1]);
        assert("chrono-worktree-config/v2"@[24] != "chrono-worktree-config/v3"@[24]);
    }
    let outcome = policy::recovery_inventory_matches(Some("abc"), "abc", true, None, None, false);
    assert(outcome);
    let outcome = policy::recovery_inventory_matches(
        Some("abc"), "abc", true, Some("owner"), Some("owner"), false);
    assert(outcome);
    let outcome = policy::recovery_inventory_matches(
        Some("abc"), "abc", true, Some("owner"), None, false);
    assert(!outcome);
    let outcome = policy::recovery_inventory_matches(
        Some("abc"), "abc", true, None, Some("owner"), false);
    assert(!outcome);
    let outcome = policy::recovery_inventory_matches(
        Some("abc"), "abc", true, Some("other"), Some("owner"), false);
    assert(!outcome);
    let outcome = policy::recovery_inventory_matches(None, "abc", true, None, None, false);
    assert(!outcome);
    let outcome = policy::recovery_inventory_matches(Some("abc"), "abc", false, None, None, false);
    assert(!outcome);
    let outcome = policy::recovery_inventory_matches(Some("abc"), "abc", true, None, None, true);
    assert(!outcome);
    let outcome = policy::maintenance_complete(0);
    assert(outcome);
    let outcome = policy::maintenance_complete(1);
    assert(!outcome);
    let outcome = policy::standalone_expiry_ready(Some("chrono-worktree-config/v2"), 0, true);
    assert(!outcome);
    let outcome = policy::standalone_expiry_ready(Some("chrono-worktree-config/v3"), 0, false);
    assert(!outcome);
    let outcome = policy::standalone_expiry_ready(Some("chrono-worktree-config/v3"), 1, true);
    assert(!outcome);
    let outcome = policy::standalone_expiry_ready(Some("chrono-worktree-config/v3"), 0, true);
    assert(outcome);
}

#[cfg(verus_keep_ghost)]
fn custody_and_shared_survivors(release: bool, owner: &str, branch: &str, reason: &str, members: usize)
    requires owner@.len() > 0, branch@.len() > 0, reason@.len() > 0, members > 0,
{
    use policy::evidence_retirement::{current_custody, declared_member, protects_selection};
    let schema = "chrono-evidence-custody/v1";
    proof {
        reveal_strlit("");
        reveal_strlit("chrono-evidence-custody/v1");
        assert(""@.len() != "chrono-evidence-custody/v1"@.len());
    }
    expect(current_custody(schema, true, release, reason, members, branch) == release);
    expect(!current_custody("", true, true, reason, members, branch));
    expect(!current_custody(schema, false, true, reason, members, branch));
    expect(!current_custody(schema, true, true, "", members, branch));
    expect(!current_custody(schema, true, true, reason, 0, branch));
    expect(!current_custody(schema, true, true, reason, members, ""));
    expect(declared_member(true, owner, reason, true));
    expect(!declared_member(false, owner, reason, true));
    expect(!declared_member(true, "", reason, true));
    expect(!declared_member(true, owner, "", true));
    expect(!declared_member(true, owner, reason, false));
    expect(!protects_selection(false, false, false, false));
    expect(protects_selection(true, false, false, false));
    expect(protects_selection(false, true, false, false));
    expect(protects_selection(false, false, true, false));
    expect(protects_selection(false, false, false, true));
}

#[cfg(verus_keep_ghost)]
fn hard_link_spelling_needs_one_directory_entry(first: u64, other: u64) {
    use policy::evidence_retirement::stored_spelling;
    let exact = stored_spelling(Some(other), Some(first), true);
    let single = stored_spelling(None, Some(first), false);
    let ambiguous = stored_spelling(None, Some(first), true);
    let absent = stored_spelling::<u64>(None, None, false);
    assert(exact == Some(other) && single == Some(first));
    assert(ambiguous.is_none() && absent.is_none());
}

#[cfg(verus_keep_ghost)]
fn owner_lease_admission_and_lock_boundaries(full_ref: String, linked_ref: String, stat_error: u8) {
    use policy::evidence_retirement::*;
    let schema = "chrono-worktree-automatic-cleanup/v2";
    let active = "active";
    let disposed = "disposed";
    proof {
        reveal_strlit("active"); reveal_strlit("disposed"); reveal_strlit("");
        reveal_strlit("chrono-worktree-automatic-cleanup/v2");
        assert(active@.len() != disposed@.len());
        assert(schema@.len() != ""@.len());
    }
    expect(policy_owner(true, schema, true, true, false));
    expect(policy_owner(true, schema, true, false, true));
    expect(!policy_owner(false, schema, true, true, true));
    expect(!policy_owner(true, "", true, true, true));
    expect(!policy_owner(true, schema, false, true, true));
    expect(!policy_owner(true, schema, true, false, false));
    expect(owner_directory(true, true));
    expect(!owner_directory(true, false)); expect(!owner_directory(false, true));
    expect(enrollment_binding(true, true, true, true));
    expect(!enrollment_binding(false, true, true, true));
    expect(!enrollment_binding(true, false, true, true));
    expect(!enrollment_binding(true, true, false, true));
    expect(!enrollment_binding(true, true, true, false));
    expect(current_entry(true, active)); expect(!current_entry(false, active));
    expect(!current_entry(true, disposed));
    expect(git_ownership(1, false, false)); expect(!git_ownership(2, false, false));
    expect(!git_ownership(0, false, false)); expect(!git_ownership(1, true, false));
    expect(!git_ownership(1, false, true));
    expect(available_enrollment(active, false, 0));
    expect(!available_enrollment(disposed, false, 0));
    expect(!available_enrollment(active, true, 0));
    expect(!available_enrollment(active, false, 1));
    let main = lock_reference(true, full_ref, || -> String requires false { String::new() });
    assert(main == full_ref);
    let linked = lock_reference(false, main, || -> (r: String) ensures r == linked_ref { linked_ref });
    assert(linked == linked_ref);
    let found = observed_presence(Ok::<(), u8>(()), false);
    let missing = observed_presence(Err::<(), u8>(stat_error), true);
    let unknown = observed_presence(Err::<(), u8>(stat_error), false);
    assert(found == Ok::<bool, u8>(true) && missing == Ok::<bool, u8>(false));
    assert(unknown == Err::<bool, u8>(stat_error));
}

#[cfg(verus_keep_ghost)]
fn retained_contents_and_source_selection(digest: &str, other: &str, n: u64, m: u64)
    requires digest@ != other@, n != m,
{
    use policy::evidence_retirement::{content_identity, protected_source, attempt_complete};
    expect(content_identity(digest, n, digest, n));
    expect(!content_identity(digest, n, other, n));
    expect(!content_identity(digest, n, digest, m));
    expect(protected_source(true, false)); expect(protected_source(false, true));
    expect(!protected_source(false, false));
    expect(!attempt_complete(1)); expect(attempt_complete(0));
}

#[cfg(verus_keep_ghost)]
fn alias_and_survivor_rechecks(dev: u64, ino: u64, new_dev: u64, new_ino: u64, stat_error: String)
    requires dev != new_dev, ino != new_ino,
{
    use policy::evidence_retirement::{check_before_unlink, same_survivor};
    let changed = "alias or survivor changed immediately before removal";
    let alias_changed = check_before_unlink(false, || -> Result<bool, String> requires false { Ok(true) });
    assert(alias_changed matches Err(e) && e@ == changed@);
    let survivor_changed = check_before_unlink(true, || -> (r: Result<bool, String>)
        ensures r == Ok::<bool, String>(false) { Ok(false) });
    assert(survivor_changed matches Err(e) && e@ == changed@);
    let original_error = check_before_unlink(true, || -> (r: Result<bool, String>)
        ensures r == Err::<bool, String>(stat_error) { Err(stat_error) });
    assert(original_error matches Err(e) && e == stat_error);
    let kept = check_before_unlink(true, || -> (r: Result<bool, String>)
        ensures r == Ok::<bool, String>(true) { Ok(true) });
    expect(kept.is_ok());
    expect(same_survivor(dev, ino, dev, ino));
    expect(!same_survivor(dev, ino, new_dev, ino));
    expect(!same_survivor(dev, ino, dev, new_ino));
}

#[cfg(verus_keep_ghost)]
fn read_stability_requires_every_observation(a: policy::evidence_retirement::FileSignature,
    b: policy::evidence_retirement::FileSignature) {
    use policy::evidence_retirement::{evidence_file, same_signature};
    let result = same_signature(&a, &b);
    if result {
        assert(a.device == b.device && a.inode == b.inode);
        assert(a.length == b.length && a.mode == b.mode);
        assert(a.mtime == b.mtime && a.mtime_nsec == b.mtime_nsec);
        assert(a.ctime == b.ctime && a.ctime_nsec == b.ctime_nsec);
    }
    expect(same_signature(&a, &a));
    expect(evidence_file(true, false));
    expect(!evidence_file(false, false));
    expect(!evidence_file(true, true));
}

#[cfg(verus_keep_ghost)]
fn current_alias_and_checkout(head: &str, branch: &str, other: &str)
    requires head@ != other@, branch@ != other@,
{
    use policy::evidence_retirement::{checkout_matches, confirm_removal, observe_alias};
    expect(checkout_matches(true, head, head, branch, branch));
    expect(!checkout_matches(false, head, head, branch, branch));
    expect(!checkout_matches(true, other, head, branch, branch));
    expect(!checkout_matches(true, head, head, branch, other));
    let decision = observe_alias(false, false);
    assert(decision == Ok::<bool, &str>(false));
    let decision = observe_alias(false, true);
    assert(decision == Ok::<bool, &str>(false));
    let decision = observe_alias(true, false);
    assert(decision == Ok::<bool, &str>(true));
    expect(observe_alias(true, true).is_err());
    expect(confirm_removal(false).is_ok());
    expect(confirm_removal(true).is_err());
}

#[cfg(verus_keep_ghost)]
fn independent_partial_effects_and_retry(n: u64, m: u64) {
    use policy::evidence_retirement::{object_effects, AliasOutcome};
    let removed = object_effects(Some(&AliasOutcome::RemovedVerifiedAbsent), n);
    let failed = object_effects(None, m);
    expect(removed.removed + failed.removed == 1 && removed.failed + failed.failed == 1);
    expect(removed.absent + failed.absent == 0 && removed.logical_bytes + failed.logical_bytes == n);

    let first_absent = object_effects(Some(&AliasOutcome::ObservedAbsent), n);
    let recovered = object_effects(Some(&AliasOutcome::RemovedVerifiedAbsent), m);
    expect(first_absent.removed + recovered.removed == 1 && first_absent.absent + recovered.absent == 1);
    expect(first_absent.failed + recovered.failed == 0 && first_absent.logical_bytes + recovered.logical_bytes == m);

    let second_absent = object_effects(Some(&AliasOutcome::ObservedAbsent), m);
    expect(first_absent.removed + second_absent.removed == 0 && first_absent.absent + second_absent.absent == 2);
    expect(first_absent.failed + second_absent.failed == 0 && first_absent.logical_bytes + second_absent.logical_bytes == 0);
}

#[cfg(verus_keep_ghost)]
fn default_branch_requires_the_advertised_ref_and_commit(branch: &str, other: &str, oid: &str, moved: &str)
    requires branch@ != other@, oid@ != moved@,
{
    use policy::default_branch::matches_advertised_head;
    let matched = matches_advertised_head(branch, oid, branch, oid);
    let renamed = matches_advertised_head(branch, oid, other, oid);
    let advanced = matches_advertised_head(branch, oid, branch, moved);
    assert(matched && !renamed && !advanced);
}

#[cfg(verus_keep_ghost)]
fn initial_worktree_binds_source_fetch_and_both_default_branch_observations(
    branch: &str, renamed: &str, root: &str, advanced: &str,
)
    requires branch@ != renamed@, root@ != advanced@,
{
    use policy::default_branch::initial_root_matches;
    let same = initial_root_matches(branch, root, root, branch, root);
    let stale = initial_root_matches(branch, root, advanced, branch, advanced);
    let moved = initial_root_matches(branch, root, root, branch, advanced);
    let renamed = initial_root_matches(branch, root, root, renamed, root);
    assert(same && !stale && !moved && !renamed);
}

#[cfg(verus_keep_ghost)]
fn fetched_commit_and_deletion_result(base: &str, other: &str, original: String)
    requires base@ != other@,
{
    use policy::start_verification::release_fetched_ref;
    let success = || -> (out: Result<(), String>) ensures out.is_ok() { Ok(()) };
    let failure = || -> (out: Result<(), String>) ensures out == Err::<(), String>(original) { Err(original) };
    let mismatch = release_fetched_ref(base, other, success);
    let accepted = release_fetched_ref(base, base, success);
    let failed = release_fetched_ref(base, base, failure);
    assert(mismatch.is_err() && mismatch->Err_0@ == "fetched target is not a commit"@);
    assert(accepted.is_ok() && failed == Err::<(), String>(original));
}

#[cfg(verus_keep_ghost)]
fn unresolved_fetch_reference(reference: &str, other: &str, head: &str, changed: &str)
    requires reference@ != other@, head@ != changed@,
{
    use policy::fetch_recovery::unresolved_fetch_report;
    let no_base = unresolved_fetch_report(reference, reference, Some(false), None, head);
    assert(no_base);
    let matched = unresolved_fetch_report(reference, reference, Some(false), Some(Some(head)), head);
    assert(matched);
    let different_ref = unresolved_fetch_report(reference, other, Some(false), None, head);
    assert(!different_ref);
    let removed = unresolved_fetch_report(reference, reference, Some(true), None, head);
    assert(!removed);
    let unknown = unresolved_fetch_report(reference, reference, None, None, head);
    assert(!unknown);
    let invalid_base = unresolved_fetch_report(reference, reference, Some(false), Some(None), head);
    assert(!invalid_base);
    let other_base = unresolved_fetch_report(reference, reference, Some(false), Some(Some(changed)), head);
    assert(!other_base);
}

#[cfg(verus_keep_ghost)]
fn failed_receipts_require_every_bound_observation() {
    use policy::maintenance_verification::failed_report_identity;
    let schema = Some("chrono-worktree-report/v1");
    let failed = Some("failed");
    proof {
        reveal_strlit("created");
        reveal_strlit("failed");
        assert("created"@.len() != "failed"@.len());
    }
    expect(failed_report_identity(schema, failed, true, true, true, true, true));
    expect(!failed_report_identity(None, failed, true, true, true, true, true));
    expect(!failed_report_identity(schema, Some("created"), true, true, true, true, true));
    expect(!failed_report_identity(schema, failed, false, true, true, true, true));
    expect(!failed_report_identity(schema, failed, true, false, true, true, true));
    expect(!failed_report_identity(schema, failed, true, true, false, true, true));
    expect(!failed_report_identity(schema, failed, true, true, true, false, true));
    expect(!failed_report_identity(schema, failed, true, true, true, true, false));
}

#[cfg(verus_keep_ghost)]
fn fetch_cleanup_distinguishes_a_conflict_from_an_explicit_absent_retry() {
    use policy::maintenance_verification::{direct_reference, fetch_ref_absent, fetch_ref_action, unchanged_report};
    use policy::maintenance_verification::FetchRefAction::{AlreadyAbsent, CheckCommit, Reject};
    expect(direct_reference(1));
    expect(!direct_reference(0));
    expect(!direct_reference(128));
    expect(matches!(fetch_ref_action(0, true), CheckCommit));
    expect(matches!(fetch_ref_action(0, false), CheckCommit));
    expect(matches!(fetch_ref_action(1, true), AlreadyAbsent));
    expect(matches!(fetch_ref_action(1, false), Reject));
    expect(matches!(fetch_ref_action(128, true), Reject));
    expect(fetch_ref_absent(1));
    expect(!fetch_ref_absent(0));
    expect(!fetch_ref_absent(128));
    let original: [u8; 2] = [9, 4];
    let replaced: [u8; 2] = [9, 8];
    expect(unchanged_report(&original, &original));
    expect(!unchanged_report(&original, &replaced));
}

#[cfg(verus_keep_ghost)]
fn cli_diagnostic_and_write_failures(code: u8) {
    use policy::cli::{diagnostic_exit, session_result};
    use policy::write_progress;
    let unexpected = || -> (n:u8) ensures n == 7u8, { 7u8 };
    let same = diagnostic_exit(code,Some(code as i32),unexpected);
    let failed = diagnostic_exit(code,Some(2),unexpected);
    let signalled = diagnostic_exit(code,None,unexpected);
    assert(same == Ok::<u8,u8>(code) && failed == Ok::<u8,u8>(2u8) && signalled == Err::<u8,u8>(7u8));
    let interrupted = write_progress(4,Err(4u8),true,5u8);
    let stalled = write_progress(4,Ok(0usize),false,5u8);
    let partial = write_progress(4,Ok(3usize),false,5u8);
    let error = write_progress(4,Err(4u8),false,5u8);
    assert(interrupted == Ok::<usize,u8>(0usize) && partial == Ok::<usize,u8>(3usize));
    assert(stalled == Err::<usize,u8>(5u8) && error == Err::<usize,u8>(4u8));
    let first = session_result(Err(7u8),Err(9u8));
    assert(first == Err::<u8,u8>(7u8));
}

#[cfg(verus_keep_ghost)]
fn cli_write_results(code: u8, primary: u32, secondary: u32) {
    use policy::cli::published_exit;
    let normal = published_exit::<u32>(code, Ok(()), Ok(()));
    let stdout = published_exit(code, Err(primary), Ok(()));
    let stderr = published_exit(code, Ok(()), Err(secondary));
    let both = published_exit(code, Err(primary), Err(secondary));
    assert(normal == Ok::<u8, u32>(code));
    assert(stdout == Err::<u8, u32>(primary) && both == stdout);
    assert(stderr == Err::<u8, u32>(secondary));
}

#[cfg(verus_keep_ghost)]
fn prelaunch_inputs(bytes: usize, pinned: &str, actual: &str) {
    use policy::process::{executable_matches, transport_limit};
    let allowed = transport_limit(bytes);
    if bytes == 0 || bytes > 0x04000000 { assert(!allowed); } else { assert(allowed); }
    let unpinned = executable_matches(None, actual);
    let observed = executable_matches(Some(pinned), actual);
    assert(unpinned && (observed == (pinned@ == actual@)));
}

#[cfg(verus_keep_ghost)]
fn selected_host_target(version: Option<u64>) {
    use policy::host_config::direct_target;
    let nested = direct_target(true, version, false);
    let nested_history = direct_target(true, version, true);
    let direct = direct_target(false, version, false);
    let history = direct_target(false, version, true);
    assert(!nested && !nested_history);
    assert(direct == (version == Some(5u64)));
    assert(history == (version == Some(3u64) || version == Some(4u64) || version == Some(5u64)));
}

#[cfg(verus_keep_ghost)]
fn retained_original_publication(selected: Result<bool, u8>, response: Result<bool, u8>) {
    use policy::retention::publish_accepted;
    let accepts = |_owner: &u8| -> (out: Result<bool, u8>)
        ensures out == selected, { selected };
    let publish = |_owner: &u8| -> (out: Result<bool, u8>)
        ensures out == response, { response };
    let absent = publish_accepted(None::<&u8>, accepts, publish);
    let adopted = publish_accepted(Some(&7u8), accepts, publish);
    assert(absent == Ok::<bool, u8>(false));
    assert(adopted == match selected {
        Ok(false) => Ok::<bool, u8>(false),
        Ok(true) => response,
        Err(code) => Err::<bool, u8>(code),
    });
}

#[cfg(verus_keep_ghost)]
fn full_git_oids(bytes: &[u8]) {
    use policy::facts::valid_git_oid;
    let answer = valid_git_oid(bytes);
    assert(answer == ((bytes.len() == 40 || bytes.len() == 64)
        && (forall|i: int| 0 <= i < bytes.len() ==> ((48 <= #[trigger] bytes@[i] <= 57)
            || (97 <= bytes@[i] <= 102)))
        && !(forall|i: int| 0 <= i < bytes.len() ==> #[trigger] bytes@[i] == 48)));
}

#[cfg(verus_keep_ghost)]
fn parent_header_boundaries() {
    use policy::facts::{parent_header, ParentLine};
    let end = parent_header(&[]);
    let tree = parent_header(&[116u8, 114u8, 101u8, 101u8, 32u8, 49u8]);
    let signed = parent_header(&[32u8, 112u8, 97u8, 114u8, 101u8, 110u8, 116u8, 32u8, 102u8]);
    let malformed_prefix = parent_header(&[112u8, 97u8, 114u8, 101u8, 110u8, 116u8, 120u8]);
    let empty_parent_line = [112u8, 97u8, 114u8, 101u8, 110u8, 116u8, 32u8];
    proof { assert(empty_parent_line@.subrange(0, 7) =~= seq![112u8, 97, 114, 101, 110, 116, 32]); }
    let empty_parent = parent_header(&empty_parent_line);
    let parent_line = [112u8, 97u8, 114u8, 101u8, 110u8, 116u8, 32u8, 97u8, 98u8, 99u8];
    proof { assert(parent_line@.subrange(0, 7) =~= seq![112u8, 97, 114, 101, 110, 116, 32]); }
    let parent = parent_header(&parent_line);
    assert(end is End && tree is Other && signed is Other && malformed_prefix is Other);
    assert(empty_parent is Parent && empty_parent->Parent_0.len() == 0);
    assert(parent is Parent);
    assert(parent->Parent_0@ =~= seq![97u8, 98u8, 99u8]);
}

#[cfg(verus_keep_ghost)]
fn reconstruction_declarations(reason: &str) {
    use policy::reconstruct::{valid_choice, Action};
    proof { reveal_strlit(""); }
    let carry = valid_choice(true, &Action::Carry, None);
    let duplicate = valid_choice(false, &Action::Carry, None);
    let unexplained = valid_choice(true, &Action::Retire, None);
    let empty = valid_choice(true, &Action::Retire, Some(""));
    let explained = valid_choice(true, &Action::Retire, Some(reason));
    let repeated = valid_choice(false, &Action::Retire, Some(reason));
    assert(carry && !duplicate && !unexplained && !empty && !repeated);
    assert(explained == (reason@.len() > 0));
}

#[cfg(verus_keep_ghost)]
fn reconstruction_pairs(path: String, declared: String, extra: String, missing: String) {
    use policy::reconstruct::{select_path, Action, Selection};
    let end = select_path(None, None);
    let extra_choice = select_path(None, Some((extra.as_str(), &Action::Retire)));
    let missing_choice = select_path(Some(missing.as_str()), None);
    assert(end is Done && extra_choice is Mismatch && missing_choice is Mismatch);
    let kept = select_path(Some(path.as_str()), Some((declared.as_str(), &Action::Carry)));
    let retired = select_path(Some(path.as_str()), Some((declared.as_str(), &Action::Retire)));
    proof { if path@ == declared@ {
        assert(kept is Carry && kept->Carry_0@ == path@ && retired is Retire);
    } else {
        assert(kept is Mismatch && retired is Mismatch);
    } }
}

#[cfg(verus_keep_ghost)]
fn ownership_observations(directory: bool, is_file: bool, is_dir: bool, bound: &str, path: &str) {
    use policy::ownership::{lease_kind, lease_identity};
    let kind = lease_kind(directory, is_file, is_dir);
    assert(kind == if directory { is_dir && !is_file } else { is_file && !is_dir });
    let unbound = lease_identity(None, path);
    assert(unbound);
    let same = lease_identity(Some(bound), path);
    assert(same == (bound@ == path@));
}

#[cfg(verus_keep_ghost)]
fn ownership_recovery_rejects_partial_evidence(
    binding: bool, quiescent: bool, birth: bool, failed: bool, attachment: bool, source: bool,
    od: u64, oi: u64, nd: u64, ni: u64, old_mount: u64, new_mount: u64,
) {
    let identity = policy::remounted_identity(od, oi, nd, ni, old_mount, new_mount);
    assert(identity == (od == old_mount && nd == new_mount && od != nd && oi == ni));
    let admission = policy::recovery_admission(binding, quiescent, birth, failed, attachment, source);
    assert(admission.is_ok() == (binding && quiescent && birth && failed && attachment && source));
    if !binding { assert(admission == Err::<(), &str>("ownership recovery binding mismatch")); }
    if binding && !quiescent {
        assert(admission == Err::<(), &str>("ownership recovery requires a quiescent established birth"));
    }
}

#[cfg(verus_keep_ghost)]
fn ownership_recovery_publication_requires_an_original_or_its_exact_successor(
    bytes: &[u8], before: &[u8], after: &[u8],
) {
    let admitted = policy::recovery_publication_member(bytes, before, after);
    assert(admitted == (bytes@ == before@ || bytes@ == after@));
}

#[cfg(verus_keep_ghost)]
fn inherited_ownership_descriptors(fd: i32, mut seen: std::collections::BTreeSet<i32>)
    requires vstd::std_specs::btree::btree_set_inv(&seen),
{
    use policy::process_fds::{insert_descriptor, reserved_copy};
    let ghost before = seen@;
    let first = insert_descriptor(&mut seen, fd);
    assert(first == (fd >= 3 && !before.contains(fd)));
    assert(seen@ == if fd >= 3 { before.insert(fd) } else { before });
    let repeated = insert_descriptor(&mut seen, fd);
    assert(!repeated);
    let reserved = reserved_copy(fd);
    assert(reserved == (fd == 255));
}

#[cfg(verus_keep_ghost)]
fn descriptor_replies(declared: usize, delivered: usize, bytes: usize, marker: u8, truncated: bool) {
    use policy::retention_session::{read_descriptor_batch, check_descriptor_marker, batch_finished};
    let read = read_descriptor_batch(declared);
    if declared > 32 { assert(read == Err::<bool, &str>("invalid removal descriptor count")); }
    else if declared == 0 { assert(read == Ok::<bool, &str>(false)); }
    else {
        assert(read == Ok::<bool, &str>(true));
        let result = check_descriptor_marker(bytes, marker, truncated);
        if bytes != 1 || marker != 1 || truncated {
            assert(result == Err::<(), &str>("invalid removal descriptor transfer"));
        } else {
            assert(result.is_ok());
            let finished = batch_finished(declared, delivered);
            if declared != delivered {
                assert(finished == Err::<bool, &str>("incomplete removal descriptor transfer"));
            } else {
                assert(finished == Ok::<bool, &str>(delivered != 32));
            }
        }
    }
    let guard = policy::removal::require_descriptors(delivered);
    assert(guard.is_ok() == (delivered != 0));
}

#[cfg(verus_keep_ghost)]
fn full_batch_then_final_batch() {
    use policy::retention_session::{read_descriptor_batch, batch_finished};
    let result = read_descriptor_batch(32);
    assert(result == Ok::<bool, &str>(true));
    let result = batch_finished(32, 32);
    assert(result == Ok::<bool, &str>(false));
    let result = read_descriptor_batch(0);
    assert(result == Ok::<bool, &str>(false));
    let result = read_descriptor_batch(1);
    assert(result == Ok::<bool, &str>(true));
    let result = batch_finished(1, 1);
    assert(result == Ok::<bool, &str>(true));
}

#[cfg(verus_keep_ghost)]
fn git_copy_requires_a_matching_root_and_absence_from_both_sources(error:String) {
    use policy::copied_body::allow_untracked;
    let wrong = allow_untracked(false, || -> Result<(bool,bool),String> requires false, {Ok((false,false))});
    assert(wrong matches Err(e) && e@ == "copied body Git root differs"@);
    let unreadable = allow_untracked(true, || -> (v:Result<(bool,bool),String>)
        ensures v == Err::<(bool,bool),String>(error), {Err(error.clone())});
    assert(unreadable == Err::<(),String>(error));
    let committed = allow_untracked(true, || -> (v:Result<(bool,bool),String>)
        ensures v == Ok::<(bool,bool),String>((true,false)), {Ok((true,false))});
    let staged = allow_untracked(true, || -> (v:Result<(bool,bool),String>)
        ensures v == Ok::<(bool,bool),String>((false,true)), {Ok((false,true))});
    assert(committed matches Err(e) && e@ == "copied body is committed or staged source; preserve it"@);
    assert(staged matches Err(e) && e@ == "copied body is committed or staged source; preserve it"@);
    let ordinary = allow_untracked(true, || -> (v:Result<(bool,bool),String>)
        ensures v == Ok::<(bool,bool),String>((false,false)), {Ok((false,false))});
    assert(ordinary == Ok::<(),String>(()));
}

#[cfg(verus_keep_ghost)]
fn declared_copy_source_requires_a_physical_marker_or_confirmed_absence(error: String) {
    use policy::copied_body::root_checkout;
    let root = root_checkout(false, || -> Result<(bool,bool),(bool,String)>
        requires false, { Ok((false,false)) });
    assert(root matches Err(e) && e@ == "copied body source root is unavailable"@);
    let missing = root_checkout(true, || -> (r: Result<(bool,bool),(bool,String)>)
        ensures r matches Err((absent,_)) && absent, { Err((true,"missing".to_string())) });
    assert(missing == Ok::<bool,String>(false));
    let denied = root_checkout(true, || -> (r: Result<(bool,bool),(bool,String)>)
        ensures r matches Err((absent,e)) && !absent && e == error, { Err((false,error.clone())) });
    assert(denied == Err::<bool,String>(error));
    let link = root_checkout(true, || -> (r: Result<(bool,bool),(bool,String)>)
        ensures r == Ok::<(bool,bool),(bool,String)>((false,false)), { Ok((false,false)) });
    assert(link matches Err(e) && e@ == "nonphysical Git marker"@);
    let linked = root_checkout(true, || -> (r: Result<(bool,bool),(bool,String)>)
        ensures r == Ok::<(bool,bool),(bool,String)>((false,true)), { Ok((false,true)) });
    assert(linked == Ok::<bool,String>(true));
    let primary = root_checkout(true, || -> (r: Result<(bool,bool),(bool,String)>)
        ensures r == Ok::<(bool,bool),(bool,String)>((true,false)), { Ok((true,false)) });
    assert(primary == Ok::<bool,String>(true));
}

#[cfg(verus_keep_ghost)]
fn original_selection_binds_both_measures(digest: String, other: &str, n: u64, size: u64, error: String)
    requires digest@ != other@, n != size,
{
    use policy::copied_body::selected_input;
    let first = selected_input(Ok((digest.clone(),n)),None);
    assert(first == Ok::<(String,u64),String>((digest,n)));
    let same = selected_input(Ok((digest.clone(),n)),Some((digest.as_str(),n)));
    assert(same == first);
    let replaced = selected_input(Ok((digest.clone(),n)),Some((other,n)));
    assert(replaced matches Err(e) && e@ == "copied input no longer matches the enrolled content"@);
    let resized = selected_input(Ok((digest.clone(),n)),Some((digest.as_str(),size)));
    assert(resized matches Err(e) && e@ == "copied input no longer matches the enrolled content"@);
    let unreadable = selected_input(Err(error.clone()),Some((other,size)));
    assert(unreadable == Err::<(String,u64),String>(error));
}

#[cfg(verus_keep_ghost)]
fn copied_members_require_both_observations_before_unlink(digest: &str, other: &str, n: u64, size: u64)
    requires digest@ != other@, n != size,
{
    use policy::copied_body::{admit_copy, copied_content_matches, protected_source};
    let mismatch = copied_content_matches(digest,n,other,n);
    let size_mismatch = copied_content_matches(digest,n,digest,size);
    let bytes = copied_content_matches(digest,n,digest,n);
    assert(!mismatch && !size_mismatch && bytes);
    let changed = admit_copy(false, || -> Result<bool,String> requires false { Ok(true) },
        || -> Result<bool,String> requires false { Ok(true) });
    assert(changed matches Err(e) && e@ == "copied body differs or is partial; preserve original member"@);
    let replaced = admit_copy(true, || -> (r: Result<bool,String>) ensures r==Ok::<bool,String>(false) { Ok(false) },
        || -> Result<bool,String> requires false { Ok(true) });
    assert(replaced matches Err(e) && e@ == "copied body differs or is partial; preserve original member"@);
    let original = admit_copy(true, || -> (r: Result<bool,String>) ensures r==Ok::<bool,String>(true) { Ok(true) },
        || -> (r: Result<bool,String>) ensures r==Ok::<bool,String>(false) { Ok(false) });
    assert(original matches Err(e) && e@ == "copied input original changed before removal"@);
    let exact = admit_copy(true, || -> (r: Result<bool,String>) ensures r==Ok::<bool,String>(true) { Ok(true) },
        || -> (r: Result<bool,String>) ensures r==Ok::<bool,String>(true) { Ok(true) });
    assert(exact.is_ok());
    let staged=protected_source(false,true); let committed=protected_source(true,false);
    let ordinary=protected_source(false,false);
    assert(staged && committed && !ordinary);
}


#[cfg(verus_keep_ghost)]
fn registration_returns_only_requested_occurrences_in_order(a: String, b: String)
    requires a@ != b@,
{
    use policy::registration::{ordered_paths, remaining_paths, same_config};
    let input = vec![a.clone(), b.clone(), a.clone()];
    let empty = Vec::<String>::new();
    let all = vec![a.clone(), b.clone(), a.clone()];
    let gap = vec![a.clone(), a.clone()];
    let excess = vec![b.clone(), b.clone()];
    let reordered = vec![b.clone(), a.clone(), b.clone()];
    let no_paths = ordered_paths(&input, &empty);
    let same = ordered_paths(&input, &all);
    let filtered = ordered_paths(&input, &gap);
    let duplicate = ordered_paths(&input, &excess);
    let reversed = ordered_paths(&input, &reordered);
    let extra = ordered_paths(&empty, &gap);
    let matching = same_config(a.as_str(), a.as_str());
    let changed = same_config(a.as_str(), b.as_str());
    proof { reveal_with_fuel(remaining_paths, 5); }
    assert(no_paths && same && filtered && !duplicate && !reversed && !extra);
    assert(matching && !changed);
}

#[cfg(verus_keep_ghost)]
fn local_request_is_unprepared_and_has_an_absolute_root() {
    use policy::prepared::accepts_local_request;
    let schema = "chrono-check-input-request/v1";
    proof { reveal_strlit("chrono-check-input-request/v1"); reveal_strlit("v2");
        reveal_strlit("local"); reveal_strlit("ci");
        assert("local"@.len() != "ci"@.len());
        assert("chrono-check-input-request/v1"@.len() != "v2"@.len());
    }
    let valid = accepts_local_request(schema, "local", true, false, false);
    let other_schema = accepts_local_request("v2", "local", true, false, false);
    let from_ci = accepts_local_request(schema, "ci", true, false, false);
    let relative = accepts_local_request(schema, "local", false, false, false);
    let native = accepts_local_request(schema, "local", true, true, false);
    let prepared = accepts_local_request(schema, "local", true, false, true);
    assert(valid && !other_schema && !from_ci && !relative && !native && !prepared);
}

#[cfg(verus_keep_ghost)]
fn local_request_uses_the_declared_profile(initial: bool, all: bool) {
    use policy::prepared::selected_profile;
    let ordinary = "delta";
    let inventory = "initial";
    let missing = selected_profile(ordinary, None, initial, all);
    let normal = selected_profile(ordinary, Some(inventory), false, all);
    let first = selected_profile(ordinary, Some(inventory), true, true);
    let invalid = selected_profile(ordinary, Some(inventory), true, false);
    assert(missing == Ok::<&str, &str>(ordinary));
    assert(normal == Ok::<&str, &str>(ordinary));
    assert(first == Ok::<&str, &str>(inventory));
    assert(invalid == Err::<&str, &str>("initial inventory requires a bare check"));
}

#[cfg(verus_keep_ghost)]
fn log_report_uses_the_actual_error_list(exit: i32, report: Option<policy::log_retention::LogRetention>) {
    let ghost original = report;
    let accepted = policy::log_retention::accept_owner_report(exit, report);
    proof { match original {
        None => {
            assert(accepted.is_ok() == (exit == 0));
            if exit == 0 { assert(accepted == Ok::<Option<policy::log_retention::LogRetention>, ()>(None)); }
        },
        Some(logs) => {
            if logs.errors.len() > 0 { assert(accepted.is_ok() == (exit == 1)); }
            else { assert(accepted.is_ok() == (exit == 0)); }
            if accepted.is_ok() { assert(accepted == Ok::<_, ()>(Some(logs))); }
        },
    } }
}

#[cfg(verus_keep_ghost)]
fn log_contract<T>(exit: i32, stderr_empty: bool, report: Option<T>, has_errors: bool) {
    let ghost original_report = report;
    let allowed = policy::log_owner_can_report(exit, stderr_empty);
    let result = policy::accept_log_report(exit, report, has_errors);
    if !stderr_empty || (exit != 0 && exit != 1) {
        assert(!allowed);
    } else {
        assert(allowed);
        proof { match original_report {
            None => {
                assert(result.is_ok() == (exit == 0 && !has_errors));
                if result.is_ok() { assert(result == Ok::<Option<T>, ()>(None)); }
            },
            Some(original) => {
                assert(result.is_ok() == (if has_errors { exit == 1 } else { exit == 0 }));
                if result.is_ok() { assert(result == Ok::<Option<T>, ()>(Some(original))); }
            },
        } }
    }
}

use policy::ProducerDeclarations;

pub struct DeclarationRows<'a> { pub rows: Vec<(&'a str, bool)> }

impl<'a> policy::ProducerDeclarations for DeclarationRows<'a> {
    open spec fn count(&self) -> nat { self.rows@.len() }
    open spec fn name_at(&self, index: int) -> Seq<char> { self.rows@[index].0@ }
    open spec fn temporary_at(&self, index: int) -> bool { self.rows@[index].1 }
    fn len(&self) -> (out: usize)
        ensures out == self.count(),
    { self.rows.len() }
    fn name(&self, index: usize) -> (out: &str)
        ensures out@ == self.name_at(index as int),
    { self.rows[index].0 }
    fn temporary(&self, index: usize) -> (out: bool)
        ensures out == self.temporary_at(index as int),
    { self.rows[index].1 }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn producer_lookup_preserves_first_match_and_temporary_admission() {
    proof {
        reveal_strlit("fixture λ\0\n"); reveal_strlit("");
        assert("fixture λ\0\n"@.len() != ""@.len());
    }
    let mut entries = Vec::new();
    entries.push(("fixture λ\0\n", false));
    entries.push(("fixture λ\0\n", true));
    entries.push(("", true));
    let rows = DeclarationRows { rows: entries };
    assert(rows.count() == 3);
    assert(rows.name_at(0) == "fixture λ\0\n"@ && !rows.temporary_at(0));
    match policy::find_producer_declaration(&rows, "fixture λ\0\n", false) {
        Ok(index) => expect(index == 0), _ => expect(false),
    }
    match policy::find_producer_declaration(&rows, "fixture λ\0\n", true) {
        Err(policy::ProducerLookupError::NotTemporary(index)) => {
            expect(index == 0);
            expect(policy::ProducerLookupError::NotTemporary(index).message() == "temporary producer is not prospectively adopted");
        },
        _ => expect(false),
    }
    match policy::find_producer_declaration(&rows, "", true) {
        Ok(index) => expect(index == 2),
        Err(policy::ProducerLookupError::Missing) => {
            assert(rows.name_at(2) == ""@);
            expect(false);
        },
        Err(policy::ProducerLookupError::NotTemporary(index)) => {
            assert(index < 3);
            if index < 2 { assert(rows.name_at(index as int) != ""@); }
            else { assert(rows.temporary_at(2)); }
            expect(false);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn producer_lookup_rejects_absence_and_nearby_full_names() {
    proof {
        reveal_strlit("fixture"); reveal_strlit("fixture-extra"); reveal_strlit("Fixture");
        assert("fixture"@.len() != "fixture-extra"@.len());
        assert("fixture"@[0] != "Fixture"@[0]);
    }
    let rows = DeclarationRows { rows: Vec::new() };
    match policy::find_producer_declaration(&rows, "", false) {
        Err(policy::ProducerLookupError::Missing) => expect(policy::ProducerLookupError::Missing.message() == "retained producer store is not declared by its owner"),
        _ => expect(false),
    }
    let mut entries = Vec::new();
    entries.push(("fixture-extra", true));
    entries.push(("Fixture", true));
    let rows = DeclarationRows { rows: entries };
    match policy::find_producer_declaration(&rows, "fixture", true) {
        Err(policy::ProducerLookupError::Missing) => expect(policy::ProducerLookupError::Missing.message() == "retained producer store is not declared by its owner"),
        _ => expect(false),
    }
}

proof fn producer_trace_prefix_step<S, T, E, F>(rows: Seq<T>, states: Seq<S>, initial: S,
    visit: &F, index: int)
    where F: Fn(S, usize, &T) -> (S, Result<bool, E>),
    requires policy::producer_visit_prefix(rows, states, initial, visit),
        0 <= index < states.len() - 1,
    ensures visit.ensures((states[index], index as usize, &rows[index]),
        (states[index + 1], Ok::<bool, E>(true))),
{
    reveal(policy::producer_visit_prefix);
}

fn producer_visit_case(stop: usize, failure: bool)
    requires stop <= 2,
{
    let mut rows = Vec::new();
    rows.push(17u8); rows.push(239u8);
    let visit = |state: Vec<(usize, u8)>, index: usize, row: &u8|
        -> (out: (Vec<(usize, u8)>, Result<bool, (u32, u64)>))
        ensures out.0@ == state@.push((index, *row)),
            out.1 == if index == stop {
                if failure { Err::<bool, (u32, u64)>((u32::MAX, u64::MAX)) }
                else { Ok::<bool, (u32, u64)>(false) }
            } else { Ok::<bool, (u32, u64)>(true) },
    {
        let mut next = state;
        next.push((index, *row));
        let result = if index == stop {
            if failure { Err((u32::MAX, u64::MAX)) } else { Ok(false) }
        } else { Ok(true) };
        (next, result)
    };
    let initial = Vec::new();
    let ghost original = initial;
    let (trace, result) = policy::visit_producer_stores(initial, &rows, &visit);
    proof {
        reveal(policy::producer_visit_prefix);
        let states = choose|states: Seq<Vec<(usize, u8)>>|
            policy::producer_visit_prefix(rows@, states, original, &visit)
                && match result {
                    Ok(true) => states.len() == rows.len() + 1 && trace == states.last(),
                    _ => states.len() <= rows.len() && visit.ensures(
                        (states.last(), (states.len() - 1) as usize,
                            &rows@[states.len() - 1]), (trace, result)),
                };
        assert(policy::producer_visit_prefix(rows@, states, original, &visit));
        assert(forall|j: int| 0 <= j < states.len() - 1 ==> #[trigger]
            visit.ensures((states[j], j as usize, &rows@[j]),
                (states[j + 1], Ok::<bool, (u32, u64)>(true))));
        assert(1 <= states.len() <= 3);
        assert(states[0]@ == Seq::<(usize, u8)>::empty());
        if states.len() >= 2 {
            producer_trace_prefix_step(rows@, states, original, &visit, 0);
            assert((&visit).ensures((states[0], 0usize, &rows@[0]),
                (states[1], Ok::<bool, (u32, u64)>(true))));
            assert(stop != 0);
            assert(states[1]@ == seq![(0usize, 17u8)]);
        }
        if states.len() == 3 {
            producer_trace_prefix_step(rows@, states, original, &visit, 1);
            assert((&visit).ensures((states[1], 1usize, &rows@[1]),
                (states[2], Ok::<bool, (u32, u64)>(true))));
            assert(stop == 2);
            assert(states[2]@ == seq![(0usize, 17u8), (1usize, 239u8)]);
        }
        match result {
            Ok(true) => {
                assert(states.len() == 3 && stop == 2);
                assert(trace@ == seq![(0usize, 17u8), (1usize, 239u8)]);
            },
            _ => {
                let index = states.len() - 1;
                assert(visit.ensures((states[index], index as usize, &rows@[index]),
                    (trace, result)));
                assert(index == stop);
                if index == 0 { assert(trace@ == seq![(0usize, 17u8)]); }
                else { assert(trace@ == seq![(0usize, 17u8), (1usize, 239u8)]); }
            },
        }
    }
    expect(trace.len() == if stop == 0 { 1 } else { 2 });
    expect(trace[0].0 == 0 && trace[0].1 == 17);
    if stop != 0 { expect(trace[1].0 == 1 && trace[1].1 == 239); }
    match result {
        Ok(value) => { expect(!failure || stop == 2); expect(value == (stop == 2)); },
        Err(error) => { expect(failure && stop < 2); expect(error.0 == u32::MAX && error.1 == u64::MAX); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn producer_visits_stop_at_the_actual_false_or_original_error() {
    producer_visit_case(0, false); producer_visit_case(1, false);
    producer_visit_case(0, true); producer_visit_case(1, true);
    producer_visit_case(2, false); producer_visit_case(2, true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn empty_producer_visit_does_not_observe_any_store() {
    let rows: Vec<u8> = Vec::new();
    let visit = |state: u8, _index: usize, _row: &u8| -> (out: (u8, Result<bool, u8>))
        ensures out == (255u8, Err::<bool, u8>(state)),
    { (255, Err(state)) };
    let (state, result) = policy::visit_producer_stores(17u8, &rows, &visit);
    expect(state == 17);
    match result { Ok(value) => expect(value), _ => expect(false), }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn single_store_adapter_preserves_value_and_full_missing_error() {
    let mut stores = Vec::new();
    stores.push((u32::MAX, u64::MAX));
    match policy::take_resolved_store(stores) {
        Ok(value) => expect(value.0 == u32::MAX && value.1 == u64::MAX), _ => expect(false),
    }
    let stores: Vec<u8> = Vec::new();
    match policy::take_resolved_store(stores) {
        Err(error) => expect(error == "retained producer store was not resolved"),
        _ => expect(false),
    }
}

fn report_scope_case(operation: &str, publication: Option<u8>,
    result: Result<(u8, u8), (u32, u64)>, expected: u8)
    requires expected <= 3,
        expected == 0 ==> operation@ == "maintain"@ && publication.is_none(),
        expected == 1 ==> operation@ == "maintain"@ && publication.is_some(),
        expected == 2 ==> operation@ != "maintain"@ && publication.is_some(),
        expected == 3 ==> operation@ != "maintain"@ && publication.is_none(),
{
    let outputs = |state: (u8, u8, u8), publication: u8|
        -> (out: ((u8, u8, u8), Result<(u8, u8), (u32, u64)>))
        ensures out.0 == (state.0, 1u8, publication), out.1 == result,
    { ((state.0, 1u8, publication), result) };
    let inputs = |state: (u8, u8, u8), publication: u8|
        -> (out: ((u8, u8, u8), Result<(u8, u8), (u32, u64)>))
        ensures out.0 == (state.0, 2u8, publication), out.1 == result,
    { ((state.0, 2u8, publication), result) };
    let caller = |state: (u8, u8, u8)|
        -> (out: ((u8, u8, u8), Result<(u8, u8), (u32, u64)>))
        ensures out.0 == (state.0, 3u8, 0u8), out.1 == result,
    { ((state.0, 3u8, 0u8), result) };
    let (state, actual) = policy::select_report_input_scope(
        (91u8, 0u8, 0u8), operation, publication, outputs, inputs, caller);
    expect(state.0 == 91);
    expect(state.1 == expected);
    match publication {
        Some(publication) => expect(state.2 == publication),
        None => expect(state.2 == 0),
    }
    if expected == 0 {
        match actual {
            Ok(None) => {},
            _ => expect(false),
        }
    } else {
        match (result, actual) {
            (Ok(scope), Ok(Some(actual))) => {
                expect(actual.0 == scope.0);
                expect(actual.1 == scope.1);
            },
            (Err(error), Err(actual)) => {
                expect(actual.0 == error.0);
                expect(actual.1 == error.1);
            },
            _ => expect(false),
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn maintenance_retains_published_outputs_and_preserves_their_original_result() {
    report_scope_case("maintain", Some(0), Ok((17, 39)), 1);
    report_scope_case("maintain", Some(255), Err((u32::MAX, u64::MAX)), 1);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn unpublished_maintenance_calls_no_input_or_output_scope_even_on_callback_error() {
    report_scope_case("maintain", None, Ok((17, 39)), 0);
    report_scope_case("maintain", None, Err((u32::MAX, u64::MAX)), 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn ordinary_published_activity_retains_only_its_publication_inputs() {
    proof {
        reveal_strlit("use"); reveal_strlit("bootstrap"); reveal_strlit("maintain");
        assert("use"@.len() != "maintain"@.len());
        assert("bootstrap"@.len() != "maintain"@.len());
    }
    report_scope_case("use", Some(0), Ok((17, 39)), 2);
    report_scope_case("bootstrap", Some(255), Err((u32::MAX, u64::MAX)), 2);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn ordinary_unpublished_activity_retains_the_original_caller_inputs() {
    proof {
        reveal_strlit("maintain"); reveal_strlit(""); reveal_strlit("maintain\0");
        reveal_strlit("Maintain"); reveal_strlit("维护");
        assert(""@.len() != "maintain"@.len());
        assert("maintain\0"@.len() != "maintain"@.len());
        assert("Maintain"@[0] != "maintain"@[0]);
        assert("维护"@.len() != "maintain"@.len());
    }
    report_scope_case("", None, Ok((17, 39)), 3);
    report_scope_case("maintain\0", None, Err((u32::MAX, u64::MAX)), 3);
    report_scope_case("Maintain", None, Ok((255, 0)), 3);
    report_scope_case("维护", None, Err((0, 0)), 3);
}




#[cfg(verus_keep_ghost)]
fn standalone_report_owner_requires_each_publication_field(path: &str, token: &str,
    operation: &str, other: &str)
    requires path@ != other@, token@ != other@, operation@ != other@,
        other@ != "chrono-worktree-report/v1"@,
{
    let schema = "chrono-worktree-report/v1";
    expect(policy::report_owner_matches(schema, true, path, path, token, token, operation, operation));
    expect(!policy::report_owner_matches(other, true, path, path, token, token, operation, operation));
    expect(!policy::report_owner_matches(schema, false, path, path, token, token, operation, operation));
    expect(!policy::report_owner_matches(schema, true, path, other, token, token, operation, operation));
    expect(!policy::report_owner_matches(schema, true, path, path, token, other, operation, operation));
    expect(!policy::report_owner_matches(schema, true, path, path, token, token, operation, other));
}

pub(crate) fn expect(actual: bool)
    requires actual,
{
    if !actual { panic!(); }
}

#[cfg(verus_keep_ghost)]
fn live_paths_require_a_write_with_a_matching_resource() {
    let empty: [u8; 0] = [];
    let left = [7u8];
    let unrelated = [5u8, 6];
    let multiple = [4u8, 7, 7];
    let matches = |a: &u8, b: &u8| -> (same: bool)
        ensures same == (*a == *b)
    { *a == *b };
    assert(!matches.ensures((&left@[0], &multiple@[1]), false));
    assert(!matches.ensures((&multiple@[1], &left@[0]), false));
    expect(!policy::operation_scopes::conflicting_resources(&left, &empty, &multiple, &empty, matches));
    expect(!policy::operation_scopes::conflicting_resources(&empty, &left, &empty, &unrelated, matches));
    expect(policy::operation_scopes::conflicting_resources(&empty, &left, &multiple, &empty, matches));
    expect(policy::operation_scopes::conflicting_resources(&multiple, &empty, &empty, &left, matches));
    expect(policy::operation_scopes::conflicting_resources(&empty, &multiple, &empty, &left, matches));
    expect(!policy::operation_scopes::conflicting_resources(&empty, &empty, &empty, &empty, matches));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn current_main_cache_custody_requires_a_released_matching_declaration() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("active"); reveal_strlit("terminal"); reveal_strlit("");
        reveal_strlit("chrono-main-cache-custody/v1"); reveal_strlit("h"); reveal_strlit("hh");
        assert("active"@.len() != "terminal"@.len());
        assert(""@.len() != "chrono-main-cache-custody/v1"@.len());
        assert("h"@.len() != "hh"@.len());
    }
    let schema = "chrono-main-cache-custody/v1";
    expect(policy::main_cache_target(true, "active", true));
    expect(!policy::main_cache_target(false, "active", true));
    expect(!policy::main_cache_target(true, "terminal", true));
    expect(!policy::main_cache_target(true, "active", false));
    expect(policy::current_main_custody(schema, true, "h", "h", true, true, 1));
    expect(!policy::current_main_custody("", true, "h", "h", true, true, 1));
    expect(!policy::current_main_custody(schema, false, "h", "h", true, true, 1));
    expect(!policy::current_main_custody(schema, true, "hh", "h", true, true, 1));
    expect(!policy::current_main_custody(schema, true, "h", "h", false, true, 1));
    expect(!policy::current_main_custody(schema, true, "h", "h", true, false, 1));
    expect(!policy::current_main_custody(schema, true, "h", "h", true, true, 0));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cache_custody_rejects_repeated_or_unregistered_outputs_and_generation_overflow() {
    expect(policy::custody_paths(3, 3, true));
    expect(!policy::custody_paths(3, 2, true));
    expect(!policy::custody_paths(3, 3, false));
    expect(policy::custody_generation(0).unwrap() == 1);
    expect(policy::custody_generation(u64::MAX - 1).unwrap() == u64::MAX);
    expect(policy::custody_generation(u64::MAX).is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn protected_drain_targets_require_ownership_and_a_cache_only_exception() {
    use policy::DrainTarget::*;
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("active"); reveal_strlit("terminal");
        assert("active"@.len() == 6 && "terminal"@.len() == 8);
    }
    expect(policy::active_cache("active", true));
    expect(!policy::active_cache("active", false));
    expect(!policy::active_cache("terminal", true));

    expect(matches!(policy::drain_target(true, false, true, true, true), UnknownOwner));
    expect(matches!(policy::drain_target(true, false, false, false, false), UnknownOwner));
    expect(matches!(policy::drain_target(true, true, true, true, false), ExcludedPath));
    expect(matches!(policy::drain_target(true, true, true, false, true), ExcludedPath));
    expect(matches!(policy::drain_target(false, false, true, false, false), ExcludedPath));
    expect(matches!(policy::drain_target(true, true, true, true, true), AcquireLease));
    expect(matches!(policy::drain_target(true, true, false, false, false), AcquireLease));
    expect(matches!(policy::drain_target(false, true, false, false, false), AcquireLease));
    expect(matches!(policy::drain_target(false, false, false, false, false), Unowned));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn real_lease_result_and_unresolved_uses_control_drain() {
    use policy::DrainLease::*;
    expect(matches!(policy::drain_lease::<u64,u16>(Ok(Some(u64::MAX))), Held(value) if value == u64::MAX));
    expect(matches!(policy::drain_lease::<u64,u16>(Ok(None)), Busy));
    expect(matches!(policy::drain_lease::<u64,u16>(Err(51)), Failed(error) if error == 51));
    expect(policy::drain_uses_released(0));
    expect(!policy::drain_uses_released(1));
    expect(!policy::drain_uses_released(usize::MAX));
}

fn expect_source(actual: policy::AdoptedPolicySource, expected: policy::AdoptedPolicySource)
    requires actual == expected,
{
    use policy::AdoptedPolicySource::*;
    expect(match (actual, expected) {
        (ImportedOriginal, ImportedOriginal) | (Current, Current)
        | (RetainedTarget, RetainedTarget) => true,
        _ => false,
    });
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn imported_original_precedes_target_binding_and_explicit_migration_supersedes_it() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("import"); reveal_strlit("birth"); reveal_strlit("import\0");
        reveal_strlit("old"); reveal_strlit("new");
        assert("old"@[0] != "new"@[0]);
        assert("import"@.len() == 6 && "birth"@.len() == 5 && "import\0"@.len() == 7);
    }
    expect(policy::imported_policy_required("import", false));
    expect(!policy::imported_policy_required("import", true));
    expect(!policy::imported_policy_required("birth", false));
    expect(!policy::imported_policy_required("import\0", false));
    use policy::AdoptedPolicySource::*;
    expect_source(policy::adopted_policy_source("import", false, "old", "old", "old", "old"), ImportedOriginal);
    expect_source(policy::adopted_policy_source("import", false, "old", "new", "old", "new"), ImportedOriginal);
    expect_source(policy::adopted_policy_source("import", true, "old", "old", "old", "old"), Current);
    expect_source(policy::adopted_policy_source("import", true, "old", "new", "old", "old"), RetainedTarget);
    expect_source(policy::adopted_policy_source("import", true, "old", "old", "old", "new"), RetainedTarget);
    expect_source(policy::adopted_policy_source("birth", false, "old", "old", "old", "old"), Current);
    expect_source(policy::adopted_policy_source("birth", false, "old", "new", "old", "old"), RetainedTarget);
    expect_source(policy::adopted_policy_source("birth", true, "old", "old", "old", "new"), RetainedTarget);
    expect_source(policy::adopted_policy_source("import\0", false, "old", "old", "old", "old"), Current);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn present_import_restoration_requires_explicit_maintenance_and_managed_originals() {
    expect(policy::restore_present_import(true, true, true));
    expect(!policy::restore_present_import(false, true, true));
    expect(!policy::restore_present_import(true, false, true));
    expect(!policy::restore_present_import(true, true, false));
    expect(!policy::restore_present_import(false, false, false));
}




#[cfg_attr(not(verus_keep_ghost), test)]
fn terminal_linked_work_releases_reusable_outputs_without_a_main_release_request() {
    expect(policy::reusable_release(true, false, 0, None));
    expect(policy::reusable_release(true, false, 7, None));
    expect(policy::reusable_release(true, false, u64::MAX, None));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn qualified_expiry_releases_reusable_outputs_without_finishing_work() {
    expect(policy::reusable_release(false, true, 0, None));
    expect(policy::reusable_release(false, true, 7, None));
    expect(policy::reusable_release(false, true, 8, Some(7)));
    expect(policy::reusable_release(false, true, u64::MAX, None));
}

fn expect_index_change(actual: Result<bool, &str>, changed: bool)
    requires actual == Ok::<bool, &str>(changed),
{
    match actual { Ok(value) => expect(value == changed), Err(_) => expect(false) }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_classification_preserves_staged_work() {
    proof {
        reveal_strlit("100644"); reveal_strlit("100755");
        reveal_strlit("blob-one"); reveal_strlit("blob-two");
        assert("100644"@[3] != "100755"@[3]);
        assert("blob-one"@[5] != "blob-two"@[5]);
        reveal_strlit("0"); reveal_strlit("1"); reveal_strlit("2"); reveal_strlit("3"); reveal_strlit("4");
        assert("1"@[0] != "0"@[0]);
        assert("2"@[0] != "0"@[0]);
        assert("3"@[0] != "0"@[0]);
        assert("4"@[0] != "0"@[0]);
        assert("4"@[0] != "1"@[0]);
        assert("4"@[0] != "2"@[0]);
        assert("4"@[0] != "3"@[0]);
    }
    let tree_entry = Some(("100644", "blob-one"));
    expect_index_change(policy::index_entry_changed("0", "100644", "blob-one", tree_entry), false);
    expect_index_change(policy::index_entry_changed("0", "100755", "blob-one", tree_entry), true);
    expect_index_change(policy::index_entry_changed("0", "100644", "blob-two", tree_entry), true);
    expect_index_change(policy::index_entry_changed("0", "100644", "blob-one", None), true);
    expect_index_change(policy::index_entry_changed("1", "100644", "blob-one", tree_entry), true);
    expect_index_change(policy::index_entry_changed("2", "100644", "blob-one", tree_entry), true);
    expect_index_change(policy::index_entry_changed("3", "100644", "blob-one", tree_entry), true);
    match policy::index_entry_changed("4", "100644", "blob-one", tree_entry) {
        Err(message) => expect(message == "invalid Git index stage"),
        Ok(_) => expect(false),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retained_reference_recovery_queries_only_permitted_advances() {
    match policy::retained_reference_ancestor_required(true, false) {
        Ok(query) => expect(!query),
        Err(_) => expect(false),
    }
    match policy::retained_reference_ancestor_required(true, true) {
        Ok(query) => expect(!query),
        Err(_) => expect(false),
    }
    match policy::retained_reference_ancestor_required(false, true) {
        Ok(query) => expect(query),
        Err(_) => expect(false),
    }
    expect(policy::retained_reference_ancestor_required(false, false).is_err());
}

pub(crate) fn expect_stage(actual: policy::CleanupStage, expected: policy::CleanupStage)
    requires actual == expected,
{
    use policy::CleanupStage::*;
    let equal = match (actual, expected) {
        (Pending, Pending) | (InProgress, InProgress)
        | (WaitingForConsumers, WaitingForConsumers) | (Retained, Retained)
        | (Failed, Failed) | (CachesReleased, CachesReleased) | (Disposed, Disposed) => true,
        _ => false,
    };
    expect(equal);
}

fn expect_cleanup_outcome(out: policy::CleanupOutcome, cache: bool, cleaned: bool,
    stage: policy::CleanupStage)
    requires out.cache == cache, out.cleaned == cleaned, out.stage == stage,
{
    expect(out.cache == cache);
    expect(out.cleaned == cleaned);
    expect_stage(out.stage, stage);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn terminal_cache_results_preserve_completion_and_actual_removal_priority() {
    use policy::CleanupStage::*;
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("active"); reveal_strlit("terminal"); reveal_strlit("cleaned");
        reveal_strlit("failed"); reveal_strlit("verified-absent"); reveal_strlit("already-absent");
        reveal_strlit("preserved"); reveal_strlit("");
        reveal_strlit("reusable-source-preserved");
        reveal_strlit("no-disposable-output-retained-checkout");
        reveal_strlit("expired-checkout-verified-absent-source-branches-retained");
        assert("active"@.len() != "terminal"@.len());
        assert("failed"@.len() != "cleaned"@.len());
        assert("preserved"@.len() != "verified-absent"@.len());
        assert("preserved"@.len() != "already-absent"@.len());
        assert("reusable-source-preserved"@.len()
            != "expired-checkout-verified-absent-source-branches-retained"@.len());
    }
    let terminal = policy::observed_cleanup_result(false, "terminal",
        Some("reusable-source-preserved"), Some("cleaned"), Some("preserved"));
    expect_cleanup_outcome(terminal, true, true, Retained);
    let no_effect = policy::observed_cleanup_result(false, "active",
        Some("no-disposable-output-retained-checkout"), Some("cleaned"), Some("preserved"));
    expect_cleanup_outcome(no_effect, true, true, CachesReleased);
    let no_effect_terminal = policy::observed_cleanup_result(false, "terminal",
        Some("no-disposable-output-retained-checkout"), Some("cleaned"), Some("preserved"));
    expect_cleanup_outcome(no_effect_terminal, true, true, Retained);
    let pending = policy::observed_cleanup_result(true, "active",
        Some("reusable-source-preserved"), Some("cleaned"), Some("verified-absent"));
    expect_cleanup_outcome(pending, true, true, CachesReleased);
    let removed = policy::observed_cleanup_result(true, "terminal",
        Some("reusable-source-preserved"), Some("cleaned"), Some("verified-absent"));
    expect_cleanup_outcome(removed, true, true, Disposed);
    let already_absent = policy::observed_cleanup_result(false, "terminal",
        Some("reusable-source-preserved"), Some("cleaned"), Some("already-absent"));
    expect_cleanup_outcome(already_absent, true, true, Disposed);
    let failed = policy::observed_cleanup_result(true, "terminal",
        Some("reusable-source-preserved"), Some("failed"), Some("verified-absent"));
    expect_cleanup_outcome(failed, true, false, Failed);
    let expired = policy::observed_cleanup_result(true, "active",
        Some("expired-checkout-verified-absent-source-branches-retained"), Some("cleaned"),
        Some("verified-absent"));
    expect_cleanup_outcome(expired, false, true, Disposed);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cleanup_observations_keep_missing_unknown_and_complete_text_distinct() {
    use policy::CleanupStage::*;
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit(""); reveal_strlit("terminal"); reveal_strlit("cleaned");
        reveal_strlit("verified-absent"); reveal_strlit("already-absent");
        reveal_strlit("reusable-source-preserved");
        reveal_strlit("no-disposable-output-retained-checkout");
        reveal_strlit("expired-checkout-verified-absent-source-branches-retained");
        reveal_strlit("unknown λ\0\n"); reveal_strlit("terminal\0");
        reveal_strlit("cleaned\0"); reveal_strlit("verified-absent\n");
        reveal_strlit("reusable-source-preserved\0");
        reveal_strlit("expired-checkout-verified-absent-source-branches-retained\n");
        assert(""@.len() != "reusable-source-preserved"@.len());
        assert(""@.len() != "expired-checkout-verified-absent-source-branches-retained"@.len());
        assert(""@.len() != "cleaned"@.len());
        assert(""@.len() != "verified-absent"@.len());
        assert(""@.len() != "already-absent"@.len());
        assert("unknown λ\0\n"@.len() != "terminal"@.len());
        assert("terminal\0"@.len() != "terminal"@.len());
        assert("cleaned\0"@.len() != "cleaned"@.len());
        assert("verified-absent\n"@.len() != "verified-absent"@.len());
        assert("verified-absent\n"@.len() != "already-absent"@.len());
        assert("reusable-source-preserved\0"@.len() != "reusable-source-preserved"@.len());
        assert("expired-checkout-verified-absent-source-branches-retained\n"@.len()
            != "expired-checkout-verified-absent-source-branches-retained"@.len());
    }
    let missing = policy::observed_cleanup_result(false, "terminal", None, None, None);
    expect_cleanup_outcome(missing, false, false, Failed);
    let pending = policy::observed_cleanup_result(true, "unknown λ\0\n", None,
        Some("cleaned"), None);
    expect_cleanup_outcome(pending, true, true, CachesReleased);
    let terminal = policy::observed_cleanup_result(true, "terminal", None,
        Some("cleaned"), None);
    expect_cleanup_outcome(terminal, true, true, Retained);
    let empty = policy::observed_cleanup_result(false, "", Some(""), Some("cleaned"), Some(""));
    expect_cleanup_outcome(empty, false, true, Retained);
    let age_suffix = policy::observed_cleanup_result(false, "terminal",
        Some("reusable-source-preserved\0"), Some("cleaned"), Some("verified-absent\n"));
    expect_cleanup_outcome(age_suffix, false, true, Retained);
    let expired_suffix = policy::observed_cleanup_result(true, "terminal\0",
        Some("expired-checkout-verified-absent-source-branches-retained\n"),
        Some("cleaned"), Some("verified-absent"));
    expect_cleanup_outcome(expired_suffix, true, true, CachesReleased);
    let status_suffix = policy::observed_cleanup_result(true, "terminal", None,
        Some("cleaned\0"), Some("already-absent"));
    expect_cleanup_outcome(status_suffix, true, false, Failed);
}

// A cursor that advances exactly one place cannot skip a fixed enrollment.
fn visit_fixed_enrollment(position: usize, target: usize, count: usize) -> (steps: usize)
    requires position <= target < count,
    ensures steps as int == target as int - position as int + 1,
    decreases target - position,
{
    let next = policy::next_enrollment(position, count).unwrap();
    if position == target { return 1; }
    1 + visit_fixed_enrollment(next, target, count)
}

// The first observation is the round's frozen snapshot. Each next observation
// is the corresponding row's visit, including the cost of all preceding work.
proof fn bounded_visits(times: Seq<int>, index: int, per_row: int)
    requires 0 <= index < times.len(), 0 <= per_row,
        forall|i: int| 1 <= i <= index ==> 0 <= #[trigger] times[i] - times[i - 1] <= per_row,
    ensures times[0] <= times[index] <= times[0] + index * per_row,
    decreases index,
{
    if index > 0 {
        bounded_visits(times, index - 1, per_row);
        assert(0 <= times[index] - times[index - 1] <= per_row);
        assert(index * per_row == (index - 1) * per_row + per_row) by(nonlinear_arith);
    }
}

// Each completed round reports path absence and conflicting Git registrations.
// The first eligible, successfully disposed row yields both physical postconditions.
// Other rounds may preserve the directory for any finite prefix.
proof fn remains_absent(observations: Seq<(bool, bool)>, first: int, later: int)
    requires 0 <= first <= later < observations.len(), observations[first] == (true, false),
        forall|i: int| first < i <= later && observations[i - 1] == (true, false)
            ==> #[trigger] observations[i] == (true, false),
    ensures observations[later] == (true, false),
    decreases later - first,
{
    if later > first {
        remains_absent(observations, first, later - 1);
        assert(observations[later - 1] == (true, false));
    }
}

fn expired_cache_cleanup_bound(ready: u128, wake: u128, visit: u128, finish: u128,
    interval: u64, per_row: u64, effect: u64, target: usize, count: usize,
    reuse: u64, delete: u64, Ghost(times): Ghost<Seq<int>>,
    path_absent: bool, registration_conflict: bool)
    -> (removed: bool)
    requires target < count, reuse < delete, ready as int > delete as int * 1_000_000_000,
        ready <= wake, visit <= finish, wake as int - ready as int <= interval as int,
        times.len() > target as int + 1, times[0] == wake, times[target as int + 1] == visit,
        forall|i: int| 1 <= i <= target as int + 1 ==> 0 <= #[trigger] times[i] - times[i - 1] <= per_row,
        finish as int - visit as int <= effect as int,
    ensures removed == (path_absent && !registration_conflict),
        finish as int <= ready as int + interval as int
            + (target as int + 1) * per_row as int + effect as int,
{
    let steps = visit_fixed_enrollment(0, target, count);
    proof { bounded_visits(times, steps as int, per_row as int); }
    expired_active_enrollment_is_selected(visit, reuse, delete);
    policy::removed_checkout(path_absent, registration_conflict)
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn last_enrollment_is_visited_and_expiry_has_a_bounded_round() {
    let steps = visit_fixed_enrollment(0, 3, 4);
    expect(steps == 4);
    expect(policy::removed_checkout(true, false));
    expect(!policy::removed_checkout(false, false));
    expect(!policy::removed_checkout(true, true));
    expect(policy::next_enrollment(4, 4).is_none());
    let ghost times = seq![3_000_000_010int, 3_000_000_020, 3_000_000_030, 3_000_000_040, 3_000_000_050];
    assert forall|i:int| 1 <= i <= 4 implies 0 <= #[trigger] times[i] - times[i - 1] <= 10 by {
        assert(i == 1 || i == 2 || i == 3 || i == 4);
    }
    expect(expired_cache_cleanup_bound(3_000_000_001, 3_000_000_010, 3_000_000_050,
        3_000_000_060, 10, 10, 10, 3, 4, 1, 3, Ghost(times), true, false));
}

// A maintenance visit observes this still-active enrollment with no pending cache.
fn expired_active_enrollment_is_selected(elapsed_nanos: u128, reuse: u64, delete: u64)
    requires reuse < delete, elapsed_nanos as int > delete as int * 1_000_000_000,
{
    let reusable = policy::age_window_passed(elapsed_nanos, reuse, delete, false);
    let expired = policy::age_window_passed(elapsed_nanos, reuse, delete, true);
    let selected = policy::select_drain("active", false, true, false, reusable);
    expect(reusable && expired && selected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn age_policy_requires_kernel_ownership_ordered_windows_and_a_trailing_slash() {
    let saved: [u8; 2] = [114, 47];
    let unterminated: [u8; 1] = [114];
    let empty: [u8; 0] = [];
    expect(policy::admits_age_policy(true, 1, 2, &saved));
    expect(policy::admits_age_policy(true, u64::MAX - 1, u64::MAX, &saved));
    expect(!policy::admits_age_policy(false, 1, 2, &saved));
    expect(!policy::admits_age_policy(true, 0, 2, &saved));
    expect(!policy::admits_age_policy(true, 2, 2, &saved));
    expect(!policy::admits_age_policy(true, 3, 2, &saved));
    expect(!policy::admits_age_policy(true, 1, 2, &unterminated));
    expect(!policy::admits_age_policy(true, 1, 2, &empty));
}

#[cfg(verus_keep_ghost)]
fn observation_at_the_threshold_waits_and_one_nanosecond_later_is_due() {
    let on_reuse = policy::age_window_passed(23_000_000_000, 23, 24, false);
    let past_reuse = policy::age_window_passed(23_000_000_001, 23, 24, false);
    let on_delete = policy::age_window_passed(24_000_000_000, 23, 24, true);
    expect(!on_reuse && past_reuse && !on_delete);
    expired_active_enrollment_is_selected(24_000_000_001, 23, 24);
    expired_active_enrollment_is_selected(u128::MAX, 0, u64::MAX);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn terminal_and_released_retained_work_remain_discoverable() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("terminal"); reveal_strlit("retained");
        assert("terminal"@[0] != "retained"@[0]);
    }
    let terminal = policy::select_cleanup("terminal", false, false, false);
    let retry = policy::select_cleanup("retained", false, true, false);
    let ordinary = policy::select_cleanup("retained", false, false, false);
    let limited = policy::select_cleanup("retained", false, true, true);
    expect(terminal && retry && !ordinary && !limited);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn active_unknown_and_disposed_work_never_gain_terminal_authority() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("active"); reveal_strlit("unknown");
        reveal_strlit("disposed"); reveal_strlit("terminal"); reveal_strlit("retained");
        assert("active"@.len() == 6 && "unknown"@.len() == 7);
        assert("disposed"@.len() == 8 && "terminal"@.len() == 8 && "retained"@.len() == 8);
        assert("disposed"@[0] != "terminal"@[0]);
        assert("disposed"@[0] != "retained"@[0]);
    }
    let active = policy::select_cleanup("active", false, true, false);
    let cache = policy::select_cleanup("active", true, false, false);
    let unknown = policy::select_cleanup("unknown", true, true, false);
    let disposed = policy::select_cleanup("disposed", true, true, false);
    expect(!active && cache && !unknown && !disposed);
}







#[cfg_attr(not(verus_keep_ghost), test)]
fn explicit_import_preserves_external_branch_names_and_birth_keeps_its_rule() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("birth"); reveal_strlit("import"); reveal_strlit("unknown");
        assert("birth"@.len() == 5 && "import"@.len() == 6 && "unknown"@.len() == 7);
    }
    let named_birth = policy::accepts_enrollment_branch("birth", true);
    let other_birth = policy::accepts_enrollment_branch("birth", false);
    let named_import = policy::accepts_enrollment_branch("import", true);
    let other_import = policy::accepts_enrollment_branch("import", false);
    let unknown_named = policy::accepts_enrollment_branch("unknown", true);
    let unknown_other = policy::accepts_enrollment_branch("unknown", false);
    expect(named_birth && !other_birth && named_import && other_import
        && !unknown_named && !unknown_other);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cleanup_of_an_import_uses_its_enrollment_and_explicit_cleanup_keeps_the_prefix_rule() {
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal_strlit("import"); reveal_strlit("birth"); reveal_strlit("explicit");
        assert("import"@.len() == 6 && "birth"@.len() == 5 && "explicit"@.len() == 8);
    }
    let imported = policy::accepts_cleanup_branch("import", false);
    let named_import = policy::accepts_cleanup_branch("import", true);
    let other_birth = policy::accepts_cleanup_branch("birth", false);
    let other_explicit = policy::accepts_cleanup_branch("explicit", false);
    let named_explicit = policy::accepts_cleanup_branch("explicit", true);
    expect(imported && named_import && !other_birth && !other_explicit && named_explicit);
}


}

#[cfg(verus_keep_ghost)]
verus! {
fn observed_reference_contract<'a>(head: &'a str, retained: &'a str, branch: &str, target: &str, other: &str)
    requires branch@ != target@, other@ != branch@, other@ != target@,
{
    use policy::{Advertised, already_absent, record_ref, retained_branch, single_endpoint};
    let actual = single_endpoint(Some(target), None, target);
    assert(actual);
    let actual = single_endpoint(Some(target), Some(target), target);
    assert(!actual);
    let actual = single_endpoint(Some(other), None, target);
    assert(!actual);
    let actual = single_endpoint(None, None, target);
    assert(!actual);
    let initial = Advertised { branch: None, target: None };
    let first = record_ref(initial, retained, target, branch, target).unwrap();
    let selected = record_ref(first, head, branch, branch, target).unwrap();
    let actual = retained_branch(selected, retained);
    assert(actual == Ok::<Option<&str>, &str>(Some(head)));
    let selected = Advertised { branch: Some(head), target: Some(retained) };
    let actual = record_ref(selected, head, branch, branch, target);
    assert(actual.is_err());
    let selected = Advertised { branch: None, target: Some(retained) };
    let actual = record_ref(selected, head, other, branch, target);
    assert(actual.is_err());
    let missing = Advertised { branch: Some(head), target: None };
    let actual = retained_branch(missing, retained);
    assert(actual.is_err());
    let actual = already_absent(Some(head), head, false);
    assert(actual == Ok::<bool, &str>(false));
    let actual = already_absent(None, head, true);
    assert(actual == Ok::<bool, &str>(true));
    let actual = already_absent(None, head, false);
    assert(actual.is_err());
}
}
