//! Opt-in lifecycle cleanup with explicit terminal and kernel-quiescent cache phases.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
#[path = "automatic/owner_deployment.rs"]
mod owner_deployment;
pub use owner_deployment::{absent_attachment_conflict, known_absent_enrollment};

verus! {

fn linked_attachment(regular:bool) -> (out:Result<(),&'static str>)
    ensures if regular {out.is_ok()} else {out==Err::<(),&str>("only an existing linked worktree can enroll")},
{ if regular {Ok(())} else {Err("only an existing linked worktree can enroll")} }

fn policy_bytes_or_missing<T>(read:Result<T,(bool,String)>) -> (out:Result<Option<T>,String>)
    ensures match read {
        Ok(t)=>out==Ok::<Option<T>,String>(Some(t)),
        Err((missing,e))=>out==if missing {Ok(None)} else {Err(e)},
    },
{
    match read {Ok(t)=>Ok(Some(t)),Err((true,_))=>Ok(None),Err((false,e))=>Err(e)}
}


fn protect_coordinator(different:bool,held:bool) -> (acquire:bool)
    ensures acquire==(different && !held),
{ different && !held }

fn mapped_inputs<T,U,F>(source:Option<T>,open:F) -> (out:Result<Option<U>,String>)
    where F:FnOnce(T)->Result<U,String>,
    requires source.is_some() ==> open.requires((source->Some_0,)),
    ensures match source {
        None=>out==Ok::<Option<U>,String>(None),
        Some(t)=>match out {Err(e)=>open.ensures((t,),Err(e)),Ok(Some(u))=>open.ensures((t,),Ok(u)),Ok(None)=>false},
    },
{
    match source {None=>Ok(None),Some(t)=>Ok(Some(open(t)?))}
}

pub fn live_policy(original:bool,imported:bool) -> (actions:(bool,bool))
    ensures actions.0==(!original || imported), actions.1==original,
{ (!original || imported,original) }

fn managed_import<F>(imported:bool,maintenance:bool,adopted:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires imported && maintenance ==> adopted.requires(()),
    ensures if imported && maintenance {adopted.ensures((),out)} else {out==Ok::<bool,String>(false)},
{ Ok(imported && maintenance && adopted()?) }

fn restore_missing<F>(present:bool,restore:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires !present ==> restore.requires(()),
    ensures if present {out.is_ok()} else {restore.ensures((),out)},
{ if present {Ok(())} else {restore()} }


fn tracked_cleanup(inside:bool,state:bool) -> (ok:bool)
    ensures ok==(inside && !state),
{ inside && !state }

pub fn policy_format(schema:&str,state:bool,slash:bool,branch:bool) -> (out:Result<bool,&'static str>)
    ensures if state && slash && branch && (schema@=="chrono-worktree-automatic-cleanup/v1"@ ||
        schema@=="chrono-worktree-automatic-cleanup/v2"@) {
            out==Ok::<bool,&str>(schema@=="chrono-worktree-automatic-cleanup/v2"@)
        } else {out==Err::<bool,&str>("invalid automatic cleanup policy")},
{
    let kernel=schema=="chrono-worktree-automatic-cleanup/v2";
    if !state || !slash || !branch || (!kernel && schema!="chrono-worktree-automatic-cleanup/v1") {
        return Err("invalid automatic cleanup policy");
    }
    Ok(kernel)
}

fn policy_features(kernel:bool,cache:bool,producers:bool) -> (out:Result<(),&'static str>)
    ensures if !kernel && cache {out==Err::<(),&str>("main cache ownership requires kernel cleanup v2")}
        else if !kernel && producers {out==Err::<(),&str>("retained producer references require kernel cleanup v2")}
        else {out.is_ok()},
{
    if !kernel && cache { return Err("main cache ownership requires kernel cleanup v2"); }
    if !kernel && producers {return Err("retained producer references require kernel cleanup v2");}
    Ok(())
}

fn bounded_history(kernel:bool,entries:bool,bytes:bool) -> (ok:bool)
    ensures ok==(kernel && entries && bytes),
{ kernel && entries && bytes }

fn producer_collision(other:bool,below:bool,above:bool) -> (overlap:bool)
    ensures overlap==(other && (below || above)),
{ other && (below || above) }

fn artifact_member<F>(directory:bool,insert:F) -> (valid:bool)
    where F:FnOnce()->bool,
    requires directory ==> insert.requires(()),
    ensures if directory {insert.ensures((),valid)} else {!valid},
{ directory && insert() }

fn direct_branch(status:i32) -> (ok:bool)
    ensures ok==(status==1),
{ status==1 }

pub fn anchor_files<C,P>(head:bool,config:C,policy:P) -> (out:Result<bool,String>)
    where C:FnOnce()->Result<bool,String>, P:FnOnce()->Result<bool,String>,
    requires head ==> config.requires(()), policy.requires(()),
    ensures if !head {out==Ok::<bool,String>(false)}
        else {(out.is_err() && config.ensures((),Err(out->Err_0))) ||
            (out==Ok::<bool,String>(false) && config.ensures((),Ok(false))) ||
            (config.ensures((),Ok(true)) && policy.ensures((),out))},
{ Ok(head && config()? && policy()?) }

fn common_repository<F>(local:bool,same:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires !local ==> same.requires(()),
    ensures if local {out==Ok::<bool,String>(true)} else {same.ensures((),out)},
{ Ok(local || same()?) }


pub fn namespace_write<W,R>(present:bool,write:W,identical:R) -> (out:Result<(),String>)
    where W:FnOnce()->Result<(),String>, R:FnOnce()->bool,
    requires !present ==> write.requires(()), identical.requires(()),
    ensures if present {out.is_ok()} else {
        exists|attempt:Result<(),String>| #[trigger] write.ensures((),attempt) &&
            match attempt {
                Ok(())=>out.is_ok(),
                Err(e)=>(out.is_ok() && identical.ensures((),true)) ||
                    (out==Err::<(),String>(e) && identical.ensures((),false)),
            }
    },
{
    if present {return Ok(());}
    let attempt=write();
    assert(write.ensures((),attempt));
    match attempt {
        Ok(())=>Ok(()),
        Err(e)=>if identical() {Ok(())} else {Err(e)},
    }
}

fn namespace_available(ledger:bool,owner:bool) -> (ok:bool)
    ensures ok==(!ledger && !owner),
{ !ledger && !owner }

fn literal_path(absolute:bool,invalid:bool) -> (ok:bool)
    ensures ok==(absolute && !invalid),
{ absolute && !invalid }

fn stable_path<F>(absent:bool,same:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires !absent ==> same.requires(()),
    ensures if absent {out==Ok::<bool,String>(true)} else {same.ensures((),out)},
{ if absent {Ok(true)} else {same()} }

fn attachment_id<T,F>(link:bool,read:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires !link ==> read.requires(()),
    ensures if link {out.is_err() && out->Err_0@=="attachment must not be a symlink"@}
        else {read.ensures((),out)},
{
    if link {return Err("attachment must not be a symlink".to_string());}
    read()
}

fn main_directory<F>(directory:bool,same:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires directory ==> same.requires(()),
    ensures if directory {same.ensures((),out)} else {out==Ok::<bool,String>(false)},
{ if directory {same()} else {Ok(false)} }

pub fn persist_record<T,W,S,P>(file:T,immutable:bool,write:W,sync:S,persist:P) -> (out:Result<(),String>)
    where W:FnOnce(T)->Result<T,String>, S:FnOnce(T)->Result<T,String>, P:FnOnce(T,bool)->Result<(),String>,
    requires write.requires((file,)), forall|t:T| sync.requires((t,)), forall|t:T| persist.requires((t,immutable)),
    ensures (out.is_err() && write.ensures((file,),Err(out->Err_0))) ||
        (exists|w:T| #[trigger] write.ensures((file,),Ok(w)) &&
            ((out.is_err() && sync.ensures((w,),Err(out->Err_0))) ||
            (exists|s:T| #[trigger] sync.ensures((w,),Ok(s)) && persist.ensures((s,immutable),out)))),
{
    persist(sync(write(file)?)?,immutable)
}

pub fn process_stream(actual:&str,expected:&str,length:u64,size:u64) -> (ok:bool)
    ensures ok==(actual@==expected@ && length==size),
{ actual==expected && length==size }

fn recorded_file<T,P,N,D>(publication:Option<T>,published:P,native:N,durable:D) -> (out:Result<(),String>)
    where P:FnOnce(T)->Result<(),String>, N:FnOnce()->Result<(),String>, D:FnOnce()->Result<(),String>,
    requires publication.is_some() ==> published.requires((publication->Some_0,)),
        publication.is_none() ==> native.requires(()), durable.requires(()),
    ensures match publication {
        Some(t)=>(out.is_err() && published.ensures((t,),out)) ||
            (published.ensures((t,),Ok(())) && durable.ensures((),out)),
        None=>(out.is_err() && native.ensures((),out)) ||
            (native.ensures((),Ok(())) && durable.ensures((),out)),
    },
{
    match publication {Some(t)=>published(t)?,None=>native()?}
    durable()
}


#[verifier::prophetic]
pub open spec fn admission_handoff_result<S, H, R, P>(initial: S,
    handoff: H, reload: R, protect: P, out: (S, Result<(), String>)) -> bool
    where H: FnOnce(S) -> (S, Result<(), String>),
        R: FnOnce(S, String) -> (S, Result<(), String>),
        P: FnOnce(S) -> (S, Result<(), String>),
{
    exists|attempted: S, result: Result<(), String>|
        #[trigger] handoff.ensures((initial,), (attempted, result))
        && match result {
            Ok(()) => protect.ensures((attempted,), out),
            Err(error) => exists|restored: S, recovery: Result<(), String>|
                #[trigger] reload.ensures((attempted, error), (restored, recovery))
                && match recovery {
                    Err(failure) => out == (restored, Err::<(), String>(failure)),
                    Ok(()) => protect.ensures((restored,), out),
                },
        }
}

/// 交接失败先保留原错并重读持久记录；必要保护成功才允许后续消费。
pub fn admission_handoff<S, H, R, P>(initial: S, handoff: H, reload: R, protect: P)
    -> (out: (S, Result<(), String>))
    where H: FnOnce(S) -> (S, Result<(), String>),
        R: FnOnce(S, String) -> (S, Result<(), String>),
        P: FnOnce(S) -> (S, Result<(), String>),
    requires handoff.requires((initial,)),
        forall|state: S, error: String| reload.requires((state, error)),
        forall|state: S| protect.requires((state,)),
    ensures admission_handoff_result(initial, handoff, reload, protect, out),
{
    let (state, result) = handoff(initial);
    let ghost attempted = state;
    let ghost observation = result;
    assert(handoff.ensures((initial,), (attempted, observation)));
    match result {
        Ok(()) => {
            let out = protect(state);
            assert(protect.ensures((attempted,), out));
            out
        },
        Err(error) => {
            let ghost original = error;
            let (state, recovery) = reload(state, error);
            let ghost restored = state;
            let ghost reloaded = recovery;
            assert(reload.ensures((attempted, original), (restored, reloaded)));
            match recovery {
                Err(error) => (state, Err(error)),
                Ok(()) => {
                    let out = protect(state);
                    assert(protect.ensures((restored,), out));
                    out
                },
            }
        },
    }
}

#[verifier::prophetic]
pub open spec fn enrollment_write_result<S, W, A>(initial: S,
    write: W, after: A, out: (S, Result<(), String>)) -> bool
    where W: FnOnce(S) -> (S, Result<(), String>),
        A: FnOnce(S) -> (S, Result<(), String>),
{
    exists|written: S, writing: Result<(), String>|
        #[trigger] write.ensures((initial,), (written, writing))
        && match writing {
            Err(error) => out == (written, Err::<(), String>(error)),
            Ok(()) => after.ensures((written,), out),
        }
}

#[verifier::prophetic]
pub open spec fn enrollment_record_result<S, B, W, A>(initial: S, grows: bool,
    before: B, write: W, after: A, out: (S, Result<(), String>)) -> bool
    where B: FnOnce(S) -> (S, Result<(), String>),
        W: FnOnce(S) -> (S, Result<(), String>),
        A: FnOnce(S) -> (S, Result<(), String>),
{
    if grows {
        exists|prepared: S, preparation: Result<(), String>|
            #[trigger] before.ensures((initial,), (prepared, preparation))
            && match preparation {
                Err(error) => out == (prepared, Err::<(), String>(error)),
                Ok(()) => enrollment_write_result(prepared, write, after, out),
            }
    } else {
        enrollment_write_result(initial, write, after, out)
    }
}

/// 新引用先保护；收窄沿用旧保护，写入成功后才发布当前引用。
pub fn publish_enrollment_record<S, B, W, A>(initial: S, grows: bool,
    before: B, write: W, after: A) -> (out: (S, Result<(), String>))
    where B: FnOnce(S) -> (S, Result<(), String>),
        W: FnOnce(S) -> (S, Result<(), String>),
        A: FnOnce(S) -> (S, Result<(), String>),
    requires before.requires((initial,)),
        forall|state: S| write.requires((state,)),
        forall|state: S| after.requires((state,)),
    ensures enrollment_record_result(initial, grows, before, write, after, out),
{
    let (state, preparation) = if grows { before(initial) } else { (initial, Ok(())) };
    let ghost prepared = state;
    let ghost preparation_result = preparation;
    assert(if grows { before.ensures((initial,), (prepared, preparation_result)) }
        else { prepared == initial && preparation_result == Ok::<(), String>(()) });
    match preparation {
        Err(error) => {
            let out = (state, Err(error));
            assert(enrollment_record_result(initial, grows, before, write, after, out));
            return out;
        },
        Ok(()) => (),
    }
    let (state, writing) = write(state);
    let ghost written = state;
    let ghost writing_result = writing;
    assert(write.ensures((prepared,), (written, writing_result)));
    let out = match writing {
        Err(error) => (state, Err(error)),
        Ok(()) => {
            let out = after(state);
            assert(after.ensures((written,), out));
            out
        },
    };
    assert(enrollment_write_result(prepared, write, after, out));
    assert(enrollment_record_result(initial, grows, before, write, after, out));
    out
}

/// The custodian may seal partial bytes after a producer dies. Their length
/// or storage state cannot turn them into the producer's returned report.
pub fn unfinished_cleanup_publication(sealed: bool, interrupted: bool, unknown: bool,
    returned: bool) -> (unfinished: bool)
    ensures unfinished == (!sealed || (interrupted && unknown && !returned)),
{
    !sealed || (interrupted && unknown && !returned)
}

/// Only explicit maintenance with the original exclusion probes a missing cache.
pub fn absence_probe_required(maintenance: bool, cache_pending: bool, excluded: bool)
    -> (required: bool)
    ensures required == (maintenance && cache_pending && excluded),
{
    maintenance && cache_pending && excluded
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize))]
pub struct MissingCacheObservation {
    pub status: &'static str,
    pub checkout_presence: &'static str,
    pub metadata_presence: &'static str,
    pub task_completion: &'static str,
    pub worktree_removal: &'static str,
    pub preserved_reason: &'static str,
}

/// An absent filesystem provides no evidence of task or disposal completion.
pub fn missing_cache_observation() -> (observation: MissingCacheObservation)
    ensures observation.status@ == "preserved"@,
        observation.checkout_presence@ == "absent"@,
        observation.metadata_presence@ == "absent"@,
        observation.task_completion@ == "unknown"@,
        observation.worktree_removal@ == "not-claimed"@,
{
    MissingCacheObservation {
        status: "preserved",
        checkout_presence: "absent",
        metadata_presence: "absent",
        task_completion: "unknown",
        worktree_removal: "not-claimed",
        preserved_reason: "checkout and original metadata are absent; retain unresolved task and original records",
    }
}

/// Settled terminal cleanup history has only one current recovery owner.
/// Age retirement and unknown results keep their separate obligations.
pub fn retain_cleanup_attempt(age_retirement: bool, pending: bool, current: bool)
    -> (retain: bool)
    ensures retain == (age_retirement || pending || current),
        !age_retirement && !pending ==> retain == current,
        age_retirement || pending ==> retain,
{
    age_retirement || pending || current
}

pub(crate) enum ProcessOutcome<E> {
    Succeeded,
    Failed(E),
    NonzeroExit,
}

/// Preserve a process supervisor's original failure even when an exit code is present.
pub(crate) fn process_outcome<E>(failure: Option<E>, exit: i32) -> (out: ProcessOutcome<E>)
    ensures out == match failure {
        Some(error) => ProcessOutcome::Failed(error),
        None if exit == 0 => ProcessOutcome::Succeeded,
        None => ProcessOutcome::NonzeroExit,
    },
{
    match failure {
        Some(error) => ProcessOutcome::Failed(error),
        None if exit == 0 => ProcessOutcome::Succeeded,
        None => ProcessOutcome::NonzeroExit,
    }
}

pub(crate) enum ManagedUseOutcome<E> {
    Succeeded,
    CommandFailed,
    HandoffFailed(E),
}

/// A failed managed command has priority over an independent artifact handoff failure.
pub(crate) fn managed_use_outcome<E>(command_failed: bool, handoff: Option<E>)
    -> (out: ManagedUseOutcome<E>)
    ensures out == if command_failed { ManagedUseOutcome::CommandFailed } else {
        match handoff {
            Some(error) => ManagedUseOutcome::HandoffFailed(error),
            None => ManagedUseOutcome::Succeeded,
        }
    },
{
    if command_failed {
        return ManagedUseOutcome::CommandFailed;
    }
    match handoff {
        Some(error) => ManagedUseOutcome::HandoffFailed(error),
        None => ManagedUseOutcome::Succeeded,
    }
}

pub(crate) fn may_start_managed_use(status: &str) -> (allowed: bool)
    ensures allowed == (status@ == "active"@),
{
    status == "active"
}

pub(crate) fn binds_completed_use(attachment: bool, enrollment_receipt: bool, token: bool)
    -> (bound: bool)
    ensures bound == (attachment && enrollment_receipt && token),
{
    attachment && enrollment_receipt && token
}

/// Main-cache finish is a release. Linked finish records a terminal handoff.
pub(crate) fn finish_error(cache_only: bool, dispose_evidence: bool, landing_pin: bool,
    status: &str, uses: usize, evidence_allowed: bool) -> (error: Option<&'static str>)
    ensures error == if cache_only && (dispose_evidence || landing_pin) {
            Some("main finish only releases caches; evidence/landing disposal is not authorized")
        } else if !cache_only && (!(status@ == "active"@ || status@ == "retained"@) || uses != 0) {
            Some("worktree is terminal or has active/unknown managed use; preserve it")
        } else if !cache_only && dispose_evidence && !evidence_allowed {
            Some("policy does not authorize terminal evidence disposal")
        } else { None },
{
    if cache_only {
        if dispose_evidence || landing_pin {
            return Some("main finish only releases caches; evidence/landing disposal is not authorized");
        }
    } else {
        if !(may_start_managed_use(status) || status == "retained") || uses != 0 {
            return Some("worktree is terminal or has active/unknown managed use; preserve it");
        }
        if dispose_evidence && !evidence_allowed {
            return Some("policy does not authorize terminal evidence disposal");
        }
    }
    None
}

}

#[cfg(verus_keep_ghost)]
#[path = "automatic/age.rs"]
pub(crate) mod age;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod age;
#[cfg(verus_keep_ghost)]
#[path = "automatic/cache_adoption.rs"]
pub(crate) mod cache_adoption;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod cache_adoption;
#[cfg(verus_keep_ghost)]
#[path = "automatic/inventory.rs"]
pub(crate) mod inventory;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod inventory;
#[cfg(verus_keep_ghost)]
#[path = "automatic/migration.rs"]
pub(crate) mod migration;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod migration;
#[cfg(not(verus_keep_ghost))]
mod owner_deployment;
#[cfg(not(verus_keep_ghost))]
pub(crate) use owner_deployment::adopted_owner;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use owner_deployment::{
    adopted_original, adoption_matches, inventory_entry, replace_prepared, selected_owner,
    settle_adoption,
};
#[cfg(verus_keep_ghost)]
#[path = "automatic/producer.rs"]
#[rustfmt::skip]
pub(crate) mod producer;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod producer;
#[cfg(verus_keep_ghost)]
#[path = "automatic/scope.rs"]
pub(crate) mod scope;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod scope;
#[cfg(verus_keep_ghost)]
#[path = "automatic/service.rs"]
pub(crate) mod service;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod service;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use inventory::write_record as write_inventory_record;
#[cfg(verus_keep_ghost)]
#[path = "automatic/retirement.rs"]
#[rustfmt::skip]
pub(crate) mod retirement;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod retirement;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::{
    Disposition, EnrollmentAccess, enrollment_initialization, select_artifact,
};
// Explicit file custody uses these same admission/enrollment capabilities, without
// draining unrelated entries or migrating a historical checkout's policy.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct EvidenceExclusion {
    coordinator_root: PathBuf,
    config_path: String,
    state_directory: String,
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct EvidenceGuard {
    namespace: Lease,
    admission: Lease,
    enrollment: Lease,
    ledger_path: PathBuf,
    ledger_bytes: Vec<u8>,
}
#[cfg(not(verus_keep_ghost))]
impl EvidenceGuard {
    // verus-boundary ed0b3489b38a2bda90d8c1955a6702c0e4bed280bfc33f947b89ae1b8224af1e Supply native namespace, admission and enrollment lease calls in custody order to after_check.
    pub(crate) fn capabilities_stable(&self) -> Result<(), String> {
        use crate::verified_lifecycle::after_check;
        after_check(self.namespace.stable(), || {
            after_check(self.admission.stable(), || self.enrollment.stable())
        })
    }
    // verus-boundary 398b19e7b1bf3b917ad5805cd8c0717bd21ed6e47579eb1b641c802f65fdfec9 Read the enrolled ledger through the OS after capability checks and pass the original bytes to ledger_snapshot.
    pub(crate) fn stable(&self) -> Result<(), String> {
        crate::verified_lifecycle::after_check(self.capabilities_stable(), || {
            crate::verified_lifecycle::ledger_snapshot(
                fs::read(&self.ledger_path).map_err(|e| e.to_string()),
                &self.ledger_bytes,
                "evidence custody enrollment changed; preserve remaining objects".into(),
            )
        })
    }
}
#[cfg(not(verus_keep_ghost))]
impl EvidenceExclusion {
    // verus-boundary 9d6a0f90014b0fc3b8e65b5c6248e25597219c3fe8eb5c23d4a4433cf42621ee Bind native leases, inventory and ledger to custody policy_owner, enrollment_binding, git_ownership and available_enrollment. Visit Git locks with recover_entries before checking attachment.
    pub(crate) fn acquire(&self, r: &mut Runner, target: &Path) -> Result<EvidenceGuard, String> {
        use crate::evidence_retirement as custody;
        let coordinator = absolute(&self.coordinator_root, false)?;
        let inventory = r.inventory(target)?;
        if inventory
            .first()
            .and_then(|row| row.get("worktree"))
            .map(PathBuf::from)
            .as_ref()
            != Some(&coordinator)
        {
            return Err("evidence coordinator must be this repository's actual Git main".into());
        }
        let (config, config_bytes) = crate::configuration(&coordinator, &self.config_path)?;
        let head = r.oid(&coordinator, "HEAD")?;
        if r.blob(&coordinator, &head, &self.config_path)? != config_bytes {
            return Err("evidence coordinator configuration differs from committed bytes".into());
        }
        let policy_path = config
            .automatic_cleanup
            .ok_or("evidence exclusion requires adopted cleanup")?;
        let policy_bytes =
            fs::read(no_symlink_parents(&coordinator, &policy_path)?).map_err(|e| e.to_string())?;
        let policy: Policy = decode(&policy_bytes)?;
        if !custody::policy_owner(
            r.blob(&coordinator, &head, &policy_path)? == policy_bytes,
            &policy.schema,
            policy.state_directory == self.state_directory,
            policy.coordinator_root == coordinator,
            policy.coordinator_root == Path::new("git-main-worktree"),
        ) {
            return Err("evidence exclusion must bind the current committed kernel owner".into());
        }
        relative_path(self.state_directory.trim_end_matches('/'))?;
        if !custody::owner_directory(
            self.state_directory.starts_with(".chrono-harness/state/"),
            self.state_directory.ends_with('/'),
        ) {
            return Err("invalid evidence owner state directory".into());
        }
        let namespace =
            no_symlink_parents(&coordinator, self.state_directory.trim_end_matches('/'))?;
        let declaration =
            json(&fs::read(namespace.join("namespace.json")).map_err(|e| e.to_string())?)?;
        let deployment = Lease::acquire(
            &namespace.join("deployment.lease"),
            Some(
                declaration["deployment_id"]
                    .as_str()
                    .ok_or("missing executable deployment identity")?,
            ),
            false,
            false,
            None,
        )?
        .ok_or("executable deployment excludes evidence custody")?;
        let directory = record_directory(&namespace, target)?;
        let owner = json(&fs::read(directory.join("owner.json")).map_err(|e| e.to_string())?)?;
        let common = absolute(&r.checkout_identity(&coordinator)?.common, false)?;
        if !custody::enrollment_binding(
            owner["schema"] == "chrono-worktree-enrollment-owner/v2",
            owner["coordinator_root"] == value!(coordinator),
            owner["common"] == value!(common),
            owner["path"] == value!(target),
        ) {
            return Err("evidence coordinator ownership mismatch".into());
        }
        let admission = Lease::acquire(
            &directory.join("metadata.lease"),
            Some(
                owner["admission_id"]
                    .as_str()
                    .ok_or("missing admission identity")?,
            ),
            false,
            true,
            None,
        )?
        .ok_or("evidence admission has live consumers")?;
        let ledger_path = directory.join("ledger.json");
        let ledger_bytes = fs::read(&ledger_path).map_err(|e| e.to_string())?;
        let ledger: Ledger = decode(&ledger_bytes)?;
        if !custody::enrollment_binding(
            ledger.schema == "chrono-worktree-enrollment-state/v2",
            ledger.coordinator_root == coordinator,
            ledger.common == common,
            ledger.admission_id.as_deref() == Some(admission.id()),
        ) {
            return Err("evidence ledger ownership mismatch".into());
        }
        let entries: Vec<_> = ledger
            .entries
            .iter()
            .filter(|e| custody::current_entry(e.path == target, &e.status))
            .collect();
        if entries.len() != 1 {
            return Err("evidence custody requires one current enrollment".into());
        }
        let e = entries[0];
        let rows: Vec<_> = inventory
            .iter()
            .filter(|row| row.get("worktree").is_some_and(|p| Path::new(p) == target))
            .collect();
        let first = rows.first();
        if !custody::git_ownership(
            rows.len(),
            first.is_some_and(|row| row.contains_key("locked")),
            first.is_some_and(|row| row.contains_key("prunable")),
        ) {
            return Err("evidence checkout has foreign or unknown Git ownership".into());
        }
        if !custody::available_enrollment(&e.status, e.terminal.is_some(), e.uses.len()) {
            return Err(
                "evidence custody requires active enrollment without outstanding use tokens".into(),
            );
        }
        let observed = r.checkout_identity(target)?;
        let branch = custody::lock_reference(e.cache_only, observed.branch.clone(), || {
            maintenance::checkout_reference(e.current_branch())
        });
        let locks = [
            observed.metadata.join("index.lock"),
            observed.metadata.join("HEAD.lock"),
            common.join("packed-refs.lock"),
            common.join("config.lock"),
            common.join(format!("{branch}.lock")),
        ];
        crate::verified_lifecycle::recover_entries((), locks.len(), |(), i| {
            if custody::present(&locks[i])? {
                return Err("evidence checkout has an active or unknown Git lock".to_string());
            }
            Ok(())
        })?;
        let actual = if e.cache_only {
            main_attachment(target, &observed.metadata)?
        } else {
            attachment(r, target)?
        };
        if actual != e.attachment
            || observed.branch != branch
            || absolute(&observed.common, false)? != common
        {
            return Err("evidence enrollment attachment changed".into());
        }
        let ownership = e
            .ownership
            .as_ref()
            .ok_or("evidence enrollment lacks kernel protection")?;
        let enrollment = Lease::acquire(
            &no_symlink_parents(&coordinator, &ownership.path)?,
            Some(&ownership.id),
            false,
            true,
            None,
        )?
        .ok_or("evidence enrollment has live consumers")?;
        let guard = EvidenceGuard {
            namespace: deployment,
            admission,
            enrollment,
            ledger_path,
            ledger_bytes,
        };
        guard.stable()?;
        Ok(guard)
    }
}
#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::document::{decode, json, no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::process::CommandSpec;
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::verified_owner_publication::{PolicyNamespace, policy_namespace_matches};
#[cfg(not(verus_keep_ghost))]
use crate::{
    Start, artifact_disposal,
    maintenance::{self, Cleanup, Retention},
    ownership::Lease,
    start::{self, Runner},
};
#[cfg(not(verus_keep_ghost))]
pub use producer::{RetainedArtifact, TemporaryHost};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    path::{Component, Path, PathBuf},
    sync::Arc,
};

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Policy {
    schema: String,
    coordinator_root: PathBuf,
    state_directory: String,
    retained_ref: String,
    retention: Retention,
    remove_branch: bool,
    allow_evidence_disposal: bool,
    #[serde(default)]
    main_cache_only: bool,
    #[serde(default)]
    retained_producers: Vec<producer::ProducerPolicy>,
    #[serde(default)]
    operation_scopes: BTreeMap<String, operation_scopes::Scope>,
    #[serde(default)]
    terminal_history: Option<TerminalHistory>,
    #[serde(default)]
    cache_history: Option<TerminalHistory>,
    #[serde(default)]
    age_policy: Option<age::AgePolicy>,
    artifacts: Vec<Artifact>,
}
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct TerminalHistory {
    keep_seconds: u64,
    max_entries: usize,
    max_bytes: u64,
}
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Artifact {
    path: String,
    disposition: Disposition,
}
#[derive(Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Attachment {
    gitfile_sha256: String,
    gitfile_id: String,
    metadata: PathBuf,
    metadata_id: String,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Receipt {
    path: String,
    sha256: String,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Attempt {
    path: String,
    token: String,
    receipt: Option<Receipt>,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Terminal {
    head: String,
    retained_commit: String,
    dispose_evidence: bool,
    artifacts_only: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    artifact_generations: Option<BTreeMap<String, String>>,
    receipt: Receipt,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    established: Option<String>,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Ownership {
    path: String,
    id: String,
    cache_pending: bool,
    generation: u64,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct CacheAttempt {
    path: String,
    intent: Receipt,
    generation: u64,
    receipt: Option<Receipt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    completed_at: Option<u64>,
}
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::AdoptedBirth;
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Entry {
    path: PathBuf,
    #[serde(default)]
    creator_agent: Option<crate::AgentIdentity>,
    #[serde(default)]
    custodian_agent: Option<crate::AgentIdentity>,
    branch: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    checkout_branch: Option<String>,
    attachment: Attachment,
    policy_sha256: String,
    status: String,
    enrollment: Value,
    uses: Vec<String>,
    terminal: Option<Terminal>,
    attempts: Vec<Attempt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    ownership: Option<Ownership>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    cache_attempts: Vec<CacheAttempt>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    policy_migrations: Vec<Receipt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    adopted_policy: Option<migration::PolicyBinding>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    adopted_birth: Option<AdoptedBirth>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    main_cache_adoptions: Vec<Receipt>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    cache_only: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    cleanup: Option<CleanupProgress>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    disposed_at: Option<u64>,
}
#[cfg(not(verus_keep_ghost))]
impl Entry {
    // verus-boundary bed1048c5a551099ced147a40ff325b704dc289e1f8ac2939e5bd34e8e765d0e Serialize the terminal fixture and its optional generation field into the handoff JSON used by the digest.
    fn terminal_facts(&self, terminal: &Terminal) -> Value {
        let mut facts = value!({"schema":"chrono-worktree-terminal-handoff/v1",
            "path":self.path,"attachment":self.attachment,
            "head":terminal.head,"retained_commit":terminal.retained_commit,
            "dispose_evidence":terminal.dispose_evidence,"artifacts_only":terminal.artifacts_only,
            "source":terminal.receipt});
        if let Some(generations) = &terminal.artifact_generations {
            facts["artifact_generations"] = value!(generations);
        }
        facts
    }
    /// Source addresses are provenance after this durable transfer. They do
    /// not promise the temporary original remains available to a new reader.
    // verus-boundary 21d322c5ccf10eca3aa316ab19b449e50b5e7134c6c6bac024af01e148d1b17c Project optional ledger values into terminal_payload and terminal_handoff, supply the JSON digest and serialize the verified binding.
    fn terminal_handoff(&self) -> Result<Option<Value>, String> {
        let terminal = self.terminal.as_ref().map(|t| {
            crate::verified_lifecycle::terminal_payload(t.established.as_deref(), || {
                self.terminal_facts(t)
            })
        });
        let payload = crate::verified_lifecycle::terminal_handoff(
            terminal,
            !self.enrollment["age_retirement"].is_null(),
            crate::document::digest,
        )?;
        Ok(payload.map(|(mut facts, established)| {
            facts["established"] = value!(established);
            facts
        }))
    }
    // verus-boundary ecde7a2a3fa6c08a2ef10b72fccc231627320eed25ea0a905ae6a89a5518c9f6 Project optional deserialized binding and migration history into policy_state_present.
    fn has_adopted_policy(&self) -> bool {
        migration::policy_state_present(
            self.adopted_policy.is_some(),
            !self.policy_migrations.is_empty(),
        )
    }
    // Creation evidence keeps `branch`; only explicit migrate adopts a new checkout.
    // verus-boundary 2adb892fe3ccb227f735340177d480a53023d80f2d482d9f59f41716dbec1f2b Borrow the optional checkout and creation names from the native ledger for checkout_branch.
    fn current_branch(&self) -> &str {
        crate::verified_lifecycle::checkout_branch(self.checkout_branch.as_deref(), &self.branch)
    }
    // verus-boundary 0585c68c83d2fc8a5543f8efe155c94482fbd528a33a1dc8f7a02ae5dd2e21bf Read JSON null and array dimensions for pending_handoff, preserving malformed non-arrays.
    fn report_handoff_pending(&self) -> bool {
        let uses = &self.enrollment["completed_uses"];
        let releases = &self.enrollment["main_cache_releases"];
        crate::verified_lifecycle::pending_handoff(
            uses.is_null(),
            uses.as_array().map(Vec::len),
            releases.is_null(),
            releases.as_array().map(Vec::len),
        )
    }
    // verus-boundary 88838c132d5d2fb3983487fb349d438b61061679a28c250bd6626ef6ab0afe4d Decode the creator receipt selected by agent_check and map creator_matches and decoding failures to ledger diagnostics.
    fn check_agents(&self) -> Result<(), String> {
        use crate::verified_lifecycle::{AgentCheck, agent_check, creator_matches};
        match agent_check(
            self.creator_agent.as_ref().map(crate::AgentIdentity::valid),
            self.custodian_agent
                .as_ref()
                .map(crate::AgentIdentity::valid),
            self.enrollment["kind"] == "birth",
        ) {
            AgentCheck::Invalid => Err("invalid recorded agent identity".into()),
            AgentCheck::ImportedCreator => {
                Err("imported worktree cannot claim a historical creator".into())
            }
            AgentCheck::Accept => Ok(()),
            AgentCheck::CheckReceipt => {
                let original = serde_json::from_value::<Option<crate::AgentIdentity>>(
                    self.enrollment["receipt"]["creator_agent"].clone(),
                )
                .map_err(|error| format!("invalid recorded creator identity: {error}"))?;
                if !creator_matches(
                    self.creator_agent
                        .as_ref()
                        .map(|a| (a.id.as_str(), a.environment.as_str())),
                    original
                        .as_ref()
                        .map(|a| (a.id.as_str(), a.environment.as_str())),
                ) {
                    return Err(
                        "enrollment creator differs from its original creation input".into(),
                    );
                }
                Ok(())
            }
        }
    }
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct CleanupProgress {
    stage: crate::verified_lifecycle::CleanupStage,
    detail: String,
    report_path: Option<String>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Ledger {
    schema: String,
    coordinator_root: PathBuf,
    common: PathBuf,
    entries: Vec<Entry>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    admission_id: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    retired_leases: Vec<retirement::RetiredLease>,
}
#[cfg(not(verus_keep_ghost))]
struct Gate {
    path: PathBuf,
    token: String,
    lease: Option<Lease>,
    directory: Option<crate::ownership::DirectoryLease>,
}
#[cfg(not(verus_keep_ghost))]
impl Gate {
    // verus-boundary c4818f61ba2f9a864efcd3f10c2f9687740acfc89c96a9f0df42f9ed2392ce16 Provide the native optional directory and file lease callbacks to optional_check in after_check order.
    fn stable(&self) -> Result<(), String> {
        use crate::verified_lifecycle::{after_check, optional_check};
        after_check(
            optional_check(self.directory.as_ref().map(|d| move || d.stable())),
            || optional_check(self.lease.as_ref().map(|l| move || l.stable())),
        )
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Gate {
    // verus-boundary c6e3ad560e3aa45a381383df60ae0e01e3d8a9fc612d04a223ba8418347e4e8a Provide OS owner-file read and gate removal callbacks to release_gate on native Drop.
    fn drop(&mut self) {
        crate::verified_lifecycle::release_gate(
            self.lease.is_some(),
            self.token.as_bytes(),
            || fs::read(self.path.join("owner")).ok(),
            || {
                let _ = fs::remove_file(self.path.join("owner"));
                fs::remove_dir(&self.path).is_ok()
            },
        );
    }
}
#[cfg(not(verus_keep_ghost))]
struct PolicyInputs {
    policy: Policy,
    policy_path: String,
    policy_bytes: Vec<u8>,
    config_path: String,
    config_bytes: Vec<u8>,
    source_root: PathBuf,
    source_head: String,
    anchor_head: String,
    anchor_config_bytes: Vec<u8>,
    anchor_policy_path: String,
    anchor_policy_bytes: Vec<u8>,
    anchor_policy: Policy,
    anchor_filemap_digest: String,
    registrations: Arc<Registrations>,
    registry_digest: String,
    common: PathBuf,
}
#[cfg(not(verus_keep_ghost))]
struct Manager {
    inputs: PolicyInputs,
    ledger: Ledger,
    directory: PathBuf,
    scope: PathBuf,
    record_directory: PathBuf,
    // Shared by readers; exclusive only while replacing the executable used
    // by every enrollment. It never serializes independent metadata updates.
    _namespace: Lease,
    _gate: Gate,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0ca79db514dcd225b53afc6843e1d203abcd0309e9796435ced7f86a09bb6993 Use namespace_available and namespace_write on legacy files and the exclusive declaration write. Read back the native deployment identity.
fn open_namespace(
    inputs: &PolicyInputs,
    directory: &Path,
    exclusive: bool,
    wait: Option<std::time::Duration>,
) -> Result<Lease, String> {
    let anchor = &inputs.policy.coordinator_root;
    let common = &inputs.common;
    if !namespace_available(
        directory.join("ledger.json").exists(),
        directory.join("owner.json").exists(),
    ) {
        return Err("aggregate cleanup state is retired; preserve originals and partition current enrollments".into());
    }
    let namespace = Lease::acquire(
        &directory.join("deployment.lease"),
        None,
        true,
        exclusive,
        wait,
    )?
    .ok_or("owner deployment is using the enrollment namespace")?;
    let declaration = value!({"schema":"chrono-worktree-enrollments/v1",
        "coordinator_root":anchor,"common":common,"deployment_id":namespace.id()});
    let namespace_path = no_symlink_parents(directory, "namespace.json")?;
    namespace_write(
        namespace_path.exists(),
        || write_json(&namespace_path, &declaration, true).map(|_| ()),
        || {
            fs::read(&namespace_path)
                .ok()
                .and_then(|raw| json(&raw).ok())
                .as_ref()
                == Some(&declaration)
        },
    )?;
    if json(&fs::read(&namespace_path).map_err(|e| e.to_string())?)? != declaration {
        return Err("enrollment namespace deployment identity changed; preserve records".into());
    }
    Ok(namespace)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f27104b268de481799fa2da1ed3c6ed14066924d9e1e2ec051e3e200237ac32a Encode the UTF-8 address using the native SHA256 library and resolve the enrollment below the symlink-checked owner directory.
fn record_directory(directory: &Path, target: &Path) -> Result<PathBuf, String> {
    let address = target.to_str().ok_or("worktree address is not UTF-8")?;
    no_symlink_parents(
        directory,
        &format!("enrollments/{}", sha256(address.as_bytes())),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7ff1fd2cefee1fc235362c48b387d745b46a975521119410e8c9f77110844f7b Supply native directory observations to enrollment_initialization and perform its requested directory creation.
pub fn prepare_enrollment_directory(
    directory: &Path,
    target: &Path,
    access: &EnrollmentAccess,
) -> Result<PathBuf, String> {
    let record = record_directory(directory, target)?;
    if enrollment_initialization(
        access,
        || record.try_exists().map_err(|e| e.to_string()),
        "worktree is not enrolled; use exact import for existing work",
    )? {
        fs::create_dir_all(&record).map_err(|e| e.to_string())?;
    }
    Ok(record)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4bedeca08fe14e3dd31fb3d2fad1ca19bc532101b500aff589d1266330b41bfb Pass native component and canonicalization observations to literal_path and stable_path.
fn absolute(path: &Path, absent: bool) -> Result<PathBuf, String> {
    if !literal_path(
        path.is_absolute(),
        path.components()
            .any(|c| !matches!(c, Component::RootDir | Component::Normal(_))),
    ) {
        return Err("automatic cleanup requires a literal absolute physical path".into());
    }
    let text = path
        .strip_prefix("/")
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("path UTF-8")?;
    let p = no_symlink_parents(Path::new("/"), text)?;
    if !stable_path(absent, || {
        Ok(fs::canonicalize(&p).map_err(|e| e.to_string())? == p)
    })? {
        return Err("physical path changed".into());
    }
    Ok(p)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ee916f0c7d96319ee8461c76e13520cd7e45a959604aea5c91632ca585b0dccc Use attachment_id before reading native device and inode identity from metadata.
pub(crate) fn directory_id(path: &Path) -> Result<String, String> {
    let m = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    attachment_id(m.file_type().is_symlink(), || {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Ok(format!("{}:{}", m.dev(), m.ino()))
        }
        #[cfg(not(unix))]
        {
            Ok(format!(
                "{:?}:{}",
                m.created().map_err(|e| e.to_string())?,
                m.len()
            ))
        }
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 57dbccb85f530afc1c588017a2cc763f27c14204540582661492459e1da8d278 Pass the Git absolute metadata directory and target to attachment_at.
fn attachment(r: &mut Runner, target: &Path) -> Result<Attachment, String> {
    let metadata = r.text(target, &["rev-parse", "--absolute-git-dir"])?;
    attachment_at(target, Path::new(metadata.trim()))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ae2e259e5e119047767049573972852669aaeb2fdb555d3d54b513967a6c3404 Apply linked_attachment to the physical Git file type before binding file and metadata identities.
fn attachment_at(target: &Path, metadata: &Path) -> Result<Attachment, String> {
    absolute(target, false)?;
    let gitfile = target.join(".git");
    linked_attachment(
        fs::symlink_metadata(&gitfile)
            .map_err(|e| e.to_string())?
            .is_file(),
    )?;
    let metadata = absolute(metadata, false)?;
    Ok(Attachment {
        gitfile_sha256: sha256(&fs::read(&gitfile).map_err(|e| e.to_string())?),
        gitfile_id: directory_id(&gitfile)?,
        metadata_id: directory_id(&metadata)?,
        metadata,
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6c2b8c4da577248074a70e1fdffa5a4ccc785cd9a807c9117f2f4f87046794ae Use main_directory to require the physical Git directory and canonical metadata match before building its native attachment.
fn main_attachment(target: &Path, metadata: &Path) -> Result<Attachment, String> {
    let git = target.join(".git");
    if !main_directory(
        fs::symlink_metadata(&git)
            .map_err(|e| e.to_string())?
            .is_dir(),
        || Ok(absolute(&git, false)? == absolute(metadata, false)?),
    )? {
        return Err("main cache ownership requires the physical Git main directory".into());
    }
    Ok(Attachment {
        gitfile_sha256: "physical-main-directory".into(),
        gitfile_id: directory_id(&git)?,
        metadata_id: directory_id(metadata)?,
        metadata: metadata.into(),
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fa929c10e540fe3cbd5c0f935d9bb809b539dfd71f46d71bd494a8c598caba2c Serialize the native JSON with its trailing newline and return those bytes after write_bytes succeeds.
fn write_json(path: &Path, v: &impl Serialize, immutable: bool) -> Result<Vec<u8>, String> {
    let mut bytes = serde_json::to_vec_pretty(v).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
    write_bytes(path, &bytes, immutable)?;
    Ok(bytes)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 48fe094969de7071e273df401534038ca5899089a48023575149dc7ca02b971c Forward the owner path and its parent staging directory to write_bytes_staged.
fn write_bytes(path: &Path, bytes: &[u8], immutable: bool) -> Result<(), String> {
    write_bytes_staged(
        path,
        bytes,
        immutable,
        path.parent().ok_or("publication parent")?,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d38d35046fdea34ef27bd067c09b1d384440b9d4d4950e376ee2f5e06da5f0b5 Bind temporary file write, sync and atomic persistence to persist_record with the original no-clobber flag.
fn write_bytes_staged(
    path: &Path,
    bytes: &[u8],
    immutable: bool,
    staging_directory: &Path,
) -> Result<(), String> {
    let out = tempfile::Builder::new()
        .prefix(".publish-")
        .tempfile_in(staging_directory)
        .map_err(|e| e.to_string())?;
    persist_record(
        out,
        immutable,
        |mut file| {
            file.write_all(bytes).map_err(|e| e.to_string())?;
            Ok(file)
        },
        |file| {
            file.as_file().sync_all().map_err(|e| e.to_string())?;
            Ok(file)
        },
        |file, no_replace| {
            if no_replace {
                file.persist_noclobber(path)
            } else {
                file.persist(path)
            }
            .map(|_| ())
            .map_err(|e| e.to_string())
        },
    )
}

/// The lifecycle report owns these live process originals, even when the
/// command runs in another checkout. The existing engine remains the only wait.
#[cfg(not(verus_keep_ghost))]
struct ManagedProcessOriginals {
    root: PathBuf,
    directory: PathBuf,
    publication: Option<crate::retention::Publication>,
}
#[cfg(not(verus_keep_ghost))]
impl ManagedProcessOriginals {
    // verus-boundary 6e5cacf8ecd0f3523e1d1c3f618fe740bd3d84d68c29132e214fdca14e262aa4 Bind native report inputs to the reserved managed process directory and its publication capability.
    fn begin(report: &mut Value) -> Result<Self, String> {
        let root = PathBuf::from(
            report["source_root"]
                .as_str()
                .ok_or("managed source root")?,
        );
        let path = format!(
            "{}.process",
            report["report_path"]
                .as_str()
                .ok_or("managed report path")?
        );
        let directory = no_symlink_parents(&root, &path)?;
        let publication = crate::retention::create_adopted(
            &root,
            "lifecycle-original",
            &directory,
            true,
            value!({"kind":"managed-process","completion":"not-established"}),
        )?;
        report["managed_process_original"] = value!({"path":path,"joined":false});
        crate::recovery::bind_report_inputs(&root, report)?;
        Ok(Self {
            root,
            directory,
            publication,
        })
    }

    // verus-boundary 1a7a25c9599ae133f6c75b90de7c583b8809cfb2c517f5443ee12d287c9c6c16 Observe the native process, record its result before launch validation and visit original streams with recover_entries and process_stream before handoff.
    fn run(
        self,
        target: &Path,
        mut command: CommandSpec,
        report: &mut Value,
    ) -> Result<crate::process::ProcessResult, String> {
        let directory = self
            .directory
            .to_str()
            .ok_or("managed process directory UTF-8")?;
        crate::process::bind_compiler_directory(&mut command.args, directory);
        let digest = crate::document::file_identity(Path::new(&command.program))?.0;
        let intent = value!({"schema":"chrono-worktree-managed-process-intent/v1",
            "cwd":target,"program":command.program,"argv":command.args,
            "environment_sha256":crate::document::digest(&command.env)?,
            "executable_sha256":digest,"stdin_sha256":sha256(&[]),
            "timeout_seconds":command.timeout_seconds,"output_limit_bytes":command.output_limit_bytes,
            "report_path":report["report_path"],"launch":"launch.json",
            "stdout":"stdout","stderr":"stderr","result":"result.json",
            "wait":"original runner native join; absent result remains unknown"});
        self.record("intent.json", &intent)?;
        let paths = ["stdout", "stderr", "launch.json"].map(|name| self.directory.join(name));
        let _custody = crate::retention::forward_scope()?;
        let mut process = crate::process::observed(
            target,
            &command,
            &[],
            Some(&digest),
            command.output_limit_bytes,
            Some(&crate::process::Evidence {
                root: &self.root,
                directory: &self.directory,
                publication: self.publication.as_ref(),
            }),
        )?;
        for value in process.environment.values_mut() {
            *value = sha256(value.as_bytes());
        }
        // Preserve the returned result before any fallible validation or handoff.
        report["managed_process"] = process.compact()?;
        report["managed_process"]["environment_representation"] = value!("sha256");
        let mut receipt = value!(&process);
        for field in ["stdout", "stderr", "stdout_bytes", "stderr_bytes"] {
            receipt.as_object_mut().unwrap().remove(field);
        }
        receipt["schema"] = value!("chrono-worktree-managed-process-result/v1");
        receipt["source_root"] = value!(&self.root);
        receipt["environment_representation"] = value!("sha256");
        receipt["stdout_original"] = value!({"path":paths[0].strip_prefix(&self.root).map_err(|e| e.to_string())?,"sha256":process.stdout_sha256,"length":process.stdout_bytes.len()});
        receipt["stderr_original"] = value!({"path":paths[1].strip_prefix(&self.root).map_err(|e| e.to_string())?,"sha256":process.stderr_sha256,"length":process.stderr_bytes.len()});
        self.record("result.json", &receipt)?;
        process.validate_launch(&paths[2])?;
        let streams = [
            (
                &paths[0],
                &process.stdout_sha256,
                process.stdout_bytes.len(),
            ),
            (
                &paths[1],
                &process.stderr_sha256,
                process.stderr_bytes.len(),
            ),
        ];
        crate::verified_lifecycle::recover_entries((), streams.len(), |(), i| {
            let (path, expected, length) = streams[i];
            let (actual, actual_length) = crate::document::file_identity(path)?;
            if !process_stream(&actual, expected, actual_length, length as u64) {
                return Err("managed process stream differs from returned original".to_string());
            }
            Ok(())
        })?;
        if let Some(publication) = self.publication {
            publication.complete(
                value!({"kind":"managed-process","owned_work_joined":process.owned_work_joined,
                "exit_code":process.exit_code,"exit_signal":process.exit_signal}),
            )?;
        }
        report["managed_process_original"]["joined"] = value!(process.owned_work_joined);
        Ok(process)
    }

    // verus-boundary 708301c39008408b81e4ef5bed6cdcaea24bc05f1e235d35b9083199a9e6626e Use recorded_file to choose the publication capability or exclusive native write and require directory sync on success.
    fn record(&self, name: &str, value: &Value) -> Result<(), String> {
        let path = self.directory.join(name);
        let data = serde_json::to_vec(value).map_err(|e| e.to_string())?;
        recorded_file(
            self.publication.as_ref(),
            |publication| publication.write_file(&path, &data),
            || {
                let mut output = fs::File::create_new(&path).map_err(|e| e.to_string())?;
                output
                    .write_all(&data)
                    .and_then(|()| output.sync_all())
                    .map_err(|e| e.to_string())
            },
            || {
                fs::File::open(&self.directory)
                    .and_then(|directory| directory.sync_all())
                    .map_err(|e| e.to_string())
            },
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ff3b991ae08674f15fa3e6f85b850ca632562201795584ce4ee25cb7d49a54eb Bind the selected tracked_cleanup path and both committed inputs through facts::equal_bytes before parse_policy.
fn load_policy(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    bytes: &[u8],
) -> Result<Option<(Policy, String, Vec<u8>)>, String> {
    let config: crate::Config = decode(bytes)?;
    let Some(path) = config.automatic_cleanup else {
        return Ok(None);
    };
    relative_path(&path)?;
    if !tracked_cleanup(
        path.starts_with(".chrono-harness/"),
        path.starts_with(".chrono-harness/state/"),
    ) {
        return Err("automatic cleanup policy must be a tracked .chrono-harness input".into());
    }
    let head = r.oid(root, "HEAD")?;
    if !facts::equal_bytes(&r.blob(root, &head, config_path)?, bytes) {
        return Err("worktree configuration differs from source commit".into());
    }
    let policy_bytes = fs::read(no_symlink_parents(root, &path)?).map_err(|e| e.to_string())?;
    if !facts::equal_bytes(&r.blob(root, &head, &path)?, &policy_bytes) {
        return Err("automatic cleanup policy differs from source commit".into());
    }
    let p = parse_policy(r, root, &policy_bytes)?;
    Ok(Some((p, path, policy_bytes)))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c78c66d250deba77e65befa90b1579b30a8ab5c86a7dcc426371e13b3daf04da Use policy_format, policy_features, bounded_history, artifact_member, recover_entries and direct_branch on decoded declarations and Git output.
fn parse_policy(r: &mut Runner, root: &Path, policy_bytes: &[u8]) -> Result<Policy, String> {
    let mut p: Policy = decode(policy_bytes)?;
    let kernel = policy_format(
        &p.schema,
        p.state_directory.starts_with(".chrono-harness/state/"),
        p.state_directory.ends_with('/'),
        p.retained_ref.starts_with("refs/heads/"),
    )?;
    relative_path(p.state_directory.trim_end_matches('/'))?;
    if let Some(age) = &p.age_policy {
        age.validate(kernel)?;
    }
    policy_features(kernel, p.main_cache_only, !p.retained_producers.is_empty())?;
    for history in [&p.terminal_history, &p.cache_history]
        .into_iter()
        .flatten()
    {
        if !bounded_history(kernel, history.max_entries > 0, history.max_bytes > 0) {
            return Err(
                "lifecycle history requires kernel cleanup v2 and positive record/byte limits"
                    .into(),
            );
        }
    }
    if p.coordinator_root == Path::new("git-main-worktree") {
        // Explicit host selector delegates physical identity to Git's existing owner inventory.
        p.coordinator_root = PathBuf::from(
            r.inventory(root)?
                .first()
                .and_then(|row| row.get("worktree"))
                .ok_or("Git main worktree identity is missing")?,
        );
    }
    absolute(&p.coordinator_root, false)?;
    use crate::verified_lifecycle::recover_entries;
    recover_entries(BTreeSet::new(), p.artifacts.len(), |mut seen, i| {
        let a = &p.artifacts[i];
        if !artifact_member(a.path.ends_with('/'), || seen.insert(&a.path)) {
            return Err("invalid or repeated automatic artifact path".to_string());
        }
        relative_path(a.path.trim_end_matches('/'))?;
        Ok(seen)
    })?;
    recover_entries((), p.artifacts.len(), |(), i| {
        let a = &p.artifacts[i];
        recover_entries((), p.artifacts.len(), |(), j| {
            let b = &p.artifacts[j];
            if a.path != b.path && a.path.starts_with(&b.path) {
                return Err("overlapping automatic artifact selections".to_string());
            }
            Ok(())
        })
    })?;
    r.git(root, &["check-ref-format", &p.retained_ref])?;
    if !direct_branch(
        r.command(root, &["symbolic-ref", "--quiet", &p.retained_ref])?
            .exit_code,
    ) {
        return Err("automatic retention requires a direct registered local branch".into());
    }
    Ok(p)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary db6587486af59e736905997aeb09e1d7757b3d698bb65e9f22ec2e9accf90acc Project the schema, raw coordinator address and state directory into the verified PolicyNamespace.
fn policy_namespace(policy: &Policy) -> PolicyNamespace {
    PolicyNamespace {
        schema: policy.schema.clone(),
        coordinator: policy
            .coordinator_root
            .as_os_str()
            .as_encoded_bytes()
            .to_vec(),
        state_directory: policy.state_directory.clone(),
    }
}
#[cfg(not(verus_keep_ghost))]
impl PolicyInputs {
    // verus-boundary 94a933082a98d6f2bcd9897601cbfec26b684452f020fdfc65f1d4f49dcd0537 Render the native coordinator and policy source roots and fixed commit into the owning report.
    fn report_source(&self, report: &mut Value) {
        report["source_root"] = value!(self.policy.coordinator_root);
        report["policy_source_root"] = value!(self.source_root);
        report["policy_source_commit"] = value!(self.source_head);
        report["lifecycle_coordinator_root"] = value!(self.policy.coordinator_root);
        report["source_commit"] = value!(self.anchor_head);
    }
    // verus-boundary dc058dac5d0bf76ff15ceed2099d328c745daf15e2a5c71e9be2d72b9bd0a80a Use common_repository, coordinator_history, recover_entries and producer_collision to bind both registration sets to source and coordinator observations.
    fn load(
        r: &mut Runner,
        root: &Path,
        config_path: &str,
        bytes: &[u8],
    ) -> Result<Option<Self>, String> {
        let Some((policy, policy_path, policy_bytes)) = load_policy(r, root, config_path, bytes)?
        else {
            return Ok(None);
        };
        let anchor = &policy.coordinator_root;
        let observed = r.checkout_identity(anchor)?;
        if absolute(&observed.top, false)? != *anchor {
            return Err("coordinator is not a Git checkout root".into());
        }
        let common = absolute(&observed.common, false)?;
        // One live checkout observation supplies both roles when the caller is
        // the coordinator. Distinct checkouts still establish their shared owner.
        if !common_repository(anchor == root, || {
            let root_common = fs::canonicalize(
                root.join(r.text(root, &["rev-parse", "--git-common-dir"])?.trim()),
            )
            .map_err(|e| e.to_string())?;
            Ok(common == root_common)
        })? {
            return Err("coordinator belongs to a different repository".into());
        }
        let anchor_head = observed.head;
        let config: crate::Config = decode(bytes)?;
        let (
            anchor_config_bytes,
            anchor_policy,
            anchor_policy_path,
            anchor_policy_bytes,
            anchor_host_config,
        ) = if anchor == root {
            (
                bytes.to_vec(),
                policy.clone(),
                policy_path.clone(),
                policy_bytes.clone(),
                config.host_config.clone(),
            )
        } else {
            let (anchor_config, anchor_bytes) = crate::configuration(anchor, config_path)?;
            let (anchor_policy, anchor_path, anchor_policy_bytes) =
                load_policy(r, anchor, config_path, &anchor_bytes)?
                    .ok_or("coordinator cleanup ownership is not adopted")?;
            (
                anchor_bytes,
                anchor_policy,
                anchor_path,
                anchor_policy_bytes,
                anchor_config.host_config,
            )
        };
        let historical = crate::verified_owner_publication::coordinator_history(
            anchor == root,
            &policy_namespace(&policy),
            &policy_namespace(&anchor_policy),
        )
        .ok_or("coordinator policy/configuration ownership namespace mismatch")?;
        let (anchor_registrations, anchor_registry_digest) =
            start::fixed_registrations(r, anchor, &anchor_head, &anchor_host_config, historical)?;
        let anchor_registrations = Arc::new(anchor_registrations);
        let anchor_filemap_digest =
            crate::document::digest(&value!(anchor_registrations.filemap()))?;
        let source_head = if root == anchor {
            anchor_head.clone()
        } else {
            r.oid(root, "HEAD")?
        };
        let (registrations, registry_digest) = if root == anchor {
            (Arc::clone(&anchor_registrations), anchor_registry_digest)
        } else {
            let (regs, digest) = start::registrations(r, root, &source_head, &config.host_config)?;
            (Arc::new(regs), digest)
        };
        let roles = [
            (
                &anchor_registrations,
                config_path,
                &anchor_policy.state_directory,
            ),
            (
                &anchor_registrations,
                anchor_policy_path.as_str(),
                &anchor_policy.state_directory,
            ),
            (&registrations, config_path, &policy.state_directory),
            (
                &registrations,
                policy_path.as_str(),
                &policy.state_directory,
            ),
        ];
        crate::verified_lifecycle::recover_entries((), roles.len(), |(), i| {
            let (registry, path, state) = roles[i];
            start::registered_policy(registry, path, state)
        })?;
        artifact_disposal::registered(
            &policy
                .artifacts
                .iter()
                .map(|a| a.path.clone())
                .collect::<Vec<_>>(),
            &[registrations.config()],
        )?;
        let retained = &anchor_policy.retained_producers;
        crate::verified_lifecycle::recover_entries(
            BTreeSet::new(),
            retained.len(),
            |mut producers, i| {
                let producer = &retained[i];
                producer.validate(&anchor_policy)?;
                if !producers.insert(&producer.id)
                    || retained.iter().any(|other| {
                        producer_collision(
                            other.id != producer.id,
                            other.directory.starts_with(&producer.directory),
                            producer.directory.starts_with(&other.directory),
                        )
                    })
                {
                    return Err(
                        "repeated or overlapping retained producer registrations".to_string()
                    );
                }
                Ok(producers)
            },
        )?;
        start::registered_policy(&registrations, config_path, &config.report_directory)?;
        Ok(Some(Self {
            policy,
            policy_path,
            policy_bytes,
            config_path: config_path.into(),
            config_bytes: bytes.into(),
            source_root: root.into(),
            source_head,
            anchor_head,
            anchor_config_bytes,
            anchor_policy_path,
            anchor_policy_bytes,
            anchor_policy,
            anchor_filemap_digest,
            registrations,
            registry_digest,
            common,
        }))
    }
    // verus-boundary ec67399fc13f8184c7dedfb0bb9950116900ea9b63884b4f743d2a42f9fff2ff Use facts::equal_bytes and policy_namespace_matches to recheck committed coordinator configuration and selected ownership namespace.
    fn stable(&self, r: &mut Runner) -> Result<(), String> {
        let anchor = &self.policy.coordinator_root;
        let head = r.oid(anchor, "HEAD")?;
        let (config, bytes) = crate::configuration(anchor, &self.config_path)?;
        if !facts::equal_bytes(&r.blob(anchor, &head, &self.config_path)?, &bytes) {
            return Err("coordinator configuration differs from committed bytes".into());
        }
        let path = config
            .automatic_cleanup
            .ok_or("coordinator cleanup ownership disappeared")?;
        let bytes = fs::read(no_symlink_parents(anchor, &path)?).map_err(|e| e.to_string())?;
        if !facts::equal_bytes(&r.blob(anchor, &head, &path)?, &bytes) {
            return Err("coordinator cleanup policy differs from committed bytes".into());
        }
        let mut observed: Policy = decode(&bytes)?;
        if observed.coordinator_root == Path::new("git-main-worktree") {
            observed.coordinator_root = anchor.clone();
        }
        if !policy_namespace_matches(
            &policy_namespace(&self.anchor_policy),
            &policy_namespace(&observed),
        ) {
            return Err("coordinator ownership namespace changed; preserve pending work".into());
        }
        Ok(())
    }
    // verus-boundary e80e83848aebb2968665365eead85be03b325d27a8c35aa7b1d211fb4743de50 Use anchor_files to order HEAD, configuration and policy checks after verifying the physical checkout and common directory.
    fn anchor_stable(&self, r: &mut Runner) -> Result<(), String> {
        let anchor = &self.policy.coordinator_root;
        let observed = r.checkout_identity(anchor)?;
        if absolute(&observed.top, false)? != *anchor
            || absolute(&observed.common, false)? != self.common
            || !anchor_files(
                observed.head == self.anchor_head,
                || {
                    Ok(fs::read(no_symlink_parents(anchor, &self.config_path)?)
                        .map_err(|e| e.to_string())?
                        == self.anchor_config_bytes)
                },
                || {
                    Ok(
                        fs::read(no_symlink_parents(anchor, &self.anchor_policy_path)?)
                            .map_err(|e| e.to_string())?
                            == self.anchor_policy_bytes,
                    )
                },
            )?
        {
            return Err(
                "coordinator HEAD/configuration/policy changed; preserve pending work".into(),
            );
        }
        Ok(())
    }
}
#[cfg(not(verus_keep_ghost))]
struct Observation<'a> {
    inputs: &'a PolicyInputs,
    directory: &'a Path,
    scope: &'a Path,
}

#[cfg(not(verus_keep_ghost))]
fn observe_status(
    r: &mut Runner,
    inputs: &PolicyInputs,
    scope: &Path,
    report: &mut Value,
    all: bool,
) -> Result<(), String> {
    let anchor = &inputs.policy.coordinator_root;
    let directory =
        no_symlink_parents(anchor, inputs.policy.state_directory.trim_end_matches('/'))?;
    let namespace_path = no_symlink_parents(&directory, "namespace.json")?;
    let existing = match fs::symlink_metadata(&directory) {
        Ok(_) => true,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(e) => return Err(e.to_string()),
    };
    if directory.join("ledger.json").exists() || directory.join("owner.json").exists() {
        return Err("aggregate cleanup state is retired; preserve originals and partition the current enrollments before adoption".into());
    }
    let namespace_bytes = if existing {
        Some(
            fs::read(&namespace_path)
                .map_err(|e| format!("unreadable enrollment namespace: {e}"))?,
        )
    } else {
        None
    };
    let namespace = if let Some(bytes) = &namespace_bytes {
        let declaration = json(bytes)?;
        let lease = Lease::acquire(
            &no_symlink_parents(&directory, "deployment.lease")?,
            Some(
                declaration["deployment_id"]
                    .as_str()
                    .ok_or("missing namespace deployment identity")?,
            ),
            false,
            false,
            Some(std::time::Duration::from_secs(r.config.timeout_seconds)),
        )?
        .ok_or("owner deployment is using the enrollment namespace")?;
        if declaration
            != value!({"schema":"chrono-worktree-enrollments/v1",
            "coordinator_root":anchor,"common":inputs.common,"deployment_id":lease.id()})
        {
            return Err(
                "enrollment namespace deployment identity changed; preserve records".into(),
            );
        }
        Some(lease)
    } else {
        None
    };
    let stable = |r: &mut Runner| -> Result<(), String> {
        inputs.anchor_stable(r)?;
        if inputs.source_root != inputs.policy.coordinator_root
            && (r.oid(&inputs.source_root, "HEAD")? != inputs.source_head
                || fs::read(no_symlink_parents(
                    &inputs.source_root,
                    &inputs.config_path,
                )?)
                .map_err(|e| e.to_string())?
                    != inputs.config_bytes
                || fs::read(no_symlink_parents(
                    &inputs.source_root,
                    &inputs.policy_path,
                )?)
                .map_err(|e| e.to_string())?
                    != inputs.policy_bytes)
        {
            return Err("status policy inputs changed during observation; preserve records".into());
        }
        if let Some(lease) = &namespace {
            lease.stable()?;
            if fs::read(&namespace_path).map_err(|e| e.to_string())?
                != *namespace_bytes.as_ref().unwrap()
            {
                return Err(
                    "enrollment namespace changed during observation; preserve records".into(),
                );
            }
        } else {
            match fs::symlink_metadata(&directory) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                _ => {
                    return Err(
                        "enrollment namespace appeared during observation; retry status".into(),
                    );
                }
            }
        }
        Ok(())
    };
    stable(r)?;
    Observation {
        inputs,
        directory: &directory,
        scope,
    }
    .observe_attention(r, report, all)?;
    stable(r)
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    fn observation(&self) -> Observation<'_> {
        Observation {
            inputs: &self.inputs,
            directory: &self.directory,
            scope: &self.scope,
        }
    }
    fn enrollment_paths(&self) -> Result<Vec<PathBuf>, String> {
        self.observation().enrollment_paths()
    }
    fn observe_attention(
        &self,
        r: &mut Runner,
        report: &mut Value,
        all: bool,
    ) -> Result<(), String> {
        self.observation().observe_attention(r, report, all)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Observation<'_> {
    /// Observe Git's explicit owner inventory without enrolling or leasing rows.
    /// This is diagnostic input, never authority for a later cleanup effect.
    fn observe_inventory(
        &self,
        r: &mut Runner,
        exclude: &[PathBuf],
        report: &mut Value,
        all: bool,
        selected: &BTreeSet<PathBuf>,
    ) -> Result<BTreeSet<PathBuf>, String> {
        report["worktree_inventory"] = value!([]);
        let mut addresses = BTreeSet::new();
        for git in r.inventory(&self.inputs.policy.coordinator_root)? {
            let path = PathBuf::from(&git["worktree"]);
            addresses.insert(path.clone());
            if !all && path != self.scope && !exclude.contains(&path) && !selected.contains(&path) {
                continue;
            }
            let snapshot = self.enrollment_snapshot(&path);
            let entry = snapshot
                .as_ref()
                .ok()
                .and_then(Option::as_ref)
                .and_then(|ledger| {
                    ledger
                        .entries
                        .iter()
                        .find(|entry| entry.status != "disposed")
                });
            let mut row = value!({"path":path,"head":git.get("HEAD"),"branch":git.get("branch"),
                "locked":git.contains_key("locked"),"prunable":git.contains_key("prunable"),
                "git":git,"enrollment_match":false});
            if let Some(e) = entry {
                row["enrollment_status"] = value!(e.status);
            }
            let observed = (|| {
                if let Err(error) = &snapshot {
                    return Err(error.clone());
                }
                absolute(&path, false)?;
                let checkout = r.checkout_identity(&path)?;
                row["checkout_identity"] = value!({"top":checkout.top,"common":checkout.common,
                    "metadata":checkout.metadata,"head":checkout.head,"branch":checkout.branch});
                if checkout.top != path || absolute(&checkout.common, false)? != self.inputs.common
                {
                    return Err(
                        "checkout attachment belongs to a different physical repository".into(),
                    );
                }
                let attached = if path == self.inputs.policy.coordinator_root {
                    main_attachment(&path, &checkout.metadata)?
                } else {
                    attachment_at(&path, &checkout.metadata)?
                };
                row["attachment"] = value!(attached);
                if let Some(e) = entry {
                    if attached != e.attachment {
                        return Err("current enrollment attachment changed".into());
                    }
                    // HEAD and branch are mutable checkout state, not birth identity.
                    row["enrollment_match"] = value!(true);
                }
                Ok::<(), String>(())
            })();
            if let Err(error) = &observed {
                row["attachment_error"] = value!(error);
            }
            let reason = if path == self.inputs.policy.coordinator_root {
                Some("coordinator worktree".to_owned())
            } else if exclude.contains(&path) {
                Some("invoking source or destination".to_owned())
            } else if entry.is_none() {
                Some(
                    "Git-registered worktree has no current enrollment; explicit import required"
                        .to_owned(),
                )
            } else if let Err(error) = &observed {
                Some(format!("unverified checkout attachment: {error}"))
            } else if git.contains_key("locked") || git.contains_key("prunable") {
                Some("Git worktree is locked or prunable; preserve its attachment".to_owned())
            } else {
                None
            };
            row["status"] = value!(if observed.is_err()
                && path != self.inputs.policy.coordinator_root
                && !exclude.contains(&path)
            {
                "blocked"
            } else if reason.is_some() {
                "preserved"
            } else {
                "enrolled"
            });
            if let Some(reason) = reason {
                row["preserved_reason"] = value!(reason);
            }
            report["worktree_inventory"]
                .as_array_mut()
                .unwrap()
                .push(row);
        }
        Ok(addresses)
    }
    fn enrollment_paths(&self) -> Result<Vec<PathBuf>, String> {
        let mut errors = Vec::new();
        let paths = self.enrollment_paths_observed(|issue| {
            // In-progress address retirement can have no owner marker. Preserve
            // the existing execution selection; diagnostics still expose it.
            if issue["owner_missing"] != true {
                errors.push(issue.to_string());
            }
        })?;
        if errors.is_empty() {
            Ok(paths)
        } else {
            Err(errors.join("; "))
        }
    }
    fn enrollment_paths_observed(
        &self,
        mut issue: impl FnMut(Value),
    ) -> Result<Vec<PathBuf>, String> {
        let namespace = no_symlink_parents(&self.directory, "enrollments")?;
        let mut paths = Vec::new();
        let items = match fs::read_dir(namespace) {
            Ok(items) => items,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(paths),
            Err(e) => return Err(e.to_string()),
        };
        for item in items {
            let item = match item {
                Ok(item) => item,
                Err(error) => {
                    issue(value!({"record_path":null,"error":error.to_string()}));
                    continue;
                }
            };
            let observed = (|| {
                if !item.file_type().map_err(|e| e.to_string())?.is_dir() {
                    return Err("enrollment namespace contains an unknown member".into());
                }
                let marker = no_symlink_parents(&item.path(), "owner.json")?;
                let raw = match fs::read(marker) {
                    Ok(raw) => raw,
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                        issue(value!({"record_path":item.path(),"owner_missing":true,
                            "error":"enrollment owner marker unavailable; address unknown"}));
                        return Ok(None);
                    }
                    Err(error) => return Err(error.to_string()),
                };
                let owner = json(&raw)?;
                let path = PathBuf::from(
                    owner["path"]
                        .as_str()
                        .ok_or("enrollment declaration lacks its worktree address")?,
                );
                if record_directory(&self.directory, &path)? != item.path() {
                    return Err("enrollment declaration address differs from its namespace".into());
                }
                Ok::<_, String>(Some(path))
            })();
            match observed {
                Ok(Some(path)) => paths.push(path),
                Ok(None) => (),
                Err(error) => issue(value!({"record_path":item.path(),"error":error})),
            }
        }
        paths.sort();
        Ok(paths)
    }
    fn enrollment_snapshot(&self, path: &Path) -> Result<Option<Ledger>, String> {
        use crate::verified_attention::{
            SnapshotProtocol, snapshot_owned, snapshot_protocol, snapshot_stable,
        };
        let record = record_directory(self.directory, path)?;
        match fs::symlink_metadata(&record) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.to_string()),
            Ok(_) => (),
        }
        let identity = directory_id(&record)?;
        let marker = no_symlink_parents(&record, "owner.json")?;
        let file = no_symlink_parents(&record, "ledger.json")?;
        let owner_bytes =
            fs::read(&marker).map_err(|e| format!("unreadable enrollment owner: {e}"))?;
        let bytes = fs::read(&file).map_err(|e| format!("unreadable enrollment ledger: {e}"))?;
        let ledger: Ledger = decode(&bytes)?;
        let protocol = snapshot_protocol(&ledger.schema, ledger.admission_id.is_some());
        let (expected_owner, admission_matches) = match &protocol {
            SnapshotProtocol::Unleased => (
                value!({"schema":"chrono-worktree-enrollment-owner/v1",
                    "coordinator_root":self.inputs.policy.coordinator_root,"common":self.inputs.common,"path":path}),
                true,
            ),
            SnapshotProtocol::Kernel => {
                let admission = ledger
                    .admission_id
                    .as_deref()
                    .ok_or("missing enrollment metadata identity")?;
                let observed =
                    crate::ownership::identity(&no_symlink_parents(&record, "metadata.lease")?)?;
                (
                    value!({"schema":"chrono-worktree-enrollment-owner/v2",
                    "coordinator_root":self.inputs.policy.coordinator_root,"common":self.inputs.common,
                    "path":path,"admission_id":admission}),
                    observed == admission,
                )
            }
            SnapshotProtocol::Invalid => {
                return Err("unknown enrollment snapshot schema or admission identity".into());
            }
        };
        if !snapshot_owned(
            &protocol,
            json(&owner_bytes)? == expected_owner,
            ledger.coordinator_root == self.inputs.policy.coordinator_root,
            ledger.common == self.inputs.common,
            ledger.entries.iter().all(|entry| entry.path == path),
            admission_matches,
        ) {
            return Err("enrollment snapshot belongs to a different owner".into());
        }
        for entry in &ledger.entries {
            entry.check_agents()?;
            entry.terminal_handoff()?;
        }
        for pending in &ledger.retired_leases {
            pending.check_agent()?;
        }
        if !snapshot_stable(
            directory_id(&record)? == identity,
            fs::read(&marker).map_err(|e| e.to_string())? == owner_bytes,
            fs::read(&file).map_err(|e| e.to_string())? == bytes,
        ) {
            return Err("enrollment snapshot changed during observation; retry status".into());
        }
        Ok(Some(ledger))
    }
    /// Project existing local state and Git inventory; never enroll or dispose.
    fn observe_attention(
        &self,
        r: &mut Runner,
        report: &mut Value,
        all: bool,
    ) -> Result<(), String> {
        use crate::verified_attention::{Attention, classify, needs_attention, pending_for_agent};
        let current = crate::AgentIdentity::from_report(report)?;
        let mut selected = BTreeSet::new();
        let mut unknown_creators = BTreeSet::new();
        let mut declared = BTreeSet::new();
        let mut empty_records = BTreeSet::new();
        let mut unreadable_records = 0;
        let mut namespace_error = None;
        let mut namespace_issues = Vec::new();
        // Read only the declared enrollment metadata to select this agent's work.
        // Other agents' physical checkouts are observed only by explicit all-status.
        if all || current.is_some() {
            match self.enrollment_paths_observed(|issue| namespace_issues.push(issue)) {
                Ok(paths) => {
                    for path in paths {
                        declared.insert(path.clone());
                        match self.enrollment_snapshot(&path) {
                            Ok(Some(ledger)) => {
                                for pending in &ledger.retired_leases {
                                    if pending.creator_agent.is_none() {
                                        unknown_creators.insert(path.clone());
                                    }
                                    if all
                                        || pending_for_agent(
                                            pending
                                                .creator_agent
                                                .as_ref()
                                                .map(|a| a.id.as_str())
                                                .unwrap_or(""),
                                            current.as_ref().map(|a| a.id.as_str()).unwrap_or(""),
                                            true,
                                        )
                                    {
                                        selected.insert(path.clone());
                                    }
                                }
                                let entry = ledger
                                    .entries
                                    .iter()
                                    .find(|e| e.status != "disposed")
                                    .or_else(|| ledger.entries.last());
                                if let Some(entry) = entry {
                                    if path != self.inputs.policy.coordinator_root
                                        && entry.status != "disposed"
                                        && entry.creator_agent.is_none()
                                    {
                                        unknown_creators.insert(path.clone());
                                    }
                                    if all
                                        || pending_for_agent(
                                            entry
                                                .creator_agent
                                                .as_ref()
                                                .map(|a| a.id.as_str())
                                                .unwrap_or(""),
                                            current.as_ref().map(|a| a.id.as_str()).unwrap_or(""),
                                            true,
                                        )
                                    {
                                        selected.insert(path);
                                    }
                                } else {
                                    if all {
                                        selected.insert(path.clone());
                                    }
                                    empty_records.insert(path);
                                }
                            }
                            Ok(None) => {
                                unknown_creators.insert(path.clone());
                                if all {
                                    selected.insert(path);
                                }
                            }
                            Err(_) => {
                                unreadable_records += 1;
                                if all {
                                    selected.insert(path);
                                }
                            }
                        }
                    }
                }
                Err(error) => namespace_error = Some(error),
            }
        }
        let mut inventory = value!({});
        let mut inventory_error = None;
        let git_addresses = match self.observe_inventory(r, &[], &mut inventory, all, &selected) {
            Ok(addresses) => addresses,
            Err(error) => {
                inventory_error = Some(error);
                inventory["worktree_inventory"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|row| row["path"].as_str().map(PathBuf::from))
                    .collect()
            }
        };
        for path in git_addresses {
            if path != self.inputs.policy.coordinator_root
                && (!declared.contains(&path) || empty_records.contains(&path))
            {
                unknown_creators.insert(path);
            }
        }
        let git_rows: BTreeMap<PathBuf, Value> = inventory["worktree_inventory"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| (PathBuf::from(row["path"].as_str().unwrap()), row.clone()))
            .collect();
        let mut paths: BTreeSet<PathBuf> = git_rows.keys().cloned().collect();
        let mut rows = Vec::new();
        paths.extend(selected);
        paths.insert(self.scope.to_path_buf());
        if let Some(error) = &namespace_error {
            rows.push(value!({"path":null,"work_state":"unknown",
                "cleanup_state":"unknown","attention_required":true,
                "agent_attention_required":false,
                "next_action":"inspect-enrollment-namespace","error":error}));
        }
        if let Some(error) = &inventory_error {
            rows.push(
                value!({"path":null,"work_state":"unknown","cleanup_state":"unknown",
                "attention_required":true,"agent_attention_required":false,
                "next_action":"inspect-git-inventory","error":error}),
            );
        }
        for issue in &namespace_issues {
            rows.push(value!({"path":null,"record_path":issue["record_path"],
                "work_state":"unknown","cleanup_state":"unknown",
                "attention_required":true,"agent_attention_required":false,
                "next_action":"inspect-enrollment-namespace","error":issue["error"]}));
        }
        for path in paths {
            let snapshot = self.enrollment_snapshot(&path);
            let entry = snapshot
                .as_ref()
                .ok()
                .and_then(Option::as_ref)
                .and_then(|ledger| {
                    ledger
                        .entries
                        .iter()
                        .find(|e| e.status != "disposed")
                        .or_else(|| ledger.entries.last())
                });
            let physical = fs::symlink_metadata(&path);
            let physical_readable = physical
                .as_ref()
                .map(|_| true)
                .unwrap_or_else(|e| e.kind() == std::io::ErrorKind::NotFound);
            let git = git_rows.get(&path);
            let error = snapshot
                .as_ref()
                .err()
                .cloned()
                .or_else(|| {
                    physical
                        .as_ref()
                        .err()
                        .filter(|e| e.kind() != std::io::ErrorKind::NotFound)
                        .map(ToString::to_string)
                })
                .or_else(|| {
                    git.and_then(|g| g["attachment_error"].as_str())
                        .map(str::to_owned)
                });
            let cleanup = entry.map(|e| e.status.as_str()).unwrap_or("unregistered");
            let view = classify(
                cleanup,
                path == self.inputs.policy.coordinator_root,
                snapshot.is_ok() && physical_readable && error.is_none(),
                entry.is_some(),
                physical.is_ok(),
                git.is_some(),
                git.is_some_and(|g| g["enrollment_match"] == true),
                entry.is_some_and(|e| e.terminal.is_some()),
            );
            // This match only encodes the proved classification for JSON/CLI.
            let (work, action) = match &view {
                Attention::Coordinator => ("coordinator", "none"),
                Attention::Active => ("active", "complete-work-and-finish"),
                Attention::TerminalPending => ("terminal", "maintain"),
                Attention::Retained => ("terminal", "resolve-retention-and-finish"),
                Attention::Disposed => ("terminal", "none"),
                Attention::Unregistered => ("unregistered", "inspect-and-import"),
                Attention::Unknown => ("unknown", "inspect-original-state"),
            };
            let creator = entry.and_then(|e| e.creator_agent.as_ref());
            let report_handoff_pending = entry.is_some_and(Entry::report_handoff_pending);
            let metadata_retirement_pending = path != self.inputs.policy.coordinator_root
                && entry.is_none()
                && physical
                    .as_ref()
                    .err()
                    .is_some_and(|e| e.kind() == std::io::ErrorKind::NotFound)
                && git.is_none()
                && snapshot.as_ref().ok().and_then(Option::as_ref).is_some();
            if metadata_retirement_pending
                && snapshot
                    .as_ref()
                    .ok()
                    .and_then(Option::as_ref)
                    .is_some_and(|ledger| ledger.retired_leases.is_empty())
            {
                unknown_creators.insert(path.clone());
            }
            let attention_required = needs_attention(&view) || report_handoff_pending;
            let action = if report_handoff_pending {
                "recover-result-handoff"
            } else if metadata_retirement_pending {
                "maintain-metadata"
            } else {
                action
            };
            let agent_attention = pending_for_agent(
                creator.map(|a| a.id.as_str()).unwrap_or(""),
                current.as_ref().map(|a| a.id.as_str()).unwrap_or(""),
                attention_required,
            );
            rows.push(value!({"path":path,"work_state":work,"cleanup_state":cleanup,
                "branch":entry.map(Entry::current_branch),"creator_agent":creator,
                "custodian_agent":entry.and_then(|e| e.custodian_agent.as_ref()),
                "cleanup_progress":entry.and_then(|e| e.cleanup.as_ref()),
                "agent_attention_required":agent_attention,
                "attention_required":attention_required,"next_action":action,
                "report_handoff_pending":report_handoff_pending,
                "metadata_retirement_pending":metadata_retirement_pending,
                "ledger_path":record_directory(&self.directory, &path)?.join("ledger.json"),
                "physical_present":physical.is_ok(),"git_registered":git.is_some(),
                "terminal_receipt":entry.and_then(|e| e.terminal.as_ref()).filter(|t| t.established.is_none()).map(|t| &t.receipt),
                "terminal_handoff":entry.map(Entry::terminal_handoff).transpose()?.flatten(),
                "cleanup_receipt":entry.and_then(|e| e.attempts.last()).and_then(|a| a.receipt.as_ref()),
                "git_observation":git,"error":error}));
            if let Some(ledger) = snapshot.as_ref().ok().and_then(Option::as_ref) {
                for pending in &ledger.retired_leases {
                    let agent_attention = pending_for_agent(
                        pending
                            .creator_agent
                            .as_ref()
                            .map(|a| a.id.as_str())
                            .unwrap_or(""),
                        current.as_ref().map(|a| a.id.as_str()).unwrap_or(""),
                        true,
                    );
                    rows.push(value!({"path":path,"record_kind":"retired-lease",
                        "work_state":"terminal","cleanup_state":"capability-retirement-pending",
                        "branch":pending.branch,"creator_agent":pending.creator_agent,
                        "retired_lease_path":pending.ownership.path,"error":pending.error,
                        "attention_required":true,"agent_attention_required":agent_attention,
                        "next_action":"maintain-retired-lease"}));
                }
            }
        }
        report["worktree_status"] = value!({"schema":"chrono-worktree-status/v1",
            "scope":if all {"coordinator"} else if current.is_some() {"target-and-current-agent"} else {"target"},
            "agent":report["agent"],"unknown_creator_records":unknown_creators.len(),
            "unreadable_records":unreadable_records,"namespace_error":namespace_error,
            "namespace_issues":namespace_issues,"inventory_error":inventory_error,
            "agent_observation_complete":current.is_some() && unknown_creators.is_empty()
                && unreadable_records == 0 && namespace_error.is_none() && namespace_issues.is_empty()
                && inventory_error.is_none(),"worktrees":rows});
        match inventory_error {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // Drop metadata leases before dispatch. Keep this operation's fixed
    // registrations so completion cannot activate the coordinator as a caller.
    // verus-boundary b8fcbefb32a610159523698b80e472cd3f3a29695e7e354c9720e4a119af135c Transfer the loaded PolicyInputs out of the manager without reconstructing ownership.
    fn into_inputs(self) -> PolicyInputs {
        self.inputs
    }

    // verus-boundary 9329bd57f26f46281fea5a1f029ae4237259dcb2d502de42cc678bed7f6e59ba Use protect_coordinator to open a separate native read scope only for a distinct unprotected coordinator.
    fn protect_reports(&self, r: &mut Runner, invoking: &Path) -> Result<(), String> {
        let coordinator = &self.inputs.policy.coordinator_root;
        if protect_coordinator(coordinator != invoking, r.coordinator_inputs.is_some()) {
            // Maintain a distinct coordinator once and retain only this
            // invocation's explicitly read originals until publication.
            r.coordinator_inputs = Some(crate::retention::read_scope(coordinator)?);
        }
        Ok(())
    }

    // verus-boundary 2f43994ff87735d8b8ce1a2c619b35cf0cd6d4e07798056d9348c9d484cd0620 Pass the metadata result through mapped_inputs to restore_absent_policy with the original manager.
    fn open(
        r: &mut Runner,
        root: &Path,
        config_path: &str,
        bytes: &[u8],
        token: &str,
        scope: &Path,
        exclusive_namespace: bool,
        wait: bool,
    ) -> Result<Option<Self>, String> {
        mapped_inputs(
            Self::open_metadata(
                r,
                root,
                config_path,
                bytes,
                token,
                scope,
                exclusive_namespace,
                wait,
                false,
            )?,
            |mut manager| {
                manager.restore_absent_policy(r)?;
                Ok(manager)
            },
        )
    }
    // Metadata ownership and its durable consumers do not depend on whether an
    // absent checkout's adopted policy can still be interpreted.
    // verus-boundary f387d0e3c23ce326e00f0f0ca6260aa7591192bd1879b971fc089fdeb7030aa9 Use mapped_inputs to bind PolicyInputs::load to the selected shared or exclusive namespace acquisition.
    fn open_metadata(
        r: &mut Runner,
        root: &Path,
        config_path: &str,
        bytes: &[u8],
        token: &str,
        scope: &Path,
        exclusive_namespace: bool,
        wait: bool,
        recover_published_results: bool,
    ) -> Result<Option<Self>, String> {
        mapped_inputs(PolicyInputs::load(r, root, config_path, bytes)?, |inputs| {
            Self::from_inputs(
                r,
                inputs,
                token,
                scope,
                if exclusive_namespace {
                    EnrollmentAccess::Exclusive
                } else {
                    EnrollmentAccess::Shared
                },
                wait,
                true,
                recover_published_results,
            )
        })
    }
    fn from_inputs(
        r: &mut Runner,
        inputs: PolicyInputs,
        token: &str,
        scope: &Path,
        access: EnrollmentAccess,
        wait: bool,
        protect: bool,
        recover_published_results: bool,
    ) -> Result<Self, String> {
        let scope = absolute(scope, true)?;
        let policy = &inputs.policy;
        let anchor = &policy.coordinator_root;
        let common = inputs.common.clone();
        let directory = no_symlink_parents(anchor, policy.state_directory.trim_end_matches('/'))?;
        fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
        if directory.join("ledger.json").exists() || directory.join("owner.json").exists() {
            return Err("aggregate cleanup state is retired; preserve originals and partition the current enrollments before adoption".into());
        }
        let namespace = open_namespace(
            &inputs,
            &directory,
            matches!(access, EnrollmentAccess::Exclusive),
            wait.then_some(std::time::Duration::from_secs(r.config.timeout_seconds)),
        )?;
        let record_directory = prepare_enrollment_directory(&directory, &scope, &access)?;
        let kernel = policy.schema == "chrono-worktree-automatic-cleanup/v2";
        let directory_lease = if kernel {
            Some(
                crate::ownership::DirectoryLease::acquire(
                    &record_directory,
                    true,
                    wait.then_some(std::time::Duration::from_secs(r.config.timeout_seconds)),
                )?
                .ok_or("enrollment metadata is busy")?,
            )
        } else {
            None
        };
        if record_directory.join("retirement.json").exists() {
            return Err("enrollment metadata retirement is pending; resume maintain".into());
        }
        let ledger_path = no_symlink_parents(&record_directory, "ledger.json")?;
        let marker = no_symlink_parents(&record_directory, "owner.json")?;
        // Recheck under the directory lease. A partial or retired address cannot
        // authorize finish to publish a replacement owner or metadata lease.
        let initialize = enrollment_initialization(
            &access,
            || marker.try_exists().map_err(|e| e.to_string()),
            "enrollment owner missing; preserve its records",
        )?;
        let gate_path = record_directory.join("gate.lock");
        let gate = if kernel {
            if gate_path.exists() {
                return Err("unknown enrollment gate; preserve its records".into());
            }
            let owner = if marker.exists() {
                Some(json(&fs::read(&marker).map_err(|e| e.to_string())?)?)
            } else {
                None
            };
            let expected = owner
                .as_ref()
                .map(|v| {
                    v["admission_id"]
                        .as_str()
                        .ok_or("missing enrollment metadata identity")
                })
                .transpose()?;
            let path = record_directory.join("metadata.lease");
            let lease = Lease::acquire(
                &path,
                expected,
                initialize && expected.is_none(),
                true,
                wait.then_some(std::time::Duration::from_secs(r.config.timeout_seconds)),
            )?
            .ok_or("enrollment metadata is busy")?;
            Gate {
                path,
                token: token.into(),
                lease: Some(lease),
                directory: directory_lease,
            }
        } else {
            let waiting = std::time::Instant::now();
            loop {
                match fs::create_dir(&gate_path) {
                    Ok(()) => break,
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                        if !wait
                            || waiting.elapsed()
                                >= std::time::Duration::from_secs(r.config.timeout_seconds)
                        {
                            return Err("enrollment metadata remains busy or interrupted; no lock was expired".into());
                        }
                        std::thread::sleep(std::time::Duration::from_millis(10));
                    }
                    Err(e) => return Err(e.to_string()),
                }
            }
            let gate = Gate {
                path: gate_path,
                token: token.into(),
                lease: None,
                directory: None,
            };
            fs::write(gate.path.join("owner"), token).map_err(|e| e.to_string())?;
            gate
        };
        let schema = if kernel {
            "chrono-worktree-enrollment-state/v2"
        } else {
            "chrono-worktree-enrollment-state/v1"
        };
        let admission_id = gate.lease.as_ref().map(|l| l.id().to_owned());
        let expected_owner = if kernel {
            value!({"schema":"chrono-worktree-enrollment-owner/v2","coordinator_root":anchor,"common":common,"path":scope,"admission_id":admission_id})
        } else {
            value!({"schema":"chrono-worktree-enrollment-owner/v1","coordinator_root":anchor,"common":common,"path":scope})
        };
        let ledger: Ledger = match fs::read(&ledger_path) {
            Ok(b) => decode(&b)?,
            Err(e)
                if initialize && e.kind() == std::io::ErrorKind::NotFound && !marker.exists() =>
            {
                let ledger = Ledger {
                    schema: schema.into(),
                    coordinator_root: anchor.clone(),
                    common: common.clone(),
                    entries: vec![],
                    admission_id: admission_id.clone(),
                    retired_leases: vec![],
                };
                if !kernel {
                    write_json(&marker, &expected_owner, true)?;
                }
                write_json(&ledger_path, &ledger, true)?;
                ledger
            }
            Err(e) => {
                return Err(format!(
                    "missing or unreadable cleanup ledger; preserve enrolled work: {e}"
                ));
            }
        };
        if ledger.schema != schema
            || ledger.coordinator_root != *anchor
            || ledger.common != common
            || ledger.admission_id != admission_id
        {
            return Err(
                "cleanup ledger/ownership identity mismatch; preserve legacy records".into(),
            );
        }
        if initialize && kernel && !marker.exists() && ledger.entries.is_empty() {
            write_json(&marker, &expected_owner, true)?;
        }
        if json(&fs::read(&marker).map_err(|e| e.to_string())?)? != expected_owner {
            return Err("cleanup owner identity mismatch".into());
        }
        // Entries are successive physical attachments, with disposed generations
        // retained in order. A pathname may have only one unresolved generation.
        let mut paths = BTreeMap::new();
        for pending in &ledger.retired_leases {
            pending.check_agent()?;
            if !kernel {
                return Err("retired capabilities require kernel ownership".into());
            }
        }
        for e in &ledger.entries {
            if e.path != scope {
                return Err("enrollment record contains another worktree".into());
            }
            e.check_agents()?;
            if e.cache_only && (e.path != *anchor || e.status != "active" || e.terminal.is_some()) {
                return Err(
                    "main cache enrollment cannot authorize terminal worktree disposal".into(),
                );
            }
            if paths
                .insert(&e.path, e.status.as_str())
                .is_some_and(|previous| previous != "disposed")
                || !matches!(
                    e.status.as_str(),
                    "active" | "terminal" | "disposed" | "retained"
                )
                || (e.status == "active") != e.terminal.is_none()
                || (e.status == "disposed" && !e.uses.is_empty())
            {
                return Err("invalid cleanup enrollment state".into());
            }
            absolute(&e.path, true)?;
        }
        let mut manager = Self {
            inputs,
            ledger,
            directory,
            scope,
            record_directory,
            _namespace: namespace,
            _gate: gate,
        };
        if recover_published_results {
            manager.reconcile_published_results()?;
        }
        if protect {
            manager.protect_originals()?;
        }
        Ok(manager)
    }
    /// The enrollment is an actual durable consumer, independently of any
    /// invocation's read scope. These are the fields owned by this schema;
    /// neither JSON traversal nor a directory scan defines dependencies.
    // verus-boundary 1cabe9fe0b40f3275a7ca312ac6979a02ddefa7652af414e225dc08083af5350 Project ledger and JSON fields into enrollment_originals and the receipt, handoff, attempt and use selectors. Decode typed receipts and collect their native paths in the ordered set.
    fn original_paths(&self, ledger: &Ledger) -> Result<BTreeSet<String>, String> {
        use crate::verified_lifecycle as policy;
        let mut paths = BTreeSet::new();
        policy::recover_entries(&mut paths, ledger.entries.len(), |paths, i| {
            let e = &ledger.entries[i];
            let receipt = &e.enrollment["receipt"];
            let (birth, report) = policy::enrollment_originals(
                e.enrollment["kind"].as_str().unwrap_or(""),
                e.adopted_birth.is_some(),
                e.has_adopted_policy(),
                e.cache_only,
                !e.uses.is_empty(),
                e.report_handoff_pending(),
                receipt["source_root"].is_null(),
                || receipt["source_root"] == value!(self.inputs.policy.coordinator_root),
                receipt["report_path"].as_str(),
                || self.policy_binding(e).map(|_| ()),
            )?;
            paths.extend(report.map(str::to_owned));
            policy::recover_entries(&mut *paths, policy::ORIGINAL_RECEIPTS, |set, index| {
                policy::original_receipt_slot(
                    set,
                    index,
                    birth,
                    |set, field| {
                        let receipt: Option<Receipt> =
                            serde_json::from_value(e.enrollment[field].clone())
                                .map_err(|error| format!("invalid enrollment {field}: {error}"))?;
                        set.extend(receipt.map(|r| r.path));
                        Ok::<_, String>(set)
                    },
                    |set, field| {
                        let receipts: Option<Vec<Receipt>> =
                            serde_json::from_value(e.enrollment[field].clone())
                                .map_err(|error| format!("invalid enrollment {field}: {error}"))?;
                        set.extend(receipts.into_iter().flatten().map(|r| r.path));
                        Ok(set)
                    },
                )
            })?;
            paths.extend(
                policy::terminal_dependency(e.terminal.as_ref().map(|t| &t.receipt.path), || {
                    e.terminal_handoff()
                })?
                .cloned(),
            );
            let observed = &e.enrollment["observed_explicit_removal"];
            let explicit = policy::explicit_originals(
                !observed.is_null(),
                observed["cleanup"]["path"].as_str(),
                observed["intent"]["path"].as_str(),
                observed["terminal_receipt"]["path"].as_str(),
                e.enrollment["pending_explicit_cleanup"]["path"].as_str(),
            )?;
            paths.extend(explicit.into_iter().flatten().map(str::to_owned));
            let retired = !e.enrollment["age_retirement"].is_null();
            let last_pending = e.attempts.last().is_some_and(|a| a.receipt.is_none());
            paths.extend(e.attempts.iter().enumerate().filter_map(|(index, a)| {
                policy::attempt_dependency(
                    &a.path,
                    retired,
                    a.receipt.is_none(),
                    last_pending,
                    index,
                    e.attempts.len(),
                )
                .cloned()
            }));
            paths.extend(
                e.cache_attempts
                    .iter()
                    .flat_map(|a| [a.intent.path.clone(), a.path.clone()]),
            );
            paths.extend(
                e.policy_migrations
                    .iter()
                    .chain(&e.main_cache_adoptions)
                    .map(|r| r.path.clone()),
            );
            paths.extend(
                policy::disposed_dependency(
                    e.cleanup
                        .as_ref()
                        .map(|p| (&p.stage, p.report_path.as_deref())),
                )
                .map(str::to_owned),
            );
            policy::recover_entries(&mut *paths, e.uses.len(), |set, index| {
                let token = &e.uses[index];
                set.extend(policy::use_dependencies(relative_path(token), |prefix| {
                    format!("{}{prefix}{token}.json", self.inputs.policy.state_directory)
                })?);
                Ok::<_, String>(set)
            })?;
            Ok::<_, String>(paths)
        })?;
        Ok(paths)
    }
    // verus-boundary 7ca2533ca4451e9e5831d0a076a84d90128457d505c579d6afc721c969d0b821 Supply the native checkout UTF-8 address and SHA-256 operation to enrollment_role.
    fn original_role(&self) -> Result<String, String> {
        crate::verified_lifecycle::enrollment_role(self.scope.to_str(), |addr| {
            sha256(addr.as_bytes())
        })
    }
    // verus-boundary 9ab03420f1514ae22adc3e7b1787093d0f20a60c82c4da079bf3d3a832e14e13 Bind native inventory acquisition and the ledger set, prune and reference APIs to protect_references.
    fn protect_originals(&self) -> Result<(), String> {
        crate::verified_lifecycle::protect_references(
            crate::retention::Inventory::adopted(&self.inputs.policy.coordinator_root),
            || {
                self.original_paths(&self.ledger)
                    .map(|paths| paths.into_iter().collect::<Vec<_>>())
            },
            || self.original_role(),
            |inventory, role, paths| inventory.prune_reference_paths(role, paths),
            |inventory, role, paths| inventory.reference_paths(role, paths),
        )
    }
    // verus-boundary d1f2f142124bd4f73129b6453ae536023fd77a501ab4b906c0bedfb51d4aa15a Read the native receipt, guarded file and JSON fields and supply the inventory and dependency APIs to result_document, result_report_matches and bind_published_result.
    fn published_result(
        &self,
        receipt: &Receipt,
        binding: &str,
        role: &str,
    ) -> Result<
        Option<(
            Option<crate::retention::Guard>,
            Option<crate::retention::Guard>,
        )>,
        String,
    > {
        use crate::verified_lifecycle as policy;
        let root = &self.inputs.policy.coordinator_root;
        let receipt_guard = crate::retention::consumer_read_guard(root, &receipt.path, role)?;
        let original = json(&self.receipt(receipt)?)?;
        policy::with_pending(original["report_path"].as_str(), None, |path| {
            let physical = no_symlink_parents(root, path)?;
            let report_guard = crate::retention::consumer_read_guard(root, path, role)?;
            let read = fs::read(physical)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
            let document = policy::result_document(read, |bytes| json(bytes))?;
            policy::with_pending(document, None, |(bytes, report)| {
                let accepted = policy::bind_published_result(
                    policy::result_report_matches(
                        report["schema"].as_str(),
                        report["report_path"] == path,
                        report["status"].as_str(),
                        report[binding] == value!(receipt),
                    ),
                    || crate::retention::Inventory::adopted(root),
                    |inventory| {
                        inventory.published_original(path, &sha256(&bytes), bytes.len() as u64)
                    },
                    || crate::recovery::bind_report_inputs_for_consumer(root, &report, Some(role)),
                );
                policy::guarded_result(accepted, (report_guard, receipt_guard))
            })
        })
    }

    /// These are pending report handoffs, not an additional command history.
    /// A full original accepting this receipt ends only its interim ledger
    /// reference. The report's own consumers and dependency edges remain.
    // verus-boundary 17ad8a812c96dca78787a855ee0893a98403ddafb7c049dd26b50198b1d67d2e Supply ledger rows, typed pending lists and native JSON updates to recover_entries, result_fields and finish_pending_result with both read guards.
    fn reconcile_published_results(&mut self) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let role = self.original_role()?;
        let count = self.ledger.entries.len();
        policy::recover_entries(&mut *self, count, |manager, i| {
            policy::recover_entries(&mut *manager, policy::RESULT_KINDS, |state, kind| {
                let (field, binding) = policy::result_fields(kind);
                let receipts: Option<Vec<Receipt>> =
                    serde_json::from_value(state.ledger.entries[i].enrollment[field].clone())
                        .map_err(|e| format!("invalid pending result handoff: {e}"))?;
                let receipts = receipts.unwrap_or_default();
                policy::recover_entries(&mut *state, receipts.len(), |entry, j| {
                    let receipt = &receipts[j];
                    let transfer = entry.published_result(receipt, binding, &role)?;
                    policy::finish_pending_result(
                        entry,
                        transfer,
                        |owner| {
                            let pending = owner.ledger.entries[i].enrollment[field]
                                .as_array_mut()
                                .ok_or("pending result handoffs")?;
                            let exact = value!(receipt);
                            pending.retain(|value| policy::keep_pending_result(*value == exact));
                            let empty = pending.is_empty();
                            Ok((owner, empty))
                        },
                        |owner| {
                            owner.ledger.entries[i]
                                .enrollment
                                .as_object_mut()
                                .ok_or("enrollment object")?
                                .remove(field);
                            Ok(owner)
                        },
                        |owner| owner.save_result_handoff(),
                    )
                })?;
                Ok::<_, String>(state)
            })?;
            Ok::<_, String>(manager)
        })?;
        policy::after_check(self.reconcile_terminal_handoffs(), || {
            self.reconcile_cleanup_results()
        })
    }

    // verus-boundary 70c9db728439595020050d377a4d2ca6785c8656f1fa074c8670a4b9bfbf711a Project serde_json fields and native host path, configuration and attempt identifiers into AutomaticCleanupReceipt.
    fn cleanup_receipt_identity(
        &self,
        report: &Value,
        attempt: &Attempt,
    ) -> crate::verified_lifecycle::AutomaticCleanupReceipt {
        crate::verified_lifecycle::AutomaticCleanupReceipt {
            schema_matches: report["schema"] == "chrono-worktree-report/v1",
            cleanup_operation: report["operation"] == "cleanup",
            automatic: report["automatic_cleanup"] == true,
            host_matches: report["source_root"] == value!(self.inputs.policy.coordinator_root),
            config_matches: report["config_path"] == self.inputs.config_path,
            attempt_matches: report["report_path"] == attempt.path,
            token_matches: report["lock_reason"] == attempt.token,
        }
    }

    /// A sealed producer can outlive its caller's ledger update. Recover only
    /// the original result reference; cleanup effects still require their own
    /// identity, ownership and Git checks in the normal execution path.
    // verus-boundary 4217ca5eb70380fe9461d909d4f41fe24a1e82afc656edced7923a85de260473 Supply typed ledger fields, producer JSON, guarded receipt I/O and native storage to pending_cleanup, defer_cleanup, read_cleanup_result, confirm_cleanup and persist_handoff.
    fn reconcile_cleanup_results(&mut self) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let root = self.inputs.policy.coordinator_root.clone();
        policy::with_pending(
            crate::retention::Inventory::adopted(&root)?,
            (),
            |inventory| {
                let role = self.original_role()?;
                let config: crate::Config = decode(&self.inputs.anchor_config_bytes)?;
                let count = self.ledger.entries.len();
                policy::recover_entries(self, count, |state, i| {
                    let e = &state.ledger.entries[i];
                    let pending = policy::pending_cleanup(
                        !e.enrollment["age_retirement"].is_null(),
                        e.attempts.last().map(|a| (a, a.receipt.is_some())),
                        e.terminal.as_ref(),
                        || e.terminal_handoff(),
                        |a| a.path == format!("{}{}.json", config.report_directory, a.token),
                    )?;
                    let transfer =
                        policy::with_pending(pending, None, |(attempt, terminal, handoff)| {
                            let source =
                                inventory.producer_status("lifecycle-original", &attempt.path)?;
                            let records = &source["records"];
                            let record = &records[0];
                            let defer = policy::defer_cleanup(
                                records.as_array().map_or(0, Vec::len),
                                record["sealed"].as_bool(),
                                record["outcome"]["publication"] == "interrupted",
                                record["outcome"]["completion"] == "not-established",
                                !record["observed_return"].is_null(),
                            );
                            policy::read_cleanup_result(
                                defer,
                                || {
                                    crate::retention::consumer_read_guard(
                                        &root,
                                        &attempt.path,
                                        &role,
                                    )
                                },
                                || {
                                    crate::recovery::state_bytes_for_consumer(
                                        &root,
                                        &attempt.path,
                                        Some(&role),
                                    )
                                },
                                |bytes| json(bytes),
                                |bytes, report| {
                                    policy::confirm_cleanup(
                                        policy::published_cleanup_receipt(
                                            &state.cleanup_receipt_identity(report, attempt),
                                            report["status"].as_str().unwrap_or(""),
                                            report
                                                .get("terminal_handoff")
                                                .map(|facts| facts == &handoff),
                                            report["terminal_receipt"] == value!(terminal.receipt),
                                        ),
                                        || {
                                            inventory.published_original(
                                                &attempt.path,
                                                &sha256(bytes),
                                                bytes.len() as u64,
                                            )
                                        },
                                        || state.verify_inputs(report),
                                    )
                                },
                                |bytes| sha256(bytes),
                            )
                        })?;
                    policy::persist_handoff(state, transfer, |manager, sha256| {
                        let attempt = manager.ledger.entries[i].attempts.last_mut().unwrap();
                        attempt.receipt = Some(Receipt {
                            path: attempt.path.clone(),
                            sha256,
                        });
                        // Keep the existing read capability through the atomic update.
                        manager.save_result_handoff()?;
                        Ok(manager)
                    })
                })
            },
        )
    }

    /// Older terminals can predate the retention store. An already published
    /// cleanup which read those exact bytes can identify the terminal facts
    /// for completed artifacts-only history. It cannot establish tree removal.
    // verus-boundary d55683e2042da4663e862be940cc0ede69a81cac79944e71f1618ba994e4069b Supply the last native attempt, report configuration, JSON fields and retention I/O to cleanup_candidate, guarded_receipt, consume_cleanup and preserved_cleanup_consumed_terminal.
    fn cleanup_consumed_terminal(
        &self,
        entry: &Entry,
        terminal: &Terminal,
        terminal_bytes: &[u8],
        inventory: &crate::retention::Inventory,
        role: &str,
    ) -> Result<bool, String> {
        use crate::verified_lifecycle as policy;
        let candidate = policy::cleanup_candidate(
            policy::artifacts_only_terminal(
                &entry.status,
                terminal.artifacts_only,
                terminal.dispose_evidence,
            ),
            entry.attempts.last().map(|a| (a, a.receipt.as_ref())),
            |attempt, receipt| {
                let config: crate::Config = decode(&self.inputs.anchor_config_bytes)?;
                Ok::<_, String>(policy::cleanup_path(
                    &receipt.path,
                    &attempt.path,
                    &format!("{}{}.json", config.report_directory, attempt.token),
                ))
            },
        );
        let root = &self.inputs.policy.coordinator_root;
        let original = policy::guarded_receipt(
            candidate,
            |(_, receipt)| crate::retention::consumer_read_guard(root, &receipt.path, role),
            |(_, receipt)| self.receipt(receipt),
        );
        policy::consume_cleanup(
            original,
            |(_, receipt), len| {
                inventory.published_original(&receipt.path, &receipt.sha256, len as u64)
            },
            |(_, receipt)| inventory.producer_status("lifecycle-original", &receipt.path),
            |bytes| json(bytes),
            |(attempt, _), source, result| {
                let records = &source["records"];
                let released = policy::released_record(
                    records.as_array().map_or(0, Vec::len),
                    records[0]["phase"].as_str(),
                    records[0]["sealed"].as_bool(),
                );
                policy::preserved_cleanup_consumed_terminal(
                    &self.cleanup_receipt_identity(result, attempt),
                    released,
                    result["destination"] == value!(entry.path),
                    result["head"] == terminal.head,
                    result["status"].as_str().unwrap_or(""),
                    result["worktree_removal"].as_str().unwrap_or(""),
                    result["terminal_receipt"] == value!(terminal.receipt),
                    result["terminal_input"]
                        == self.retained_input(&terminal.receipt.path, terminal_bytes, "receipt"),
                )
            },
        )
    }

    // verus-boundary 4e53ba2f11911cbee27211b9a7379927c056a9a023303c93cbd342b1bc0909ee Supply ledger references, JSON projections, retention I/O and native assignment to recover_entries, guarded_receipt, terminal_transfer, publication_digest and save_transfer.
    fn reconcile_terminal_handoffs(&mut self) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let role = self.original_role()?;
        let count = self.ledger.entries.len();
        policy::recover_entries(self, count, |manager, i| {
            let root = &manager.inputs.policy.coordinator_root;
            let e = &manager.ledger.entries[i];
            let pending = policy::pending_terminal(
                e.terminal_handoff(),
                !e.enrollment["age_retirement"].is_null(),
                e.terminal.as_ref(),
            );
            let original = policy::guarded_receipt(
                pending,
                |terminal| {
                    crate::retention::consumer_read_guard(root, &terminal.receipt.path, &role)
                },
                |terminal| manager.receipt(&terminal.receipt),
            );
            let transfer = policy::terminal_transfer(
                original,
                |bytes| json(bytes),
                |terminal, original| {
                    policy::recover_original(
                        policy::terminal_original(original["schema"].as_str()),
                        || {
                            policy::absence_original(
                                &e.status,
                                e.enrollment["absent_adoption"] == value!(terminal.receipt),
                                original["binding"] == Self::birth_binding(e),
                                original["head"].as_str(),
                                &terminal.head,
                                &terminal.retained_commit,
                                terminal.dispose_evidence,
                                terminal.artifacts_only,
                                original["observed_worktree"].as_str(),
                                original["original_outcomes"].as_str(),
                                original["task_completion"].as_str(),
                            )
                        },
                        || {
                            policy::completion_original(
                                original["path"] == value!(e.path),
                                original["attachment"] == value!(e.attachment),
                                original["head"].as_str(),
                                &terminal.head,
                                original["retained_commit"].as_str(),
                                &terminal.retained_commit,
                                original["dispose_evidence"].as_bool(),
                                terminal.dispose_evidence,
                                original["artifacts_only"].as_bool(),
                                terminal.artifacts_only,
                                original["handoff"].as_str(),
                            )
                        },
                    )
                },
                |terminal, bytes, guarded| {
                    policy::publication_digest(
                        crate::retention::Inventory::adopted(root),
                        guarded,
                        |owner| {
                            owner.published_original(
                                &terminal.receipt.path,
                                &terminal.receipt.sha256,
                                bytes.len() as u64,
                            )
                        },
                        |owner| manager.cleanup_consumed_terminal(e, terminal, bytes, owner, &role),
                        || crate::document::digest(&e.terminal_facts(terminal)),
                    )
                },
            );
            policy::save_transfer(
                manager,
                transfer,
                |state, binding| {
                    state.ledger.entries[i]
                        .terminal
                        .as_mut()
                        .unwrap()
                        .established = Some(binding);
                    state
                },
                |state| state.save_result_handoff(),
            )
        })
    }

    // verus-boundary 7315f2a5fbf0109f4f6d113b7751b59a1b55afe14066224502b2c87aafca842a Use live_policy to select current-target validation and retained input restoration for the observed enrollment.
    fn adopt_live_policy(&mut self, r: &mut Runner) -> Result<(), String> {
        let (original, imported) = if let Some(i) = self.current_entry(&self.scope) {
            let entry = &self.ledger.entries[i];
            (
                self.policy_binding(entry)?.policy_source.is_some(),
                entry.enrollment["kind"] == "import",
            )
        } else {
            (false, false)
        };
        // An import still validates its current target before restoring its retained source.
        let (target, restore) = live_policy(original, imported);
        if target {
            self.adopt_target_policy(r)?;
        }
        if restore {
            self.restore_adopted_policy(r)?;
        }
        Ok(())
    }

    // verus-boundary bb51e7ae72d0c44cfbe43ec68ced55bf30c6cfe7dd8cc2d98ec240affe54294f Apply policy_bytes_or_missing and policy_namespace_matches before replacing the loaded policy inputs.
    fn adopt_target_policy(&mut self, r: &mut Runner) -> Result<(), String> {
        if self.scope == self.inputs.source_root {
            return Ok(());
        }
        // A target without its own cleanup policy keeps the invoking policy.
        let path = no_symlink_parents(&self.scope, &self.inputs.config_path)?;
        let Some(bytes) = policy_bytes_or_missing(
            fs::read(path).map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )?
        else {
            return Ok(());
        };
        if let Some(inputs) = PolicyInputs::load(r, &self.scope, &self.inputs.config_path, &bytes)?
        {
            if !policy_namespace_matches(
                &policy_namespace(&self.inputs.policy),
                &policy_namespace(&inputs.policy),
            ) {
                return Err(
                    "selected worktree ownership namespace differs from invoking host".into(),
                );
            }
            self.inputs = inputs;
        }
        Ok(())
    }

    // verus-boundary be4563409d0f04f7be273cade765f914fbc45abab32c4d51edee0e48c53fd2e6 Use managed_import and restore_present_import to select the retained original or live policy.
    fn adopt_cleanup_policy(&mut self, r: &mut Runner, maintenance: bool) -> Result<(), String> {
        let imported = self
            .current_entry(&self.scope)
            .is_some_and(|i| self.ledger.entries[i].enrollment["kind"] == "import");
        // An optional retention owner supplies the identity-bound original.
        // Other hosts retain their existing current-target validation path.
        let managed_originals = managed_import(imported, maintenance, || {
            Ok(
                crate::retention::Inventory::adopted(&self.inputs.policy.coordinator_root)?
                    .is_some(),
            )
        })?;
        if crate::verified_lifecycle::restore_present_import(
            imported,
            maintenance,
            managed_originals,
        ) {
            self.restore_adopted_policy(r)
        } else {
            self.adopt_live_policy(r)
        }
    }

    // verus-boundary 58b23596fd00d9266a91df8c601a889e90e3cf182a676953a7546d833ad92b80 Feed native target presence into restore_missing before restoring adopted inputs.
    fn restore_absent_policy(&mut self, r: &mut Runner) -> Result<(), String> {
        restore_missing(self.scope.exists(), || self.restore_adopted_policy(r))
    }

    /// Imports retain the caller's adopted policy until explicit migration.
    /// Interrupted removal uses the same fixed inputs after checkout removal.
    /// Only candidate code executes; target configuration stays bound raw data.
    fn restore_adopted_policy(&mut self, r: &mut Runner) -> Result<(), String> {
        let Some(i) = self.current_entry(&self.scope) else {
            return Ok(());
        };
        let entry = &self.ledger.entries[i];
        let original_binding = self.policy_binding(entry)?;
        let mut binding = original_binding.clone();
        let mut import_handoff = false;
        let root = self.inputs.policy.coordinator_root.clone();
        // An import adopts the caller's policy while retaining the target's raw
        // input bindings. Those are separate sources until an explicit migration.
        let mut _original_guard = None;
        if let Some(source) = binding.policy_source.take() {
            binding.head = source.head;
            binding.inputs = source.inputs;
        } else {
            match crate::verified_lifecycle::adopted_policy_source(
                entry.enrollment["kind"].as_str().unwrap_or(""),
                entry.has_adopted_policy(),
                &binding.head,
                &self.inputs.source_head,
                &binding.policy_sha256,
                &sha256(&self.inputs.policy_bytes),
            ) {
                crate::verified_lifecycle::AdoptedPolicySource::Current => return Ok(()),
                crate::verified_lifecycle::AdoptedPolicySource::RetainedTarget => (),
                crate::verified_lifecycle::AdoptedPolicySource::ImportedOriginal => {
                    let path = entry.enrollment["receipt"]["report_path"]
                        .as_str()
                        .ok_or("import enrollment lacks its original report path")?;
                    _original_guard =
                        crate::retention::consumer_read_guard(&root, path, &self.original_role()?)?;
                    let bytes = crate::recovery::state_bytes_for_consumer(
                        &root,
                        path,
                        Some(&self.original_role()?),
                    )?;
                    let inventory = crate::retention::Inventory::adopted(&root)?
                        .ok_or("import policy restoration requires its published original")?;
                    let published =
                        inventory.published_original(path, &sha256(&bytes), bytes.len() as u64)?;
                    let report = json(&bytes)?;
                    let fields = crate::verified_lifecycle::ImportedPolicyReceipt {
                        schema: report["schema"].as_str(),
                        operation: report["operation"].as_str(),
                        status: report["status"].as_str(),
                        source_root: report["source_root"].as_str(),
                        report_path: report["report_path"].as_str(),
                        config_path: report["config_path"].as_str(),
                    };
                    if !crate::verified_lifecycle::imported_policy_receipt_valid(
                        &fields,
                        published,
                        root.to_str().ok_or("non-UTF8 coordinator root")?,
                        path,
                        &self.inputs.config_path,
                    ) {
                        return Err("import policy original does not bind this adoption".into());
                    }
                    self.verify_inputs(&report)?;
                    binding.head = crate::verified_lifecycle::imported_policy_source_commit(
                        report.get("policy_source_commit").is_some(),
                        report["policy_source_commit"].as_str(),
                        report["source_commit"].as_str(),
                    )
                    .ok_or("import policy original lacks a valid fixed policy source commit")?
                    .into();
                    facts::full_oid(&binding.head)?;
                    let config_sha256 = report["config_sha256"]
                        .as_str()
                        .ok_or("import policy original lacks its configuration digest")?;
                    binding.inputs = BTreeMap::from([
                        (self.inputs.config_path.clone(), Some(config_sha256.into())),
                        (
                            self.inputs.policy_path.clone(),
                            Some(binding.policy_sha256.clone()),
                        ),
                    ]);
                    import_handoff = true;
                }
            }
        }
        let config_bytes = r.blob(&root, &binding.head, &self.inputs.config_path)?;
        let policy_bytes = r.blob(&root, &binding.head, &self.inputs.policy_path)?;
        let expected = BTreeMap::from([
            (self.inputs.config_path.clone(), Some(sha256(&config_bytes))),
            (self.inputs.policy_path.clone(), Some(sha256(&policy_bytes))),
        ]);
        if !facts::equal_bytes(
            &serde_json::to_vec(&expected).map_err(|e| e.to_string())?,
            &serde_json::to_vec(&binding.inputs).map_err(|e| e.to_string())?,
        ) || &sha256(&policy_bytes) != &binding.policy_sha256
        {
            return Err("adopted worktree policy does not match its retained inputs".into());
        }
        // These bound bytes supply addresses, never an executable configuration.
        #[derive(Deserialize)]
        struct AdoptedPolicyAddresses {
            host_config: String,
            automatic_cleanup: Option<String>,
        }
        let config: AdoptedPolicyAddresses = decode(&config_bytes)?;
        if !facts::equal_bytes(
            &serde_json::to_vec(&config.automatic_cleanup).map_err(|e| e.to_string())?,
            &serde_json::to_vec(&Some(&self.inputs.policy_path)).map_err(|e| e.to_string())?,
        ) {
            return Err("adopted worktree policy input address changed".into());
        }
        // Coordinator producers execute from anchor_policy, not from this
        // checkout's retained data. Keep its original bytes bound.
        let mut cleanup_policy = json(&policy_bytes)?;
        if let Some(object) = cleanup_policy.as_object_mut() {
            object.remove("retained_producers");
        }
        let policy = parse_policy(
            r,
            &root,
            &serde_json::to_vec(&cleanup_policy).map_err(|e| e.to_string())?,
        )?;
        if !policy_namespace_matches(
            &policy_namespace(&policy),
            &policy_namespace(&self.inputs.anchor_policy),
        ) {
            return Err("adopted worktree ownership namespace changed".into());
        }
        let (registrations, registry_digest) =
            start::registrations(r, &root, &binding.head, &config.host_config)?;
        artifact_disposal::registered(
            &policy
                .artifacts
                .iter()
                .map(|a| a.path.clone())
                .collect::<Vec<_>>(),
            &[registrations.config()],
        )?;
        for path in expected.keys() {
            start::registered_policy(&registrations, path, &policy.state_directory)?;
        }
        if import_handoff {
            // The original target bindings remain raw observations. Transfer
            // only the fully verified caller policy source to the existing
            // durable owner before its temporary report dependency shrinks.
            let mut current = original_binding;
            current.policy_source = Some(migration::PolicySource {
                head: binding.head.clone(),
                inputs: binding.inputs.clone(),
            });
            self.validate_adopted_binding(&current)?;
            self.ledger.entries[i].adopted_policy = Some(current);
            self.save_result_handoff()?;
        }
        self.inputs.policy = policy;
        self.inputs.policy_bytes = policy_bytes;
        self.inputs.config_bytes = config_bytes;
        self.inputs.source_root = root;
        self.inputs.source_head = binding.head;
        self.inputs.registrations = Arc::new(registrations);
        self.inputs.registry_digest = registry_digest;
        Ok(())
    }
    // verus-boundary e9b9a99e9e9aabbb9fe6e802d669d871a4ead90b3167b10918ab6fae442e4575 Supply native ledger path equality, namespace and gate checks and the symlink-safe destination to ledger_update_path.
    fn update_path(&self) -> Result<PathBuf, String> {
        crate::verified_lifecycle::ledger_update_path(
            &self.inputs.policy.schema,
            self._gate.lease.is_some(),
            self.ledger.entries.len(),
            |i| self.ledger.entries[i].path == self.scope,
            || self._namespace.stable(),
            || self._gate.stable(),
            || no_symlink_parents(&self.record_directory, "ledger.json"),
        )
    }
    // verus-boundary 90303a344ca41b567a3bb6587fa067252b16f51546a17b62a60e9ccc7299445a Read the prior ledger and supply the native path-set inclusion result and write callback to require_match and after_check.
    fn save_result_handoff(&self) -> Result<(), String> {
        let path = self.update_path()?;
        let previous: Ledger = decode(&fs::read(&path).map_err(|e| e.to_string())?)?;
        let preserved = self
            .original_paths(&self.ledger)?
            .is_subset(&self.original_paths(&previous)?);
        // The existing role is deliberately unchanged on either side of this
        // write. A failed or interrupted write preserves the old recovery roots;
        // the next open prunes only what the durable ledger no longer consumes.
        crate::verified_lifecycle::after_check(
            crate::verified_lifecycle::require_match(
                preserved,
                "result handoff cannot introduce recovery inputs".to_string(),
            ),
            || write_json(&path, &self.ledger, false).map(|_| ()),
        )
    }
    // verus-boundary e144927e6f9d2ef294e9283fbd8143f9aaef329d09c04e031489a0ce282b66de Supply inventory acquisition, ledger decoding, native path sets and reference writes to save_enrollment and publish_enrollment_record.
    fn save(&self) -> Result<(), String> {
        let path = self.update_path()?;
        crate::verified_lifecycle::save_enrollment(
            crate::retention::Inventory::adopted(&self.inputs.policy.coordinator_root),
            || write_json(&path, &self.ledger, false).map(|_| ()),
            |inventory, write| {
                let previous: Ledger = decode(&fs::read(&path).map_err(|e| e.to_string())?)?;
                let previous = self.original_paths(&previous)?;
                let next = self.original_paths(&self.ledger)?;
                let grows = !next.is_subset(&previous);
                let role = self.original_role()?;
                let (_, result) = publish_enrollment_record(
                    (),
                    grows,
                    |()| {
                        let mut paths = previous;
                        paths.extend(next.iter().cloned());
                        let result = inventory
                            .reference_paths(&role, &paths.into_iter().collect::<Vec<_>>());
                        ((), result)
                    },
                    |()| ((), write()),
                    |()| {
                        let result = inventory
                            .reference_paths(&role, &next.iter().cloned().collect::<Vec<_>>());
                        ((), result)
                    },
                );
                result
            },
        )
    }
    // verus-boundary 20e792b078b6f3166e58670c0a831475199e065187fbf4e86665b2163a730d4e Supply the native namespace, gate and runner input checks to after_check.
    fn stable(&self, r: &mut Runner) -> Result<(), String> {
        use crate::verified_lifecycle::after_check;
        after_check(self._namespace.stable(), || {
            after_check(self._gate.stable(), || self.inputs.stable(r))
        })
    }
    // Only this worktree's metadata is excluded. Independent report owners
    // and worktrees use their own capabilities; no global release/reload join
    // is required around physical IO or an independent owner's failure.
    // verus-boundary ec24a3083a8a2d666adb88d1fbeef06527130b7c9db74398bd86cb17055f2d30 Use after_check to run the native activity only under stable enrollment capabilities.
    fn outside_enrollment_readonly<T>(
        &mut self,
        r: &mut Runner,
        activity: impl FnOnce(&Self, &mut Runner) -> Result<T, String>,
    ) -> Result<T, String> {
        crate::verified_lifecycle::after_check(self.stable(r), || activity(self, r))
    }
    // verus-boundary 111141d22df06a2dfe026450295acb86f5f9abfd84d4389048fad742f68e019c Apply direct_branch to Git symbolic-ref status before retained_commit_reachable consumes the observed OID.
    fn pinned_retention(&self, r: &mut Runner, t: &Terminal) -> Result<(), String> {
        if !direct_branch(
            r.command(
                &self.inputs.policy.coordinator_root,
                &["symbolic-ref", "--quiet", &self.inputs.policy.retained_ref],
            )?
            .exit_code,
        ) {
            return Err(
                "retained reference changed after terminal handoff; preserve checkout".into(),
            );
        }
        let current = r.oid(
            &self.inputs.policy.coordinator_root,
            &self.inputs.policy.retained_ref,
        )?;
        maintenance::retained_commit_reachable(
            r,
            &self.inputs.policy.coordinator_root,
            &t.retained_commit,
            &current,
        )
    }
    // verus-boundary 0d53efad186fb02fb7bed1b7178cf6ae34614a9a49c9b702ab6773359170e2c1 Use replay_entries on configuration and policy paths with native Git blobs and physical file observations.
    fn target_policy_inputs(
        &self,
        r: &mut Runner,
        target: &Path,
        head: &str,
    ) -> Result<BTreeMap<String, Option<String>>, String> {
        let tree = r.tree(target, head)?;
        let paths = [&self.inputs.config_path, &self.inputs.policy_path];
        let (_, inputs) = crate::verified_lifecycle::replay_entries(
            (&mut *r, BTreeMap::new()),
            paths.len(),
            |(r, mut inputs), i| {
                let path = paths[i];
                let physical = no_symlink_parents(target, path)?;
                let digest = if tree.contains_key(path) {
                    let committed = r.blob(target, head, path)?;
                    if fs::read(&physical).map_err(|e| e.to_string())? != committed {
                        return Err(format!(
                            "enrolled target policy input differs from commit: {path}"
                        ));
                    }
                    Some(sha256(&committed))
                } else {
                    match fs::symlink_metadata(&physical) {
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                        Err(e) => return Err(e.to_string()),
                        Ok(_) => {
                            return Err(format!(
                                "uncommitted target policy input must be preserved: {path}"
                            ));
                        }
                    }
                    None
                };
                inputs.insert(path.clone(), digest);
                Ok::<_, String>((r, inputs))
            },
        )?;
        Ok(inputs)
    }
    fn check_entry(
        &self,
        r: &mut Runner,
        e: &Entry,
        head: &str,
        lock: Option<&str>,
    ) -> Result<(), String> {
        let binding = self.policy_binding(e)?;
        if binding.policy_sha256 != sha256(&self.inputs.policy_bytes) {
            return Err("enrolled policy changed; explicit migration is required".into());
        }
        self.check_attachment(r, e, head, lock)?;
        if self.target_policy_inputs(r, &e.path, head)? != binding.inputs {
            return Err("enrolled target policy/configuration changed; preserve work for explicit migration".into());
        }
        if e.cache_only {
            self.main_cache_owned(e)?;
            let owned: Vec<String> = serde_json::from_value(
                e.enrollment["main_cache_artifacts"].clone(),
            )
            .map_err(|_| "main cache artifact declarations missing or invalid; preserve outputs")?;
            let protected = e.enrollment["protected_historical_artifacts"]
                .as_array()
                .ok_or("main historical ownership declarations missing; preserve outputs")?;
            let mut declared: BTreeSet<_> = owned.iter().map(String::as_str).collect();
            for artifact in protected {
                if !declared.insert(
                    artifact["path"]
                        .as_str()
                        .ok_or("main historical artifact path missing")?,
                ) {
                    return Err("ambiguous main cache ownership; preserve outputs".into());
                }
            }
            let registered: BTreeSet<_> = self
                .inputs
                .policy
                .artifacts
                .iter()
                .filter(|a| select_artifact(&a.disposition, true, false))
                .map(|a| a.path.as_str())
                .collect();
            if !crate::verified_lifecycle::valid_main_ownership(
                owned.len(),
                owned.iter().collect::<BTreeSet<_>>().len(),
                e.has_adopted_policy(),
                declared == registered,
            ) {
                return Err(
                    "main cache ownership does not match its exact artifact registration".into(),
                );
            }
        }
        Ok(())
    }
    // verus-boundary 2d41a86922402cb5641bca5c69a0ba12b48c352a715caf63dcf84e839a7de479 Supply lease metadata to check_owner, dispatch attachment_check to native Git and OS observations, and compare fields with attachment_matches before checking locks.
    fn check_attachment(
        &self,
        r: &mut Runner,
        e: &Entry,
        head: &str,
        lock: Option<&str>,
    ) -> Result<(), String> {
        use crate::verified_lifecycle::{
            AttachmentCheck, attachment_check, attachment_matches, check_owner, require_match,
        };
        let policy = &self.inputs.policy;
        check_owner(
            &policy.schema,
            e.ownership.as_ref().map(|owner| {
                (
                    owner.path.starts_with(&policy.state_directory),
                    owner.id.as_str(),
                    move || {
                        let path = no_symlink_parents(&policy.coordinator_root, &owner.path)?;
                        crate::ownership::identity(&path)
                    },
                )
            }),
        )?;
        absolute(&e.path, false)?;
        let matches = |actual: Attachment| {
            let expected = &e.attachment;
            attachment_matches(
                actual.metadata == expected.metadata,
                &actual.gitfile_sha256,
                &actual.gitfile_id,
                &actual.metadata_id,
                &expected.gitfile_sha256,
                &expected.gitfile_id,
                &expected.metadata_id,
            )
        };
        let main_branch = match attachment_check(
            e.cache_only,
            self.inputs.policy.main_cache_only,
            e.path == self.inputs.policy.coordinator_root,
        ) {
            AttachmentCheck::Reject => {
                return Err("main cache ownership is not adopted at this coordinator".into());
            }
            AttachmentCheck::Main => {
                let observed = r.checkout_identity(&e.path)?;
                let changed = "main cache attachment changed; preserve outputs";
                require_match(
                    crate::verified_lifecycle::same_main_checkout(
                        observed.top == e.path,
                        observed.common == self.ledger.common,
                        &observed.head,
                        head,
                    ),
                    changed,
                )?;
                require_match(
                    matches(main_attachment(&e.path, &observed.metadata)?),
                    changed,
                )?;
                Some(observed.branch)
            }
            AttachmentCheck::Linked => {
                let observed = maintenance::identity(
                    r,
                    &self.inputs.policy.coordinator_root,
                    &e.path,
                    e.current_branch(),
                    head,
                    lock,
                )?;
                require_match(
                    matches(attachment_at(&e.path, &observed.metadata)?),
                    "enrolled checkout attachment changed",
                )?;
                None
            }
        };
        self.git_locks(e, main_branch.as_deref())?;
        self.stable(r)
    }
    // verus-boundary 6963be64a686fe5f3d37109da7e47d5e0d65736bf0bcd5857c283ca0325aaf8d Resolve the fixed Git lock paths and branch_lock reference on disk and supply metadata errors to inspect_locks.
    fn git_locks(&self, e: &Entry, main_branch: Option<&str>) -> Result<(), String> {
        let mut locks = vec![
            e.attachment.metadata.join("index.lock"),
            e.attachment.metadata.join("HEAD.lock"),
            self.ledger.common.join("packed-refs.lock"),
            self.ledger.common.join("config.lock"),
        ];
        let mut references = vec![self.inputs.policy.retained_ref.clone()];
        references.extend(crate::verified_lifecycle::branch_lock(
            main_branch,
            e.current_branch(),
        ));
        for reference in references {
            relative_path(&reference)?;
            locks.push(self.ledger.common.join(format!("{reference}.lock")));
        }
        crate::verified_lifecycle::inspect_locks(locks.len(), |index| {
            let lock = &locks[index];
            match fs::symlink_metadata(lock) {
                Err(x) if x.kind() == std::io::ErrorKind::NotFound => None,
                Err(x) => Some(x.to_string()),
                Ok(_) => Some(format!(
                    "Git lock remains owned or unknown: {}",
                    lock.display()
                )),
            }
        })
        .map_err(|(_, error)| error)
    }
    // verus-boundary fa8506b7f9ab5fe5eecd9f658df2bc22f1a95bdfca280c62bb6dbb00600fce07 Expose native Path equality and the ledger status at the index requested by current_enrollment.
    fn current_entry(&self, target: &Path) -> Option<usize> {
        crate::verified_lifecycle::current_enrollment(self.ledger.entries.len(), |i| {
            let e = &self.ledger.entries[i];
            (e.path == target, e.status.as_str())
        })
    }
    // verus-boundary 90f2513546ffcde68e76385f874964329609acdafcfe790957b9c7029a05e002 Convert the native ledger lookup into enrollment_available and own its diagnostic for the runner.
    fn enrollment_available(&self, target: &Path) -> Result<(), String> {
        crate::verified_lifecycle::enrollment_available(self.current_entry(target))
            .map_err(String::from)
    }
    // verus-boundary d1f4741cfb7e961c5fb86dd4fdcf6ea9c00b422bf860108c7d5a6827cbdc41a4 Read symlink metadata and Git worktree rows for birth_admission and attached_destination after enrollment_available.
    fn preflight_birth(&self, r: &mut Runner, target: &Path) -> Result<(), String> {
        self.enrollment_available(target)?;
        let destination = match fs::symlink_metadata(target) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(e.to_string()),
            Ok(_) => Ok(true),
        };
        crate::verified_lifecycle::birth_admission(
            destination,
            || {
                let rows = r.inventory(&self.inputs.policy.coordinator_root)?;
                Ok(crate::verified_lifecycle::attached_destination(
                    rows.len(),
                    |i| {
                        rows[i]
                            .get("worktree")
                            .is_some_and(|p| Path::new(p) == target)
                    },
                ))
            },
            "birth destination must be absent before enrollment".into(),
            "birth destination still has a Git attachment; preserve it".into(),
        )
    }
    fn enroll(
        &mut self,
        r: &mut Runner,
        target: &Path,
        kind: &str,
        receipt: Value,
    ) -> Result<(), String> {
        // Explicit import observes existing work under the invoking host's
        // current policy. Its original inputs are bound below as raw committed
        // bytes; adopting the target's policy is a separate migrate operation.
        if kind != "import" {
            self.adopt_live_policy(r)?;
        }
        let target = absolute(target, false)?;
        self.enrollment_available(&target)?;
        let cache_only = kind == "main-cache";
        let observed = r.checkout_identity(&target)?;
        let branch = if cache_only || (kind == "import" && observed.branch == "HEAD") {
            observed.branch
        } else {
            observed
                .branch
                .strip_prefix("refs/heads/")
                .ok_or("enrollment requires a local branch or explicit detached import")?
                .to_owned()
        };
        if cache_only
            && (!self.inputs.policy.main_cache_only
                || self._gate.lease.is_none()
                || target != self.inputs.policy.coordinator_root)
        {
            return Err("main cache ownership is not explicitly adopted".into());
        }
        if !cache_only
            && !crate::verified_lifecycle::accepts_enrollment_branch(
                kind,
                ["feature_prefix", "integration_prefix"].iter().any(|k| {
                    self.inputs.registrations.workflow()[k]
                        .as_str()
                        .is_some_and(|p| branch.starts_with(p))
                }),
            )
        {
            return Err("enrollment branch is not a registered work branch".into());
        }
        let head = r.oid(&target, "HEAD")?;
        let attached = if cache_only {
            let observed = r.checkout_identity(&target)?;
            main_attachment(&target, &observed.metadata)?
        } else {
            attachment(r, &target)?
        };
        let policy_inputs = self.target_policy_inputs(r, &target, &head)?;
        let adopted_policy = if kind == "import" {
            Some(migration::PolicyBinding {
                policy_sha256: sha256(&self.inputs.policy_bytes),
                head: head.clone(),
                inputs: policy_inputs.clone(),
                policy_source: Some(self.committed_policy_source(r)?),
            })
        } else {
            None
        };
        if kind == "birth"
            && (policy_inputs.get(&self.inputs.config_path)
                != Some(&Some(sha256(&self.inputs.config_bytes)))
                || policy_inputs.get(&self.inputs.policy_path)
                    != Some(&Some(sha256(&self.inputs.policy_bytes))))
        {
            return Err("new birth did not adopt the coordinator policy/configuration".into());
        }
        let mut birth_lease = None;
        let ownership = if self._gate.lease.is_some() {
            let token = receipt["report_path"]
                .as_str()
                .ok_or("enrollment receipt identity")?;
            let path = format!(
                "{}enrollment-{}.lease",
                self.inputs.policy.state_directory,
                sha256(token.as_bytes())
            );
            let physical = no_symlink_parents(&self.inputs.policy.coordinator_root, &path)?;
            if physical.exists() {
                return Err("enrollment lease identity already exists".into());
            }
            let lease = Lease::acquire(&physical, None, true, true, None)?
                .ok_or("new enrollment lease unavailable")?;
            let owner = Ownership {
                path,
                id: lease.id().into(),
                cache_pending: !cache_only,
                generation: 1,
            };
            if kind == "birth" {
                birth_lease = Some(lease);
            }
            Some(owner)
        } else {
            None
        };
        // Existing main outputs have no adopted release history. Enrollment can
        // own absent registered outputs before its managed producer starts; it
        // cannot silently migrate historical output or unknown consumers.
        let mut main_cache_artifacts = vec![];
        let mut historical_artifacts = vec![];
        if cache_only {
            for artifact in self
                .inputs
                .policy
                .artifacts
                .iter()
                .filter(|a| select_artifact(&a.disposition, true, false))
            {
                let path = no_symlink_parents(&target, artifact.path.trim_end_matches('/'))?;
                match fs::symlink_metadata(path) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => main_cache_artifacts.push(artifact.path.clone()),
                    Err(e) => return Err(e.to_string()),
                    Ok(_) => historical_artifacts.push(value!({"path":artifact.path,
                        "reason":"pre-existing output has no adopted consumer release; explicit migration required"})),
                }
            }
        }
        let mut enrollment = value!({"kind":kind,"observed_head":head,"receipt":receipt,"policy_inputs":policy_inputs});
        if cache_only {
            enrollment["main_cache_artifacts"] = value!(main_cache_artifacts);
            enrollment["protected_historical_artifacts"] = value!(historical_artifacts);
        }
        let entry = Entry {
            path: target,
            creator_agent: if kind == "birth" {
                serde_json::from_value(receipt["creator_agent"].clone())
                    .map_err(|error| format!("invalid birth creator identity: {error}"))?
            } else {
                None
            },
            custodian_agent: if kind == "import" {
                serde_json::from_value(receipt["custodian_agent"].clone())
                    .map_err(|error| format!("invalid import custodian identity: {error}"))?
            } else {
                None
            },
            branch,
            checkout_branch: None,
            attachment: attached,
            policy_sha256: sha256(&self.inputs.policy_bytes),
            status: "active".into(),
            enrollment,
            uses: vec![],
            terminal: None,
            attempts: vec![],
            ownership,
            cache_attempts: vec![],
            policy_migrations: vec![],
            adopted_policy,
            adopted_birth: None,
            main_cache_adoptions: vec![],
            cache_only,
            cleanup: None,
            disposed_at: None,
        };
        self.check_entry(r, &entry, &head, None)?;
        let host_config = decode::<crate::Config>(&self.inputs.config_bytes)?.host_config;
        let target_snapshot = if crate::verified_lifecycle::same_registry_snapshot(
            &head,
            &self.inputs.source_head,
            &host_config,
            self.inputs.registrations.entry_path(),
        ) {
            None
        } else {
            Some(start::registrations(r, &entry.path, &head, &host_config)?)
        };
        let target_registrations = target_snapshot
            .as_ref()
            .map_or(self.inputs.registrations.as_ref(), |(registrations, _)| {
                registrations
            });
        if kind != "import" {
            artifact_disposal::registered(
                &self
                    .inputs
                    .policy
                    .artifacts
                    .iter()
                    .map(|a| a.path.clone())
                    .collect::<Vec<_>>(),
                &[target_registrations.config()],
            )?;
        }
        for (path, digest) in &policy_inputs {
            if digest.is_some() {
                start::registered_policy(
                    &target_registrations,
                    path,
                    &self.inputs.policy.state_directory,
                )?;
            }
        }
        self.ledger.entries.push(entry);
        self.save()?;
        r.birth_lease = birth_lease;
        Ok(())
    }
    // verus-boundary 13d703b3ee5baf194d994eaa0778d739cbf70c4bc8d40038267a0bc842e3e070 Serialize the ledger, optional creator and ownership fields for the recovered_birth binding comparison.
    fn birth_binding(e: &Entry) -> Value {
        let mut binding = value!({"path":e.path,"branch":e.branch,"attachment":e.attachment,
            "policy_sha256":e.policy_sha256,"observed_head":e.enrollment["observed_head"],
            "policy_inputs":e.enrollment["policy_inputs"],"original_receipt":e.enrollment["receipt"],
            "ownership":e.ownership.as_ref().map(|o| value!({"path":o.path,"id":o.id}))});
        if let Some(agent) = &e.creator_agent {
            binding["creator_agent"] = value!(agent);
        }
        binding
    }
    // verus-boundary 6713cb498f0eed86f4dfc7a2d8341e48973e01fb9d7690dd393635cee356a109 Discard the decoded birth fact payload while forwarding the receipt check result to cleanup.
    fn birth_ready(&self, e: &Entry) -> Result<(), String> {
        self.birth_fact(e).map(|_| ())
    }
    // verus-boundary eae863253769acf47cc3df614d0eeac61e4ff4310a6ef0388019f0c170972b15 Acquire a retention guard at the JSON receipt address selected by birth_guard_field.
    fn birth_original_guard(&self, e: &Entry) -> Result<Option<crate::retention::Guard>, String> {
        let Some(field) = crate::verified_lifecycle::birth_guard_field(
            e.enrollment["kind"].as_str(),
            e.adopted_birth.is_some(),
            !e.enrollment["sealed_receipt"].is_null(),
        ) else {
            return Ok(None);
        };
        let receipt: Receipt = serde_json::from_value(e.enrollment[field].clone())
            .map_err(|_| "birth has no completed original receipt; preserve it")?;
        crate::retention::consumer_read_guard(
            &self.inputs.policy.coordinator_root,
            &receipt.path,
            &self.original_role()?,
        )
    }
    // verus-boundary ff2db12b3f2f14d8b5801fd45956a25d2fff5b014df3fed605b014b4f0a4bfd8 Read and decode the receipt selected by birth_source and supply native JSON fields to recovered_birth or sealed_birth.
    fn birth_fact(&self, e: &Entry) -> Result<Option<AdoptedBirth>, String> {
        use crate::verified_lifecycle::{BirthSource, birth_source, recovered_birth, sealed_birth};
        match birth_source(
            e.enrollment["kind"].as_str(),
            e.adopted_birth.is_some(),
            !e.enrollment["sealed_receipt"].is_null(),
            !e.enrollment["recovered_receipt"].is_null(),
        ) {
            BirthSource::Invalid => {
                Err("current birth fact belongs to another enrollment kind".into())
            }
            BirthSource::Imported => Ok(None),
            BirthSource::Adopted => Ok(e.adopted_birth),
            BirthSource::Recovered => {
                let receipt: Receipt =
                    serde_json::from_value(e.enrollment["recovered_receipt"].clone())
                        .map_err(|_| "invalid recovered birth receipt")?;
                let recovered = json(&self.receipt(&receipt)?)?;
                recovered_birth(
                    recovered["schema"].as_str(),
                    recovered["binding"] == Self::birth_binding(e),
                    recovered["original_outcome"].as_str(),
                    recovered["terminal_handoff"].as_str(),
                )
                .map_err(String::from)
            }
            BirthSource::Sealed => {
                let receipt: Receipt =
                    serde_json::from_value(e.enrollment["sealed_receipt"].clone())
                        .map_err(|_| "birth has no completed original receipt; preserve it")?;
                let original = json(&self.receipt(&receipt)?)?;
                sealed_birth(
                    original["status"].as_str(),
                    original["destination"] == value!(e.path),
                    original["branch_ref"].as_str(),
                    &e.branch,
                )
                .map_err(String::from)
            }
        }
    }
    // verus-boundary 6cd2744b942a9d93e409ff8822245876af78bd10f189151feee9009f769cf34a Read adopted birth and receipt JSON and provide both native lease checks and inventory access to release_interrupted_birth.
    fn release_birth_recovery(&self, i: usize, lease: &Lease) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let e = &self.ledger.entries[i];
        policy::release_interrupted_birth(
            e.adopted_birth,
            e.enrollment["receipt"]["source_root"].as_str(),
            e.enrollment["receipt"]["report_path"].as_str(),
            || lease.stable(),
            relative_path,
            |source, report| {
                policy::with_pending(
                    crate::retention::Inventory::adopted(Path::new(source))?,
                    (),
                    |inventory| inventory.reference_paths(&format!("recovery:{report}"), &[]),
                )
            },
            || lease.stable(),
        )
    }
    // verus-boundary 298f8a6042640e2e2cf2c332c6a56e13e51ed60fbb0f9a80b3374ade22e4d1cb Provide native Git, policy, JSON, retained bytes and ledger access to birth_recovery_needed, reconcile_file, reconciled_birth and record_recovery.
    fn reconcile_birth(&mut self, r: &mut Runner, i: usize, lease: &Lease) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let e = self.ledger.entries[i].clone();
        if !policy::birth_recovery_needed(
            e.adopted_birth.is_some(),
            e.enrollment["kind"].as_str(),
            !e.enrollment["sealed_receipt"].is_null(),
            !e.enrollment["recovered_receipt"].is_null(),
            || self.birth_ready(&e),
        )? {
            return self.release_birth_recovery(i, lease);
        }
        lease.stable()?;
        let head = r.oid(&e.path, "HEAD")?;
        self.check_entry(r, &e, &head, None)?;
        let original_head = e.enrollment["observed_head"]
            .as_str()
            .ok_or("birth original HEAD")?;
        let inputs: BTreeMap<String, Option<String>> =
            serde_json::from_value(e.enrollment["policy_inputs"].clone())
                .map_err(|_| "birth original policy inputs")?;
        policy::require_match(
            self.target_policy_inputs(r, &e.path, original_head)? == inputs,
            "birth original policy bindings changed; preserve enrollment".to_owned(),
        )?;
        let report_path = e.enrollment["receipt"]["report_path"]
            .as_str()
            .ok_or("birth original report path")?;
        let name = format!("interrupted-birth-{}.json", sha256(report_path.as_bytes()));
        let physical = no_symlink_parents(
            &self.inputs.policy.coordinator_root,
            &format!("{}{name}", self.inputs.policy.state_directory),
        )?;
        let binding = Self::birth_binding(&e);
        // Reuse an already-published reconciliation on repeated interruption.
        // Its original missing/partial outcome is immutable, even if another
        // report becomes available later.
        let receipt = policy::reconcile_file(
            fs::read(&physical)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
            |bytes| {
                let original = json(&bytes)?;
                policy::reconciled_birth(
                    original["schema"].as_str(),
                    original["binding"] == binding,
                    || self.verify_inputs(&original),
                )?;
                Ok(Receipt {
                    path: format!("{}{name}", self.inputs.policy.state_directory),
                    sha256: sha256(&bytes),
                })
            },
            || {
                relative_path(report_path)?;
                let source = Path::new(policy::birth_report_source(
                    report_path.starts_with(&r.config.report_directory),
                    e.enrollment["receipt"]["source_root"].as_str(),
                )?);
                let original_path = no_symlink_parents(source, report_path)?;
                let original_result = policy::reconcile_file(
                    fs::read(&original_path)
                        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
                    |bytes| {
                        Ok(
                            value!({"presence":"present","sha256":sha256(&bytes),"input":self.retain_bytes(&bytes)?}),
                        )
                    },
                    || Ok(value!({"presence":"absent"})),
                )?;
                let sealed_original =
                    policy::with_pending(e.enrollment["receipt"]["token"].as_str(), None, |t| {
                        relative_path(t)?;
                        self.result_input(
                            &format!("{}birth-{t}.json", self.inputs.policy.state_directory),
                            None,
                        )
                        .map(Some)
                    })?;
                self.immutable(&name, &value!({"schema":"chrono-worktree-interrupted-birth/v2","binding":binding,
                    "original_report":{"source_root":source,"path":report_path,"result":original_result},
                    "unreferenced_original_receipt":sealed_original,"original_outcome":"not-established",
                    "state":"registered-consumers-quiescent","terminal_handoff":"not-claimed","task_completion":"not-claimed"}))
            },
        )?;
        // Publication and ledger attachment can themselves be interrupted.
        self.check_entry(r, &e, &head, None)?;
        lease.stable()?;
        policy::record_recovery(
            self,
            receipt,
            |manager, receipt| {
                manager.ledger.entries[i].enrollment["recovered_receipt"] = value!(receipt);
                manager.ledger.entries[i].adopted_birth =
                    Some(AdoptedBirth::InterruptedNotEstablished);
                Ok::<_, String>(manager)
            },
            |manager| {
                manager.save()?;
                Ok(manager)
            },
            |manager| {
                manager.release_birth_recovery(i, lease)?;
                Ok(manager)
            },
        )?;
        Ok(())
    }
    // verus-boundary e13b146420611fc375e1169da31a0383764ce9af8aa91b1971d24e8bb9141780 Serialize one native JSON original with its newline and derive the receipt hash from the same published bytes.
    fn immutable(&self, name: &str, v: &Value) -> Result<Receipt, String> {
        relative_path(name)?;
        let path = format!("{}{name}", self.inputs.policy.state_directory);
        let mut b = serde_json::to_vec_pretty(v).map_err(|error| error.to_string())?;
        b.push(b'\n');
        self.publish_original(&path, &b, Some(v), false)?;
        Ok(Receipt {
            path,
            sha256: sha256(&b),
        })
    }
    // verus-boundary 9b1c7bcf1f2b9f85eff5c49db39a90b02116c250af30c46e26abad97086ea689 Supply namespace and gate guards, inventory operations, target and bytes to reuse_original, original_owner and publish_automatic.
    fn publish_original(
        &self,
        path: &str,
        bytes: &[u8],
        receipt: Option<&Value>,
        reuse: bool,
    ) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        self._namespace.stable()?;
        policy::with_pending(self._gate.lease.as_ref(), (), |lease| lease.stable())?;
        let root = &self.inputs.policy.coordinator_root;
        let target = no_symlink_parents(root, path)?;
        policy::reuse_original(
            reuse,
            || target.exists(),
            || Ok(crate::recovery::state_bytes(root, path)? == bytes),
            || {
                let owner = policy::original_owner(
                    crate::retention::Inventory::adopted(root),
                    |inventory| inventory.accepts("lifecycle-original", path),
                );
                policy::publish_automatic(
                    owner,
                    || {
                        policy::with_pending(receipt, Vec::new(), |v| {
                            crate::recovery::original_paths(root, v)
                        })
                    },
                    |inventory| {
                        inventory.create_referenced(
                            "lifecycle-original",
                            path,
                            &self.original_role()?,
                            value!({"kind":"automatic-original","completion":"not-established"}),
                        )
                    },
                    |publication| publication.replace_file(&target, bytes),
                    |dependencies| {
                        crate::retention::Inventory::adopted(root)?
                            .ok_or("automatic original retention disappeared")?
                            .dependencies_paths(path, &dependencies)
                    },
                    |publication| {
                        publication.complete(
                            value!({"kind":"automatic-original","publication":"complete"}),
                        )
                    },
                    || write_bytes(&target, bytes, true),
                )
            },
        )
    }
    // verus-boundary e62aaa6dc67b356ce53c396237cf8cafd0fd92cf5f618a90bb31595fdf93ff02 Hold the native reader while reconcile_file selects validated JSON reuse and dependency binding or exclusive publication.
    fn immutable_reconciled(&self, name: &str, value: &Value) -> Result<Receipt, String> {
        use crate::verified_lifecycle as policy;
        let path = format!("{}{name}", self.inputs.policy.state_directory);
        let root = &self.inputs.policy.coordinator_root;
        let physical = no_symlink_parents(root, &path)?;
        let _input = crate::retention::read_guard(root, &path)?;
        policy::reconcile_file(
            fs::read(&physical)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
            |bytes| {
                policy::require_match(
                    json(&bytes)? == *value,
                    "interrupted use reconciliation receipt changed".to_owned(),
                )?;
                policy::with_pending(
                    crate::retention::Inventory::adopted(root)?,
                    (),
                    |inventory| {
                        inventory.dependencies_paths(
                            &path,
                            &crate::recovery::original_paths(root, value)?,
                        )
                    },
                )?;
                Ok(Receipt {
                    path,
                    sha256: sha256(&bytes),
                })
            },
            || self.immutable(name, value),
        )
    }
    // verus-boundary e54f6f229ac5b6580fe5b74a95d70853941a6ec1d4e329dc8ef35ea0aa85dfff Supply retained bytes, observed SHA-256 and the JSON input verifier to lifecycle_bytes.
    fn receipt(&self, receipt: &Receipt) -> Result<Vec<u8>, String> {
        let b = crate::recovery::state_bytes_for_consumer(
            &self.inputs.policy.coordinator_root,
            &receipt.path,
            Some(&self.original_role()?),
        )?;
        let actual = sha256(&b);
        crate::verified_lifecycle::lifecycle_bytes(b, &actual, &receipt.sha256, |bytes| {
            self.verify_inputs(&json(bytes)?)
        })
    }
    // verus-boundary 30d7db789b978123abb91573940014a3a3685f066153ead99827a86d074f18bc Serialize the coordinator path and receipt bytes through recovery::retained_input for the native JSON identity comparison.
    fn retained_input(&self, path: &str, bytes: &[u8], format: &str) -> Value {
        crate::recovery::retained_input(&self.inputs.policy.coordinator_root, path, bytes, format)
    }
    /// Preserve partial/unsealed bytes independently of their mutable source.
    // verus-boundary b2475cd0ecb86df913eae735fdead1ec87b944825e633ea847e30d77519fdf60 Derive the native content address, publish reusable bytes and serialize their retained input descriptor.
    fn retain_bytes(&self, bytes: &[u8]) -> Result<Value, String> {
        let path = format!(
            "{}input-{}.bin",
            self.inputs.policy.state_directory,
            sha256(bytes)
        );
        self.publish_original(&path, bytes, None, true)?;
        Ok(self.retained_input(&path, bytes, "bytes"))
    }
    // verus-boundary d39d631fc95269069e9cb45deae85c350d709ce7be0b9eb306e257785cac76b6 Supply the coordinator root and exact original role to the nested input verifier.
    fn verify_inputs(&self, report: &Value) -> Result<(), String> {
        crate::recovery::verify_inputs_for_consumer(
            &self.inputs.policy.coordinator_root,
            report,
            Some(&self.original_role()?),
        )
    }
    // verus-boundary edc7a538db7144a7e48f875d96ed5b27119b720711019a77f701ee1589813e67 Supply native owner paths, kernel identity and acquisition options to managed_lease.
    fn lease(&self, e: &Entry, exclusive: bool) -> Result<Option<Lease>, String> {
        crate::verified_lifecycle::managed_lease(
            e.ownership.as_ref().map(|owner| {
                (
                    owner,
                    owner.path.starts_with(&self.inputs.policy.state_directory),
                )
            }),
            self._gate.lease.is_some(),
            |owner| {
                let path = no_symlink_parents(&self.inputs.policy.coordinator_root, &owner.path)?;
                Lease::acquire(&path, Some(&owner.id), false, exclusive, None)
            },
        )
    }
    // verus-boundary 8c267e960c42318f5116671209c2eb261ea1337134e9fb4d467505081bdd835b Supply native use tokens, intent fields, retained receipt, history writes and process release to recover_entries, interrupted_use_binding and record_recovery.
    fn reconcile_uses(&mut self, i: usize, lease: &Lease) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        lease.stable()?;
        let e = self.ledger.entries[i].clone();
        policy::recover_entries(self, e.uses.len(), |manager, index| {
            let token = &e.uses[index];
            relative_path(token)?;
            let intent_path = format!(
                "{}use-intent-{token}.json",
                manager.inputs.policy.state_directory
            );
            let intent_bytes = crate::recovery::state_bytes(
                &manager.inputs.policy.coordinator_root,
                &intent_path,
            )?;
            let intent = json(&intent_bytes)?;
            policy::interrupted_use_binding(
                intent["path"] == value!(e.path),
                intent["attachment"] == value!(e.attachment),
                e.ownership.as_ref().map(|o| {
                    (
                        intent["lease_path"] == value!(o.path),
                        intent["lease_id"] == value!(o.id),
                    )
                }),
            )?;
            let path = format!("{}use-{token}.json", manager.inputs.policy.state_directory);
            let original = manager.result_input(&path, None)?;
            let receipt = manager.immutable_reconciled(&format!("interrupted-use-{token}.json"), &value!({
                "schema":"chrono-worktree-interrupted-use/v2", "path":e.path, "token":token,
                "intent":{"path":intent_path,"sha256":sha256(&intent_bytes)}, "original_result":original,
                "state":"registered-consumers-quiescent", "command_outcome":"result-unavailable-unless-original-proves-it",
                "task_completion":"not-claimed", "terminal_handoff":"not-claimed"
            }))?;
            policy::record_recovery(
                manager,
                receipt,
                |manager, receipt| {
                    let entry = &mut manager.ledger.entries[i];
                    let history = entry
                        .enrollment
                        .as_object_mut()
                        .ok_or("enrollment object")?
                        .entry("interrupted_uses")
                        .or_insert(value!([]));
                    history
                        .as_array_mut()
                        .ok_or("interrupted use history")?
                        .push(value!(receipt));
                    entry
                        .uses
                        .retain(|s| policy::keep_pending_result(s == token));
                    Ok(manager)
                },
                |manager| {
                    manager.save()?;
                    Ok(manager)
                },
                |manager| {
                    crate::recovery::release_managed_process_original(
                        &manager.inputs.policy.coordinator_root,
                        &intent,
                    )?;
                    Ok(manager)
                },
            )
        })
    }
    // verus-boundary 502c557a5023525992efbe8d581051ff198852aa07d53c0d1787870af22b4bb8 Serialize sealed or unsealed native inputs chosen by lifecycle_result and reconcile_file, preserving unknown unsealed outcomes.
    fn result_input(&self, path: &str, receipt: Option<&Receipt>) -> Result<Value, String> {
        use crate::verified_lifecycle as policy;
        policy::lifecycle_result(
            path,
            receipt.map(|r| (r.path.as_str(), r)),
            |r| {
                let bytes = self.receipt(r)?;
                Ok(
                    value!({"presence":"present","sha256":sha256(&bytes),"input":self.retained_input(path, &bytes, "receipt"),"receipt":r}),
                )
            },
            || {
                let physical = no_symlink_parents(&self.inputs.policy.coordinator_root, path)?;
                policy::reconcile_file(
                    fs::read(physical)
                        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
                    |bytes| {
                        Ok(
                            value!({"presence":"present","sha256":sha256(&bytes),"input":self.retain_bytes(&bytes)?,"original_outcome":"unknown"}),
                        )
                    },
                    || Ok(value!({"presence":"absent","original_outcome":"unknown"})),
                )
            },
        )
    }
    fn execute_cache(
        &mut self,
        r: &mut Runner,
        i: usize,
        token: &str,
        report: &mut Value,
        expired_source_preserved: bool,
    ) -> Result<(), String> {
        let e = self.ledger.entries[i].clone();
        let owner = e
            .ownership
            .as_ref()
            .ok_or("cache disposal requires kernel ownership")?;
        let head = r.oid(&e.path, "HEAD")?;
        self.check_entry(r, &e, &head, None)?;
        if expired_source_preserved && !self.age_eligible(&e, true)? {
            return Err("preserved checkout no longer qualifies for expired cache disposal".into());
        }
        let release_reusable = crate::verified_lifecycle::reusable_release(
            e.terminal.is_some(),
            expired_source_preserved,
            owner.generation,
            self.cache_release_generation(&e)?,
        );
        let owned = if e.cache_only {
            Some(self.main_cache_owned(&e)?)
        } else {
            None
        };
        let names: Vec<_> = self
            .inputs
            .policy
            .artifacts
            .iter()
            .filter(|a| {
                select_artifact(&a.disposition, release_reusable, false)
                    && owned.as_ref().is_none_or(|paths| paths.contains(&a.path))
            })
            .map(|a| a.path.clone())
            .collect();
        let host_config = decode::<crate::Config>(&self.inputs.config_bytes)?.host_config;
        // check_entry just verified the live attachment and common repository.
        // Equal immutable commits use the already observed coordinator registry;
        // different commits acquire their own snapshot. No live check is reused.
        let target_snapshot = if crate::verified_lifecycle::same_registry_snapshot(
            &head,
            &self.inputs.source_head,
            &host_config,
            self.inputs.registrations.entry_path(),
        ) {
            None
        } else {
            Some(start::registrations(r, &e.path, &head, &host_config)?)
        };
        let (target_regs, target_digest) = target_snapshot.as_ref().map_or(
            (
                self.inputs.registrations.as_ref(),
                &self.inputs.registry_digest,
            ),
            |(r, d)| (r, d),
        );
        artifact_disposal::registered(
            &names,
            &[self.inputs.registrations.config(), target_regs.config()],
        )?;
        let paths = artifact_disposal::paths(r, &e.path, &head, &names)?;
        let initial = if expired_source_preserved && self.idle_mode(&e) {
            age::existing_outputs(&e.path, &names)?
        } else {
            Vec::new()
        };
        let binding = value!({"path":e.path,"branch":e.current_branch(),"attachment":e.attachment,"lease_path":owner.path,"lease_id":owner.id,
            "head":head,"policy_sha256":self.policy_binding(&e)?.policy_sha256,"config_sha256":sha256(&self.inputs.config_bytes),
            "anchor_registry_digest":self.inputs.anchor_filemap_digest,
            "policy_source_root":self.inputs.source_root,"policy_source_commit":self.inputs.source_head,
            "policy_registry_digest":self.inputs.registry_digest,
            "target_registry_digest":target_digest,"artifacts":names,"generation":owner.generation,
            "release_reusable":release_reusable});
        if let Some(prior) = e
            .cache_attempts
            .last()
            .filter(|a| a.generation == owner.generation)
        {
            let bytes = self.receipt(&prior.intent)?;
            let intent = json(&bytes)?;
            if intent["binding"] != binding {
                return Err("interrupted cache disposal bindings changed; preserve original intent and work".into());
            }
            report["prior_cache_attempt"] = value!({"intent":prior.intent,"intent_input":self.retained_input(&prior.intent.path, &bytes, "receipt"),"result":self.result_input(&prior.path, prior.receipt.as_ref())?});
        }
        let intent = self.immutable(&format!("cache-intent-{token}.json"), &value!({"schema":"chrono-worktree-cache-intent/v2","binding":binding,"report_path":report["report_path"],"terminal_handoff":"not-claimed"}))?;
        self.ledger.entries[i].cache_attempts.push(CacheAttempt {
            path: report["report_path"]
                .as_str()
                .ok_or("cache report path")?
                .into(),
            intent: intent.clone(),
            generation: owner.generation,
            receipt: None,
            completed_at: None,
        });
        self.save()?;
        report["cache_intent"] = value!(intent);
        report["cache_generation"] = value!(owner.generation);
        report["cache_release"] = value!({"reusable":release_reusable,
            "expired_source_preserved":expired_source_preserved});
        report["destination"] = value!(e.path);
        report["head"] = value!(head);
        report["worktree_removal"] = value!("preserved");
        report["branch_removal"] = value!("not-requested");
        report["protected_historical_artifacts"] = if e.cache_only {
            self.protected_main_history(&e)?
        } else {
            Value::Null
        };
        report["preserved_reason"] =
            value!("unfinished resumable enrollment; only registered disposable outputs selected");
        report["artifact_disposals"] = value!([]);
        self.outside_enrollment_readonly(r, |manager, r| {
            artifact_disposal::dispose(&e.path, &names, &paths, report, || {
                manager.check_entry(r, &e, &head, None)?;
                if expired_source_preserved && !manager.age_after_disposals(&e, true, &initial)? {
                    return Err("checkout no longer qualifies for expired cache disposal".into());
                }
                artifact_disposal::paths(r, &e.path, &head, &names)?;
                Ok(())
            })?;
            manager.check_entry(r, &e, &head, None)
        })
    }
    // verus-boundary e9f885a6a8702451944de7514c43dc792f58005b9eb8b862775a1db232acd912 Supply native Git, artifact and ledger operations to finish_recovery, finish_error, finish_route, landing_pin, finish_artifact, previous_terminal and record_recovery.
    fn finish(
        &mut self,
        r: &mut Runner,
        target: &Path,
        dispose_evidence: bool,
        artifacts_only: bool,
        pin: Option<&str>,
        token: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        let target = absolute(target, false)?;
        let i = self
            .current_entry(&target)
            .ok_or("worktree is not enrolled; use exact import for existing work")?;
        let _lease = crate::verified_lifecycle::finish_recovery(
            self.ledger.entries[i].ownership.is_some(),
            &mut *self,
            |manager| manager.lease(&manager.ledger.entries[i], true),
            |manager, lease| {
                manager.reconcile_uses(i, lease)?;
                Ok(manager)
            },
            |manager, lease| manager.reconcile_birth(r, i, lease),
        )?;
        let e = self.ledger.entries[i].clone();
        use crate::verified_lifecycle as policy;
        let denied = finish_error(
            e.cache_only,
            dispose_evidence,
            pin.is_some(),
            &e.status,
            e.uses.len(),
            self.inputs.policy.allow_evidence_disposal,
        );
        if policy::finish_route(e.cache_only, denied)? {
            let head = r.oid(&target, "HEAD")?;
            self.check_entry(r, &e, &head, None)?;
            let owner = e.ownership.as_ref().ok_or("main cache ownership missing")?;
            let generation = cache_adoption::custody_generation(owner.generation)
                .ok_or("main cache release generation overflow")?;
            let receipt = self.immutable(
                &format!("main-release-{token}.json"),
                &value!({
                    "schema":"chrono-main-cache-release/v1","path":target,"head":head,"report_path":report["report_path"],
                    "attachment":e.attachment,"ownership":e.ownership,"cache_generation":generation,
                    "worktree_removal":"not-authorized","task_completion":"not-claimed"
                }),
            )?;
            policy::record_recovery(
                (&mut *self, &mut *report),
                receipt,
                |(manager, report), receipt| {
                    report["main_cache_release"] = value!(receipt);
                    manager.ledger.entries[i]
                        .enrollment
                        .as_object_mut()
                        .ok_or("enrollment object")?
                        .entry("main_cache_releases")
                        .or_insert(value!([]))
                        .as_array_mut()
                        .ok_or("main cache release history")?
                        .push(value!(receipt));
                    manager.ledger.entries[i].enrollment["cache_release"] = value!(receipt);
                    let owner = manager.ledger.entries[i].ownership.as_mut().unwrap();
                    owner.generation = generation;
                    owner.cache_pending = true;

                    Ok::<_, String>((manager, report))
                },
                |(manager, report)| {
                    manager.save()?;
                    Ok((manager, report))
                },
                |(manager, report)| {
                    crate::recovery::bind_report_inputs(
                        &manager.inputs.policy.coordinator_root,
                        report,
                    )?;
                    report["worktree_removal"] = value!("preserved");
                    Ok((manager, report))
                },
            )?;
            return Ok(());
        }
        self.birth_ready(&e)?;
        let head = r.oid(&target, "HEAD")?;
        self.check_entry(r, &e, &head, None)?;
        let retained_commit = r.oid(
            &self.inputs.policy.coordinator_root,
            &self.inputs.policy.retained_ref,
        )?;
        policy::landing_pin(pin, &retained_commit, facts::full_oid)?;
        let artifact_generations = if policy::snapshot_artifacts(
            artifacts_only,
            dispose_evidence,
            self.idle_mode(&e),
            _lease.is_some(),
        ) {
            let mut generations = BTreeMap::new();
            let config: crate::Config = decode(&self.inputs.config_bytes)?;
            let artifacts = &self.inputs.policy.artifacts;
            policy::recover_entries(
                (&mut generations, &mut *report),
                artifacts.len(),
                |(saved, result), n| {
                    let artifact = &artifacts[n];
                    let name = &artifact.path;
                    let observation = policy::finish_artifact(
                        select_artifact(&artifact.disposition, true, false),
                        config.report_directory.starts_with(name),
                        name.starts_with(&config.report_directory),
                        || {
                            let path = no_symlink_parents(&target, name.trim_end_matches('/'))?;
                            Ok((!retirement::absent(&path)?).then_some(path))
                        },
                        |path| artifact_disposal::artifact_generation(&path),
                    )?;
                    match observation {
                        Some(Ok(generation)) => {
                            saved.insert(name.clone(), generation);
                        }
                        Some(Err(error)) => result["preserved_artifacts"][name] = value!(error),
                        None => (),
                    }
                    Ok::<_, String>((saved, result))
                },
            )?;
            Some(generations)
        } else {
            None
        };
        let receipt=self.immutable(&format!("terminal-{token}.json"),&value!({
            "schema":"chrono-worktree-terminal/v1","path":target,"branch":e.current_branch(),"head":head,"attachment":e.attachment,
            "policy_sha256":self.policy_binding(&e)?.policy_sha256,"retained_ref":self.inputs.policy.retained_ref,"retained_commit":retained_commit,
            "dispose_evidence":dispose_evidence,"artifacts_only":artifacts_only,
            "artifact_generations":artifact_generations,
            "handoff":"caller-joined-owned-jobs-and-established-completion","report_path":report["report_path"]
        }))?;
        self.stable(r)?;
        if let Some(old) =
            policy::previous_terminal(e.terminal.as_ref().map(|t| (t, t.established.is_some())))
        {
            let history = self.ledger.entries[i]
                .enrollment
                .as_object_mut()
                .ok_or("enrollment object")?
                .entry("terminal_history")
                .or_insert(value!([]));
            history
                .as_array_mut()
                .ok_or("terminal history")?
                .push(value!(old.receipt));
        }
        let mut terminal = Terminal {
            head,
            retained_commit,
            dispose_evidence,
            artifacts_only,
            artifact_generations,
            receipt: receipt.clone(),
            established: None,
        };
        terminal.established = Some(crate::document::digest(&e.terminal_facts(&terminal))?);
        policy::record_recovery(
            (&mut *self, &mut *report),
            terminal,
            |(manager, report), terminal| {
                manager.ledger.entries[i].terminal = Some(terminal);
                manager.ledger.entries[i].status = "terminal".into();
                manager.progress(
                    i,
                    policy::CleanupStage::Pending,
                    "terminal handoff recorded; cleanup not completed",
                    report,
                )?;
                Ok::<_, String>((manager, report))
            },
            |(manager, report)| {
                manager.save()?;
                Ok((manager, report))
            },
            |(manager, report)| {
                report["terminal_receipt"] = value!(receipt);
                Ok((manager, report))
            },
        )?;
        Ok(())
    }
    fn drain_entries(
        &mut self,
        r: &mut Runner,
        exclude: &[PathBuf],
        report: &mut Value,
        maintenance: bool,
    ) -> Result<Vec<String>, String> {
        // Selection and execution must use this checkout's committed choices;
        // the coordinator's thresholds can differ or be absent.
        // A failed admission can leave an owned metadata address without an
        // enrolled checkout. Its existing directory is not a policy consumer.
        if crate::verified_lifecycle::enrolled_policy_required(self.ledger.entries.len()) {
            self.adopt_cleanup_policy(r, maintenance)?;
        }
        self.reconcile_published_results()?;
        let mut failures = self.rotate_history(r, report)?;
        failures.extend(self.rotate_cache_history(r, report)?);
        failures.extend(self.retire_leases(r, report)?);
        for i in 0..self.ledger.entries.len() {
            let e = self.ledger.entries[i].clone();
            let cache_pending = e.ownership.as_ref().is_some_and(|o| o.cache_pending);
            let cache = crate::verified_lifecycle::active_cache(&e.status, cache_pending);
            let idle = self.idle_mode(&e);
            let mut age = if idle {
                e.enrollment["age_retirement"].is_null()
            } else if matches!(e.status.as_str(), "active" | "terminal" | "retained")
                && e.enrollment["age_retirement"].is_null()
            {
                match self.age_eligible(&e, false) {
                    Ok(eligible) => eligible,
                    Err(error) => {
                        report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,
                            "status":"preserved","age_eligibility":"unknown","preserved_reason":error}));
                        false
                    }
                }
            } else {
                false
            };
            if !crate::verified_lifecycle::select_drain(
                &e.status,
                cache_pending,
                maintenance,
                e.terminal.as_ref().is_some_and(|t| t.artifacts_only),
                age,
            ) {
                continue;
            }
            use crate::verified_lifecycle::{DrainLease, DrainTarget};
            let target = crate::verified_lifecycle::drain_target(
                self._gate.lease.is_some(),
                e.ownership.is_some(),
                exclude.contains(&e.path),
                cache,
                e.cache_only,
            );
            let _lease = match target {
                DrainTarget::UnknownOwner => {
                    report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"preserved","preserved_reason":"legacy/unknown enrollment has no kernel ownership"}));
                    continue;
                }
                DrainTarget::ExcludedPath => {
                    if idle {
                        self.reset_idle(i)?;
                    }
                    report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"preserved","preserved_reason":"invoking source or destination"}));
                    continue;
                }
                DrainTarget::Unowned => None,
                DrainTarget::AcquireLease => {
                    match crate::verified_lifecycle::drain_lease(self.lease(&e, true)) {
                        DrainLease::Held(lease) => Some(lease),
                        DrainLease::Busy => {
                            if idle {
                                self.reset_idle(i)?;
                            }
                            self.progress(i, crate::verified_lifecycle::CleanupStage::WaitingForConsumers,
                            "live registered consumers hold enrollment lease; retry after their release", report)?;
                            report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"preserved","preserved_reason":"live registered consumers hold enrollment lease"}));
                            continue;
                        }
                        DrainLease::Failed(error) => {
                            if idle {
                                self.reset_idle(i)?;
                            }
                            self.progress(
                                i,
                                crate::verified_lifecycle::CleanupStage::Failed,
                                &error,
                                report,
                            )?;
                            failures.push(format!("{}: {error}", e.path.display()));
                            report["drain"]
                                .as_array_mut()
                                .unwrap()
                                .push(value!({"path":e.path,"status":"failed","error":error}));
                            continue;
                        }
                    }
                }
            };
            if let Some(lease) = &_lease {
                if idle && !e.uses.is_empty() {
                    self.reset_idle(i)?;
                }
                if let Err(error) = self.reconcile_uses(i, lease) {
                    self.progress(
                        i,
                        crate::verified_lifecycle::CleanupStage::Failed,
                        &error,
                        report,
                    )?;
                    failures.push(format!("{}: {error}", e.path.display()));
                    report["drain"]
                        .as_array_mut()
                        .unwrap()
                        .push(value!({"path":e.path,"status":"failed","error":error}));
                    continue;
                }
            }
            if !crate::verified_lifecycle::drain_uses_released(self.ledger.entries[i].uses.len()) {
                self.progress(i, crate::verified_lifecycle::CleanupStage::WaitingForConsumers,
                    "active/unknown managed use; establish original result or reconcile under exclusive lease", report)?;
                failures.push(format!("{}: active/unknown managed use", e.path.display()));
                report["drain"].as_array_mut().unwrap().push(
                    value!({"path":e.path,"status":"failed","error":"active/unknown managed use"}),
                );
                continue;
            }
            let observed = &e.enrollment["observed_explicit_removal"];
            if !observed.is_null() {
                let outcome = (|| {
                    let handoff = e
                        .terminal_handoff()?
                        .ok_or("observed cleanup terminal missing")?;
                    if observed["terminal"] != handoff["established"]
                        || observed["terminal_receipt"] != handoff["source"]
                    {
                        return Err("observed cleanup terminal generation changed".into());
                    }
                    for name in ["cleanup", "terminal_receipt"] {
                        let receipt: Receipt = serde_json::from_value(observed[name].clone())
                            .map_err(|e| e.to_string())?;
                        self.receipt(&receipt)?;
                    }
                    let intent: Receipt = serde_json::from_value(observed["intent"].clone())
                        .map_err(|e| e.to_string())?;
                    self.receipt(&intent)?;
                    self.check_absent_enrollment(
                        &e,
                        &r.inventory(&self.inputs.policy.coordinator_root)?,
                    )?;
                    self.pinned_retention(
                        r,
                        e.terminal
                            .as_ref()
                            .ok_or("observed cleanup terminal missing")?,
                    )?;
                    self.stable(r)?;
                    _lease
                        .as_ref()
                        .ok_or("retained explicit cleanup requires exclusive ownership")?
                        .stable()
                })();
                match outcome {
                    Ok(()) => report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"preserved",
                        "worktree_removal":"observed-absent","history":"retained","explicit_cleanup_receipt":observed["cleanup"]})),
                    Err(error) => {
                        failures.push(format!("{}: {error}",e.path.display()));
                        report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,"status":"failed","error":error}));
                    }
                }
                continue;
            }
            // A missing checkout has no cache filesystem to maintain. Observe
            // the original attachment under its lease without claiming that
            // the external removal finished this task or authorizes retirement.
            if absence_probe_required(maintenance, cache, _lease.is_some()) {
                let absence = (|| {
                    if !retirement::absent(&e.path)? {
                        return Ok(false);
                    }
                    self.check_absent_enrollment(
                        &e,
                        &r.inventory(&self.inputs.policy.coordinator_root)?,
                    )?;
                    self.stable(r)?;
                    _lease.as_ref().unwrap().stable()?;
                    Ok::<_, String>(true)
                })();
                match absence {
                    Ok(true) => {
                        let mut observation = value!(missing_cache_observation());
                        observation["path"] = value!(e.path);
                        report["drain"].as_array_mut().unwrap().push(observation);
                        continue;
                    }
                    Ok(false) => (),
                    Err(error) => {
                        failures.push(format!("{}: {error}", e.path.display()));
                        report["drain"]
                            .as_array_mut()
                            .unwrap()
                            .push(value!({"path":e.path,"status":"failed","error":error}));
                        continue;
                    }
                }
            }
            if idle && (age || retirement::absent(&e.path) != Ok(true)) {
                let result = _lease
                    .as_ref()
                    .ok_or_else(|| "idle observation requires exclusive lease".to_string())
                    .and_then(|lease| self.observe_idle(r, i, lease));
                use crate::verified_lifecycle::IdleAction;
                let prompt = e.terminal.as_ref().is_some_and(|t| {
                    crate::verified_lifecycle::prompt_artifacts(
                        &e.status,
                        t.artifacts_only,
                        t.dispose_evidence,
                        t.established.is_some() && t.artifact_generations.is_some(),
                        _lease.is_some(),
                    )
                });
                let reason = match crate::verified_lifecycle::after_idle(result, prompt) {
                    IdleAction::Continue => None,
                    IdleAction::BoundArtifacts => {
                        age = false;
                        None
                    }
                    IdleAction::Preserve => Some("continuous idle window not established".into()),
                    IdleAction::Reset(error) => {
                        self.reset_idle(i)?;
                        Some(error)
                    }
                };
                if let Some(reason) = reason {
                    report["drain"].as_array_mut().unwrap().push(value!({"path":e.path,
                        "status":"preserved","idle_observation":self.ledger.entries[i].enrollment["idle_observation"],
                        "preserved_reason":reason}));
                    continue;
                }
            }
            let observation = match &_lease {
                Some(lease) if maintenance && age => self.observe_settled_age(r, i, lease),
                _ => Ok(false),
            };
            if observation == Ok(true) {
                report["drain"].as_array_mut().unwrap().push(value!({
                    "path":e.path,"status":"preserved",
                    "age_outcome":"no-disposable-output-retained-checkout",
                    "preserved_reason":"all disposable roots absent; retained file prevents checkout retirement"
                }));
                continue;
            }
            let (config, bytes) = crate::configuration(
                &self.inputs.policy.coordinator_root,
                &self.inputs.config_path,
            )?;
            let root = self.inputs.policy.coordinator_root.clone();
            let config_path = self.inputs.config_path.clone();
            self.progress(
                i,
                crate::verified_lifecycle::CleanupStage::InProgress,
                "cleanup started; retain original attempt across interruption",
                report,
            )?;
            let outcome = start::with_report(
                &root,
                &config_path,
                config,
                &bytes,
                "cleanup",
                "cleaned",
                |r, token, attempt| {
                    self.adopt_cleanup_policy(r, maintenance)?;
                    attempt["source_commit"] = value!(self.inputs.anchor_head);
                    attempt["policy_source_root"] = value!(self.inputs.source_root);
                    attempt["policy_source_commit"] = value!(self.inputs.source_head);
                    attempt["registry_digest"] = value!(crate::document::digest(&value!(
                        self.inputs.registrations.filemap()
                    ))?);
                    attempt["automatic_cleanup"] = value!(true);
                    observation?;
                    if let Some(lease) = &_lease {
                        self.reconcile_birth(r, i, lease)?;
                    }
                    if age {
                        self.execute_age(r, i, token, attempt)
                    } else if cache {
                        self.execute_cache(r, i, token, attempt, false)
                    } else {
                        self.execute_entry(r, i, token, attempt, _lease.as_ref())
                    }
                },
            );
            // Reattach the exact physical enrollment. Other worktrees have
            // separate records and cannot be overwritten by this result.
            let i = self
                .ledger
                .entries
                .iter()
                .position(|current| {
                    current.path == e.path
                        && current.attachment == e.attachment
                        && current.enrollment["receipt"] == e.enrollment["receipt"]
                })
                .ok_or("cleanup enrollment changed while its physical effect ran")?;
            match outcome {
                Ok(result) => {
                    let path = result["report_path"]
                        .as_str()
                        .ok_or("cleanup report path")?
                        .to_owned();
                    let b = crate::recovery::state_bytes_for_consumer(
                        &root,
                        &path,
                        Some(&self.original_role()?),
                    )?;
                    let crate::verified_lifecycle::CleanupOutcome {
                        cache: cache_outcome,
                        cleaned,
                        stage,
                    } = crate::verified_lifecycle::observed_cleanup_result(
                        cache,
                        e.status.as_str(),
                        result["age_outcome"].as_str(),
                        result["status"].as_str(),
                        result["worktree_removal"].as_str(),
                    );
                    if cache_outcome {
                        if let Some(a) = self.ledger.entries[i]
                            .cache_attempts
                            .last_mut()
                            .filter(|a| a.path == path)
                        {
                            a.receipt = Some(Receipt {
                                path: path.clone(),
                                sha256: sha256(&b),
                            });
                            if cleaned {
                                a.completed_at = Some(
                                    std::time::SystemTime::now()
                                        .duration_since(std::time::UNIX_EPOCH)
                                        .map_err(|error| error.to_string())?
                                        .as_secs(),
                                );
                                self.ledger.entries[i]
                                    .ownership
                                    .as_mut()
                                    .unwrap()
                                    .cache_pending = false;
                                self.ledger.entries[i]
                                    .enrollment
                                    .as_object_mut()
                                    .ok_or("enrollment object")?
                                    .remove("cache_release");
                            }
                        }
                    }
                    if let Some(a) = self.ledger.entries[i].attempts.last_mut() {
                        if a.path == path {
                            a.receipt = Some(Receipt {
                                path: path.clone(),
                                sha256: sha256(&b),
                            });
                        }
                    }
                    match &stage {
                        crate::verified_lifecycle::CleanupStage::Disposed => {
                            self.ledger.entries[i].status = "disposed".into();
                            if let Some(owner) = &mut self.ledger.entries[i].ownership {
                                owner.cache_pending = false;
                            }
                            self.ledger.entries[i].disposed_at = Some(
                                std::time::SystemTime::now()
                                    .duration_since(std::time::UNIX_EPOCH)
                                    .map_err(|error| error.to_string())?
                                    .as_secs(),
                            );
                        }
                        crate::verified_lifecycle::CleanupStage::Retained => {
                            self.ledger.entries[i].status = "retained".into()
                        }
                        _ => {}
                    }
                    if !cleaned {
                        failures.push(format!("{}: {}", e.path.display(), result["error"]));
                    }
                    self.progress(
                        i,
                        stage,
                        result["error"]
                            .as_str()
                            .or_else(|| result["preserved_reason"].as_str())
                            .unwrap_or("original cleanup result recorded"),
                        &result,
                    )?;
                    report["drain"].as_array_mut().unwrap().push(value!({
                        "path":e.path,"status":result["status"],"error":result["error"],
                        "receipt":{"path":path,"sha256":sha256(&b)},
                        "input":self.retained_input(&path, &b, "receipt")
                    }));
                }
                Err(error) => {
                    self.progress(
                        i,
                        crate::verified_lifecycle::CleanupStage::Failed,
                        &error,
                        report,
                    )?;
                    failures.push(format!("{}: {error}", e.path.display()));
                    report["drain"]
                        .as_array_mut()
                        .unwrap()
                        .push(value!({"path":e.path,"status":"failed","error":error}));
                }
            }
        }
        Ok(failures)
    }
    fn verify_cache_history(
        &self,
        entry: &Entry,
        owner: &Ownership,
        attempt: &CacheAttempt,
    ) -> Result<(), String> {
        let receipt = attempt
            .receipt
            .as_ref()
            .ok_or("cache history result missing")?;
        let result = json(&self.receipt(receipt)?)?;
        let intent = json(&self.receipt(&attempt.intent)?)?;
        let binding = crate::verified_lifecycle::CacheHistoryBinding {
            receipt_matches: receipt.path == attempt.path,
            result_checkout_matches: result["destination"] == value!(entry.path),
            result_generation_matches: result["cache_generation"] == attempt.generation,
            result_intent_matches: result["cache_intent"] == value!(attempt.intent),
            intent_checkout_matches: intent["binding"]["path"] == value!(entry.path),
            intent_attachment_matches: intent["binding"]["attachment"] == value!(entry.attachment),
            intent_generation_matches: intent["binding"]["generation"] == attempt.generation,
            owner_matches: intent["binding"]["lease_id"] == owner.id,
        };
        if !crate::verified_lifecycle::cache_history_result(
            &binding,
            result["status"].as_str().unwrap_or(""),
        ) {
            return Err("cache history original does not establish completed generation".into());
        }
        Ok(())
    }
    fn rotate_cache_history(
        &mut self,
        r: &mut Runner,
        report: &mut Value,
    ) -> Result<Vec<String>, String> {
        let Some(history) = self.inputs.policy.cache_history.clone() else {
            return Ok(vec![]);
        };
        let observed = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_secs();
        let mut failures = vec![];
        for i in 0..self.ledger.entries.len() {
            let entry = self.ledger.entries[i].clone();
            let Some(owner) = entry
                .ownership
                .as_ref()
                .filter(|_| matches!(entry.status.as_str(), "active" | "terminal" | "retained"))
            else {
                continue;
            };
            if !entry.uses.is_empty() || entry.cache_attempts.is_empty() {
                continue;
            }
            let lease = match self.lease(&entry, true) {
                Ok(Some(lease)) => lease,
                Ok(None) => continue,
                Err(error) => {
                    failures.push(format!("{}: {error}", entry.path.display()));
                    continue;
                }
            };
            let mut count = entry.cache_attempts.len();
            let sizes = entry
                .cache_attempts
                .iter()
                .map(|attempt| serde_json::to_vec(attempt).map(|bytes| bytes.len() as u64))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|error| error.to_string())?;
            let mut bytes = sizes
                .iter()
                .try_fold(0u64, |sum, size| sum.checked_add(*size))
                .ok_or("cache history byte count overflow")?;
            let mut removed = BTreeSet::new();
            for (index, attempt) in entry.cache_attempts.iter().enumerate() {
                if !crate::verified_lifecycle::retire_cache_history(
                    attempt.receipt.is_some(),
                    attempt.generation,
                    owner.generation,
                    entry.cache_only && !owner.cache_pending,
                    true,
                    attempt.completed_at,
                    observed,
                    history.keep_seconds,
                    count > history.max_entries || bytes > history.max_bytes,
                ) {
                    continue;
                }
                let verified = (|| {
                    self.verify_cache_history(&entry, owner, attempt)?;
                    self.stable(r)?;
                    lease.stable()
                })();
                match verified {
                    Ok(()) => {
                        removed.insert(index);
                        count -= 1;
                        bytes -= sizes[index];
                    }
                    Err(error) => failures.push(format!("{}: {error}", entry.path.display())),
                }
            }
            if !removed.is_empty() {
                let mut index = 0;
                self.ledger.entries[i].cache_attempts.retain(|_| {
                    let keep = !removed.contains(&index);
                    index += 1;
                    keep
                });
                // save publishes the replacement ledger before releasing its
                // old original references. Physical disposal stays with retention.
                self.save()?;
            }
            if report["cache_history_rotation"].is_null() {
                report["cache_history_rotation"] = value!([]);
            }
            report["cache_history_rotation"]
                .as_array_mut()
                .ok_or("cache history rotation report is not an array")?
                .push(value!({"path":entry.path,"removed_records":removed.len(),
                    "remaining_records":count,"remaining_bytes":bytes,
                    "over_limit":count > history.max_entries || bytes > history.max_bytes,
                    "original_files":"retention-owner","task_completion":"not-claimed"}));
        }
        Ok(failures)
    }
    fn rotate_history(
        &mut self,
        r: &mut Runner,
        report: &mut Value,
    ) -> Result<Vec<String>, String> {
        let Some(history) = self.inputs.policy.terminal_history.clone() else {
            return Ok(vec![]);
        };
        let observed = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_secs();
        let mut count = 0usize;
        let mut bytes = 0u64;
        let mut sizes = Vec::with_capacity(self.ledger.entries.len());
        for entry in &self.ledger.entries {
            let size = serde_json::to_vec(entry)
                .map_err(|error| error.to_string())?
                .len() as u64;
            if entry.status == "disposed" {
                count = count
                    .checked_add(1)
                    .ok_or("terminal history count overflow")?;
                bytes = bytes
                    .checked_add(size)
                    .ok_or("terminal history byte count overflow")?;
            }
            sizes.push(size);
        }
        let mut removed = BTreeSet::new();
        let mut leases = Vec::new();
        let mut failures = vec![];
        for (i, entry) in self.ledger.entries.iter().enumerate() {
            let over_limit = count > history.max_entries || bytes > history.max_bytes;
            if !crate::verified_lifecycle::retire_history(
                entry.status == "disposed",
                entry.uses.is_empty(),
                entry.disposed_at,
                observed,
                history.keep_seconds,
                over_limit,
            ) {
                continue;
            }
            let verified = (|| {
                let terminal = entry
                    .terminal
                    .as_ref()
                    .ok_or("disposed record lacks its terminal handoff")?;
                if !crate::verified_lifecycle::terminal_history_ready(
                    entry.uses.len(),
                    entry.report_handoff_pending(),
                    entry.cache_only,
                    terminal.artifacts_only,
                    entry.ownership.as_ref().map(|owner| owner.cache_pending),
                ) {
                    return Err("disposed history still has unresolved responsibilities".into());
                }
                let lease = self
                    .lease(entry, true)?
                    .ok_or("terminal history has live consumers")?;
                let receipt = entry
                    .attempts
                    .last()
                    .and_then(|attempt| attempt.receipt.as_ref())
                    .ok_or("disposed history lacks its original cleanup result")?;
                let original = json(&self.receipt(receipt)?)?;
                let handoff = entry.terminal_handoff()?;
                let inline = handoff.map(|facts| original["terminal_handoff"] == facts);
                let original_matches = if inline.is_none() {
                    let facts = json(&self.receipt(&terminal.receipt)?)?;
                    facts["path"] == value!(entry.path)
                        && facts["attachment"] == value!(entry.attachment)
                        && facts["head"] == terminal.head
                } else {
                    false
                };
                let matches_handoff = crate::verified_lifecycle::terminal_history_handoff(
                    inline,
                    original["terminal_receipt"] == value!(terminal.receipt),
                    original_matches,
                );
                let progress = entry.cleanup.as_ref();
                if !crate::verified_lifecycle::terminal_history_result(
                    matches_handoff,
                    original["destination"] == value!(entry.path),
                    original["head"] == terminal.head,
                    progress.is_some_and(|p| {
                        p.stage == crate::verified_lifecycle::CleanupStage::Disposed
                    }),
                    progress.and_then(|p| p.report_path.as_deref()) == Some(receipt.path.as_str()),
                    original["status"].as_str().unwrap_or(""),
                    original["worktree_removal"].as_str().unwrap_or(""),
                ) {
                    return Err(
                        "disposed history original does not establish this attachment's removal"
                            .into(),
                    );
                }
                // A present/reused address remains protected. This method releases
                // history only; it never removes a checkout or Git registration.
                match fs::symlink_metadata(&entry.path) {
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                    Err(error) => return Err(error.to_string()),
                    Ok(_) => {
                        return Err(
                            "terminal history address is present; preserve its record".into()
                        );
                    }
                }
                if r.inventory(&self.inputs.policy.coordinator_root)?
                    .iter()
                    .any(|row| {
                        row.get("worktree")
                            .is_some_and(|path| Path::new(path) == entry.path)
                    })
                {
                    return Err("terminal history address remains Git-registered".into());
                }
                self.stable(r)?;
                lease.stable()?;
                Ok::<_, String>(lease)
            })();
            match verified {
                Ok(lease) => {
                    removed.insert(i);
                    self.ledger.retired_leases.push(retirement::RetiredLease {
                        ownership: entry.ownership.clone().unwrap(),
                        creator_agent: entry.creator_agent.clone(),
                        branch: entry.current_branch().into(),
                        error: None,
                    });
                    count -= 1;
                    bytes -= sizes[i];
                    // Keep exclusion through publication of the replacement ledger.
                    leases.push(lease);
                }
                Err(error) => failures.push(format!("{}: {error}", entry.path.display())),
            }
        }
        if !removed.is_empty() {
            let mut i = 0usize;
            self.ledger.entries.retain(|_| {
                let keep = !removed.contains(&i);
                i += 1;
                keep
            });
            self.save()?;
        }
        if report["history_rotation"].is_null() {
            report["history_rotation"] = value!([]);
        }
        report["history_rotation"]
            .as_array_mut()
            .ok_or("history rotation report is not an array")?
            .push(value!({"path":self.scope,"removed_records":removed.len(),
                "remaining_disposed_records":count,"remaining_disposed_bytes":bytes,
                "over_limit":count > history.max_entries || bytes > history.max_bytes,
                "original_files":"not-disposed","checkout_disposal":"not-attempted"}));
        Ok(failures)
    }
    fn progress(
        &mut self,
        i: usize,
        stage: crate::verified_lifecycle::CleanupStage,
        detail: &str,
        report: &Value,
    ) -> Result<(), String> {
        self.ledger.entries[i].cleanup = Some(CleanupProgress {
            stage,
            detail: detail.into(),
            // Progress consumes a child's cleanup result for history retirement.
            // finish and whole-round maintain reports only supply observations;
            // keeping their paths would root already transferred terminal facts.
            report_path: if report["operation"] == "cleanup" {
                report["report_path"].as_str().map(str::to_owned)
            } else {
                None
            },
        });
        self.save()
    }
    fn execute_entry(
        &mut self,
        r: &mut Runner,
        i: usize,
        token: &str,
        report: &mut Value,
        lease: Option<&Lease>,
    ) -> Result<(), String> {
        if !self.ledger.entries[i].enrollment["age_retirement"].is_null() {
            return self.execute_age_retirement(r, i, token, report);
        }
        if self.ledger.entries[i].cache_only
            || self.ledger.entries[i].path == self.inputs.policy.coordinator_root
        {
            return Err("main checkout has no worktree deletion authority".into());
        }
        let e = self.ledger.entries[i].clone();
        let t = e
            .terminal
            .as_ref()
            .ok_or("missing terminal handoff")?
            .clone();
        report["terminal_handoff"] = e
            .terminal_handoff()?
            .ok_or("terminal facts have not been transferred")?;
        if self.policy_binding(&e)?.policy_sha256 != sha256(&self.inputs.policy_bytes) {
            return Err("enrolled policy changed; preserve terminal work".into());
        }
        self.stable(r)?;
        self.pinned_retention(r, &t)?;
        if let Some(prior) = e.attempts.last() {
            let root = &self.inputs.policy.coordinator_root;
            let interrupted = if prior.receipt.is_none() {
                lease
                    .ok_or("interrupted cleanup requires the enrolled worktree's exclusive lease")?
                    .stable()?;
                let intent = format!("{}.intent.json", prior.path);
                let bytes = crate::recovery::state_bytes(root, &intent)?;
                let digest = sha256(&bytes);
                let inventory = crate::retention::Inventory::adopted(root)?
                    .ok_or("interrupted cleanup intent has no enrolled producer")?;
                if !inventory.published_original(&intent, &digest, bytes.len() as u64)? {
                    return Err("interrupted cleanup intent is not sealed".into());
                }
                let expected = match crate::recovery::original_bytes(root, &prior.path)? {
                    Some(bytes) => crate::recovery::ExpectedResult::Present {
                        sha256: sha256(&bytes),
                    },
                    None => crate::recovery::ExpectedResult::Absent {},
                };
                let evidence = crate::recovery::inspect(
                    root,
                    &self.inputs.config_path,
                    &self.inputs.anchor_config_bytes,
                    &intent,
                    &digest,
                    &expected,
                    report,
                )?;
                let binding = &evidence.descriptor;
                let text = |key: &str| {
                    binding[key]
                        .as_str()
                        .ok_or("missing interrupted cleanup field")
                };
                let original = crate::verified_lifecycle::CleanupBinding {
                    token: text("lock_reason")?,
                    report_path: text("report_path")?,
                    checkout: text("destination")?,
                    branch: text("branch_ref")?,
                    head: text("base")?,
                    registry_digest: text("registry_digest")?,
                };
                let expected = crate::verified_lifecycle::CleanupBinding {
                    token: &prior.token,
                    report_path: &prior.path,
                    checkout: e.path.to_str().ok_or("cleanup path is not UTF-8")?,
                    branch: e.current_branch(),
                    head: &t.head,
                    registry_digest: report["registry_digest"]
                        .as_str()
                        .ok_or("missing current registry digest")?,
                };
                if !crate::verified_lifecycle::binds_interrupted_cleanup(
                    text("operation")?,
                    &original,
                    &expected,
                ) {
                    return Err(
                        "interrupted cleanup intent differs from its terminal enrollment".into(),
                    );
                }
                if retirement::absent(&e.path)? {
                    self.check_absent_enrollment(&e, &r.inventory(root)?)?;
                }
                evidence.stable()?;
                Some(evidence)
            } else {
                None
            };
            if e.path.exists() {
                let locked = r
                    .inventory(&self.inputs.policy.coordinator_root)?
                    .into_iter()
                    .find(|row| row.get("worktree").is_some_and(|p| Path::new(p) == e.path))
                    .and_then(|row| row.get("locked").cloned());
                if locked.as_deref() == Some(prior.token.as_str()) {
                    self.check_entry(r, &e, &t.head, Some(&prior.token))?;
                    let tree = r.oid(&e.path, &format!("{}^{{tree}}", t.head))?;
                    let source = match (&prior.receipt, &interrupted) {
                        (Some(receipt), None) => {
                            let original = json(&self.receipt(receipt)?)?;
                            maintenance::release_reconciled(
                                r,
                                root,
                                report,
                                &original,
                                &t.head,
                                &tree,
                                || self.receipt(receipt).map(|_| ()),
                            )?;
                            value!(receipt)
                        }
                        (None, Some(evidence)) => {
                            maintenance::release_reconciled(
                                r,
                                root,
                                report,
                                &evidence.descriptor,
                                &t.head,
                                &tree,
                                || evidence.stable(),
                            )?;
                            value!({"path":report["prior_intent"]["path"],
                                "sha256":report["prior_intent"]["sha256"]})
                        }
                        _ => return Err("prior cleanup evidence unavailable".into()),
                    };
                    // The new original receives the established recovery facts.
                    // The old address describes their source, not another
                    // runtime dependency on all prior cleanup attempts.
                    report["cleanup_lock_recovery"] = value!({
                        "schema":"chrono-worktree-cleanup-lock-handoff/v1",
                        "source_root":self.inputs.policy.coordinator_root,
                        "source":source,"lock_reason":prior.token,
                        "path":e.path,"attachment":e.attachment,
                        "head":t.head,"index_tree":tree,
                        "handoff":"prior-lock-released-under-original-exclusion"
                    });
                }
            }
        }
        self.stable(r)?;
        self.git_locks(&e, None)?;
        self.pinned_retention(r, &t)?;
        let names: Vec<_> = self
            .inputs
            .policy
            .artifacts
            .iter()
            .filter(|a| select_artifact(&a.disposition, true, t.dispose_evidence))
            .map(|a| a.path.clone())
            .collect();
        let mut preserved = None;
        if t.artifacts_only {
            preserved = Some("terminal owner requested artifacts only".to_owned());
        } else if crate::verified_lifecycle::retain_evidence(
            t.dispose_evidence,
            self.evidence_present(&e.path)?,
        ) {
            preserved =
                Some("needed evidence remains retained by policy and terminal owner".to_owned());
        }
        if let Some(path) = e.enrollment["pending_explicit_cleanup"]["path"].as_str() {
            return Err(format!(
                "explicit cleanup handoff pending: recover original {path} with reconcile-cleanup"
            ));
        }
        if e.path.exists() {
            self.check_entry(r, &e, &t.head, None)?;
            if preserved.is_none() {
                if let Err(error) = maintenance::saved_commit_with_reference(
                    r,
                    &self.inputs.policy.coordinator_root,
                    &t.head,
                    &self.inputs.policy.retained_ref,
                    &t.retained_commit,
                    &self.inputs.policy.retention,
                    true,
                ) {
                    preserved = Some(format!("commit retention unresolved: {error}"));
                }
                let host_config = decode::<crate::Config>(&self.inputs.config_bytes)?.host_config;
                let (target_regs, _) = start::registrations(r, &e.path, &t.head, &host_config)?;
                let mut disposal = target_regs.config().clone();
                disposal["artifacts"]
                    .as_array_mut()
                    .unwrap()
                    .retain(|a| names.iter().any(|p| a["path"] == *p));
                if preserved.is_none() {
                    if let Err(error) = start::cleanliness(r, &e.path, &disposal) {
                        preserved = Some(format!(
                            "checkout work or retained artifacts remain: {error}"
                        ));
                    }
                }
            }
        } else if e.attempts.is_empty() {
            return Err(
                "enrolled checkout disappeared without an original disposal attempt".into(),
            );
        }
        // The current attempt takes the recovery responsibility only after
        // the previous lock has been reconciled and all current checks pass.
        // Preserve unknown originals; their outcome has not been handed off.
        self.ledger.entries[i]
            .attempts
            .retain(|attempt| retain_cleanup_attempt(false, attempt.receipt.is_none(), false));
        self.ledger.entries[i].attempts.push(Attempt {
            path: report["report_path"].as_str().ok_or("report path")?.into(),
            token: token.into(),
            receipt: None,
        });
        self.save()?;
        self.outside_enrollment_readonly(r, |manager, r| {
            if let Some(reason) = preserved {
                report["preserved_reason"] = value!(reason);
                report["worktree_removal"] = value!("preserved");
                report["branch_removal"] = value!("not-requested");
                report["artifact_disposals"] = value!([]);
                manager.check_entry(r, &e, &t.head, None)?;
                let host_config =
                    decode::<crate::Config>(&manager.inputs.config_bytes)?.host_config;
                let (target_regs, _) = start::registrations(r, &e.path, &t.head, &host_config)?;
                artifact_disposal::registered(
                    &names,
                    &[manager.inputs.registrations.config(), target_regs.config()],
                )?;
                artifact_disposal::paths(r, &e.path, &t.head, &names)?;
                report["destination"] = value!(e.path);
                report["branch_ref"] = value!(e.current_branch());
                report["head"] = value!(t.head);
                report["base"] = value!(t.head);
                crate::recovery::publish(&manager.inputs.policy.coordinator_root, report)?;
                let path = e.path.to_str().ok_or("path UTF-8")?;
                r.git(
                    &manager.inputs.policy.coordinator_root,
                    &["worktree", "lock", "--reason", token, "--", path],
                )?;
                manager.check_entry(r, &e, &t.head, Some(token))?;
                let paths = artifact_disposal::paths(r, &e.path, &t.head, &names)?;
                artifact_disposal::dispose_generations(
                    &e.path,
                    &names,
                    &paths,
                    report,
                    t.artifact_generations.as_ref(),
                    || {
                        manager.check_entry(r, &e, &t.head, Some(token))?;
                        manager.pinned_retention(r, &t)
                    },
                )?;
                manager.check_entry(r, &e, &t.head, Some(token))?;
                manager.pinned_retention(r, &t)?;
                start::unlock(
                    r,
                    &manager.inputs.policy.coordinator_root,
                    path,
                    &maintenance::checkout_reference(e.current_branch()),
                    &t.head,
                )?;
                manager.check_entry(r, &e, &t.head, None)?;
                manager.pinned_retention(r, &t)
            } else {
                Cleanup {
                    path: e.path.clone(),
                    branch: e.current_branch().into(),
                    head: t.head.clone(),
                    retained_ref: manager.inputs.policy.retained_ref.clone(),
                    retained_commit: t.retained_commit.clone(),
                    retention: manager.inputs.policy.retention.clone(),
                    allow_retained_ref_advance: true,
                    discard_artifacts: names,
                    remove_branch: manager.inputs.policy.remove_branch,
                    allow_absent_worktree: !e.attempts.is_empty(),
                }
                .execute_checked(
                    r,
                    &manager.inputs.policy.coordinator_root,
                    &manager.inputs.registrations,
                    token,
                    report,
                    e.enrollment["kind"].as_str().unwrap_or(""),
                    |r| {
                        manager.stable(r)?;
                        manager.git_locks(&e, None)?;
                        manager.pinned_retention(r, &t)?;
                        if fs::symlink_metadata(&e.path).is_ok() {
                            let row = r
                                .inventory(&manager.inputs.policy.coordinator_root)?
                                .into_iter()
                                .find(|row| {
                                    row.get("worktree").is_some_and(|p| Path::new(p) == e.path)
                                })
                                .ok_or("enrolled checkout inventory disappeared")?;
                            let lock = row.get("locked").map(String::as_str);
                            if lock.is_some() && lock != Some(token) {
                                return Err("another worktree lock owns pending disposal".into());
                            }
                            manager.check_entry(r, &e, &t.head, lock)?;
                        }
                        Ok(())
                    },
                )
            }
        })
    }
    fn evidence_present(&self, target: &Path) -> Result<bool, String> {
        for artifact in self
            .inputs
            .policy
            .artifacts
            .iter()
            .filter(|a| a.disposition == Disposition::EvidenceRetain)
        {
            let path = no_symlink_parents(target, artifact.path.trim_end_matches('/'))?;
            match fs::symlink_metadata(path) {
                Ok(_) => return Ok(true),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                Err(error) => return Err(format!("cannot establish evidence presence: {error}")),
            }
        }
        Ok(false)
    }
}

/// Only the named destination is excluded through creation and enrollment.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn create(
    r: &mut Runner,
    o: &Start,
    bytes: &[u8],
    token: &str,
    report: &mut Value,
    create: impl FnOnce(&mut Runner, &mut Value) -> Result<(), String>,
) -> Result<(), String> {
    let destination = absolute(
        &fs::canonicalize(o.destination.parent().ok_or("destination parent")?)
            .map_err(|e| e.to_string())?
            .join(o.destination.file_name().ok_or("destination name")?),
        true,
    )?;
    let Some(mut manager) = Manager::open(
        r,
        &o.root,
        &o.config_path,
        bytes,
        token,
        &destination,
        false,
        true,
    )?
    else {
        return create(r, report);
    };
    manager.protect_reports(r, &o.root)?;
    manager.preflight_birth(r, &destination)?;
    manager.stable(r)?;
    manager.preflight_birth(r, &destination)?;
    create(r, report)?;
    manager.stable(r)?;
    manager.enroll(r,Path::new(report["destination"].as_str().ok_or("birth destination")?),"birth",value!({"source_root":o.root,"report_path":report["report_path"],"operation":report["operation"],"base":report["base"],"token":report["lock_reason"],"creator_agent":crate::AgentIdentity::from_report(report)?}))?;
    report["cleanup_enrollment"] = value!({"coordinator_root":manager.inputs.policy.coordinator_root,"state_directory":manager.inputs.policy.state_directory,"kind":"birth"});
    manager.observe_attention(r, report, false)?;
    report["drain"] = value!([]);
    report["cleanup_failures"] = value!([]);
    report["maintenance_request"] = service::handoff(&manager.inputs, "birth");
    Ok(())
}

/// Complete custody at the repaired HEAD. Historical Git creation stays in the
/// original start report. The import records who took custody during recovery.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn resume_start(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    bytes: &[u8],
    target: &Path,
    head: &str,
    token: &str,
    report: &mut Value,
) -> Result<Option<Lease>, String> {
    let mut manager = Manager::open(r, root, config_path, bytes, token, target, false, true)?
        .ok_or("start recovery requires automatic cleanup enrollment")?;
    manager.protect_reports(r, root)?;
    manager.stable(r)?;
    let host_config = r.config.host_config.clone();
    let (target_regs, _) = start::registrations(r, target, head, &host_config)?;
    artifact_disposal::registered(
        &manager
            .inputs
            .policy
            .artifacts
            .iter()
            .map(|artifact| artifact.path.clone())
            .collect::<Vec<_>>(),
        &[target_regs.config()],
    )?;
    let source = &report["prior_report"]["receipt"];
    if let Some(i) = manager.current_entry(target) {
        let entry = &manager.ledger.entries[i];
        if entry.status != "active"
            || entry.enrollment["kind"] != "import"
            || &entry.enrollment["receipt"]["resumed_start"] != source
        {
            return Err("another enrollment already owns the recovery target".into());
        }
        manager.check_entry(r, entry, head, None)?;
    } else {
        manager.enroll(
            r,
            target,
            "import",
            value!({
                "report_path":report["report_path"], "historical_birth":"not-claimed",
                "custodian_agent":crate::AgentIdentity::from_report(report)?, "resumed_start":source
            }),
        )?;
    }
    manager.stable(r)?;
    report["cleanup_enrollment"] = value!({"coordinator_root":manager.inputs.policy.coordinator_root,
        "state_directory":manager.inputs.policy.state_directory,"kind":"import"});
    let index = manager
        .current_entry(target)
        .ok_or("missing resumed enrollment")?;
    let entry = &manager.ledger.entries[index];
    if entry.ownership.is_some() {
        return Ok(Some(
            manager
                .lease(entry, true)?
                .ok_or("resumed enrollment is busy")?,
        ));
    }
    Ok(None)
}

/// Own the enrollment across the Git effect and publication of the explicit receipt.
#[cfg(not(verus_keep_ghost))]
pub(crate) struct ExplicitCleanup {
    manager: Manager,
    owner: Option<(usize, Lease)>,
}

#[cfg(not(verus_keep_ghost))]
impl ExplicitCleanup {
    pub(crate) fn prepare(
        r: &mut Runner,
        root: &Path,
        config_path: &str,
        config: &[u8],
        cleanup: &Cleanup,
        token: &str,
        report: &mut Value,
    ) -> Result<Option<Self>, String> {
        let Some(mut manager) = Manager::open(
            r,
            root,
            config_path,
            config,
            token,
            &cleanup.path,
            false,
            true,
        )?
        else {
            return Ok(None);
        };
        let Some(index) = manager.current_entry(&cleanup.path) else {
            // Hold the address gate through explicit removal so a simultaneous import
            // cannot enroll this checkout after the empty ledger was observed.
            return Ok(Some(Self {
                manager,
                owner: None,
            }));
        };
        manager.reconcile_published_results()?;
        manager.adopt_live_policy(r)?;
        let entry = &manager.ledger.entries[index];
        let handoff = entry
            .terminal_handoff()?
            .ok_or("finish the enrolled checkout before explicit cleanup")?;
        let terminal = entry.terminal.as_ref().ok_or("missing terminal owner")?;
        if manager.inputs.policy.coordinator_root != root
            || entry.cache_only
            || terminal.artifacts_only
            || !entry.uses.is_empty()
            || !entry.attempts.is_empty()
            || !entry.cache_attempts.is_empty()
            || !entry.enrollment["pending_explicit_cleanup"].is_null()
            || entry.report_handoff_pending()
            || terminal.head != cleanup.head
            || entry.current_branch() != cleanup.branch
            || manager.inputs.policy.retained_ref != cleanup.retained_ref
        {
            return Err(
                "explicit cleanup conflicts with the checkout's terminal handoff or pending work"
                    .into(),
            );
        }
        let lease = manager
            .lease(entry, true)?
            .ok_or("enrolled checkout is in use")?;
        manager.check_entry(r, entry, &terminal.head, None)?;
        if crate::verified_lifecycle::retain_evidence(
            terminal.dispose_evidence,
            manager.evidence_present(&entry.path)?,
        ) {
            return Err("terminal owner retained evidence in the checkout".into());
        }
        manager.pinned_retention(r, terminal)?;
        maintenance::retained_commit_reachable(
            r,
            root,
            &terminal.retained_commit,
            &cleanup.retained_commit,
        )?;
        report["terminal_handoff"] = handoff;
        report["terminal_receipt"] = value!(terminal.receipt);
        report["explicit_cleanup"] = value!(true);
        let path = report["report_path"]
            .as_str()
            .ok_or("missing explicit cleanup address")?;
        manager.ledger.entries[index].enrollment["pending_explicit_cleanup"] = value!({"path":path,"token":token,"terminal":report["terminal_handoff"]["established"]});
        manager.save()?;
        Ok(Some(Self {
            manager,
            owner: Some((index, lease)),
        }))
    }

    pub(crate) fn stable(&self, r: &mut Runner) -> Result<(), String> {
        self.manager.stable(r)?;
        let Some((index, lease)) = &self.owner else {
            return Ok(());
        };
        lease.stable()?;
        let entry = &self.manager.ledger.entries[*index];
        self.manager.pinned_retention(
            r,
            entry.terminal.as_ref().ok_or("missing cleanup terminal")?,
        )?;
        if !retirement::absent(&entry.path)?
            && attachment_at(&entry.path, &entry.attachment.metadata)? != entry.attachment
        {
            return Err("explicit cleanup attachment changed".into());
        }
        Ok(())
    }

    pub(crate) fn complete(self, result: &Value) -> Result<(), String> {
        let Self { mut manager, owner } = self;
        let Some((index, lease)) = owner else {
            return Ok(());
        };
        lease.stable()?;
        let path = result["report_path"]
            .as_str()
            .ok_or("missing explicit cleanup address")?;
        let root = &manager.inputs.policy.coordinator_root;
        let role = manager.original_role()?;
        let _guard = crate::retention::consumer_read_guard(root, path, &role)?;
        let bytes = crate::recovery::state_bytes_for_consumer(root, path, Some(&role))?;
        if json(&bytes)? != *result {
            return Err("published explicit cleanup differs from its returned result".into());
        }
        let sha = sha256(&bytes);
        if let Some(inventory) = crate::retention::Inventory::adopted(root)? {
            if !inventory.published_original(path, &sha, bytes.len() as u64)? {
                return Err("explicit cleanup publication is incomplete".into());
            }
        }
        let entry = &mut manager.ledger.entries[index];
        let pending = &entry.enrollment["pending_explicit_cleanup"];
        if pending["path"] != path
            || pending["token"] != result["lock_reason"]
            || pending["terminal"] != result["terminal_handoff"]["established"]
        {
            return Err("admitted explicit attempt changed".into());
        }
        if result["status"] == "cleaned"
            && result["worktree_removal"] == "verified-absent"
            && result["worktree_removed"] == true
        {
            entry.attempts.push(Attempt {
                path: path.into(),
                token: result["lock_reason"]
                    .as_str()
                    .ok_or("cleanup token")?
                    .into(),
                receipt: Some(Receipt {
                    path: path.into(),
                    sha256: sha,
                }),
            });
            mark_explicit_disposed(entry, path)?;
        } else if result["worktree_removal"] != "not-attempted" {
            return Ok(());
        }
        entry
            .enrollment
            .as_object_mut()
            .ok_or("invalid enrollment")?
            .remove("pending_explicit_cleanup");
        manager.save()
    }
}

#[cfg(not(verus_keep_ghost))]
fn mark_explicit_disposed(entry: &mut Entry, path: &str) -> Result<(), String> {
    entry.disposed_at = Some(
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_secs(),
    );
    entry.status = "disposed".into();
    entry
        .ownership
        .as_mut()
        .ok_or("missing enrollment owner")?
        .cache_pending = false;
    entry.cleanup = Some(CleanupProgress {
        stage: crate::verified_lifecycle::CleanupStage::Disposed,
        detail: "confirmed explicit cleanup receipt and terminal enrollment".into(),
        report_path: Some(path.into()),
    });
    Ok(())
}

/// Recover an already published explicit removal. This path never removes a checkout or a ref.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn reconcile_explicit_cleanup(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    config: &[u8],
    token: &str,
    path: &Path,
    head: &str,
    expected_terminal: &str,
    receipt: &maintenance::Receipt,
    report: &mut Value,
) -> Result<(), String> {
    let mut manager = Manager::open(r, root, config_path, config, token, path, false, true)?
        .ok_or("explicit cleanup recovery requires an adopted enrollment")?;
    if manager.inputs.policy.coordinator_root != root {
        return Err("recover explicit cleanup from its original coordinator".into());
    }
    // The caller names the terminal generation. Even exact receipt replay cannot
    // authorize changing a new owner after a checkout address has been reused.
    let matches: Vec<_> = manager
        .ledger
        .entries
        .iter()
        .enumerate()
        .filter(|(_, e)| {
            e.path == path
                && e.terminal.as_ref().and_then(|t| t.established.as_deref())
                    == Some(expected_terminal)
        })
        .collect();
    let [(index, entry)] = matches.as_slice() else {
        return Err("missing or ambiguous terminal checkout generation".into());
    };
    let index = *index;
    let terminal = entry.terminal.as_ref().ok_or("missing cleanup terminal")?;
    let handoff = entry
        .terminal_handoff()?
        .ok_or("terminal facts were not established")?;
    if manager.current_entry(path).is_some_and(|i| i != index)
        || entry.cache_only
        || terminal.head != head
        || terminal.artifacts_only
        || !entry.uses.is_empty()
        || entry.report_handoff_pending()
    {
        return Err(
            "explicit cleanup target has a conflicting generation, consumers or pending work"
                .into(),
        );
    }
    let lease = manager
        .lease(entry, true)?
        .ok_or("enrolled checkout is in use")?;
    let _read = crate::retention::read_guard(root, &receipt.path)?;
    let original_bytes = crate::recovery::state_bytes(root, &receipt.path)?;
    if sha256(&original_bytes) != receipt.sha256 {
        return Err("explicit cleanup receipt changed".into());
    }
    let original = json(&original_bytes)?;
    let original_token = original["lock_reason"]
        .as_str()
        .ok_or("missing explicit cleanup token")?;
    if original["schema"] != "chrono-worktree-report/v1"
        || original["operation"] != "cleanup"
        || original["status"] != "cleaned"
        || original["worktree_removal"] != "verified-absent"
        || original["worktree_removed"] != true
        || !original["automatic_cleanup"].is_null()
        || original["source_root"] != value!(root)
        || original["config_path"] != config_path
        || original["config_sha256"] != sha256(config)
        || original["destination"] != value!(path)
        || original["branch_ref"] != entry.current_branch()
        || original["head"] != head
        || original["retained_ref"] != manager.inputs.policy.retained_ref
        || original["report_path"] != receipt.path
        || !original_token.starts_with("cleanup-")
        || receipt.path != format!("{}{}.json", r.config.report_directory, original_token)
    {
        return Err(
            "original does not establish explicit removal of this terminal checkout".into(),
        );
    }
    maintenance::explicit_plan(root, &original)?;
    let source = original["source_commit"]
        .as_str()
        .ok_or("missing original source commit")?;
    facts::full_oid(source)?;
    let host_config = r.config.host_config.clone();
    let (_, digest) = start::registrations(r, root, source, &host_config)?;
    if original["registry_digest"] != digest || r.blob(root, source, config_path)? != config {
        return Err("original cleanup policy differs from its fixed source".into());
    }
    let intent_path = format!("{}.intent.json", receipt.path);
    let _intent_read = crate::retention::read_guard(root, &intent_path)?;
    let intent_bytes = crate::recovery::state_bytes(root, &intent_path)?;
    let intent_sha = sha256(&intent_bytes);
    let intent = json(&intent_bytes)?;
    if original["recovery_intent"] != value!({"path":intent_path,"sha256":intent_sha})
        || intent["schema"] != "chrono-worktree-recovery-intent/v1"
        || [
            "operation",
            "source_root",
            "source_commit",
            "config_path",
            "config_sha256",
            "registry_digest",
            "report_path",
            "lock_reason",
            "destination",
            "branch_ref",
            "base",
        ]
        .iter()
        .any(|k| intent[*k] != original[*k])
    {
        return Err("explicit removal does not bind its original intent".into());
    }
    if let Some(inventory) = crate::retention::Inventory::adopted(root)? {
        if !inventory.published_original(
            &receipt.path,
            &receipt.sha256,
            original_bytes.len() as u64,
        )? || !inventory.published_original(
            &intent_path,
            &intent_sha,
            intent_bytes.len() as u64,
        )? {
            return Err("original explicit cleanup or intent publication is incomplete".into());
        }
    }
    use crate::verified_lifecycle::{ExplicitRemovalBinding, explicit_removal_binding};
    let binding = explicit_removal_binding(
        original["explicit_cleanup"] == true,
        original
            .get("terminal_handoff")
            .map(|facts| facts == &handoff),
    );
    if binding == ExplicitRemovalBinding::Reject {
        return Err("explicit cleanup belongs to another terminal handoff".into());
    }
    for attempt in &entry.cache_attempts {
        let owner = entry.ownership.as_ref().ok_or("missing cache owner")?;
        if !crate::verified_lifecycle::historical_cache_attempt(
            binding == ExplicitRemovalBinding::Historical,
            owner.cache_pending,
            attempt.completed_at.is_some(),
            attempt.generation,
            owner.generation,
        ) {
            return Err("cache work conflicts with the explicit cleanup receipt".into());
        }
        manager.verify_cache_history(entry, owner, attempt)?;
    }
    if binding == ExplicitRemovalBinding::Historical {
        // Older producers observed the Git attachment and the successful removal.
        // Keep that evidence distinct from a pre-removal physical inode binding.
        let terminal_original = json(&manager.receipt(&terminal.receipt)?)?;
        if terminal_original["attachment"] != value!(entry.attachment)
            || terminal_original["path"] != value!(path)
            || terminal_original["head"] != head
            || terminal_original["branch"] != entry.current_branch()
            || terminal_original["retained_ref"] != manager.inputs.policy.retained_ref
            || terminal_original["retained_commit"] != terminal.retained_commit
        {
            return Err("original terminal receipt differs from the enrolled attachment".into());
        }
        let terminal_path = no_symlink_parents(root, &terminal.receipt.path)?;
        let intent_file = no_symlink_parents(root, &intent_path)?;
        if fs::metadata(terminal_path)
            .and_then(|m| m.modified())
            .map_err(|e| e.to_string())?
            >= fs::metadata(intent_file)
                .and_then(|m| m.created())
                .map_err(|e| e.to_string())?
        {
            return Err(
                "explicit cleanup intent does not follow the original terminal handoff".into(),
            );
        }
        verify_explicit_git_removal(&original, root, entry, &manager.ledger.common, head)?;
    }
    let retained = original["retained_commit"]
        .as_str()
        .ok_or("missing explicit retained commit")?;
    facts::full_oid(retained)?;
    maintenance::retained_commit_reachable(r, root, &terminal.retained_commit, retained)?;
    maintenance::saved_commit_with_reference(
        r,
        root,
        head,
        &manager.inputs.policy.retained_ref,
        retained,
        &manager.inputs.policy.retention,
        true,
    )?;
    manager.check_absent_enrollment(entry, &r.inventory(root)?)?;
    manager.stable(r)?;
    lease.stable()?;
    let pending = &entry.enrollment["pending_explicit_cleanup"];
    if !pending.is_null()
        && pending
            != &value!({"path":receipt.path,"token":original_token,"terminal":expected_terminal})
    {
        return Err("another explicit attempt owns this enrollment".into());
    }
    let original_reference = value!({"path":receipt.path,"sha256":receipt.sha256});
    report["terminal_handoff"] = handoff;
    report["explicit_cleanup_receipt"] = original_reference.clone();
    if binding == ExplicitRemovalBinding::Historical {
        let observation = value!({"terminal":expected_terminal, "cleanup":original_reference,
            "intent":original["recovery_intent"], "terminal_receipt":terminal.receipt});
        if entry.status != "terminal" || !entry.attempts.is_empty() || !pending.is_null() {
            return Err(
                "an existing attempt or ownership transition conflicts with the historical cleanup"
                    .into(),
            );
        }
        report["attachment_evidence"] = value!("terminal-and-git-originals-current-absence");
        report["history"] = value!("retained");
        let previous = &entry.enrollment["observed_explicit_removal"];
        if !previous.is_null() {
            return if previous == &observation {
                Ok(())
            } else {
                Err("conflicting historical removal observation".into())
            };
        }
        let entry = &mut manager.ledger.entries[index];
        entry.enrollment["observed_explicit_removal"] = observation;
        entry.cleanup = Some(CleanupProgress {
            stage: crate::verified_lifecycle::CleanupStage::Retained,
            detail: "original Git removal and current absence verified; physical generation history retained".into(),
            report_path: None,
        });
        return manager.save();
    }
    report["attachment_evidence"] = value!("enrolled-before-removal");
    let existing = match entry.attempts.as_slice() {
        [] if entry.status == "terminal" && !pending.is_null() => false,
        [a] if a.path == receipt.path
            && a.token == original_token
            && a.receipt
                .as_ref()
                .is_some_and(|s| s.path == receipt.path && s.sha256 == receipt.sha256) =>
        {
            true
        }
        _ => return Err("conflicting disposal attempt or enrollment status".into()),
    };
    if entry.status == "disposed" {
        return Ok(());
    }
    let entry = &mut manager.ledger.entries[index];
    let recovered = Receipt {
        path: receipt.path.clone(),
        sha256: receipt.sha256.clone(),
    };
    if existing {
        entry.attempts[0].receipt = Some(recovered);
    } else {
        entry.attempts.push(Attempt {
            path: receipt.path.clone(),
            token: original_token.into(),
            receipt: Some(recovered),
        });
    }
    entry
        .enrollment
        .as_object_mut()
        .ok_or("invalid enrollment")?
        .remove("pending_explicit_cleanup");
    mark_explicit_disposed(entry, &receipt.path)?;
    manager.save()
}

#[cfg(not(verus_keep_ghost))]
fn verify_explicit_git_removal(
    original: &Value,
    root: &Path,
    entry: &Entry,
    common: &Path,
    head: &str,
) -> Result<(), String> {
    let branch = maintenance::checkout_reference(entry.current_branch());
    let output = format!(
        "{}\n{}\n{}\n{}\n{}\n",
        entry.path.display(),
        common.display(),
        entry.attachment.metadata.display(),
        head,
        branch
    );
    let observed = value!([
        "--no-replace-objects",
        "rev-parse",
        "--show-toplevel",
        "--git-common-dir",
        "--absolute-git-dir",
        "HEAD",
        "--symbolic-full-name",
        "HEAD"
    ]);
    let remove = value!([
        "--no-replace-objects",
        "worktree",
        "remove",
        "--force",
        "--",
        entry.path
    ]);
    let mut observed_attachment = false;
    for action in original["processes"]
        .as_array()
        .ok_or("missing original Git observations")?
    {
        let p = &action["process"];
        if p["exit_code"] != 0
            || !p["failure"].is_null()
            || p["owned_work_joined"] != true
            || p["executable"] != original["tool"]["path"]
            || p["sha256"] != original["tool"]["sha256"]
        {
            continue;
        }
        let mut expected_argv = vec![original["tool"]["path"].clone()];
        expected_argv.extend(
            action["argv"]
                .as_array()
                .ok_or("missing Git command arguments")?
                .iter()
                .cloned(),
        );
        if p["argv"] != Value::Array(expected_argv) {
            continue;
        }
        if action["root"] == value!(entry.path)
            && p["cwd"] == value!(entry.path)
            && action["argv"] == observed
            && p["stdout_complete"] == true
            && p["stdout_sha256"] == sha256(output.as_bytes())
            && p["stdout_length"] == output.len()
        {
            observed_attachment = true;
        }
        if observed_attachment
            && action["root"] == value!(root)
            && p["cwd"] == value!(root)
            && action["argv"] == remove
        {
            return Ok(());
        }
    }
    Err("original Git process evidence does not establish removal of this attachment".into())
}

/// Preserve the original producer report at the surviving anchor before admitting use/finish.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f9f6ca98fcc033e7404bf335d87420e86cc53c389d496a74053f7763ade46253 Supply native manager, enrollment and report fields to with_pending, seal_enrollment and sealed_birth and persist the resulting receipt.
pub(crate) fn seal_birth(
    r: &mut Runner,
    root: &Path,
    config_path: &str,
    bytes: &[u8],
    report: &Value,
) -> Result<(), String> {
    let token = report["lock_reason"].as_str().ok_or("birth token")?;
    let target = Path::new(report["destination"].as_str().ok_or("birth destination")?);
    use crate::verified_lifecycle as policy;
    policy::with_pending(
        Manager::open(r, root, config_path, bytes, token, target, false, true)?,
        (),
        |mut manager| {
            let i = manager
                .current_entry(target)
                .ok_or("birth enrollment missing")?;
            let entry = &manager.ledger.entries[i];
            policy::seal_enrollment(
                &entry.status,
                entry.enrollment["kind"].as_str(),
                entry.enrollment["receipt"]["report_path"] == report["report_path"],
            )?;
            let fact = policy::sealed_birth(
                report["status"].as_str(),
                report["destination"] == value!(target),
                report["branch_ref"].as_str(),
                &entry.branch,
            )?;
            let receipt = manager.immutable(&format!("birth-{token}.json"), report)?;
            manager.ledger.entries[i].enrollment["sealed_receipt"] = value!(receipt);
            manager.ledger.entries[i].adopted_birth = fact;
            manager.save()
        },
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn dispatch(args: &[String]) -> Result<Value, String> {
    let operation = args.first().ok_or("missing lifecycle command")?;
    let mut values = BTreeMap::new();
    let mut flags = BTreeSet::new();
    let mut n = 1;
    while n < args.len() {
        let key = &args[n];
        if operation == "check" && key == "--collect" {
            if !flags.insert("--collect") {
                return Err("repeated check selection".into());
            }
            n += 1;
            continue;
        }
        if [
            "--dispose-evidence",
            "--artifacts-only",
            "--adopt-cleanup-policy",
        ]
        .contains(&key.as_str())
        {
            let valid = if key == "--adopt-cleanup-policy" {
                operation == "migrate"
            } else {
                operation == "finish"
            };
            if !valid || !flags.insert(key.as_str()) {
                return Err("invalid or repeated terminal flag".into());
            }
            n += 1;
            continue;
        }
        if ![
            "--host-root",
            "--config",
            "--path",
            "--operation",
            "--retained-commit",
            "--unit",
            "--bootstrap-config",
            "--adopt-cache",
            "--adopt-fixtures",
            "--partition-producer",
            "--stage-result",
            "--stage-sha256",
            "--report-consumer",
            "--scope",
            "--scope-sha256",
        ]
        .contains(&key.as_str())
            || n + 1 >= args.len()
            || args[n + 1].is_empty()
            || values.insert(key.as_str(), args[n + 1].as_str()).is_some()
        {
            return Err("unknown, repeated or missing lifecycle argument".into());
        }
        n += 2;
    }
    if (values.contains_key("--scope-sha256") && !values.contains_key("--scope"))
        || (values.contains_key("--scope") && operation != "maintain")
        || (values.contains_key("--bootstrap-config")
            && !matches!(operation.as_str(), "bootstrap" | "deploy-owner"))
        || (operation == "bootstrap" && !values.contains_key("--bootstrap-config"))
        || (values.contains_key("--path") && operation == "bootstrap")
        || (values.contains_key("--unit") && operation != "check")
        || (values.contains_key("--unit") && flags.contains("--collect"))
        || (values.contains_key("--path") && operation == "check")
        || (values.contains_key("--operation") && operation != "use")
        || (operation == "use" && !values.contains_key("--operation"))
        || (values.contains_key("--retained-commit") && operation != "finish")
        || (operation == "maintain" && values.contains_key("--path"))
        || (operation == "migrate" && !values.contains_key("--path"))
        || (values.contains_key("--adopt-cache") && operation != "migrate")
        || (values.contains_key("--adopt-fixtures") && operation != "migrate")
        || (values.contains_key("--partition-producer") && operation != "migrate")
        || (values.contains_key("--stage-result") && operation != "deploy-owner")
        || (values.contains_key("--stage-sha256") && operation != "deploy-owner")
        || (operation == "deploy-owner"
            && (!values.contains_key("--bootstrap-config")
                || !values.contains_key("--stage-result")
                || !values.contains_key("--stage-sha256")
                || values.contains_key("--path")))
    {
        return Err("invalid lifecycle command arguments".into());
    }
    let invoking = fs::canonicalize(values.get("--host-root").copied().unwrap_or("."))
        .map_err(|e| e.to_string())?;
    if values
        .get("--report-consumer")
        .is_some_and(|name| name.trim().is_empty() || name.len() > 247)
    {
        return Err("invalid bounded report consumer identity".into());
    }
    let config_path = values
        .get("--config")
        .copied()
        .unwrap_or(".chrono-harness/worktree.json");
    let (config, bytes) = crate::configuration(&invoking, config_path)?;
    if config.automatic_cleanup.is_none() {
        return Err("automatic cleanup is not opted in".into());
    }
    let target = values
        .get("--path")
        .map(|p| invoking.join(p))
        .unwrap_or_else(|| invoking.clone());
    let target =
        if operation == "maintain" || (operation == "status" && !values.contains_key("--path")) {
            None
        } else {
            Some(absolute(&target, operation == "status")?)
        };
    let success = match operation.as_str() {
        "finish" => "finished",
        "maintain" => "maintained",
        "status" => "observed",
        "import" => "imported",
        "migrate" => "migrated",
        "deploy-owner" => "owner-deployed",
        "use" | "check" | "bootstrap" => "used",
        _ => return Err("unknown lifecycle operation".into()),
    };
    if operation == "maintain" {
        if let Some(path) = values.get("--scope") {
            return scope::dispatch(
                &invoking,
                config_path,
                Path::new(path),
                values.get("--scope-sha256").copied(),
                values.get("--report-consumer").copied(),
            );
        }
        return service::maintain(
            &invoking,
            config_path,
            "explicit",
            values.get("--report-consumer").copied(),
        );
    }
    let mut _use_guard = None;
    let result = start::with_report_for_consumer(
        &invoking,
        config_path,
        config,
        &bytes,
        operation,
        success,
        values.get("--report-consumer").copied(),
        |r, report| {
            report["invoking_root"] = value!(invoking);
            let inputs = PolicyInputs::load(r, &invoking, config_path, &bytes)?
                .ok_or("automatic cleanup is not opted in")?;
            Ok((inputs.policy.coordinator_root.clone(), inputs))
        },
        |r, token, report, inputs| {
            if operation == "status" {
                inputs.report_source(report);
                return observe_status(
                    r,
                    &inputs,
                    target.as_deref().unwrap_or(&invoking),
                    report,
                    target.is_none(),
                );
            }
            let handoff = crate::verified_lifecycle::ordinary_admission(operation.as_str());
            let mut manager = Manager::from_inputs(
                r,
                inputs,
                token,
                target.as_deref().unwrap_or(&invoking),
                crate::verified_lifecycle::enrollment_access(operation),
                true,
                !handoff,
                false,
            )?;
            manager.restore_absent_policy(r)?;
            if operation == "migrate" {
                if !flags.contains("--adopt-cleanup-policy") {
                    manager.adopt_target_policy(r)?;
                }
            } else if !matches!(operation.as_str(), "maintain" | "import") {
                manager.adopt_live_policy(r)?;
            }
            let mut manager = if handoff {
                // Settle sealed predecessors before adding another consumer,
                // including at the previous role's membership limit. Recovery
                // failure preserves the durable ledger and its original error;
                // independent work still proceeds if its protection succeeds.
                let (manager, result) = admission_handoff(
                    manager,
                    |mut manager| {
                        let result = manager.reconcile_published_results();
                        (manager, result)
                    },
                    |mut manager, error| {
                        report["result_handoff_error"] = value!(error);
                        let result = (|| {
                            let path =
                                no_symlink_parents(&manager.record_directory, "ledger.json")?;
                            manager.ledger = decode(&fs::read(path).map_err(|e| e.to_string())?)?;
                            Ok(())
                        })();
                        (manager, result)
                    },
                    |manager| {
                        let result = manager.protect_originals();
                        (manager, result)
                    },
                );
                result?;
                manager
            } else {
                manager
            };
            manager.inputs.report_source(report);
            report["drain"] = value!([]);
            report["cleanup_failures"] = value!([]);
            report["producer_drains"] = value!([]);
            report["output_retention"] = Value::Null;
            match operation.as_str() {
                "deploy-owner" => manager.deploy_owner(
                    r,
                    &invoking,
                    values["--bootstrap-config"],
                    values["--stage-result"],
                    values["--stage-sha256"],
                    report,
                ),
                "import" => {
                    manager.enroll(
                    r,
                    target.as_ref().unwrap(),
                    if manager.inputs.policy.main_cache_only
                        && target.as_ref().unwrap() == &manager.inputs.policy.coordinator_root
                    {
                        "main-cache"
                    } else {
                        "import"
                    },
                    value!({"report_path":report["report_path"],"historical_birth":"not-claimed",
                        "custodian_agent":crate::AgentIdentity::from_report(report)?}),
                    )?;
                    manager.observe_attention(r, report, false)
                }
                "migrate" => {
                    let target = target.as_ref().unwrap();
                    manager.migrate(r, target, flags.contains("--adopt-cleanup-policy"), report)?;
                    if let Some(producer) = values.get("--partition-producer") {
                        manager.partition_producer(r, target, producer, report)?;
                    }
                    if let Some(plan) = values.get("--adopt-cache") {
                        manager.adopt_main_cache(r, target, plan, report)?;
                    }
                    if let Some(plan) = values.get("--adopt-fixtures") {
                        manager.adopt_fixture_bodies(r, target, plan, report)?;
                    }
                    manager.observe_attention(r, report, false)
                }
                "finish" => {
                    manager.finish(
                        r,
                        target.as_ref().unwrap(),
                        flags.contains("--dispose-evidence"),
                        flags.contains("--artifacts-only"),
                        values.get("--retained-commit").copied(),
                        token,
                        report,
                    )?;
                    manager.observe_attention(r, report, false)?;
                    report["maintenance_request"] = service::handoff(&manager.inputs, "finish");
                    Ok(())
                }
                "use" | "check" | "bootstrap" => {
                    let target = target.as_ref().unwrap();
                    if manager.current_entry(target).is_none()
                        && target == &manager.inputs.policy.coordinator_root
                        && manager.inputs.policy.main_cache_only
                    {
                        manager.enroll(
                            r,
                            target,
                            "main-cache",
                            value!({"report_path":report["report_path"]}),
                        )?;
                    }
                    let use_operation = match operation.as_str() {
                        "check" => "validate.delta",
                        "bootstrap" => "bootstrap.build",
                        _ => values["--operation"],
                    };
                    let _scope = operation_scopes::enter(
                        &manager.directory,
                        &manager.inputs.anchor_policy.operation_scopes,
                        || r.checkout_identity(target),
                        use_operation,
                        token,
                    )?;
                    let selection = if flags.contains("--collect") {
                        vec!["--collect".to_owned()]
                    } else if let Some(unit) = values.get("--unit") {
                        vec!["--unit".to_owned(), (*unit).to_owned()]
                    } else {
                        vec![]
                    };
                    let i = match manager.current_entry(target) {
                        Some(i) => i,
                        None if matches!(operation.as_str(), "check" | "bootstrap")
                            && target == &manager.inputs.policy.coordinator_root =>
                        {
                            let command = if operation == "bootstrap" {
                                bootstrap_command(
                                    r,
                                    target,
                                    &manager.inputs.registrations,
                                    values["--bootstrap-config"],
                                )?
                            } else {
                                canonical_command(
                                    target,
                                    &manager.inputs.registrations,
                                    &selection,
                                )?
                            };
                            drop(manager);
                            let process = ManagedProcessOriginals::begin(report)?
                                .run(target, command, report)?;
                            // This main checkout has no cache enrollment, but
                            // its caller still consumes the agent's pending work.
                            let observer = Manager::open(
                                r,
                                &invoking,
                                config_path,
                                &bytes,
                                token,
                                target,
                                false,
                                true,
                            )?
                            .ok_or("cleanup policy disappeared during main check")?;
                            observer.observe_attention(r, report, false)?;
                            if !matches!(
                                process_outcome(process.failure.as_ref(), process.exit_code),
                                ProcessOutcome::Succeeded
                            ) {
                                report["managed_command_failed"] = value!(true);
                                return Err(format!(
                                    "check failed with exit {}",
                                    process.exit_code
                                ));
                            }
                            return Ok(());
                        }
                        None => return Err("managed use requires an enrolled worktree".into()),
                    };
                    let e = manager.ledger.entries[i].clone();
                    if !may_start_managed_use(&e.status) {
                        return Err("terminal worktree refuses new managed use".into());
                    }
                    if e.enrollment["kind"] == "birth"
                        && e.enrollment["sealed_receipt"].is_null()
                        && e.enrollment["recovered_receipt"].is_null()
                    {
                        let lease = manager
                            .lease(&e, true)?
                            .ok_or("birth still has live registered consumers; preserve it")?;
                        manager.reconcile_birth(r, i, &lease)?;
                    }
                    let e = manager.ledger.entries[i].clone();
                    manager.birth_ready(&e)?;
                    let head = r.oid(target, "HEAD")?;
                    manager.check_entry(r, &e, &head, None)?;
                    let host_config =
                        decode::<crate::Config>(&manager.inputs.config_bytes)?.host_config;
                    let target_snapshot = if head == manager.inputs.source_head
                        && host_config == manager.inputs.registrations.entry_path()
                    {
                        None
                    } else {
                        Some(start::registrations(r, target, &head, &host_config)?)
                    };
                    let target_regs = target_snapshot.as_ref().map_or(
                        manager.inputs.registrations.as_ref(),
                        |(registrations, _)| registrations,
                    );
                    let mut command = if operation == "check" {
                        canonical_command(target, target_regs, &selection)?
                    } else if operation == "bootstrap" {
                        bootstrap_command(r, target, target_regs, values["--bootstrap-config"])?
                    } else {
                        registered_command(target, target_regs, values["--operation"])?
                    };
                    let artifact_producer = manager
                        .inputs
                        .policy
                        .retained_producers
                        .iter()
                        .find(|producer| {
                            producer.operations.iter().any(|name| name == use_operation)
                        })
                        .map(|producer| producer.id.clone());
                    let originals = ManagedProcessOriginals::begin(report)?;
                    if e.ownership.is_some() {
                        _use_guard = Some(
                            manager
                                .lease(&e, false)?
                                .ok_or("enrollment lease is busy")?,
                        );
                        let published_attempt = manager.ledger.entries[i]
                            .cache_attempts
                            .iter()
                            .any(|a| a.generation == e.ownership.as_ref().unwrap().generation);
                        let owner = manager.ledger.entries[i].ownership.as_mut().unwrap();
                        if !owner.cache_pending || published_attempt {
                            owner.generation = cache_adoption::custody_generation(owner.generation)
                                .ok_or("cache generation overflow")?;
                        }
                        owner.cache_pending = true;
                        let owner = owner.clone();
                        let intent = manager.immutable(&format!("use-intent-{token}.json"), &value!({"schema":"chrono-worktree-managed-use-intent/v2","path":target,"attachment":e.attachment,"lease_path":owner.path,"lease_id":owner.id,"operation":use_operation,"report_path":report["report_path"],"managed_process_original":report["managed_process_original"]}))?;
                        report["managed_use_intent"] = value!(intent);
                    }
                    manager.ledger.entries[i].enrollment["idle_observation"] = Value::Null;
                    manager.ledger.entries[i].uses.push(token.into());
                    manager.save()?;
                    let coordinator = manager.inputs.policy.coordinator_root.clone();
                    let activation =
                        crate::maintenance_signal::RequestContext::new(target, &coordinator)?;
                    command.env.insert(
                        crate::maintenance_signal::CONTEXT_ENV.into(),
                        serde_json::to_string(&activation).map_err(|error| error.to_string())?,
                    );
                    manager.observe_attention(r, report, false)?;
                    let inputs = manager.into_inputs();
                    let mut artifact = artifact_producer
                        .as_deref()
                        .map(|producer| {
                            TemporaryHost::registered_allocate(
                                &coordinator,
                                config_path,
                                producer,
                                "run-",
                            )
                        })
                        .transpose()?;
                    if let Some(artifact) = &artifact {
                        let directory = artifact
                            .path()
                            .to_str()
                            .ok_or("artifact directory UTF8")?
                            .to_owned();
                        command
                            .env
                            .insert("CHRONO_ARTIFACT_DIRECTORY".into(), directory.clone());
                        command.env.insert("TMPDIR".into(), directory);
                        report["artifact_directory"] =
                            value!({"producer":artifact_producer,"path":artifact.path()});
                    }
                    let process = originals.run(target, command, report)?;
                    let command_failed = !matches!(
                        process_outcome(process.failure.as_ref(), process.exit_code),
                        ProcessOutcome::Succeeded
                    );
                    let artifact_error = if let Some(artifact) = &mut artifact {
                        match artifact.finish(command_failed) {
                            Ok(handoff) => {
                                report["artifact_directory"]["handoff"] = value!({"status":handoff["status"],"report_path":handoff["report_path"],"error":handoff["error"]});
                                (handoff["status"] != "finished").then(|| {
                                    format!(
                                        "artifact directory handoff failed: {}",
                                        handoff["error"]
                                    )
                                })
                            }
                            Err(error) => {
                                report["artifact_directory"]["error"] = value!(error);
                                Some(error)
                            }
                        }
                    } else {
                        None
                    };
                    inputs.anchor_stable(r)?;
                    let mut manager = Manager::from_inputs(
                        r,
                        inputs,
                        token,
                        target,
                        EnrollmentAccess::Shared,
                        true,
                        true,
                        false,
                    )?;
                    manager.restore_absent_policy(r)?;
                    let receipt=manager.immutable(&format!("use-{token}.json"),&value!({"schema":"chrono-worktree-managed-use-result/v1","path":target,"operation":use_operation,"report_path":report["report_path"],"process":report["managed_process"],"managed_process_original":report["managed_process_original"]}))?;
                    report["managed_use_receipt"] = value!(receipt);
                    crate::recovery::bind_report_inputs(&coordinator, report)?;
                    let i = manager
                        .current_entry(target)
                        .ok_or("managed enrollment disappeared")?;
                    let current = &manager.ledger.entries[i];
                    if !binds_completed_use(
                        current.attachment == e.attachment,
                        current.enrollment["receipt"] == e.enrollment["receipt"],
                        current.uses.iter().any(|s| s == token),
                    ) {
                        return Err("managed use identity disappeared".into());
                    }
                    manager.ledger.entries[i]
                        .enrollment
                        .as_object_mut()
                        .ok_or("enrollment object")?
                        .entry("completed_uses")
                        .or_insert(value!([]))
                        .as_array_mut()
                        .ok_or("completed use history")?
                        .push(value!(receipt));
                    manager.ledger.entries[i].uses.retain(|s| s != token);
                    manager.save()?;
                    report["maintenance_request"] =
                        service::handoff(&manager.inputs, "use-completed");
                    match managed_use_outcome(command_failed, artifact_error) {
                        ManagedUseOutcome::Succeeded => Ok(()),
                        ManagedUseOutcome::CommandFailed => {
                            report["managed_command_failed"] = value!(true);
                            Err(format!(
                                "registered managed command failed with exit {}: {:?}",
                                process.exit_code, process.failure
                            ))
                        }
                        ManagedUseOutcome::HandoffFailed(error) => Err(error),
                    }
                }
                _ => unreachable!(),
            }
        },
    );
    drop(_use_guard.take());
    // Release lifecycle leases before any network work. A failed refresh cannot
    // undo a completed handoff. The sync operation publishes its own receipt.
    let mut result = result;
    if let Some(report) = result.as_mut().ok().filter(|report| {
        operation == "finish"
            && !flags.contains("--artifacts-only")
            && report["status"] == "finished"
    }) {
        let root = report["lifecycle_coordinator_root"]
            .as_str()
            .unwrap_or_default();
        report["default_branch_sync"] =
            match crate::default_branch::run(&["--host-root".into(), root.into()]) {
                Ok(sync) if sync["default_branch_sync"].is_object() => {
                    sync["default_branch_sync"].clone()
                }
                Ok(sync) => value!({"status":"error","reason":sync["error"]}),
                Err(error) => value!({"status":"error","reason":error}),
            };
    }
    if let Ok(report) = &result {
        if matches!(
            operation.as_str(),
            "finish" | "use" | "check" | "bootstrap" | "import" | "migrate"
        ) {
            // The original result and its necessary sealing have returned before activation.
            let root = report["lifecycle_coordinator_root"].as_str().unwrap_or("");
            if !root.is_empty() {
                crate::maintenance_signal::announce_adopted(Path::new(root), "published-handoff");
            }
        }
    }
    result
}

/// Warnings are a projection of the already-persisted report, never new state.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn attention_reminder(report: &Value) -> String {
    let mut text = String::new();
    let status = &report["worktree_status"];
    let known = status["agent"]["status"] == "known";
    if let Some(rows) = status["worktrees"].as_array() {
        let mut total = 0;
        for row in rows {
            let required = if known {
                row["agent_attention_required"] == true
            } else {
                row["attention_required"] == true
            };
            if required {
                total += 1;
                if total <= 64 {
                    let detail: String = row["cleanup_progress"]["detail"]
                        .as_str()
                        .unwrap_or("")
                        .chars()
                        .take(512)
                        .collect();
                    text.push_str(&format!(
                        "W_WORKTREE_ATTENTION: creator={} path={} branch={} work_state={} cleanup_state={} detail={} next_action={}; inspect chrono-worktree status and maintain unfinished work.\n",
                        row["creator_agent"], row["path"], row["branch"], row["work_state"],
                        row["cleanup_state"], value!(detail), row["next_action"]
                    ));
                }
            }
        }
        if total > 64 {
            text.push_str(&format!("W_WORKTREE_ATTENTION: {total} pending objects; showing 64; inspect chrono-worktree status for all rows.\n"));
        }
        if status["agent_observation_complete"] != true {
            text.push_str(&format!("W_WORKTREE_AGENT_SCOPE: agent={} unknown_creator_records={} unreadable_records={} namespace_error={}; observation is incomplete; unknown ownership is preserved.\n",
                status["agent"], status["unknown_creator_records"], status["unreadable_records"], status["namespace_error"]));
        }
    }
    text
}

#[cfg(not(verus_keep_ghost))]
fn registered_command(
    root: &Path,
    registrations: &Registrations,
    operation: &str,
) -> Result<CommandSpec, String> {
    let mut selected = vec![];
    for category in ["projects", "scripts"] {
        for item in registrations.projects()[category]
            .as_array()
            .ok_or("missing consuming command registrations")?
        {
            for action in item["actions"]
                .as_object()
                .ok_or("missing registered actions")?
                .values()
            {
                if action["operation"] == operation {
                    selected.push(action);
                }
            }
        }
    }
    if selected.len() != 1 {
        return Err("managed use requires one exact registered project/script operation".into());
    }
    action_command(root, registrations.config(), selected[0])
}
#[cfg(not(verus_keep_ghost))]
fn action_command(root: &Path, config: &Value, a: &Value) -> Result<CommandSpec, String> {
    let tool = config["tools"]
        .as_array()
        .ok_or("missing registered tools")?
        .iter()
        .find(|t| t["id"] == a["tool"])
        .ok_or("consuming tool is not registered")?;
    program_command(
        root,
        config,
        tool["program"].as_str().ok_or("registered program")?,
        serde_json::from_value(a["argv"].clone()).map_err(|e| e.to_string())?,
    )
}
#[cfg(not(verus_keep_ghost))]
fn program_command(
    root: &Path,
    config: &Value,
    program: &str,
    argv: Vec<String>,
) -> Result<CommandSpec, String> {
    let mut environment = BTreeMap::new();
    for key in config["environment"]["inherit"]
        .as_array()
        .ok_or("missing command environment")?
    {
        let key = key.as_str().ok_or("environment name")?;
        match std::env::var(key) {
            Ok(v) => {
                environment.insert(key.into(), v);
            }
            Err(std::env::VarError::NotPresent) => (),
            Err(e) => return Err(e.to_string()),
        }
    }
    for (k, v) in config["environment"]["values"]
        .as_object()
        .ok_or("missing command environment values")?
    {
        environment.insert(k.clone(), v.as_str().ok_or("environment value")?.into());
    }
    let program = crate::process::resolve_program(
        root,
        program,
        environment.get("PATH").map(String::as_str),
    )?;
    let command = CommandSpec {
        program: program.to_str().ok_or("command path UTF-8")?.into(),
        args: argv,
        env: environment,
        timeout_seconds: config["protocol"]["timeout_seconds"]
            .as_u64()
            .ok_or("registered command timeout")?,
        output_limit_bytes: config["protocol"]["stdout_limit_bytes"]
            .as_u64()
            .ok_or("registered output limit")? as usize,
    };
    crate::process::validate_command(&command)?;
    Ok(command)
}

#[cfg(not(verus_keep_ghost))]
fn bootstrap_policy(
    r: &mut Runner,
    root: &Path,
    registrations: &Registrations,
    path: &str,
) -> Result<Value, String> {
    relative_path(path)?;
    if !path.starts_with(".chrono-harness/ci/") {
        return Err("bootstrap configuration must be a registered CI policy".into());
    }
    let head = r.oid(root, "HEAD")?;
    let bytes = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
    if r.blob(root, &head, path)? != bytes {
        return Err("bootstrap configuration differs from commit".into());
    }
    let policy = json(&bytes)?;
    if policy["schema"] != "chrono-bootstrap/v1" || policy["participation"].is_null() {
        return Err("bootstrap has not adopted participation".into());
    }
    let script = policy["entrypoint"]["script"]
        .as_str()
        .ok_or("bootstrap entrypoint script")?;
    relative_path(script)?;
    start::registered_policy(registrations, path, &r.config.report_directory)?;
    start::registered_policy(registrations, script, &r.config.report_directory)?;
    let source = fs::read(no_symlink_parents(root, script)?).map_err(|e| e.to_string())?;
    if r.blob(root, &head, script)? != source {
        return Err("bootstrap entrypoint differs from commit".into());
    }
    Ok(policy)
}

#[cfg(not(verus_keep_ghost))]
fn bootstrap_command(
    r: &mut Runner,
    root: &Path,
    registrations: &Registrations,
    path: &str,
) -> Result<CommandSpec, String> {
    let policy = bootstrap_policy(r, root, registrations, path)?;
    let script = policy["entrypoint"]["script"]
        .as_str()
        .ok_or("bootstrap entrypoint script")?;
    let action = value!({"tool":policy["entrypoint"]["tool"],"argv":[script,root,path]});
    let mut command = action_command(root, registrations.config(), &action)?;
    command.env.insert(
        "CHRONO_WORKTREE_BOOTSTRAP".into(),
        root.to_str().ok_or("bootstrap root UTF-8")?.into(),
    );
    Ok(command)
}

#[cfg(not(verus_keep_ghost))]
fn canonical_command(
    root: &Path,
    registrations: &Registrations,
    selection: &[String],
) -> Result<CommandSpec, String> {
    let config = registrations.config();
    let mut argv = vec!["check".to_owned()];
    argv.extend_from_slice(selection);
    let mut command = program_command(
        root,
        config,
        config["runner"]["path"]
            .as_str()
            .ok_or("canonical runner path")?,
        argv,
    )?;
    let participation = crate::prepared::participation(root, config, &command)?
        .ok_or("canonical check has not adopted worktree participation")?;
    if participation.operation != "worktree.check" || participation.argv != ["check"] {
        return Err("canonical participation must declare worktree.check with check argv".into());
    }
    command.env.insert(
        "CHRONO_WORKTREE_CHECK".into(),
        root.to_str().ok_or("check root UTF-8")?.into(),
    );
    Ok(command)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod operation_scopes;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod standalone_expiry;
