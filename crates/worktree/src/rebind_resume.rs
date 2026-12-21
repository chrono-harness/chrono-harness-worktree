//! Resume only the explicit old plan and preserved pre-effect identity.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub(crate) fn retained_match<F,M>(mismatch:Option<usize>, fail:M, stable:F)
    -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>, M:FnOnce(usize)->String,
    requires mismatch.is_none() ==> stable.requires(()),
        mismatch.is_some() ==> fail.requires((mismatch->Some_0,)),
    ensures match mismatch {
        Some(i)=>out.is_err() && fail.ensures((i,),out->Err_0),
        None=>stable.ensures((),out),
    },
{
    match mismatch { Some(i)=>Err(fail(i)), None=>stable() }
}

pub(crate) fn unchanged_plan<F>(evidence:Result<(),String>, compare:F)
    -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires evidence.is_ok() ==> compare.requires(()),
    ensures match evidence {
        Err(e)=>out==Err::<(),String>(e),
        Ok(())=>match out {
            Ok(())=>compare.ensures((),Ok(true)),
            Err(e)=>compare.ensures((),Err(e)) ||
                (compare.ensures((),Ok(false)) && e@=="rebind continuation plan changed"@),
        }
    },
{
    evidence?;
    if compare()? { Ok(()) } else { Err("rebind continuation plan changed".to_string()) }
}

pub(crate) fn retained_plan<F>(same:bool, digest:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<bool,String>,
    requires same ==> digest.requires(()),
    ensures match out {
        Ok(())=>same && digest.ensures((),Ok(true)),
        Err(e)=>(same && digest.ensures((),Err(e))) ||
            ((!same || digest.ensures((),Ok(false))) &&
                e@=="original rebind plan differs from retained intent"@),
    },
{
    if same && digest()? { Ok(()) } else {
        Err("original rebind plan differs from retained intent".to_string())
    }
}

/// Preserve the historical outcome independently of this attempt's return code.
pub fn resume_attempt<S,T,R,F>(report:S, original:T, run:R, restore:F)
    -> (out:(S,Result<(),String>))
    where R:FnOnce(S)->(S,Result<(),String>), F:FnOnce(S,T)->S,
    requires run.requires((report,)), forall|s:S| restore.requires((s,original)),
    ensures exists|p:(S,Result<(),String>)| #[trigger] run.ensures((report,),p) &&
        restore.ensures((p.0,original),out.0) && p.1==out.1,
{
    let attempt=run(report);
    (restore(attempt.0,original),attempt.1)
}


/// Report the earliest conflicting retained field, preserving the wire order.
pub fn first_rebind_mismatch(observed: &[bool]) -> (first: Option<usize>)
    ensures match first {
        Some(i) => i < observed.len() && !observed@[i as int]
            && (forall|j: int| 0 <= j < i ==> observed@[j]),
        None => forall|j: int| 0 <= j < observed.len() ==> observed@[j],
    },
{
    let mut i = 0usize;
    while i < observed.len()
        invariant i <= observed.len(), forall|j: int| 0 <= j < i ==> observed@[j],
        decreases observed.len() - i,
    {
        if !observed[i] { return Some(i); }
        i += 1;
    }
    None
}

pub fn rebind_intent_header(schema: &str, op: &str) -> (ok: bool)
    ensures ok == (schema@ == "chrono-worktree-rebind-intent/v1"@ && op@ == "rebind"@),
{
    schema == "chrono-worktree-rebind-intent/v1" && op == "rebind"
}

pub fn rebind_intent_source(root: bool, source: bool, config: bool, config_hash: bool,
    registry: bool, head: bool) -> (ok: bool)
    ensures ok == (root && source && config && config_hash && registry && head),
{ root && source && config && config_hash && registry && head }

pub fn rebind_intent_paths(lock_reason: bool, report: bool, intent: bool,
    destination: bool, metadata: bool, backup: bool, donor: bool, branch: bool) -> (ok: bool)
    ensures ok == (lock_reason && report && intent && destination && metadata && backup && donor && branch),
{ lock_reason && report && intent && destination && metadata && backup && donor && branch }


pub fn rebind_original_plan_matches(schema: &str, operation: &str, head: &str, wanted_head: &str,
    visible: &str, retained_visible: &str) -> (matches: bool)
    ensures matches == (schema@ == "chrono-worktree-maintenance/v1"@ && operation@ == "rebind"@
        && head@ == wanted_head@ && visible@ == retained_visible@),
{
    schema == "chrono-worktree-maintenance/v1" && operation == "rebind"
        && head == wanted_head && visible == retained_visible
}

pub fn rebind_resume_path_distinct(invocation: &str, plan: &str, result: &str, intent: &str)
    -> (distinct: bool)
    ensures distinct == (invocation@ != plan@ && invocation@ != result@ && invocation@ != intent@),
{
    invocation != plan && invocation != result
        && invocation != intent
}

}

#[cfg(not(verus_keep_ghost))]
use crate::document as wire;
#[cfg(not(verus_keep_ghost))]
use crate::document::decode;
#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::{
    maintenance,
    rebind::Binding,
    recovery::{self, Evidence, ExpectedResult},
    start::Runner,
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Intent {
    schema: String,
    operation: String,
    source_root: String,
    source_commit: String,
    config_path: String,
    config_sha256: String,
    registry_digest: String,
    destination: String,
    branch_ref: String,
    head: String,
    index_tree: String,
    metadata_path: String,
    backup_path: String,
    donor_path: String,
    lock_reason: String,
    report_path: String,
    visible_before: String,
    plan_path: String,
    plan_sha256: String,
    expected_inputs_digest: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OriginalPlan {
    schema: String,
    operation: String,
    head: String,
    binding: Binding,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Continuation {
    evidence: Evidence,
    root: PathBuf,
    invocation_path: String,
    invocation_bytes: Vec<u8>,
}
#[cfg(not(verus_keep_ghost))]
impl Continuation {
    // verus-boundary 61a7921a688eb1fec936e95d0af5fe4ec8a6f59036d3b47334cb299ad24a3958 Bind the retained evidence result and current invocation bytes to unchanged_plan.
    pub(crate) fn stable(&self) -> Result<(), String> {
        unchanged_plan(self.evidence.stable(), || {
            Ok(maintenance::unchanged_report(
                &recovery::state_bytes(&self.root, &self.invocation_path)?,
                &self.invocation_bytes,
            ))
        })
    }
    // verus-boundary a3a76e49b1aa54af224db02eba7dfb2e63621a84a04f2bf9a67964521bd82e47 Supply ordered JSON field comparisons to first_rebind_mismatch and dispatch the first conflict or stability probe through retained_match.
    pub(crate) fn matches(&self, report: &Value) -> Result<(), String> {
        let fields = [
            "source_root",
            "source_commit",
            "config_path",
            "config_sha256",
            "registry_digest",
            "destination",
            "branch_ref",
            "head",
            "index_tree",
            "metadata_path",
            "backup_path",
            "donor_path",
        ];
        let observed = fields.map(|field| report[field] == self.evidence.descriptor[field]);
        retained_match(
            first_rebind_mismatch(&observed),
            |i| format!("rebind continuation differs from retained {}", fields[i]),
            || self.stable(),
        )
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6320a38e33a7ede847c439adc2951a13eeaafd39551285d03cfa2a77985ca55b Bind native intent fields and records to rebind_intent_header, rebind_intent_source, rebind_intent_paths, rebind_resume_path_distinct, retained_plan and resume_attempt.
pub(crate) fn execute(
    r: &mut Runner,
    root: &Path,
    registrations: &Registrations,
    report: &mut Value,
    head: &str,
    intent_path: &str,
    intent_digest: &str,
    result: &ExpectedResult,
    invocation_path: &str,
    invocation_bytes: &[u8],
) -> Result<(), String> {
    maintenance::artifacts(registrations, &[intent_path])?;
    let (bytes, descriptor) = recovery::read_intent(root, intent_path, intent_digest, report)?;
    let intent: Intent = decode(&bytes)?;
    if !rebind_intent_header(&intent.schema, &intent.operation)
        || !rebind_intent_source(
            intent.source_root == root.to_str().ok_or("source root is not UTF-8")?,
            intent.source_commit == report["source_commit"],
            intent.config_path == report["config_path"],
            intent.config_sha256 == report["config_sha256"],
            intent.registry_digest == report["registry_digest"],
            intent.head == head,
        )
        || !rebind_intent_paths(
            intent.lock_reason.starts_with("rebind-"),
            intent.report_path
                == format!("{}{}.json", r.config.report_directory, intent.lock_reason),
            intent_path == format!("{}.rebind-intent.json", intent.report_path),
            Path::new(&intent.destination).is_absolute(),
            Path::new(&intent.metadata_path).is_absolute(),
            Path::new(&intent.backup_path).is_absolute(),
            Path::new(&intent.donor_path).is_absolute(),
            !intent.branch_ref.is_empty(),
        )
    {
        return Err("rebind intent/source/configuration identity mismatch".into());
    }
    facts::full_oid(&intent.source_commit)?;
    facts::full_oid(&intent.head)?;
    facts::full_oid(&intent.index_tree)?;
    maintenance::artifacts(registrations, &[&intent.plan_path, &intent.report_path])?;
    if !rebind_resume_path_distinct(
        invocation_path,
        &intent.plan_path,
        &intent.report_path,
        intent_path,
    ) {
        return Err("continuation plan must have its own path".into());
    }
    let original_bytes = recovery::state_bytes(root, &intent.plan_path)?;
    if !facts::identity_text(Some(&sha256(&original_bytes)), &intent.plan_sha256) {
        return Err("original rebind plan digest mismatch".into());
    }
    let original: OriginalPlan = decode(&original_bytes)?;
    let expected = original
        .binding
        .expected
        .as_ref()
        .ok_or("original rebind plan has no expected identities")?;
    retained_plan(
        rebind_original_plan_matches(
            &original.schema,
            &original.operation,
            &original.head,
            head,
            &expected.visible,
            &intent.visible_before,
        ),
        || {
            Ok(facts::identity_text(
                Some(&wire::digest(&value!(expected))?),
                &intent.expected_inputs_digest,
            ))
        },
    )?;
    let evidence = recovery::observe_rebind_result(
        root,
        intent_path,
        bytes,
        descriptor,
        &intent.report_path,
        result,
        report,
    )?;
    report["original_plan"] =
        value!({"path":intent.plan_path,"sha256":intent.plan_sha256,"input_bytes":original_bytes});
    report["rebind_intent"] = value!({"path":intent_path,"sha256":intent_digest});
    report["invocation_lock_reason"] = report["lock_reason"].clone();
    report["lock_reason"] = value!(intent.lock_reason);
    let continuation = Continuation {
        evidence,
        root: root.into(),
        invocation_path: invocation_path.into(),
        invocation_bytes: invocation_bytes.into(),
    };
    let outcome = report["original_outcome"].clone();
    resume_attempt(
        report,
        outcome,
        |report| {
            let completed = original.binding.execute(
                r,
                root,
                registrations,
                &intent.lock_reason,
                report,
                head,
                &intent.plan_path,
                &original_bytes,
                false,
                Some(&continuation),
            );
            (report, completed)
        },
        |report, previous| {
            report["original_outcome"] = previous;
            report
        },
    )
    .1
}
