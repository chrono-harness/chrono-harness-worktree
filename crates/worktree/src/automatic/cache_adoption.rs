//! Current operator custody of exact historical main outputs, not past producer release.
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn main_cache_target(cache_only: bool, status: &str, main: bool) -> (admitted: bool)
    ensures admitted == (cache_only && status@ == "active"@ && main),
{
    cache_only && status == "active" && main
}

pub fn custody_declaration(schema: &str, same_path: bool, released: bool, reason_present: bool,
    artifacts: usize) -> (valid: bool)
    ensures valid == (schema@ == "chrono-main-cache-custody/v1"@ && same_path && released
        && reason_present && artifacts > 0),
{
    schema == "chrono-main-cache-custody/v1" && same_path && released
        && reason_present && artifacts > 0
}

/// New custody is bound to today's checkout. Replay checks the recorded historical HEAD separately.
pub fn current_main_custody(schema: &str, same_path: bool, declared_head: &str, actual_head: &str,
    released: bool, reason_present: bool, artifacts: usize) -> (valid: bool)
    ensures valid == (schema@ == "chrono-main-cache-custody/v1"@ && same_path
        && declared_head@ == actual_head@ && released && reason_present && artifacts > 0),
{
    custody_declaration(schema, same_path, released, reason_present, artifacts)
        && declared_head == actual_head
}

pub fn unique_ownership(requested:usize, distinct:usize) -> (valid:bool)
    ensures valid == (requested == distinct),
{
    requested == distinct
}

pub fn custody_paths(requested: usize, distinct: usize, all_declared: bool) -> (valid: bool)
    ensures valid == (requested == distinct && all_declared),
{
    unique_ownership(requested,distinct) && all_declared
}

pub fn custody_generation(current: u64) -> (generation: Option<u64>)
    ensures generation == (if current < u64::MAX { Some((current + 1) as u64) } else { None }),
{
    current.checked_add(1)
}

pub fn cache_receipt(schema:&str, birth:bool, previous:bool, historical:&str, disposal:&str,
    handoff:&str, declared:bool, requested:usize, distinct:usize, disjoint:bool) -> (valid:bool)
    ensures valid == (schema@ == "chrono-main-cache-adoption/v1"@ && birth && previous &&
        historical@ == "unknown"@ && disposal@ == "not-performed"@ && handoff@ == "not-claimed"@ &&
        declared && requested == distinct && disjoint),
{
    schema == "chrono-main-cache-adoption/v1" && birth && previous && historical == "unknown" &&
        disposal == "not-performed" && handoff == "not-claimed" &&
        custody_paths(requested,distinct,declared) && disjoint
}

pub fn extend_custody<T,F:FnOnce(T) -> (T,bool)>(previous:T, valid:bool, head:Result<(),String>, extend:F)
    -> (out:Result<T,String>)
    requires extend.requires((previous,)),
    ensures if !valid {
        out.is_err() && (out->Err_0)@ == "main cache adoption chain does not bind current custody"@
    } else { match head {
        Err(e) => out == Err(e),
        Ok(()) => match out {
            Ok(t) => extend.ensures((previous,),(t,true)),
            Err(e) => e@ == "main cache adoption has an invalid ownership transition"@ &&
                exists|t:T| #[trigger] extend.ensures((previous,),(t,false)),
        },
    } },
{
    if !valid { return Err("main cache adoption chain does not bind current custody".to_string()); }
    head?;
    let (next,matched) = extend(previous);
    if !matched { return Err("main cache adoption has an invalid ownership transition".to_string()); }
    Ok(next)
}

pub fn disposable_path<F:Fn(usize,usize)->bool>(index:usize, declarations:usize, matches:&F) -> (ok:bool)
    requires forall|j:usize| j < declarations ==> matches.requires((index,j)),
    ensures if ok { exists|j:usize| j < declarations && matches.ensures((index,j),true) }
        else { forall|j:usize| j < declarations ==> matches.ensures((index,j),false) },
{
    let mut j = 0;
    while j < declarations
        invariant j <= declarations,
            forall|k:usize| k < declarations ==> matches.requires((index,k)),
            forall|k:usize| k < j ==> matches.ensures((index,k),false),
        decreases declarations-j,
    {
        if matches(index,j) { return true; }
        j += 1;
    }
    false
}

#[verifier::prophetic]
pub open spec fn path_covered<F:Fn(usize,usize)->bool>(i:usize, count:usize, matches:F) -> bool {
    exists|j:usize| j < count && matches.ensures((i,j),true)
}

#[verifier::prophetic]
pub open spec fn path_uncovered<F:Fn(usize,usize)->bool>(i:usize, count:usize, matches:F) -> bool {
    forall|j:usize| j < count ==> matches.ensures((i,j),false)
}

pub fn disposable_selection<F:Fn(usize,usize)->bool>(requested:usize, distinct:usize, declarations:usize,
    matches:F) -> (ok:bool)
    requires forall|i:usize,j:usize| i < requested && j < declarations ==> matches.requires((i,j)),
    ensures if ok { distinct == requested && forall|i:usize| i < requested ==> #[trigger] path_covered(i,declarations,matches) }
        else { distinct != requested ||
            exists|i:usize| i < requested && #[trigger] path_uncovered(i,declarations,matches) },
{
    if !unique_ownership(requested,distinct) { return false; }
    let mut i = 0;
    while i < requested
        invariant i <= requested, requested == distinct,
            forall|p:usize,j:usize| p < requested && j < declarations ==> matches.requires((p,j)),
            forall|p:usize| p < i ==> #[trigger] path_covered(p,declarations,matches),
        decreases requested-i,
    {
        if !disposable_path(i,declarations,&matches) {
            assert(path_uncovered(i,declarations,matches));
            return false;
        }
        assert(path_covered(i,declarations,matches));
        i += 1;
    }
    true
}

pub fn protected_history<T>(mut kept:Vec<T>, row:T, owned:Option<bool>) -> (out:Vec<T>)
    ensures out@ == if owned == Some(true) { kept@ } else { kept@.push(row) },
{
    if owned != Some(true) { kept.push(row); }
    kept
}

pub fn cache_release<T,F:FnOnce(T)->Result<u64,String>>(request:Option<T>,read:F)
    -> (out:Result<Option<u64>,String>)
    requires forall|t:T| read.requires((t,)),
    ensures match request {
        None => out == Ok(None),
        Some(t) => match out {
            Ok(None) => false,
            Ok(Some(n)) => read.ensures((t,),Ok(n)),
            Err(e) => read.ensures((t,),Err(e)),
        },
    },
{
    let Some(t) = request else { return Ok(None); };
    Ok(Some(read(t)?))
}

/// A receipt is still provisional. Preserve the first failed observation and
/// hold the exclusive lease through the last read of the operator's bytes.
pub fn recheck_custody<P,D,L>(entry:Result<(),String>, paths:P, declaration:D, stable:L)
    -> (out:Result<(),String>)
    where P:FnOnce()->Result<(),String>, D:FnOnce()->Result<bool,String>, L:FnOnce()->Result<(),String>,
    requires paths.requires(()), declaration.requires(()), stable.requires(()),
    ensures match entry {
        Err(e) => out == Err(e),
        Ok(()) => (out.is_err() && paths.ensures((),out)) ||
            (paths.ensures((),Ok(())) && (
                (out.is_err() && declaration.ensures((),Err(out->Err_0))) ||
                (declaration.ensures((),Ok(false)) && out.is_err() &&
                    (out->Err_0)@ == "current custody declaration changed before adoption"@) ||
                (declaration.ensures((),Ok(true)) && stable.ensures((),out)))),
    },
{
    entry?;
    paths()?;
    if !declaration()? { return Err("current custody declaration changed before adoption".to_string()); }
    stable()
}

pub fn custody_delta<T>(mut selected:Vec<T>, path:T, held:bool) -> (out:Vec<T>)
    ensures out@ == if held { selected@ } else { selected@.push(path) },
{
    if !held { selected.push(path); }
    selected
}

pub fn already_managed(new_paths:usize) -> (done:bool)
    ensures done == (new_paths == 0),
{
    new_paths == 0
}

/// Install a new generation only for a live owner. Both migrations and
/// main checkout adoption must fail before publishing on overflow.
pub fn advance_owner<T>(current:Option<(u64,T)>, active:bool, missing:&str) -> (out:Result<(T,u64,bool),String>)
    ensures match current {
        None => out.is_err() && (out->Err_0)@ == missing@,
        Some((n,o)) => if n == u64::MAX {
            out.is_err() && (out->Err_0)@ == "ownership generation overflow"@
        } else { out == Ok((o,(n+1) as u64,active)) },
    },
{
    let Some((n,owner)) = current else { return Err(missing.to_string()); };
    let Some(next) = custody_generation(n) else { return Err("ownership generation overflow".to_string()); };
    Ok((owner,next,active))
}

pub fn qualified_adoption<E,L:FnOnce()->Result<(),E>>(entry:Result<(),E>, stable:L)
    -> (out:Result<(),E>)
    requires stable.requires(()),
    ensures match entry { Err(e) => out == Err(e), Ok(()) => stable.ensures((),out) },
{
    entry?;
    stable()
}

/// The report must already protect any temporary original before the
/// enrollment becomes authoritative. A failed gate cannot reach installation.
pub fn publish_adoption<S,E,G,W>(qualified:Result<(),E>, candidate:S, guard:G, install:W)
    -> (out:Result<(),E>)
    where G:FnOnce()->Result<(),E>, W:FnOnce(S)->Result<(),E>,
    requires guard.requires(()), install.requires((candidate,)),
    ensures match qualified {
        Err(e) => out == Err(e),
        Ok(()) => (out.is_err() && guard.ensures((),out)) ||
            (guard.ensures((),Ok(())) && install.ensures((candidate,),out)),
    },
{
    qualified?;
    guard()?;
    install(candidate)
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Custody {
    schema: String,
    path: PathBuf,
    head: String,
    artifacts: Vec<String>,
    current_consumers_released: bool,
    reason: String,
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // verus-boundary f8efd405097ddd8ab28d719b797a35b2a149671964447a3658d469a9971d9d03 JSON and receipt IO supply cache_release and release_generation.
    pub(super) fn cache_release_generation(&self, e: &Entry) -> Result<Option<u64>, String> {
        cache_release(e.enrollment.get("cache_release"), |request| {
            let receipt: Receipt =
                serde_json::from_value(request.clone()).map_err(|e| e.to_string())?;
            let record = json(&self.originals().receipt(&receipt)?)?;
            crate::verified_lifecycle::release_generation(
                record["schema"].as_str(),
                record["path"] == value!(e.path),
                record["attachment"] == value!(e.attachment),
                record["cache_generation"].as_u64(),
            )
            .map_err(String::from)
        })
    }

    // verus-boundary 04355787c1a2c54804730d5da5af2d8e4b3dd25f3fcfa46a59abcbeb9aee5a2e Receipt decoding and ordered set observations for replay_entries, cache_receipt and extend_custody.
    pub(super) fn main_cache_owned(&self, e: &Entry) -> Result<BTreeSet<String>, String> {
        let initial: Vec<String> = serde_json::from_value(
            e.enrollment["main_cache_artifacts"].clone(),
        )
        .map_err(|_| "main cache artifact declarations missing or invalid; preserve outputs")?;
        let owned: BTreeSet<_> = initial.iter().cloned().collect();
        if !unique_ownership(initial.len(), owned.len()) {
            return Err("ambiguous main cache ownership; preserve outputs".into());
        }
        crate::verified_lifecycle::replay_entries(
            owned,
            e.main_cache_adoptions.len(),
            |owned, i| {
                let receipt = &e.main_cache_adoptions[i];
                let record = json(&self.originals().receipt(receipt)?)?;
                let plan: Custody = serde_json::from_value(record["custody"].clone())
                    .map_err(|e| format!("invalid current custody record: {e}"))?;
                let selected: BTreeSet<_> = plan.artifacts.iter().cloned().collect();
                let valid = cache_receipt(
                    record["schema"].as_str().unwrap_or_default(),
                    record["binding"] == e.birth_binding(),
                    record["previous"] == value!(owned),
                    record["historical_producer_outcome"]
                        .as_str()
                        .unwrap_or_default(),
                    record["disposal"].as_str().unwrap_or_default(),
                    record["terminal_handoff"].as_str().unwrap_or_default(),
                    custody_declaration(
                        &plan.schema,
                        plan.path == e.path,
                        plan.current_consumers_released,
                        !plan.reason.trim().is_empty(),
                        plan.artifacts.len(),
                    ),
                    plan.artifacts.len(),
                    selected.len(),
                    selected.is_disjoint(&owned),
                );
                extend_custody(owned, valid, facts::full_oid(&plan.head), |mut next| {
                    next.extend(selected);
                    let matched = record["next"] == value!(next);
                    (next, matched)
                })
            },
        )
    }

    // verus-boundary 7395cd6dc404c4994a267b81f30fc12c0d9bbfbddd7ecdc8934ab71c5e2c695b JSON rows and set membership for inventory_pass and protected_history.
    pub(super) fn protected_main_history(&self, e: &Entry) -> Result<Value, String> {
        let owned = self.main_cache_owned(e)?;
        let rows = e.enrollment["protected_historical_artifacts"]
            .as_array()
            .ok_or("main historical ownership declarations missing")?;
        let kept = super::inventory::inventory_pass(Vec::new(), rows.len(), |kept, i| {
            let row = &rows[i];
            protected_history(
                kept,
                row,
                row["path"].as_str().map(|path| owned.contains(path)),
            )
        });
        Ok(value!(kept))
    }

    // verus-boundary 2a748f1d02498cd66e2f9ca0c4e41d8ce07ae52bf56e14f358238c9ae473da17 Git, custody bytes, lease and ledger IO for disposable_selection, recheck_custody and publish_adoption.
    pub(super) fn adopt_main_cache(
        &mut self,
        r: &mut Runner,
        target: &Path,
        plan_path: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        let i = self
            .ledger
            .current_entry(target)
            .ok_or("current custody requires main enrollment")?;
        let e = self.ledger.entries[i].clone();
        if !main_cache_target(
            e.cache_only,
            &e.status,
            target == self.inputs.policy.coordinator_root,
        ) {
            return Err(
                "current cache custody requires the active adopted Git main checkout".into(),
            );
        }
        let lease = self
            .lease(&e, true)?
            .ok_or("main has live registered consumers; preserve outputs")?;
        let head = r.oid(target, "HEAD")?;
        self.check_entry(r, &e, &head, None)?;
        let bytes = crate::recovery::state_bytes(target, plan_path)?;
        let plan: Custody = decode(&bytes)?;
        if !current_main_custody(
            &plan.schema,
            plan.path == target,
            &plan.head,
            &head,
            plan.current_consumers_released,
            !plan.reason.trim().is_empty(),
            plan.artifacts.len(),
        ) {
            return Err(
                "current custody must bind exact main HEAD and explicit consumer release".into(),
            );
        }
        let selected: BTreeSet<_> = plan.artifacts.iter().cloned().collect();
        let declarations = &self.inputs.policy.artifacts;
        if !disposable_selection(
            plan.artifacts.len(),
            selected.len(),
            declarations.len(),
            |i, j| {
                let artifact = &declarations[j];
                artifact.path == plan.artifacts[i]
                    && select_artifact(&artifact.disposition, true, false)
            },
        ) {
            return Err("current custody selects repeated or undeclared disposable outputs".into());
        }
        artifact_disposal::registered(&plan.artifacts, &[self.inputs.registrations.config()])?;
        artifact_disposal::paths(r, target, &head, &plan.artifacts)?;
        let previous = self.main_cache_owned(&e)?;
        let (newly_owned, _) = super::inventory::inventory_pass(
            (Vec::new(), selected.iter()),
            selected.len(),
            |(delta, mut iter), _| {
                let path = iter.next().expect("fixed selected paths");
                (custody_delta(delta, path, previous.contains(path)), iter)
            },
        );
        if already_managed(newly_owned.len()) {
            report["cache_adoption"] = value!({"status":"already-managed", "path":target,
                "disposal":"not-performed", "terminal_handoff":"not-claimed"});
            return lease.stable();
        }
        // Preserve the exact current declaration, and record only its new ownership delta.
        // The operator's declaration covers prior unmanaged consumers; kernel exclusion
        // covers adopted concurrent users. Neither proves any historical producer outcome.
        let mut custody = value!(plan);
        custody["artifacts"] = value!(newly_owned);
        let mut next = previous.clone();
        next.extend(newly_owned.into_iter().cloned());
        let record = value!({"schema":"chrono-main-cache-adoption/v1",
            "binding":e.birth_binding(), "previous":previous, "next":next,
            "custody":custody, "declaration_input":self.originals().retain_bytes(&bytes)?,
            "coordinator_commit":self.inputs.anchor_head, "policy_sha256":sha256(&self.inputs.policy_bytes),
            "registry_digest":self.inputs.registry_digest, "historical_producer_outcome":"unknown",
            "disposal":"not-performed", "terminal_handoff":"not-claimed"});
        let name = format!(
            "main-cache-adoption-{}.json",
            crate::document::digest(&record)?
        );
        let receipt = self.originals().immutable_reconciled(&name, &record)?;
        recheck_custody(
            self.check_entry(r, &e, &head, None),
            || artifact_disposal::paths(r, target, &head, &plan.artifacts).map(|_| ()),
            || Ok(crate::recovery::state_bytes(target, plan_path)? == bytes),
            || lease.stable(),
        )?;
        self.reconcile_uses(i, &lease)?;
        let mut updated = self.ledger.entries[i].clone();
        updated.main_cache_adoptions.push(receipt.clone());
        let (owner, generation, pending) = advance_owner(
            updated.ownership.as_mut().map(|o| (o.generation, o)),
            true,
            "main custody lost kernel ownership",
        )?;
        owner.generation = generation;
        owner.cache_pending = pending;
        publish_adoption(
            self.check_entry(r, &updated, &head, None),
            updated,
            || lease.stable(),
            |updated| {
                self.ledger.entries[i] = updated;
                self.save()
            },
        )?;
        report["cache_adoption"] = value!({"status":"adopted", "path":target,
            "receipt":receipt, "selected":custody["artifacts"],
            "historical_producer_outcome":"unknown", "disposal":"not-performed",
            "terminal_handoff":"not-claimed"});
        Ok(())
    }
}
