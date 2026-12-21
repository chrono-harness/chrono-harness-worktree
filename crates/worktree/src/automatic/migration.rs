//! Explicit policy and checkout adoption preserve original enrollment evidence.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::accepts_enrollment_branch;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::accepts_enrollment_branch;

verus! {
// The caller holds the original exclusive lease. Cleanup observations are
// diagnostic history; actual unjoined work still prevents checkout adoption.
pub fn checkout_migration_ready(status: &str, terminal: bool, uses_pending: bool,
    handoff_pending: bool) -> (ready: bool)
    ensures ready <==> (status@ == "active"@ && !terminal
        && !uses_pending && !handoff_pending),
{
    status == "active" && !terminal && !uses_pending && !handoff_pending
}

pub fn policy_state_present(current: bool, history: bool) -> (present: bool)
    ensures present <==> (current || history),
{
    current || history
}

pub fn policy_state_conflict(current: bool, history: bool) -> (conflict: bool)
    ensures conflict <==> (current && history),
{
    current && history
}

pub struct PolicyMigrationDecision {
    pub store_current: bool,
    pub proceed: bool,
}

pub fn policy_migration_decision(current: bool, history: bool,
    policy_changed: bool, checkout_changed: bool) -> (decision: PolicyMigrationDecision)
    ensures
        decision.store_current <==> (policy_changed || (!current && history)),
        decision.proceed <==> (policy_changed || checkout_changed || (!current && history)),
{
    let store_current = policy_changed || (!current && history);
    PolicyMigrationDecision { store_current, proceed: store_current || checkout_changed }
}

/// This is the actual in-memory handoff saved by the enrollment publisher.
/// It retains one current value and no audit-original chain.
pub fn store_current_policy<B, R>(current: &mut Option<B>, originals: &mut Vec<R>, next: B)
    ensures *final(current) == Some(next), final(originals)@.len() == 0,
{
    *current = Some(next);
    originals.clear();
}

/// JSON/map and committed-byte observations are supplied by the adapter.
/// This function owns the new binding's admission and first-error order.
pub fn adopted_policy_binding_error(digest_valid: bool, input_keys_valid: bool,
    input_digests_valid: bool, source_keys_valid: bool, source_digests_valid: bool,
    policy_digest_matches: bool) -> (error: Option<&'static str>)
    ensures error == (if !digest_valid || !input_keys_valid || !input_digests_valid {
        Some("invalid current adopted policy binding")
    } else if !source_keys_valid || !source_digests_valid {
        Some("adopted cleanup source does not bind policy inputs")
    } else if !policy_digest_matches {
        Some("current adopted policy digest differs from its committed inputs")
    } else { None }),
{
    if !digest_valid || !input_keys_valid || !input_digests_valid {
        Some("invalid current adopted policy binding")
    } else if !source_keys_valid || !source_digests_valid {
        Some("adopted cleanup source does not bind policy inputs")
    } else if !policy_digest_matches {
        Some("current adopted policy digest differs from its committed inputs")
    } else { None }
}

/// Preserve the first mismatch, including an error reading the fixed source.
/// A different HEAD is insufficient authority to read replacement inputs.
pub fn migration_source<F:FnOnce() -> Result<bool,String>>(same_head:bool, inputs:F)
    -> (out: Result<(),String>)
    requires same_head ==> inputs.requires(()),
    ensures match out {
        Ok(()) => same_head && inputs.ensures((),Ok(true)),
        Err(e) => (same_head && inputs.ensures((),Err(e))) ||
            (e@ == "cleanup policy source changed before adoption"@ &&
                (!same_head || inputs.ensures((),Ok(false)))),
    },
{
    if !same_head || !inputs()? {
        return Err("cleanup policy source changed before adoption".to_string());
    }
    Ok(())
}

pub fn migration_receipt(schema:&str, birth:bool, previous:bool, handoff:&str, disposal:&str)
    -> (valid:bool)
    ensures valid == (schema@ == "chrono-worktree-policy-migration/v1"@ && birth && previous
        && handoff@ == "not-claimed"@ && disposal@ == "not-performed"@),
{
    schema == "chrono-worktree-policy-migration/v1" && birth && previous
        && handoff == "not-claimed" && disposal == "not-performed"
}

pub fn historical_source(head:Result<(),String>, keys:bool, digest:bool) -> (out:Result<(),String>)
    ensures match head {
        Err(e) => out == Err(e),
        Ok(()) => if keys && digest { out == Ok(()) }
            else { out.is_err() && (out->Err_0)@ == "adopted cleanup source does not bind policy inputs"@ },
    },
{
    head?;
    if !keys || !digest { return Err("adopted cleanup source does not bind policy inputs".to_string()); }
    Ok(())
}

pub fn migration_blob<T,R,D>(path:Result<(),String>, present:bool, read:R, matches:D)
    -> (out:Result<Option<T>,String>)
    where R:FnOnce() -> Result<T,String>, D:FnOnce(&Option<T>) -> bool,
    requires read.requires(()), forall|v:&Option<T>| matches.requires((v,)),
    ensures match path {
        Err(e) => out == Err(e),
        Ok(()) => match out {
            Ok(v) => matches.ensures((&v,),true) && match v {
                None => !present, Some(t) => present && read.ensures((),Ok(t)),
            },
            Err(e) => (present && read.ensures((),Err(e))) ||
                (e@ == "migration source does not match retained policy inputs"@ &&
                    (exists|v:Option<T>| #[trigger] matches.ensures((&v,),false) && match v {
                        None => !present, Some(t) => present && read.ensures((),Ok(t)),
                    })),
        },
    },
{
    path?;
    let value = if present { Some(read()?) } else { None };
    if !matches(&value) { return Err("migration source does not match retained policy inputs".to_string()); }
    Ok(value)
}


pub fn migration_enrollment(status:&str) -> (ok:bool)
    ensures ok == (status@ == "active"@ || status@ == "retained"@),
{
    status == "active" || status == "retained"
}

pub fn migration_branch<'a>(observed:&'a str, local:Option<&'a str>) -> (out:Result<&'a str,&'static str>)
    ensures out == if observed@ == "HEAD"@ { Ok(observed) } else { match local {
        Some(branch) => Ok(branch),
        None => Err("checkout migration requires a local branch or explicit imported checkout"),
    } },
{
    if observed == "HEAD" { return Ok(observed); }
    match local {
        Some(branch) => Ok(branch),
        None => Err("checkout migration requires a local branch or explicit imported checkout"),
    }
}

pub fn checkout_change<'a>(branch:&'a str, current:&str, original:&str,
    status:&str, terminal:bool, kind:&str, feature:bool, integration:bool)
    -> (out:Result<Option<Option<&'a str>>,&'static str>)
    ensures out == if branch@ == current@ { Ok(None) }
        else if status@ != "active"@ || terminal {
            Err("checkout migration preserves pending work; reconcile its use, result or terminal handoff first")
        } else if kind@ == "import"@ || (branch@ != "HEAD"@ && kind@ == "birth"@ && (feature || integration)) {
            Ok(Some(if branch@ == original@ { None } else { Some(branch) }))
        } else { Err("checkout migration requires a registered local work branch or explicit imported checkout") },
{
    if branch == current { return Ok(None); }
    // Uses and handoff are reconciled only after the candidate is qualified.
    if !checkout_migration_ready(status,terminal,false,false) {
        return Err("checkout migration preserves pending work; reconcile its use, result or terminal handoff first");
    }
    if (branch == "HEAD" && kind != "import") ||
        !accepts_enrollment_branch(kind,feature || integration) {
        return Err("checkout migration requires a registered local work branch or explicit imported checkout");
    }
    Ok(Some(if branch == original { None } else { Some(branch) }))
}

pub fn policy_admission(explicit:bool, own:bool, addresses:bool) -> (out:Result<(),&'static str>)
    ensures out == if !explicit && !own {
        Err("migration target must adopt its own committed policy/configuration")
    } else if !addresses { Err("policy input address relocation requires a separate explicit migration") }
        else { Ok(()) },
{
    if !explicit && !own { return Err("migration target must adopt its own committed policy/configuration"); }
    if !addresses { return Err("policy input address relocation requires a separate explicit migration"); }
    Ok(())
}

pub fn changed_policy(digest:bool, inputs:bool, source:bool) -> (changed:bool)
    ensures changed == !(digest && inputs && source),
{
    !digest || !inputs || !source
}

pub fn transfer_birth<T>(adopted:bool, fact:Option<T>) -> (handoff:Option<T>)
    ensures handoff == if adopted { None } else { fact },
{
    if adopted { None } else { fact }
}

pub fn current_binding<T>(changed:bool, previous:T, next:T) -> (binding:T)
    ensures binding == if changed { next } else { previous },
{
    if changed { next } else { previous }
}

pub fn policy_snapshots<T,E,F:FnOnce()->Result<Vec<T>,E>>(previous:Result<Vec<T>,E>, next:F)
    -> (out:Result<Vec<T>,E>)
    requires next.requires(()),
    ensures match previous {
        Err(e) => out == Err(e),
        Ok(p) => match out {
            Err(e) => next.ensures((),Err(e)),
            Ok(rows) => exists|n:Vec<T>| #[trigger] next.ensures((),Ok(n)) && rows@ == p@ + n@,
        },
    },
{
    let mut rows = previous?;
    let mut added = next()?;
    rows.append(&mut added);
    Ok(rows)
}

pub fn recheck_policy<T,F:FnOnce(T)->Result<bool,String>>(target:Result<bool,String>, source:Option<T>, read:F)
    -> (out:Result<(),String>)
    requires forall|t:T| read.requires((t,)),
    ensures match target {
        Err(e) => out == Err(e),
        Ok(false) => out.is_err() && (out->Err_0)@ == "migration target policy changed before adoption"@,
        Ok(true) => match source {
            None => out == Ok(()),
            Some(s) => match out {
                Ok(()) => read.ensures((s,),Ok(true)),
                Err(e) => read.ensures((s,),Err(e)) ||
                    (read.ensures((s,),Ok(false)) && e@ == "cleanup policy source changed before adoption"@),
            },
        },
    },
{
    if !target? { return Err("migration target policy changed before adoption".to_string()); }
    if let Some(s) = source {
        if !read(s)? { return Err("cleanup policy source changed before adoption".to_string()); }
    }
    Ok(())
}

pub enum MigrationFailure<E> {
    ResultHandoff(E),
    Interrupted(E),
    Unchanged(E),
    Pending,
}

#[verifier::prophetic]
pub open spec fn handoff_state<S,E,H:FnOnce(S)->Result<S,E>>(initial:S, changed:bool, pending:bool, handoff:H, s:S) -> bool {
    if changed && pending { handoff.ensures((initial,),Ok(s)) } else { s == initial }
}

/// The checked candidate has not been installed. Reconcile a pending result
/// before uses, then qualify the freshly read enrollment, never the old copy.
pub fn settle_migration<S,E,H,U,Q>(state:S, changed:bool, pending:bool, handoff:H, uses:U, ready:Q)
    -> (out:Result<S,MigrationFailure<E>>)
    where H:FnOnce(S)->Result<S,E>, U:FnOnce(S)->Result<S,E>, Q:FnOnce(&S)->bool,
    requires handoff.requires((state,)), forall|s:S| uses.requires((s,)),
        forall|s:&S| ready.requires((s,)),
    ensures match out {
        Err(MigrationFailure::ResultHandoff(e)) => changed && pending && handoff.ensures((state,),Err(e)),
        _ => exists|s:S| #[trigger] handoff_state(state,changed,pending,handoff,s) && match out {
                Err(MigrationFailure::Interrupted(e)) => changed && uses.ensures((s,),Err(e)),
                Err(MigrationFailure::Unchanged(e)) => !changed && uses.ensures((s,),Err(e)),
                Err(MigrationFailure::Pending) => changed && exists|t:S| #[trigger] uses.ensures((s,),Ok(t)) &&
                    ready.ensures((&t,),false),
                Ok(t) => uses.ensures((s,),Ok(t)) && (!changed || ready.ensures((&t,),true)),
                _ => false,
            },
    },
{
    let s = if changed && pending {
        match handoff(state) {
            Ok(s) => s,
            Err(e) => return Err(MigrationFailure::ResultHandoff(e)),
        }
    } else { state };
    assert(handoff_state(state,changed,pending,handoff,s));
    let t = match uses(s) {
        Ok(t) => t,
        Err(e) => return Err(if changed { MigrationFailure::Interrupted(e) } else { MigrationFailure::Unchanged(e) }),
    };
    if changed && !ready(&t) { return Err(MigrationFailure::Pending); }
    Ok(t)
}

pub fn protect_migration<T,F:FnOnce(T)->Result<(),String>>(receipt:Option<T>, protect:F)
    -> (out:Result<(),String>)
    requires forall|t:T| protect.requires((t,)),
    ensures match receipt { None => out == Ok(()), Some(t) => protect.ensures((t,),out) },
{
    match receipt { None => Ok(()), Some(t) => protect(t) }
}

pub fn binding_source<T,E>(target:T, source:Option<(Result<(),E>,T,bool,bool)>)
    -> (out:Result<(T,bool,bool),E>)
    ensures match source {
        None => out == Ok((target,true,true)),
        Some((oid,inputs,keys,digests)) => match oid {
            Err(e) => out == Err(e),
            Ok(()) => out == Ok((inputs,keys,digests)),
        },
    },
{
    let Some((oid,inputs,keys,digests)) = source else { return Ok((target,true,true)); };
    oid?;
    Ok((inputs,keys,digests))
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct PolicySource {
    pub(super) head: String,
    pub(super) inputs: BTreeMap<String, Option<String>>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct PolicyBinding {
    pub(super) policy_sha256: String,
    pub(super) head: String,
    pub(super) inputs: BTreeMap<String, Option<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) policy_source: Option<PolicySource>,
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // verus-boundary 37d3d60e1248e5d3211d6c05286b3254035f1189ad0708358a08ead23e7f69e7 Git HEAD and policy bytes feed migration_source.
    pub(super) fn committed_policy_source(&self, r: &mut Runner) -> Result<PolicySource, String> {
        let inputs = BTreeMap::from([
            (
                self.inputs.config_path.clone(),
                Some(sha256(&self.inputs.config_bytes)),
            ),
            (
                self.inputs.policy_path.clone(),
                Some(sha256(&self.inputs.policy_bytes)),
            ),
        ]);
        migration_source(
            r.oid(&self.inputs.source_root, "HEAD")? == self.inputs.source_head,
            || {
                Ok(self.target_policy_inputs(
                    r,
                    &self.inputs.source_root,
                    &self.inputs.source_head,
                )? == inputs)
            },
        )?;
        Ok(PolicySource {
            head: self.inputs.source_head.clone(),
            inputs,
        })
    }

    // verus-boundary efef7e6eddf6e7aa7b57a64285850672e406122ccea0927cbd9ce5151695b20f JSON receipts, birth identity and map equality feed replay_entries and migration_receipt.
    pub(super) fn policy_binding(&self, e: &Entry) -> Result<PolicyBinding, String> {
        if let Some(binding) = &e.adopted_policy {
            if policy_state_conflict(true, !e.policy_migrations.is_empty()) {
                return Err("current policy binding cannot retain a migration chain".into());
            }
            self.validate_adopted_binding(binding)?;
            return Ok(binding.clone());
        }
        let binding = PolicyBinding {
            policy_sha256: e.policy_sha256.clone(),
            head: e.enrollment["observed_head"]
                .as_str()
                .ok_or("enrollment lacks original observed HEAD")?
                .into(),
            inputs: serde_json::from_value(e.enrollment["policy_inputs"].clone())
                .map_err(|_| "enrollment lacks original target policy input bindings")?,
            policy_source: None,
        };
        crate::verified_lifecycle::replay_entries(
            binding,
            e.policy_migrations.len(),
            |binding, i| {
                let report = json(&self.originals().receipt(&e.policy_migrations[i])?)?;
                if !migration_receipt(
                    report["schema"].as_str().unwrap_or_default(),
                    report["binding"] == e.birth_binding(),
                    report["previous"] == value!(binding),
                    report["terminal_handoff"].as_str().unwrap_or_default(),
                    report["disposal"].as_str().unwrap_or_default(),
                ) {
                    return Err("policy migration chain does not bind this enrollment".into());
                }
                let next: PolicyBinding = serde_json::from_value(report["next"].clone())
                    .map_err(|e| format!("invalid migrated policy binding: {e}"))?;
                facts::full_oid(&next.head)?;
                if let Some(source) = &next.policy_source {
                    historical_source(
                        facts::full_oid(&source.head),
                        source.inputs.keys().eq(next.inputs.keys()),
                        source.inputs.get(&self.inputs.policy_path)
                            == Some(&Some(next.policy_sha256.clone())),
                    )?;
                }
                Ok(next)
            },
        )
    }

    // verus-boundary b1e1f52f491c914e4b7078d2dd9d11bb47906d99f01a3aaea867fabc073e40b9 OID and digest observations feed binding_source and adopted_policy_binding_error.
    pub(super) fn validate_adopted_binding(&self, binding: &PolicyBinding) -> Result<(), String> {
        facts::full_oid(&binding.head)?;
        let input_keys_valid = binding.inputs.keys().eq(BTreeMap::from([
            (self.inputs.config_path.clone(), ()),
            (self.inputs.policy_path.clone(), ()),
        ])
        .keys());
        let input_digests_valid = binding
            .inputs
            .values()
            .flatten()
            .all(|digest| crate::document::valid_digest(digest));
        let (source_inputs, source_keys_valid, source_digests_valid) = binding_source(
            &binding.inputs,
            binding.policy_source.as_ref().map(|source| {
                (
                    facts::full_oid(&source.head),
                    &source.inputs,
                    source.inputs.keys().eq(binding.inputs.keys()),
                    source
                        .inputs
                        .values()
                        .flatten()
                        .all(|digest| crate::document::valid_digest(digest)),
                )
            }),
        )?;
        if let Some(error) = adopted_policy_binding_error(
            crate::document::valid_digest(&binding.policy_sha256),
            input_keys_valid,
            input_digests_valid,
            source_keys_valid,
            source_digests_valid,
            source_inputs.get(&self.inputs.policy_path)
                == Some(&Some(binding.policy_sha256.clone())),
        ) {
            return Err(error.into());
        }
        Ok(())
    }

    // verus-boundary dbbcbd2e18091bec9a1c33c6ac11ab7070d3b7bb3fba463c20caa96d5ee10c5e Git tree, blob hashes and JSON rows for replay_entries and migration_blob.
    fn migration_inputs(
        &self,
        r: &mut Runner,
        target: &Path,
        binding: &PolicyBinding,
        phase: &str,
    ) -> Result<Vec<Value>, String> {
        let tree = r.tree(target, &binding.head)?;
        let (mut retained, _, _) = crate::verified_lifecycle::replay_entries(
            (Vec::new(), binding.inputs.iter(), &mut *r),
            binding.inputs.len(),
            |(mut retained, mut iter, r), _| {
                let (path, expected) = iter.next().expect("fixed policy inputs");
                let bytes = migration_blob(
                    relative_path(path),
                    tree.contains_key(path),
                    || r.blob(target, &binding.head, path),
                    |b| b.as_ref().map(|data| sha256(data)) == *expected,
                )?;
                let mut row = value!({"phase":phase,"path":path,"head":binding.head,
                "presence":if bytes.is_some() {"present"} else {"absent"}});
                if let Some(bytes) = bytes {
                    // The exact committed blob is already the durable input owner.
                    // A second temporary copy would either renew old evidence or
                    // prevent the next migration once its creation window closes.
                    row["sha256"] = value!(sha256(&bytes));
                    row["byte_length"] = value!(bytes.len());
                }
                retained.push(row);
                Ok::<_, String>((retained, iter, r))
            },
        )?;
        if let Some(source) = &binding.policy_source {
            retained.extend(self.migration_inputs(
                r,
                target,
                &PolicyBinding {
                    policy_sha256: binding.policy_sha256.clone(),
                    head: source.head.clone(),
                    inputs: source.inputs.clone(),
                    policy_source: None,
                },
                &format!("{phase}-policy-source"),
            )?);
        }
        Ok(retained)
    }

    // verus-boundary cd7484018dc83b74b48a0aeb4a228cc94292afbadcbe85a16477e62e824a5cea Git, registration, leases and ledger IO for checkout_change, settle_migration, publish_adoption and record_recovery.
    pub(super) fn migrate(
        &mut self,
        r: &mut Runner,
        target: &Path,
        adopt_cleanup_policy: bool,
        report: &mut Value,
    ) -> Result<(), String> {
        let target = absolute(target, false)?;
        let i = self
            .ledger
            .current_entry(&target)
            .ok_or("policy migration requires an existing enrollment")?;
        let e = self.ledger.entries[i].clone();
        if !migration_enrollment(&e.status) {
            return Err(
                "policy migration preserves pending terminal disposal; reconcile it first".into(),
            );
        }
        let lease = self
            .lease(&e, true)?
            .ok_or("worktree has live registered consumers; preserve it")?;
        let head = r.oid(&target, "HEAD")?;
        let mut current = e.clone();
        if !e.cache_only {
            let observed = r.checkout_identity(&target)?;
            let branch = migration_branch(
                &observed.branch,
                observed.branch.strip_prefix("refs/heads/"),
            )?;
            let registered = |key: &str| {
                self.inputs.registrations.workflow()[key]
                    .as_str()
                    .is_some_and(|prefix| branch.starts_with(prefix))
            };
            if let Some(change) = checkout_change(
                branch,
                e.current_branch(),
                &e.branch,
                &e.status,
                e.terminal.is_some(),
                e.enrollment["kind"].as_str().unwrap_or_default(),
                registered("feature_prefix"),
                registered("integration_prefix"),
            )? {
                current.checkout_branch = change.map(str::to_owned);
            }
        }
        let checkout_changed = current.current_branch() != e.current_branch();
        // The original exclusive lease excludes registered descendants. The
        // ordinary attachment check still verifies inventory, HEAD and Git locks
        // against this exact candidate; ordinary use never follows a new branch.
        self.check_attachment(r, &current, &head, None)?;
        let _birth_original = self.birth_original_guard(&e)?;
        let adopted_birth = self.originals().birth_fact(&e)?;
        let checkout_report = (!e.cache_only).then(|| {
            value!({
                "status":if checkout_changed {"adopted"} else {"already-current"},
                "path":target,"previous_branch":e.current_branch(),
                "branch":current.current_branch(),"head":head,
                "terminal_handoff":"not-claimed","disposal":"not-performed"
            })
        });
        let previous = self.policy_binding(&e)?;
        let adopted = BTreeMap::from([
            (
                self.inputs.config_path.clone(),
                Some(sha256(&self.inputs.config_bytes)),
            ),
            (
                self.inputs.policy_path.clone(),
                Some(sha256(&self.inputs.policy_bytes)),
            ),
        ]);
        let next = PolicyBinding {
            policy_sha256: sha256(&self.inputs.policy_bytes),
            inputs: self.target_policy_inputs(r, &target, &head)?,
            head: head.clone(),
            policy_source: if adopt_cleanup_policy {
                Some(self.committed_policy_source(r)?)
            } else {
                None
            },
        };
        policy_admission(
            adopt_cleanup_policy,
            next.inputs == adopted,
            previous.inputs.keys().eq(next.inputs.keys()),
        )?;
        let host_config = decode::<crate::Config>(&self.inputs.config_bytes)?.host_config;
        // Ordinary migration has already admitted the target's executable policy.
        // Explicit adoption executes the caller's policy. Its target supplies
        // only the fixed artifact declarations and registered policy paths.
        let target_config = crate::host_config::read_policy(&host_config, true, |path| {
            r.blob(&target, &head, path)
        })?
        .into_selected()?;
        let client = r.registration()?;
        let filemap_path = client.custody(&target_config)?;
        let target_filemap: Value = decode(&r.blob(&target, &head, &filemap_path)?)?;
        client.custody_filemap(&target_filemap)?;
        artifact_disposal::registered(
            &self
                .inputs
                .policy
                .artifacts
                .iter()
                .map(|a| a.path.clone())
                .collect::<Vec<_>>(),
            &[self.inputs.registrations.config(), &target_config],
        )?;
        crate::verified_lifecycle::replay_entries(
            next.inputs.keys(),
            next.inputs.len(),
            |mut paths, _| {
                start::registered_policy_inputs(
                    &target_config,
                    &target_filemap,
                    paths.next().expect("fixed policy paths"),
                    &self.inputs.policy.state_directory,
                )?;
                Ok::<_, String>(paths)
            },
        )?;
        let policy_changed = changed_policy(
            previous.policy_sha256 == next.policy_sha256,
            previous.inputs == next.inputs,
            previous.policy_source == next.policy_source,
        );
        let decision = policy_migration_decision(
            e.adopted_policy.is_some(),
            !e.policy_migrations.is_empty(),
            policy_changed,
            checkout_changed,
        );
        if !decision.proceed {
            super::cache_adoption::qualified_adoption(
                self.check_entry(r, &e, &head, None),
                || lease.stable(),
            )?;
            if let Some(birth) = transfer_birth(e.adopted_birth.is_some(), adopted_birth) {
                crate::verified_lifecycle::record_recovery(
                    &mut *self,
                    birth,
                    |m, birth| {
                        m.ledger.entries[i].adopted_birth = Some(birth);
                        Ok(m)
                    },
                    |m| {
                        m.save()?;
                        Ok(m)
                    },
                    |m| {
                        m.release_birth_recovery(i, &lease)?;
                        Ok::<_, String>(m)
                    },
                )?;
                report["birth_state_handoff"] = value!({"status":"adopted",
                    "owner":"worktree-enrollment","state":self.ledger.entries[i].adopted_birth,
                    "terminal_handoff":"not-claimed","disposal":"not-performed"});
            }
            if let Some(checkout_report) = checkout_report {
                report["checkout_migration"] = checkout_report;
            }
            report["policy_migration"] = value!({"status":"already-current","path":target,
                "terminal_handoff":"not-claimed","disposal":"not-performed"});
            return Ok(());
        }
        let receipt = if policy_changed {
            // Both snapshots supply fixed data, never historical programs.
            let inputs = policy_snapshots(
                self.migration_inputs(r, &target, &previous, "previous"),
                || self.migration_inputs(r, &target, &next, "next"),
            )?;
            let record = value!({"schema":"chrono-worktree-policy-migration/v1",
                "binding":e.birth_binding(),"previous":previous,"next":next,
                "coordinator_commit":self.inputs.anchor_head,
                "policy_source_root":self.inputs.source_root,
                "policy_source_commit":self.inputs.source_head,"migration_inputs":inputs,
                "terminal_handoff":"not-claimed","disposal":"not-performed"});
            let name = format!(
                "policy-migration-{}.json",
                crate::document::digest(&record)?
            );
            Some(self.originals().immutable_reconciled(&name, &record)?)
        } else {
            None
        };
        let _migration_original = receipt
            .as_ref()
            .map(|receipt| {
                crate::retention::read_guard(&self.inputs.policy.coordinator_root, &receipt.path)
            })
            .transpose()?;
        // A published receipt alone is not adoption. Admission and the original
        // lease remain held until the ledger references the complete transition.
        self.check_attachment(r, &current, &head, None)?;
        recheck_policy(
            self.target_policy_inputs(r, &target, &head)
                .map(|inputs| inputs == next.inputs),
            next.policy_source.as_ref(),
            |source| Ok(self.committed_policy_source(r)? == *source),
        )?;
        lease.stable()?;
        let reconciled = settle_migration(
            &mut *self,
            checkout_changed,
            checkout_changed && e.report_handoff_pending(),
            |m| {
                m.reconcile_published_results()?;
                Ok(m)
            },
            |m| {
                m.reconcile_uses(i, &lease)?;
                Ok::<_, String>(m)
            },
            |m| {
                let enrolled = &m.ledger.entries[i];
                checkout_migration_ready(
                    &enrolled.status,
                    enrolled.terminal.is_some(),
                    !enrolled.uses.is_empty(),
                    enrolled.report_handoff_pending(),
                )
            },
        );
        reconciled.map_err(|failure| match failure {
                MigrationFailure::ResultHandoff(error) =>
                    format!("checkout migration preserves pending work; result handoff is not established: {error}"),
                MigrationFailure::Interrupted(error) =>
                    format!("checkout migration preserves pending work; interrupted use is not reconciled: {error}"),
                MigrationFailure::Unchanged(error) => error,
                MigrationFailure::Pending => "checkout migration preserves pending work; reconcile its use, result or terminal handoff first".into(),
            })?;
        let mut updated = self.ledger.entries[i].clone();
        updated.checkout_branch = current.checkout_branch;
        updated.adopted_birth = adopted_birth;
        if decision.store_current {
            // Transfer only the state required for future operations to the
            // existing durable enrollment owner. Audit originals retain their
            // own finite publication lifetime; they are not runtime authority.
            store_current_policy(
                &mut updated.adopted_policy,
                &mut updated.policy_migrations,
                current_binding(policy_changed, previous, next),
            );
        }
        let (owner, generation, pending) = super::cache_adoption::advance_owner(
            updated.ownership.as_mut().map(|o| (o.generation, o)),
            updated.status == "active",
            "migration lost kernel ownership",
        )?;
        owner.generation = generation;
        owner.cache_pending = pending;
        let root = self.inputs.policy.coordinator_root.clone();
        super::cache_adoption::publish_adoption(
            super::cache_adoption::qualified_adoption(
                self.check_entry(r, &updated, &head, None),
                || lease.stable(),
            ),
            updated,
            || {
                report["policy_migration"] = value!({
                    "status":"pending","path":target,
                    "terminal_handoff":"not-claimed","disposal":"not-performed"});
                protect_migration(receipt.as_ref(), |receipt| {
                    report["policy_migration"]["receipt"] = value!(receipt);
                    // Protect the exact audit original through the actual report before
                    // the smaller durable enrollment relinquishes its temporary role.
                    crate::recovery::bind_report_inputs(&root, report)
                })
            },
            |updated| {
                crate::verified_lifecycle::record_recovery(
                    &mut *self,
                    updated,
                    |m, updated| {
                        m.ledger.entries[i] = updated;
                        Ok(m)
                    },
                    |m| {
                        m.save()?;
                        Ok(m)
                    },
                    |m| {
                        m.release_birth_recovery(i, &lease)?;
                        Ok::<_, String>(m)
                    },
                )?;
                Ok::<_, String>(())
            },
        )?;
        if let Some(checkout_report) = checkout_report {
            report["checkout_migration"] = checkout_report;
        }
        report["policy_migration"]["status"] = value!(if policy_changed {
            "adopted"
        } else {
            "already-current"
        });
        report["policy_migration"]["policy_state_owner"] = value!("worktree-enrollment");
        Ok(())
    }
}
