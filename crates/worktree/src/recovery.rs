//! Immutable pre-effect identity; an intent never certifies completion or a stopped process.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub enum RecoveryResult { Unknown, FailedRebind, Terminal }

#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct RetainedRecord<P> {
    schema: String,
    source_root: P,
    path: String,
    sha256: String,
    byte_length: usize,
    format: String,
}

fn retained_record<'a,P,H>(root:P, path:&str, bytes:&'a [u8], format:&str, digest:H)
    -> (record: RetainedRecord<P>)
    where H: FnOnce(&'a [u8]) -> String,
    requires digest.requires((bytes,)),
    ensures record.schema@ == "chrono-worktree-retained-input/v1"@,
        record.source_root == root, record.path@ == path@, record.format@ == format@,
        record.byte_length == bytes.len(), digest.ensures((bytes,),record.sha256),
{
    RetainedRecord {
        schema: "chrono-worktree-retained-input/v1".to_string(),
        source_root: root,
        path: path.to_string(),
        sha256: digest(bytes),
        byte_length: bytes.len(),
        format: format.to_string(),
    }
}

/// After source and schema admission, a repeated path can still require a
/// different content check or expansion as a receipt.
fn retained_key<P>(input: &RetainedRecord<P>) -> (key: (String, String, usize, String))
    ensures
        key.0@ == input.path@, key.1@ == input.sha256@,
        key.2 == input.byte_length, key.3@ == input.format@,
{
    (input.path.clone(), input.sha256.clone(), input.byte_length, input.format.clone())
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "presence", rename_all = "lowercase", deny_unknown_fields))]
pub enum ExpectedResult {
    Absent {},
    Present { sha256: String },
}

fn expected_digest(expected: &ExpectedResult) -> (out: Option<&str>)
    ensures match expected {
        ExpectedResult::Absent {} => out.is_none(),
        ExpectedResult::Present { sha256 } => out.is_some() && out.unwrap()@ == sha256@,
    },
{
    match expected {
        ExpectedResult::Absent {} => None,
        ExpectedResult::Present { sha256 } => Some(sha256.as_str()),
    }
}

pub fn recovery_result(schema: Option<&str>, status: Option<&str>, op: Option<&str>,
    allow_failed_rebind: bool) -> (decision: RecoveryResult)
    ensures
        (decision is FailedRebind) == (required_text(schema, "chrono-worktree-report/v1")
            && required_text(status, "failed") && required_text(op, "rebind") && allow_failed_rebind),
        (decision is Unknown) == (!required_text(schema, "chrono-worktree-report/v1")
            || !(required_text(status, "failed") || required_text(status, "created")
            || required_text(status, "reconstructed") || required_text(status, "recovered")
            || required_text(status, "cleaned") || required_text(status, "observed")
            || required_text(status, "rebound"))),
{
    if !matches_required(schema, "chrono-worktree-report/v1") { return RecoveryResult::Unknown; }
    if matches_required(status, "failed") {
        if allow_failed_rebind && matches_required(op, "rebind") { RecoveryResult::FailedRebind }
        else { RecoveryResult::Terminal }
    } else if matches_required(status, "created") || matches_required(status, "reconstructed")
        || matches_required(status, "recovered") || matches_required(status, "cleaned")
        || matches_required(status, "observed") || matches_required(status, "rebound")
    { RecoveryResult::Terminal } else { RecoveryResult::Unknown }
}

/// 仅在专用字段缺失时消费原件已固定的调用提交。
/// 恢复所有者继续核发布、完整 OID 和两份保留输入的摘要。
pub fn imported_policy_source_commit<'a>(policy_field_present: bool,
    policy_commit: Option<&'a str>, source_commit: Option<&'a str>) -> (source: Option<&'a str>)
    ensures source == if policy_field_present { policy_commit } else { source_commit },
{
    if policy_field_present { policy_commit } else { source_commit }
}

pub struct ImportedPolicyReceipt<'a> {
    pub schema: Option<&'a str>,
    pub operation: Option<&'a str>,
    pub status: Option<&'a str>,
    pub source_root: Option<&'a str>,
    pub report_path: Option<&'a str>,
    pub config_path: Option<&'a str>,
}

pub open spec fn required_text(observed: Option<&str>, expected: &str) -> bool {
    match observed { Some(text) => text@ == expected@, None => false }
}

fn matches_required(observed: Option<&str>, expected: &str) -> (valid: bool)
    ensures valid == required_text(observed, expected),
{
    match observed { Some(text) => text == expected, None => false }
}

pub fn imported_policy_receipt_valid(receipt: &ImportedPolicyReceipt, published: bool,
    root: &str, path: &str, config: &str) -> (valid: bool)
    ensures valid <==> (published
        && required_text(receipt.schema, "chrono-worktree-report/v1")
        && required_text(receipt.operation, "import")
        && required_text(receipt.status, "imported")
        && required_text(receipt.source_root, root)
        && required_text(receipt.report_path, path)
        && required_text(receipt.config_path, config)),
{
    published
        && matches_required(receipt.schema, "chrono-worktree-report/v1")
        && matches_required(receipt.operation, "import")
        && matches_required(receipt.status, "imported")
        && matches_required(receipt.source_root, root)
        && matches_required(receipt.report_path, path)
        && matches_required(receipt.config_path, config)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::document::{decode, json, no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeSet,
    fs,
    io::Write,
    path::{Path, PathBuf},
};

/// A compact outcome points to the already published complete diagnostic.
/// Keeping the error body again in inventory would duplicate the original and
/// could prevent publication of a legitimate large failure.
#[cfg(not(verus_keep_ghost))]
// verus-boundary aebdecf0ab49047b25d445395182bbf91e2d019b01cf286135a3be09e3011a6e Serialize native status and descriptor fields and supply the original SHA-256 callback to outcome_error.
pub(crate) fn publication_outcome(report: &Value, raw: &[u8]) -> Value {
    let mut outcome = value!({"operation":report["operation"],"status":report["status"]});
    let error = crate::verified_lifecycle::outcome_error(
        !report["error"].is_null(),
        || value!({"path":report["report_path"],"sha256":sha256(raw),"pointer":"/error"}),
    );
    if let Some(original) = error {
        outcome["error_original"] = original;
    }
    outcome
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary eacb63d98b6cba648b4001099985acf237b3915594dfa85a7ed1db988e75a94d Pass native path validity, state-prefix membership and symlink resolution to validated_state_path.
fn state_path(root: &Path, path: &str) -> Result<PathBuf, String> {
    crate::verified_lifecycle::validated_state_path(
        relative_path(path),
        path.starts_with(".chrono-harness/state/"),
        || no_symlink_parents(root, path),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary bc4d38923025624542ef64c28fc61a34203afe1a8185b060fe3e973f69532462 Forward a native state path without a consumer role to state_bytes_for_consumer.
pub fn state_bytes(root: &Path, path: &str) -> Result<Vec<u8>, String> {
    state_bytes_for_consumer(root, path, None)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ce495179cb3bff18b264c9a69e27d2d16dbf29854c280a2ea82d1f7429cabbd5 Supply role-scoped and ordinary retention guards and the actual filesystem read to recovery_read.
pub fn state_bytes_for_consumer(
    root: &Path,
    path: &str,
    consumer: Option<&str>,
) -> Result<Vec<u8>, String> {
    crate::verified_lifecycle::recovery_read(
        consumer,
        |role| crate::retention::consumer_read_guard(root, path, role),
        || crate::retention::read_guard(root, path),
        || fs::read(state_path(root, path)?).map_err(|e| e.to_string()),
    )
}
#[cfg(not(verus_keep_ghost))]
type RetainedInput = RetainedRecord<PathBuf>;
#[cfg(not(verus_keep_ghost))]
impl RetainedInput {
    // verus-boundary aa13026e4519391c57763d33be0998f483302980e823d490dc7810dd3d8079b1 Supply the native RetainedInput and root without an explicit reader role.
    fn bytes(&self, root: &Path) -> Result<Vec<u8>, String> {
        self.bytes_for_consumer(root, None)
    }
    // verus-boundary eedee9c33b67a308a978b407824a47e3bca23c430a5391f6b9cf0b4b4b117bdd Supply source equality to retained_binding, then the guarded read and digest comparison to read_retained.
    fn bytes_for_consumer(&self, root: &Path, consumer: Option<&str>) -> Result<Vec<u8>, String> {
        use crate::verified_lifecycle as policy;
        policy::read_retained(
            policy::retained_binding(&self.schema, self.source_root == root, &self.format),
            || state_bytes_for_consumer(root, &self.path, consumer),
            self.byte_length,
            |bytes| sha256(bytes) == self.sha256,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e6d6d6916ef25625b75db1485eb87aecf670e6534e934640f18ef2934899f304 Deserialize the typed native retained input and forward its checked read.
pub fn retained_bytes(root: &Path, input: &Value) -> Result<Vec<u8>, String> {
    let input: RetainedInput = serde_json::from_value(input.clone())
        .map_err(|e| format!("invalid retained lifecycle input: {e}"))?;
    input.bytes(root)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 61dd116090e928c4298ce0730d02979726c96926fef4574482fba88afcbf8087 Serialize the retained_record bound to the native root and SHA-256 of the original bytes.
pub fn retained_input(root: &Path, path: &str, bytes: &[u8], format: &str) -> Value {
    value!(retained_record(
        root.to_owned(),
        path,
        bytes,
        format,
        sha256
    ))
}

/// Follow only the reference-bearing fields of the lifecycle contract.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2e8afcf8d196f5a8e0b17b938338bf0c9d712d3ba88845d66ab17cbd014733b3 Decode the declared JSON pointers and optional migration and drain inputs in collect_report_inputs order.
fn collect_inputs(report: &Value, inputs: &mut Vec<RetainedInput>) -> Result<(), String> {
    use crate::verified_lifecycle as policy;
    let prior = &report["prior_report"];
    let drain = report["drain"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    let migrations = report["migration_inputs"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    policy::collect_report_inputs(
        inputs,
        policy::reject_inline_prior(
            prior.get("report").is_some(),
            prior.get("input_bytes").is_some(),
        ),
        |set| {
            let pointers = policy::retained_pointers();
            policy::recover_entries(&mut *set, pointers.len(), |rows, i| {
                let pointer = pointers[i];
                rows.extend(
                    report
                        .pointer(pointer)
                        .map(|input| {
                            serde_json::from_value::<RetainedInput>(input.clone()).map_err(|e| {
                                format!("invalid retained lifecycle input at {pointer}: {e}")
                            })
                        })
                        .transpose()?,
                );
                Ok::<_, String>(rows)
            })?;
            Ok(set)
        },
        |set| {
            policy::recover_entries(&mut *set, migrations.len(), |rows, i| {
                rows.extend(
                    migrations[i]
                        .get("input")
                        .map(|input| {
                            serde_json::from_value::<RetainedInput>(input.clone())
                                .map_err(|e| format!("invalid retained migration input: {e}"))
                        })
                        .transpose()?,
                );
                Ok::<_, String>(rows)
            })?;
            Ok(set)
        },
        |set| {
            policy::recover_entries(set, drain.len(), |rows, i| {
                rows.extend(
                    drain[i]
                        .get("input")
                        .map(|input| {
                            serde_json::from_value::<RetainedInput>(input.clone())
                                .map_err(|e| format!("invalid retained drain input: {e}"))
                        })
                        .transpose()?,
                );
                Ok(rows)
            })
        },
        || !policy::all_recovery_rows(drain.len(), |i| drain[i].get("report").is_none()),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 811f09025db40bd6cbba863b61b87137feec6a69b493d79a286812922833ad0b Forward the native report and root for input verification without a scoped consumer.
pub fn verify_inputs(root: &Path, report: &Value) -> Result<(), String> {
    verify_inputs_for_consumer(root, report, None)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e2b1a460cc9e2b99056aafcffe902a3e4a2fd9d021e1cfa2270d97dc6ae27939 Supply verify_worklist with native JSON, guarded reads and BTreeSet insertion (length grows iff retained_key is new) after retained_binding.
pub(crate) fn verify_inputs_for_consumer(
    root: &Path,
    report: &Value,
    consumer: Option<&str>,
) -> Result<(), String> {
    use crate::verified_lifecycle as policy;
    let mut inputs = Vec::new();
    collect_inputs(report, &mut inputs)?;
    policy::verify_worklist(
        BTreeSet::new(),
        inputs,
        BTreeSet::len,
        |mut checked, input| {
            policy::retained_binding(&input.schema, input.source_root == root, &input.format)?;
            let fresh = checked.insert(retained_key(input));
            Ok((checked, fresh))
        },
        |input, mut pending| {
            policy::visit_retained(
                &input.format,
                || input.bytes_for_consumer(root, consumer),
                |bytes| collect_inputs(&json(&bytes)?, &mut pending),
            )?;
            Ok(pending)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7c752f37dadd77f35a261937d4337325fe900201fcbf5389c62372f14de71a56 Supply filesystem metadata, not-found classification and read to original_file.
pub(crate) fn original_bytes(root: &Path, path: &str) -> Result<Option<Vec<u8>>, String> {
    let path = state_path(root, path)?;
    crate::verified_lifecycle::original_file(
        fs::symlink_metadata(&path)
            .map(|m| m.is_file())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        || fs::read(path).map_err(|e| e.to_string()),
    )
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Intent {
    schema: String,
    #[serde(default)]
    creator_agent: Option<crate::AgentIdentity>,
    operation: String,
    source_root: String,
    source_commit: String,
    config_path: String,
    config_sha256: String,
    registry_digest: String,
    base: String,
    destination: String,
    branch_ref: String,
    lock_reason: String,
    report_path: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ad4bbb46a0e4aa4b0df88472406814e835a6dcbf31694c1795338134c2227d6f Forward the native root, report, wire schema, suffix and binding with the verified intent_fields.
pub(crate) fn publish(root: &Path, report: &mut Value) -> Result<(), String> {
    publish_fields(
        root,
        report,
        "chrono-worktree-recovery-intent/v1",
        ".intent.json",
        "recovery_intent",
        &crate::verified_lifecycle::intent_fields(),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c61cba57826eec511c19fb84c279652fb536e2b75912c83941a0cce6c9d66c4 Supply native report fields, creator JSON, retention APIs and the durable no-clobber file writer to intent_text, intent_creator and publish_intent.
pub(crate) fn publish_fields(
    root: &Path,
    report: &mut Value,
    schema: &str,
    suffix: &str,
    binding: &str,
    fields: &[&str],
) -> Result<(), String> {
    let mut intent = value!({"schema":schema});
    use crate::verified_lifecycle as policy;
    policy::recover_entries(&mut intent, fields.len(), |document, i| {
        let field = fields[i];
        let text = policy::intent_text(report[field].as_str())
            .ok_or_else(|| format!("recovery intent lacks {field}"))?;
        document[field] = value!(text);
        Ok::<_, String>(document)
    })?;
    let creator = policy::intent_creator(schema, report["operation"].as_str(), || {
        crate::AgentIdentity::from_report(report)
    })?;
    policy::with_pending(creator, (), |id| {
        intent["creator_agent"] = value!(id);
        Ok::<_, String>(())
    })?;
    let path = format!("{}{suffix}", intent["report_path"].as_str().unwrap());
    let target = state_path(root, &path)?;
    let mut bytes = serde_json::to_vec_pretty(&intent).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
    let owned = crate::retention::publish_owned_original(
        root,
        "lifecycle-original",
        &path,
        &bytes,
        value!({"kind":"recovery-intent","completion":"not-established"}),
    );
    policy::publish_intent(
        owned,
        || {
            policy::with_pending(
                crate::retention::Inventory::adopted(root)?,
                (),
                |inventory| {
                    let result = intent["report_path"].as_str().unwrap();
                    inventory.reference_paths(
                        &format!("recovery:{result}"),
                        &[path.clone(), result.into()],
                    )
                },
            )
        },
        || {
            let mut output = tempfile::Builder::new()
                .prefix("intent-")
                .tempfile_in(target.parent().ok_or("intent directory missing")?)
                .map_err(|e| format!("recovery intent preparation: {e}"))?;
            output
                .write_all(&bytes)
                .map_err(|e| format!("recovery intent write: {e}"))?;
            output
                .as_file()
                .sync_all()
                .map_err(|e| format!("recovery intent sync: {e}"))?;
            output
                .persist_noclobber(&target)
                .map_err(|e| format!("recovery intent publication: {e}"))?;
            Ok(())
        },
    )?;
    report[binding] = value!({"path":path,"sha256":sha256(&bytes)});
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub struct Evidence {
    pub(crate) descriptor: Value,
    root: PathBuf,
    intent_path: String,
    intent_bytes: Vec<u8>,
    result_path: String,
    result_bytes: Option<Vec<u8>>,
    _retention: Vec<crate::retention::Guard>,
}
#[cfg(not(verus_keep_ghost))]
impl Evidence {
    // verus-boundary 7c8237cc115b9ec03c2a0edefc1660290b8b0a7850959097c2cd6b6cd8eef053 Supply guarded intent bytes and optional result observations to equal_bytes and same_original in canonical_step order.
    pub fn stable(&self) -> Result<(), String> {
        use crate::verified_lifecycle as policy;
        let same = policy::canonical_step(
            state_bytes(&self.root, &self.intent_path)
                .map(|bytes| facts::equal_bytes(&bytes, &self.intent_bytes)),
            || {
                original_bytes(&self.root, &self.result_path).map(|result| {
                    policy::same_original(result.as_deref(), self.result_bytes.as_deref())
                })
            },
        )?;
        policy::require_match(
            same,
            "interrupted-operation evidence changed during recovery".to_owned(),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a447cc8c4bcc5e859d762b7b623e0575df99bcd2140e6439ea9954fd7997ef20 Supply decoded native operation, paths, digest, agent and namespace evidence to interrupted_identity before full Git OID checks.
pub(crate) fn inspect(
    root: &Path,
    config_path: &str,
    config_bytes: &[u8],
    path: &str,
    digest: &str,
    expected: &ExpectedResult,
    report: &mut Value,
) -> Result<Evidence, String> {
    let (bytes, descriptor) = read_intent(root, path, digest, report)?;
    let intent: Intent = decode(&bytes)?;
    let config: crate::Config = decode(config_bytes)?;
    crate::verified_lifecycle::interrupted_identity(
        &intent.schema,
        intent
            .creator_agent
            .as_ref()
            .is_none_or(|agent| agent.valid()),
        &intent.operation,
        root.to_str(),
        &intent.source_root,
        intent.config_path == config_path,
        intent.config_sha256 == sha256(config_bytes),
        intent.report_path == format!("{}{}.json", config.report_directory, intent.lock_reason),
        path == format!("{}.intent.json", intent.report_path),
        intent
            .lock_reason
            .starts_with(&format!("{}-", intent.operation)),
        !intent.registry_digest.is_empty(),
        !intent.branch_ref.is_empty(),
        Path::new(&intent.destination).is_absolute(),
    )?;
    facts::full_oid(&intent.source_commit)?;
    facts::full_oid(&intent.base)?;
    observe_result(
        root,
        path,
        bytes,
        descriptor,
        &intent.report_path,
        expected,
        report,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 79420617d1cebc44022945627056449264ffe32f30014ac57a3d15096082389a Supply the file digest check to require_match before JSON decoding and prior-intent serialization.
pub(crate) fn read_intent(
    root: &Path,
    path: &str,
    digest: &str,
    report: &mut Value,
) -> Result<(Vec<u8>, Value), String> {
    let bytes = state_bytes(root, path)?;
    crate::verified_lifecycle::require_match(
        sha256(&bytes) == digest,
        "recovery intent digest mismatch".to_owned(),
    )?;
    let descriptor = json(&bytes)?;
    report["prior_intent"] =
        value!({"path":path,"sha256":digest,"input_bytes":bytes,"intent":descriptor});
    Ok((bytes, descriptor))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6f4c9c3053efc4cc51d8b268681743bed2a6fd695b126f16c4098d99d377dab1 Forward native observed evidence with failed rebind recovery disabled.
pub fn observe_result(
    root: &Path,
    path: &str,
    bytes: Vec<u8>,
    descriptor: Value,
    result_path: &str,
    expected: &ExpectedResult,
    report: &mut Value,
) -> Result<Evidence, String> {
    observe_result_kind(
        root,
        path,
        bytes,
        descriptor,
        result_path,
        expected,
        report,
        false,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 90ac76545b1bbf02ee88978c48406e7df7dc1e43f3a46e191256ba1465a988e3 Forward native observed evidence with the failed rebind recovery mode enabled.
pub fn observe_rebind_result(
    root: &Path,
    path: &str,
    bytes: Vec<u8>,
    descriptor: Value,
    result_path: &str,
    expected: &ExpectedResult,
    report: &mut Value,
) -> Result<Evidence, String> {
    observe_result_kind(
        root,
        path,
        bytes,
        descriptor,
        result_path,
        expected,
        report,
        true,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5b615f3a1167bbff6a489b0cbd6dd387e248e8d8d1518961a8061d079d89ce8f Project native expected presence and original JSON into expected_original and observed_outcome, serialize the result and acquire recovery_guards.
fn observe_result_kind(
    root: &Path,
    path: &str,
    bytes: Vec<u8>,
    descriptor: Value,
    result_path: &str,
    expected: &ExpectedResult,
    report: &mut Value,
    allow_failed_rebind: bool,
) -> Result<Evidence, String> {
    use crate::verified_lifecycle as policy;
    let result = original_bytes(root, result_path)?;
    policy::expected_original(expected_digest(expected), result.as_deref(), sha256)?;
    report["prior_result"] = match &result {
        Some(bytes) => {
            value!({"path":result_path,"presence":"present","sha256":sha256(bytes),"input_bytes":bytes})
        }
        None => value!({"path":result_path,"presence":"absent"}),
    };
    let original = result.as_deref().and_then(|bytes| json(bytes).ok());
    let kind = original.as_ref().map(|r| {
        recovery_result(
            r["schema"].as_str(),
            r["status"].as_str(),
            r["operation"].as_str(),
            allow_failed_rebind,
        )
    });
    let outcome = policy::observed_outcome(kind, report["original_outcome"] == "failed", || {
        original.as_ref().is_some_and(|original| {
            let keys = policy::failed_rebind_fields();
            policy::all_recovery_rows(keys.len(), |i| original[keys[i]] == descriptor[keys[i]])
        })
    })?;
    report["original_outcome"] = value!(outcome);
    let (intent_guard, result_guard) = policy::recovery_guards(path, result_path, |original| {
        crate::retention::read_guard(root, original)
    })?;
    let retention = intent_guard.into_iter().chain(result_guard).collect();
    Ok(Evidence {
        _retention: retention,
        descriptor,
        root: root.into(),
        intent_path: path.into(),
        intent_bytes: bytes,
        result_path: result_path.into(),
        result_bytes: result,
    })
}

/// Hand the actual caller its exact root before relinquishing publication.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 09474cc280615d9f479ccd5ba38d05e499942b06a8585a6c264c032c6bcf3cba Supply the actual publication capability to protect_consumer and serialize its caller reference.
pub(crate) fn protect_report_consumer(
    report: &mut Value,
    publication: Option<&crate::retention::Publication>,
    consumer: Option<&str>,
) -> Result<(), String> {
    use crate::verified_lifecycle as policy;
    let protected = policy::protect_consumer(consumer, publication, |p, c| p.protect_consumer(c))?;
    policy::with_pending(protected, (), |(consumer, original)| {
        report["report_consumer"] = value!({"schema":"chrono-retention-consumer/v1",
            "consumer":consumer,"purpose":"Lifecycle caller consumes producer original and declared receipt closure",
            "originals":[original]});
        Ok(())
    })
}

/// The schema's declared input paths, shared by automatic originals and final
/// reports. Neither directory scans nor recursive JSON guesses define edges.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 534bec42313914775cfdb7e9d2ce485bb7ce8bcde2b90c9b00003b36aaf22e26 Read JSON slots selected by retained_pointers, recovery_bindings, recovery_pointers, owner_stage and drain_sources and sort and deduplicate native paths.
pub(crate) fn original_paths(root: &Path, report: &Value) -> Result<Vec<String>, String> {
    use crate::verified_lifecycle as policy;
    let mut originals = Vec::new();
    let checked_path = |path: &str| state_path(root, path).map(|_| path.to_owned());
    originals.extend(
        report["complete_inventory"]["path"]
            .as_str()
            .map(checked_path)
            .transpose()?,
    );
    let mut inputs = Vec::new();
    collect_inputs(report, &mut inputs)?;
    policy::recover_entries(&mut originals, inputs.len(), |paths, i| {
        let input = &inputs[i];
        policy::retained_binding(&input.schema, input.source_root == root, &input.format)?;
        state_path(root, &input.path)?;
        paths.push(input.path.clone());
        Ok::<_, String>(paths)
    })?;
    originals.extend(
        policy::recovery_bindings()
            .into_iter()
            .filter_map(|binding| report[binding]["path"].as_str().map(str::to_owned)),
    );
    originals.extend(
        policy::owner_stage(report["schema"].as_str(), report["stage_result"].as_str())?
            .map(checked_path)
            .transpose()?,
    );
    originals.extend(
        policy::recovery_pointers()
            .into_iter()
            .filter_map(|pointer| {
                report
                    .pointer(pointer)
                    .and_then(Value::as_str)
                    .map(str::to_owned)
            }),
    );
    originals.extend(
        policy::result_back_reference(report["schema"].as_str(), report["report_path"].as_str())
            .map(str::to_owned),
    );
    let passes = [report, &report["post_use_cleanup"]];
    originals.extend(
        policy::drain_sources()
            .into_iter()
            .flat_map(|(post, field)| {
                passes[usize::from(post)][field]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|item| item["receipt"]["path"].as_str().map(str::to_owned))
            }),
    );
    originals.sort();
    originals.dedup();
    Ok(originals)
}

/// The actual result handoff or exclusive lifecycle reconciliation owns this
/// release. It does not manufacture a missing command result.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ceacc20bb2dce30d6aa56c4f32452ed8fa745ed1b80c1a8f7e80dab2feb46c50 Provide optional native paths, checked state access and inventory reference writes to with_pending.
pub(crate) fn release_managed_process_original(root: &Path, report: &Value) -> Result<(), String> {
    use crate::verified_lifecycle as policy;
    policy::with_pending(
        report["managed_process_original"]["path"].as_str(),
        (),
        |path| {
            state_path(root, path)?;
            policy::with_pending(
                crate::retention::Inventory::adopted(root)?,
                (),
                |inventory| inventory.reference_paths(&format!("recovery:{path}"), &[]),
            )
        },
    )
}

/// Attach recovery inputs before the domain releases a use token or returns
/// an original which its still-unpublished report must consume.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f164d1937f9a082a0e8bba0a2afb3a0be981a6e9edc2b590250747c0e4527b46 Forward native report and root references without an existing retention role.
pub fn bind_report_inputs(root: &Path, report: &Value) -> Result<(), String> {
    bind_report_inputs_for_consumer(root, report, None)
}

/// Complete an existing domain's report handoff without admitting new readers.
#[cfg(not(verus_keep_ghost))]
// verus-boundary fbddbe579b60c892b671f7f0f1aa00aea6a191748df39de9202825168e5ee03e Supply inventory acquisition, the report address and native dependency writes to with_pending and bind_result_dependencies.
pub(crate) fn bind_report_inputs_for_consumer(
    root: &Path,
    report: &Value,
    consumer: Option<&str>,
) -> Result<(), String> {
    use crate::verified_lifecycle as policy;
    policy::with_pending(
        crate::retention::Inventory::adopted(root)?,
        (),
        |inventory| {
            policy::bind_result_dependencies(
                report["report_path"].as_str(),
                |path| inventory.dependencies_paths(path, &original_paths(root, report)?),
                || bind_result_handoffs(&inventory, root, report, consumer),
            )
        },
    )
}

/// The pending result is the ledger's actual reader of its final report.
/// Retention already collects unrooted cycles: neither direction is a root.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 553461becd3d3ee6a192a72cee435784505814cb14687df57636828f7d0454f2 Supply the receipt bytes, SHA-256, JSON fields and dependency writer at each result_fields binding to bind_result_original.
fn bind_result_handoffs(
    inventory: &crate::retention::Inventory,
    root: &Path,
    report: &Value,
    consumer: Option<&str>,
) -> Result<(), String> {
    use crate::verified_lifecycle as policy;
    policy::recover_entries((), policy::RESULT_KINDS, |(), kind| {
        let (_, binding) = policy::result_fields(kind);
        policy::with_pending(report[binding]["path"].as_str(), (), |path| {
            let bytes = state_bytes_for_consumer(root, path, consumer)?;
            policy::bind_result_original(
                report[binding]["sha256"] == sha256(&bytes),
                || json(&bytes),
                |original| original["report_path"] == report["report_path"],
                |original| inventory.dependencies_paths(path, &original_paths(root, original)?),
            )
        })
    })
}

/// A producer terminal result ends its interrupted-operation recovery need.
/// A failed rebind has an explicit resume consumer and keeps that root.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f9930087f081e02592f4cd9a3616ba680a3b8f8c90ca2d4fd738b0969171e98 Bind inventory, original paths and role operations to settle_dependencies and settle_recovery_roles.
pub(crate) fn settle_report(root: &Path, report: &Value) -> Result<(), String> {
    use crate::verified_lifecycle as policy;
    policy::with_pending(
        crate::retention::Inventory::adopted(root)?,
        (),
        |inventory| {
            policy::settle_dependencies(
                report["report_path"].as_str(),
                || original_paths(root, report),
                |path, originals| inventory.dependencies_paths(path, originals),
                || {
                    policy::with_pending(
                        report["complete_inventory"]["receipt"]["path"].as_str(),
                        (),
                        |original| inventory.reference_paths(&format!("recovery:{original}"), &[]),
                    )
                },
                || bind_result_handoffs(&inventory, root, report, None),
                |path| {
                    policy::settle_recovery_roles(
                        report["managed_process_original"]["joined"] == true,
                        report["status"].as_str(),
                        report["operation"].as_str(),
                        || release_managed_process_original(root, report),
                        || inventory.retain_diagnostic_path(path),
                        || inventory.reference_paths(&format!("recovery:{path}"), &[]),
                    )
                },
            )
        },
    )
}
