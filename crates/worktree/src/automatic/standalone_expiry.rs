//! Roll the registered worktree report directory when no shared original owner is installed.
//! Current Git source, inherited directory leases and enrollment references take precedence.
use vstd::prelude::*;

verus! {
/// The observed document belongs to this publisher and this report address.
pub fn report_owner_matches(schema: &str, root_matches: bool,
    expected_path: &str, recorded_path: &str, expected_token: &str, recorded_token: &str,
    named: &str, recorded: &str) -> (matched: bool)
    ensures matched == (schema@ == "chrono-worktree-report/v1"@ && root_matches
        && expected_path@ == recorded_path@ && expected_token@ == recorded_token@
        && named@ == recorded@),
{
    schema == "chrono-worktree-report/v1" && root_matches
        && expected_path == recorded_path
        && expected_token == recorded_token
        && named == recorded
}
pub fn decimal_field(bytes:&[u8]) -> (valid:bool)
    ensures valid == (bytes.len()>0 && forall|i:int| 0<=i<bytes.len() ==> 48 <= #[trigger] bytes@[i] <= 57),
{
    if bytes.is_empty() {return false;}
    let mut i=0usize;
    while i<bytes.len()
        invariant 0<=i<=bytes.len(), forall|j:int| 0<=j<i ==> 48 <= #[trigger] bytes@[j] <= 57,
        decreases bytes.len()-i,
    {
        if bytes[i]<48 || bytes[i]>57 { return false; }
        i+=1;
    }
    true
}

pub fn report_fields(operation:&str,pid:&[u8],clock:&[u8],sequence:&[u8]) -> (ok:bool)
    ensures ok == (operation@ != ""@ && pid.len()>0 && clock.len()>0 && sequence.len()>0 &&
        (forall|i:int| 0<=i<pid.len() ==> 48 <= #[trigger] pid@[i] <= 57) &&
        (forall|i:int| 0<=i<clock.len() ==> 48 <= #[trigger] clock@[i] <= 57) &&
        (forall|i:int| 0<=i<sequence.len() ==> 48 <= #[trigger] sequence@[i] <= 57)),
{
    operation!="" && decimal_field(sequence) && decimal_field(clock) && decimal_field(pid)
}

pub fn report_bytes<F:FnOnce()->Result<u64,String>>(file:bool,len:u64,measure:F)
    -> (out:Result<u64,String>)
    requires measure.requires(()),
    ensures if file { out==Ok(len) } else { measure.ensures((),out) },
{
    if file { Ok(len) } else { measure() }
}

pub fn report_member(suffix:&str,current:bool) -> (ok:bool)
    ensures ok == (!current && (suffix@ == ".json"@ || suffix@ == ".json.intent.json"@ ||
        suffix@ == ".json.fetch-intent.json"@ || suffix@ == ".json.inventory.jsonl"@ ||
        suffix@ == ".json.process"@)),
{
    !current && (suffix==".json" || suffix==".json.intent.json" || suffix==".json.fetch-intent.json"
        || suffix==".json.inventory.jsonl" || suffix==".json.process")
}

pub fn recognized_attachment(path:bool,root:bool,schema:bool) -> (valid:bool)
    ensures valid == (path && root && schema),
{
    path && root && schema
}

pub fn inventory_binding<F:FnOnce()->Result<(bool,bool),String>>(path:bool,read:F) -> (out:Result<bool,String>)
    requires read.requires(()),
    ensures if !path {out==Ok(false)} else {match out {
        Err(e)=>read.ensures((),Err(e)),
        Ok(ok)=>exists|digest:bool,length:bool| #[trigger] read.ensures((),Ok((digest,length))) && ok==(digest && length),
    }},
{
    if !path {return Ok(false);}
    let (digest,length)=read()?;
    Ok(digest && length)
}

pub fn attachment_address(report:bool,state_leaf:bool) -> (eligible:bool)
    ensures eligible == (report || state_leaf),
{
    report || state_leaf
}

pub fn managed_result(address:bool,joined:bool) -> (ok:bool)
    ensures ok == (address && joined),
{
    address && joined
}

fn authenticated_result<T,E,F:FnOnce()->Result<T,E>>(same_digest:bool,decode:F)
    -> (out:Result<Option<T>,E>)
    requires decode.requires(()),
    ensures if !same_digest { out==Ok(None) } else { match out {
        Ok(Some(data)) => decode.ensures((),Ok(data)),
        Err(e) => decode.ensures((),Err(e)),
        Ok(None) => false,
    } },
{
    if !same_digest { return Ok(None); }
    Ok(Some(decode()?))
}

pub fn result_bytes<T,E>(read:Result<T,(bool,E)>) -> (out:Result<Option<T>,E>)
    ensures out == match read {
        Ok(bytes)=>Ok(Some(bytes)), Err((true,_))=>Ok(None), Err((false,e))=>Err(e),
    },
{
    match read { Ok(bytes)=>Ok(Some(bytes)), Err((true,_))=>Ok(None), Err((false,e))=>Err(e) }
}

pub fn restore_shared<T,L,E>(outcome:Result<T,E>,guard:&mut Option<L>,shared:Result<L,E>)
    -> (out:Result<T,E>)
    ensures match shared {
        Ok(lease)=>*final(guard)==Some(lease) && out==outcome,
        Err(e)=>*final(guard)==*old(guard) && out==Err(e),
    },
{
    *guard=Some(shared?);
    outcome
}

pub fn add_dependency(missing_intent:bool,receipt:bool) -> (needed:bool)
    ensures needed == (missing_intent && receipt),
{
    missing_intent && receipt
}

pub fn directory_effect<F:FnOnce()->Result<bool,String>>(lease:Result<(),String>,same:F)
    -> (out:Result<(),String>)
    requires same.requires(()),
    ensures match lease {
        Err(e)=>out==Err(e),
        Ok(())=>match out {
            Ok(())=>same.ensures((),Ok(true)),
            Err(e)=>same.ensures((),Err(e)) || (same.ensures((),Ok(false)) &&
                e@=="managed original directory identity changed"@),
        },
    },
{
    lease?;
    if !same()? {return Err("managed original directory identity changed".to_string());}
    Ok(())
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    time::{SystemTime, UNIX_EPOCH},
};

#[cfg(not(verus_keep_ghost))]
struct Original {
    identity: String,
    bytes: u64,
    written: u64,
    dependencies: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3cefee18c54d67a8cdf81347cc40f31b0fe019ef0ba456969f738760cd7812c4 Pass native filename slices to report_fields and decimal_field.
pub fn name_token(name: &str) -> Option<(&str, &str)> {
    let (token, _) = name.split_once(".json")?;
    let mut fields = token.rsplitn(4, '-');
    let sequence = fields.next()?;
    let clock = fields.next()?;
    let pid = fields.next()?;
    let operation = fields.next()?;
    if !report_fields(
        operation,
        pid.as_bytes(),
        clock.as_bytes(),
        sequence.as_bytes(),
    ) {
        return None;
    }
    Some((token, operation))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a9d4e5a958e37ce9ac57548016fb58c741636eb4c48d82475da2efdec387e30b Read lstat identity and write time and use report_bytes for file and directory measurement.
fn capture(root: &Path, relative: &str, dependencies: Vec<String>) -> Result<Original, String> {
    let path = no_symlink_parents(root, relative)?;
    let metadata = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
    if !metadata.is_file() && !metadata.is_dir() {
        return Err(format!(
            "report member is not a physical file/directory: {relative}"
        ));
    }
    let written = metadata
        .modified()
        .map_err(|e| e.to_string())?
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_secs();
    Ok(Original {
        identity: crate::artifact_disposal::identity(&path)?,
        bytes: report_bytes(metadata.is_file(), metadata.len(), || {
            Ok(crate::artifact_disposal::artifact_footprint(&path)?.logical_bytes)
        })?,
        written,
        dependencies,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 25fdb4058cfb0137d4fcae223a6b1647bfafb3f7d182cdf2e5da0ab361c40e42 Decode the native report strings and call report_owner_matches with exact addresses and root.
fn recognized_report(
    root: &Path,
    address: &str,
    token: &str,
    operation: &str,
    value: &Value,
) -> bool {
    let (Some(schema), Some(recorded_path), Some(recorded_token), Some(recorded_operation)) = (
        value["schema"].as_str(),
        value["report_path"].as_str(),
        value["lock_reason"].as_str(),
        value["operation"].as_str(),
    ) else {
        return false;
    };
    report_owner_matches(
        schema,
        value["source_root"] == value!(root),
        address,
        recorded_path,
        token,
        recorded_token,
        operation,
        recorded_operation,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9b2d79c2557718b6e3b10b32559658e9c1a3bc0aefd8e1a3d07860807964f420 Use managed_use_fields for the six inputs to binds_use_intent.
fn use_binding(value: &Value) -> Option<crate::verified_lifecycle::ManagedUseBinding<'_>> {
    let process = &value["managed_process_original"];
    crate::verified_lifecycle::managed_use_fields(
        value["schema"].as_str(),
        value["path"].as_str(),
        value["operation"].as_str(),
        value["report_path"].as_str(),
        process["path"].as_str(),
        process["joined"].as_bool(),
    )
}

/// A sidecar has the report's actual receipt, or its own identity-bound operation record.
/// Undeclared foreign files in either business directory never enter the disposal set.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 472004087da999c66d6947bab544a44c13ea0ef27ca08644a37bdc5c2458274f Bind inventory_binding, recognized_attachment, loaded_index, managed_result, result_bytes, authenticated_result and binds_use_intent to exact paths, original bytes and receipts.
pub fn related_file(
    root: &Path,
    report_path: &str,
    report: &Value,
    state: &str,
    path: &str,
) -> Result<bool, String> {
    let p = no_symlink_parents(root, path)?;
    let name = Path::new(report_path)
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("invalid report name")?;
    if path == format!("{report_path}.inventory.jsonl") {
        let binding = &report["complete_inventory"];
        return inventory_binding(binding["path"] == path, || {
            let digest = binding["receipt"]["sha256"]
                .as_str()
                .ok_or("inventory receipt lacks digest")?;
            let (actual, bytes) = crate::document::file_identity(&p)?;
            Ok((actual == digest, binding["byte_length"] == bytes))
        });
    }
    if path == format!("{state}birth-{name}") {
        let value = crate::document::json(&fs::read(&p).map_err(|e| e.to_string())?)?;
        return Ok(recognized_attachment(
            value["report_path"] == report_path,
            value["source_root"] == value!(root),
            value["schema"] == "chrono-worktree-report/v1",
        ));
    }
    if !attachment_address(
        path.starts_with(&format!("{report_path}.")),
        path.strip_prefix(state)
            .is_some_and(|s| !s.contains('/') && s.ends_with(name)),
    ) {
        return Ok(false);
    }
    let bindings = [
        "managed_use_receipt",
        "managed_use_intent",
        "main_cache_release",
        "cache_intent",
        "terminal_receipt",
    ];
    if let Some(i) =
        super::producer::loaded_index(bindings.len(), |i| report[bindings[i]]["path"] == path)
    {
        return Ok(report[bindings[i]]["sha256"]
            .as_str()
            .is_some_and(|digest| {
                crate::document::file_identity(&p).is_ok_and(|(hash, _)| hash == digest)
            }));
    }
    let value = crate::document::json(&fs::read(&p).map_err(|e| e.to_string())?)?;
    if path == format!("{state}use-intent-{name}") {
        let result = &report["managed_use_receipt"];
        let result_path = format!("{state}use-{name}");
        if !managed_result(
            result["path"] == result_path,
            report["managed_process_original"]["joined"] == true,
        ) {
            return Ok(false);
        }
        let result_file = no_symlink_parents(root, &result_path)?;
        let Some(bytes) = result_bytes(
            fs::read(&result_file)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )?
        else {
            return Ok(false);
        };
        let Some(original) =
            authenticated_result(result["sha256"] == crate::document::sha256(&bytes), || {
                crate::document::json(&bytes)
            })?
        else {
            return Ok(false);
        };
        let (Some(intent), Some(completed)) = (use_binding(&value), use_binding(&original)) else {
            return Ok(false);
        };
        return Ok(
            original["managed_process_original"] == report["managed_process_original"]
                && crate::verified_lifecycle::binds_use_intent(
                    &intent,
                    &completed,
                    report_path,
                    &format!("{report_path}.process"),
                ),
        );
    }
    Ok(recognized_attachment(
        value["report_path"] == report_path,
        value["source_root"] == value!(root),
        value["schema"]
            .as_str()
            .is_some_and(|s| s.starts_with("chrono-worktree-")),
    ))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 66944d119333fa78255975d42cdffcf5d4c322ec9c0bebade8f9ece7bb4e6b5f Observe shared ownership, exclusive admission and the locked result, then apply restore_shared with the actual reacquisition outcome.
pub(super) fn expire(
    r: &mut Runner,
    token: &str,
    inputs: &PolicyInputs,
    observation: &Observation<'_>,
    current: &Value,
) -> Result<Option<Value>, String> {
    let root = &inputs.policy.coordinator_root;
    if root
        .join(crate::retention::POLICY_PATH)
        .try_exists()
        .map_err(|e| e.to_string())?
    {
        return Ok(None);
    }
    let keep = inputs
        .policy
        .terminal_history
        .as_ref()
        .map_or(86_400, |policy| policy.keep_seconds);
    let prefix = r.config.report_directory.clone();
    let state = &inputs.policy.state_directory;
    let directory = no_symlink_parents(root, prefix.trim_end_matches('/'))?;
    // Only our own shared lease is handed over. If any other invocation is live
    // the exclusive attempt fails and the next scheduled round handles expiry.
    drop(r.report_guard.take());
    let exclusive = crate::ownership::DirectoryLease::acquire(&directory, true, None)?;
    let result = if let Some(lease) = exclusive {
        let result = expire_locked(
            r,
            token,
            inputs,
            observation,
            current,
            keep,
            &prefix,
            state,
            &directory,
            &lease,
        );
        drop(lease);
        result
    } else {
        Ok(Some(
            value!({"status":"active-publishers","removed_files":0}),
        ))
    };
    restore_shared(
        result,
        &mut r.report_guard,
        crate::ownership::DirectoryLease::shared(&directory),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 00bebb9beb2a6cee331ed9e27d7cafc2f99e7013be1b139f120e9f473a56a593 Read the coordinator's published history under the report lease. Use snapshot_at and replay_entries to keep original failures independently of today's scope.
fn retired_dependencies(
    observation: &Observation<'_>,
    protected: &mut BTreeSet<String>,
) -> Result<(), String> {
    use super::retirement::{Entries, walk_directory};
    use crate::verified_lifecycle::{replay_entries, require_match};
    let history = no_symlink_parents(observation.directory, "retired-enrollments")?;
    if retirement::absent(&history)? {
        return Ok(());
    }
    let entries = fs::read_dir(history).map_err(|e| e.to_string())?;
    walk_directory(Entries(entries), protected, |paths, item| {
        let item = item.map_err(|e| e.to_string())?;
        require_match(
            item.file_type().map_err(|e| e.to_string())?.is_dir(),
            "unexpected historical member",
        )?;
        let directory = item.path();
        let read = |name: &str| {
            let file = no_symlink_parents(&directory, name)?;
            crate::ownership::identity(&file)?;
            fs::read(file).map_err(|e| e.to_string())
        };
        let handoff = json(&read("handoff.json")?)?;
        let path = Path::new(
            handoff["path"]
                .as_str()
                .ok_or("historical path unavailable")?,
        );
        require_match(
            handoff["schema"] == "chrono-worktree-historical-registration/v1"
                && historical_directory(observation.directory, path)? == directory
                && handoff["directory_id"] == directory_id(&directory)?
                && handoff["coordinator_root"]
                    == value!(observation.inputs.policy.coordinator_root)
                && handoff["root_id"] == directory_id(&observation.inputs.policy.coordinator_root)?
                && handoff["common_id"] == directory_id(&observation.inputs.common)?
                && handoff["ledger_sha256"] == sha256(&read("ledger.json")?)
                && handoff["owner_sha256"] == sha256(&read("owner.json")?),
            "unverified historical dependencies",
        )?;
        let ledger = observation
            .snapshot_at(path, directory)?
            .ok_or("historical dependencies unavailable")?;
        require_match(
            ledger.entries.len() == 1
                && ledger.entries[0].path == path
                && handoff["admission_id"] == value!(ledger.admission_id)
                && handoff["failure"].is_null() == ledger.entries[0].attempts.is_empty(),
            "invalid historical registration",
        )?;
        let attempts = &ledger.entries[0].attempts;
        replay_entries(paths, attempts.len(), |paths, i| {
            let report = attempts[i]
                .receipt
                .as_ref()
                .ok_or("unsealed historical attempt")?;
            let failure = &handoff["failure"];
            let intent: Receipt =
                serde_json::from_value(failure["intent"].clone()).map_err(|e| e.to_string())?;
            require_match(
                failure["receipt"] == value!(report)
                    && report.path == attempts[i].path
                    && intent.path == format!("{}.intent.json", report.path),
                "historical failure dependency changed",
            )?;
            // Protect both originals even when the report that normally supplies
            // this dependency is itself no longer readable.
            paths.insert(report.path.clone());
            paths.insert(intent.path);
            Ok::<_, String>(paths)
        })
    })?;
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4948f5de0c0d2e363bb200eed7266a04c3f3c0ea616e5fa249833b1d6b79f953 Use replay_entries, walk_directory, report_member, expired_original and directory_effect to protect current and referenced originals and dispose sidecars first.
fn expire_locked(
    r: &mut Runner,
    token: &str,
    inputs: &PolicyInputs,
    observation: &Observation<'_>,
    current: &Value,
    keep: u64,
    prefix: &str,
    state: &str,
    directory: &Path,
    lease: &crate::ownership::DirectoryLease,
) -> Result<Option<Value>, String> {
    let root = &inputs.policy.coordinator_root;
    let mut protected = BTreeSet::new();
    retired_dependencies(observation, &mut protected)?;
    if let Some(history) = observation.history {
        protected.extend(
            history
                .records
                .values()
                .flatten()
                .flat_map(|record| record.paths.iter().cloned()),
        );
    }
    protected.insert(
        current["report_path"]
            .as_str()
            .ok_or("missing current report path")?
            .to_owned(),
    );
    let mut incomplete = false;
    let paths = observation.enrollment_paths_observed(|_| incomplete = true)?;
    if incomplete {
        return Err("incomplete enrollment inventory; preserve reports".into());
    }
    use super::inventory::inventory_pass;
    use super::retirement::{Entries, walk_directory};
    use crate::verified_lifecycle::replay_entries;
    let (protected, _) = replay_entries(
        (protected, &mut *r),
        paths.len(),
        |(mut protected, r), i| {
            let path = &paths[i];
            let owner = Manager::open_metadata(
                r,
                root,
                &inputs.config_path,
                &inputs.anchor_config_bytes,
                token,
                &path,
                false,
                false,
                false,
            )?
            .ok_or("enrollment unavailable")?;
            protected.extend(
                owner
                    .originals()
                    .original_paths(&owner.ledger, |e| owner.policy_binding(e).map(|_| ()))?,
            );
            Ok::<_, String>((protected, r))
        },
    )?;
    let entries = fs::read_dir(directory).map_err(|e| e.to_string())?;
    let (originals, report_members) = walk_directory(
        Entries(entries),
        (BTreeMap::new(), Vec::new()),
        |(originals, mut report_members), entry| {
            let entry = entry.map_err(|e| e.to_string())?;
            let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
                return Ok((originals, report_members));
            };
            let Some((report_token, operation)) = name_token(&name) else {
                return Ok((originals, report_members));
            };
            let path = format!("{prefix}{name}");
            let address = format!("{prefix}{report_token}.json");
            // These suffixes are allocated by the worktree publisher. The report directory
            // is its explicit business directory. A crash may leave any prefix of a report.
            let suffix = &name[report_token.len()..];
            if report_member(suffix, address == current["report_path"])
                && (entry.file_type().map_err(|e| e.to_string())?.is_file()
                    || (suffix == ".json.process"
                        && entry.file_type().map_err(|e| e.to_string())?.is_dir()))
            {
                report_members.push((path.clone(), address));
            }
            if name != format!("{report_token}.json")
                || path == current["report_path"]
                || !entry.file_type().map_err(|e| e.to_string())?.is_file()
            {
                return Ok((originals, report_members));
            }
            let bytes = fs::read(entry.path()).map_err(|e| e.to_string())?;
            // An interrupted publication has no terminal owner evidence. It never authorizes a sidecar.
            let Ok(report) = crate::document::json(&bytes) else {
                return Ok((originals, report_members));
            };
            if !recognized_report(root, &path, report_token, operation, &report) {
                return Ok((originals, report_members));
            }
            let mut dependencies = crate::recovery::original_paths(root, &report)?;
            if add_dependency(
                report["managed_use_intent"].is_null(),
                report["managed_use_receipt"]["path"].is_string(),
            ) {
                dependencies.push(format!("{state}use-intent-{name}"));
            }
            let birth = format!("{state}birth-{name}");
            if root.join(&birth).try_exists().map_err(|e| e.to_string())? {
                dependencies.push(birth);
            }
            let mut originals =
                replay_entries(originals, dependencies.len(), |mut originals, i| {
                    let dep = &dependencies[i];
                    if originals.contains_key(dep) {
                        return Ok::<_, String>(originals);
                    }
                    let source = no_symlink_parents(root, dep)?;
                    if source.try_exists().map_err(|e| e.to_string())?
                        && fs::symlink_metadata(&source)
                            .map_err(|e| e.to_string())?
                            .is_file()
                        && related_file(root, &path, &report, state, dep)?
                    {
                        originals.insert(dep.clone(), capture(root, dep, vec![])?);
                    }
                    Ok(originals)
                })?;
            originals.insert(path.clone(), capture(root, &path, dependencies)?);
            Ok((originals, report_members))
        },
    )?;
    let originals = replay_entries(originals, report_members.len(), |mut originals, i| {
        let (path, parent) = &report_members[i];
        if path != parent {
            if let Some(record) = originals.get_mut(parent) {
                record.dependencies.push(path.clone());
            }
        }
        if !originals.contains_key(path) {
            originals.insert(path.clone(), capture(root, path, vec![])?);
        }
        Ok::<_, String>(originals)
    })?;
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_secs();
    let (protected, _) = inventory_pass(
        (protected, originals.iter()),
        originals.len(),
        |(mut protected, mut entries), _| {
            let (path, item) = entries.next().unwrap();
            if !crate::verified_lifecycle::expired_original(item.written, now, keep, false) {
                protected.insert(path.clone());
            }
            (protected, entries)
        },
    );
    let protected = protect_dependencies(protected, |path| {
        originals.get(path).map(|o| o.dependencies.as_slice())
    })?;
    // Sidecars first. A failed subset remains attributable to its original report on retry.
    let (mut expired, _) = inventory_pass(
        (Vec::new(), originals.iter()),
        originals.len(),
        |(mut expired, mut entries), _| {
            let (path, item) = entries.next().unwrap();
            if crate::verified_lifecycle::expired_original(
                item.written,
                now,
                keep,
                protected.contains(path),
            ) {
                expired.push((path, item));
            }
            (expired, entries)
        },
    );
    expired.sort_by_key(|(_, record)| !record.dependencies.is_empty());
    if !expired.is_empty() {
        crate::artifact_disposal::source_safe(r, root, prefix.trim_end_matches('/'))?;
        crate::artifact_disposal::source_safe(r, root, state.trim_end_matches('/'))?;
    }
    let (removed, bytes) = replay_entries((0usize, 0u64), expired.len(), |(removed, bytes), i| {
        let (path, record) = expired[i];
        if record.identity.ends_with(":directory") {
            let physical = no_symlink_parents(root, path)?;
            crate::artifact_disposal::dispose(
                root,
                std::slice::from_ref(path),
                std::slice::from_ref(&physical),
                &mut value!({"artifact_disposals":[]}),
                || {
                    directory_effect(lease.stable(), || {
                        Ok(crate::artifact_disposal::identity(&physical)? == record.identity)
                    })
                },
            )?;
        } else {
            crate::artifact_disposal::dispose_entry(root, path, &record.identity, || {
                lease.stable()
            })?;
        }
        Ok::<_, String>((
            removed + 1,
            crate::artifact_disposal::add_measure(
                bytes,
                record.bytes,
                "expired report byte count overflow",
            )?,
        ))
    })?;
    Ok(Some(
        value!({"status":"rotated","keep_seconds":keep,"removed_files":removed,"removed_bytes":bytes}),
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d39a15f4bbd11e8c60d13e0fdbceb6c9b2bb077f7eef7c2354f374185adf7490 Use scan_tree and inventory_pass to follow only newly inserted native set members through the original dependency graph.
pub fn protect_dependencies<'a>(
    protected: BTreeSet<String>,
    dependencies: impl Fn(&str) -> Option<&'a [String]>,
) -> Result<BTreeSet<String>, String> {
    use crate::artifact_disposal::Batches;
    let stack = Batches(vec![protected.iter().cloned().collect::<Vec<_>>()]);
    let result = super::producer::rolling::scan_tree(stack, protected, |protected, path| {
        let children = dependencies(&path).unwrap_or_default();
        let (protected, batch) = super::inventory::inventory_pass(
            (protected, Vec::new()),
            children.len(),
            |(mut protected, mut batch), i| {
                if protected.insert(children[i].clone()) {
                    batch.push(children[i].clone());
                }
                (protected, batch)
            },
        );
        Ok::<_, std::convert::Infallible>(Some((protected, (!batch.is_empty()).then_some(batch))))
    });
    result
        .unwrap()
        .ok_or_else(|| "report dependency scan interrupted".to_string())
}
