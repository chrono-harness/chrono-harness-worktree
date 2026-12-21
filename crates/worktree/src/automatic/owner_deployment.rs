//! Selected coordinator bytes change only under original affected enrollment EX leases.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

fn host_program(absolute:bool,component:bool) -> (join:bool)
    ensures join==(!absolute && component),
{ !absolute && component }


fn deployment_source(main:bool,held:bool) -> (ok:bool)
    ensures ok==(main && held),
{ main && held }

fn deployment_enrollment(cache:bool,status:&str,terminal:bool) -> (ok:bool)
    ensures ok==(cache && status@=="active"@ && !terminal),
{ cache && status=="active" && !terminal }

fn deployment_namespace(coordinator:bool,common:bool,foreign:bool) -> (ok:bool)
    ensures ok==(coordinator && common && !foreign),
{ coordinator && common && !foreign }

pub fn inventory_entry(enrolled:bool,locked:bool,prunable:bool) -> (out:Result<(),bool>)
    ensures if !enrolled {out==Err::<(),bool>(false)}
        else if locked || prunable {out==Err::<(),bool>(true)}
        else {out.is_ok()},
{
    if !enrolled {return Err(false);}
    if locked || prunable {return Err(true);}
    Ok(())
}

fn deployment_reference(branch:bool,local:bool,detached:bool) -> (out:Result<bool,&'static str>)
    ensures if branch && local && !detached {out==Ok::<bool,&str>(true)}
        else if !branch && detached {out==Ok::<bool,&str>(false)}
        else {out==Err::<bool,&str>("owner deployment checkout reference is unknown")},
{
    if branch && local && !detached {Ok(true)}
    else if !branch && detached {Ok(false)}
    else {Err("owner deployment checkout reference is unknown")}
}

fn stage_origin(schema:&str,status:&str,config:bool,clean:bool,commit:bool,root:bool) -> (ok:bool)
    ensures ok==(schema@=="chrono-bootstrap-result/v1"@ && status@=="passed"@ && config && clean && commit && root),
{ schema=="chrono-bootstrap-result/v1" && status=="passed" && config && clean && commit && root }

pub fn settle_adoption<G,W,S>(guard:Result<G,String>,write:W,settle:S) -> (out:Result<G,String>)
    where W:FnOnce()->Result<(),String>, S:FnOnce()->Result<(),String>,
    requires guard.is_ok() ==> write.requires(()), settle.requires(()),
    ensures match guard {
        Err(e)=>out==Err::<G,String>(e),
        Ok(g)=>(out.is_err() && write.ensures((),Err(out->Err_0))) ||
            (write.ensures((),Ok(())) && match out {Err(e)=>settle.ensures((),Err(e)),Ok(t)=>t==g && settle.ensures((),Ok(()))}),
    },
{
    let retained=guard?;
    write()?;
    settle()?;
    Ok(retained)
}


fn adoption_scope(consumer:bool,inside:bool) -> (ok:bool)
    ensures ok==(!consumer || inside),
{ !consumer || inside }

pub fn adoption_matches<F>(digest:bool,equal:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires digest ==> equal.requires(()),
    ensures if digest {equal.ensures((),out)} else {out==Ok::<bool,String>(false)},
{ Ok(digest && equal()?) }

fn valid_owner_input(absolute:bool,directory:bool,bin:bool) -> (valid:bool)
    ensures valid==(absolute && directory && bin),
{ absolute && directory && bin }

pub fn selected_owner<F>(commit:Option<bool>,installed:bool,read:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires commit!=Some(false) && installed ==> read.requires(()),
    ensures if commit==Some(false) {out==Ok::<bool,String>(false)}
        else if installed {read.ensures((),out)}
        else {out==Ok::<bool,String>(true)},
{
    if let Some(false)=commit {return Ok(false);}
    if installed {read()} else {Ok(true)}
}

fn publication_matches<F>(header:bool,stage:bool,installed:bool,verify:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<bool,String>,
    requires header && stage && installed ==> verify.requires(()),
    ensures if header && stage && installed {verify.ensures((),out)}
        else {out==Ok::<bool,String>(false)},
{ Ok(header && stage && installed && verify()?) }

pub fn adopted_original<I,S>(publication:bool,installed:bool,previous:bool,image:I,slot:S)
    -> (out:Result<bool,String>)
    where I:FnOnce()->Result<bool,String>, S:FnOnce()->Result<bool,String>,
    requires publication && installed && previous ==> image.requires(()), slot.requires(()),
    ensures if !publication || !installed || !previous {out==Ok::<bool,String>(false)}
        else {(out.is_err() && image.ensures((),Err(out->Err_0))) ||
            (out==Ok::<bool,String>(false) && image.ensures((),Ok(false))) ||
            (image.ensures((),Ok(true)) && slot.ensures((),out))},
{ Ok(publication && installed && previous && image()? && slot()?) }

pub fn replace_prepared<F>(same:bool,rename:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires same ==> rename.requires(()),
    ensures if same {rename.ensures((),out)}
        else {out.is_err() && out->Err_0@=="prepared publication owner changed"@},
{
    if !same {return Err("prepared publication owner changed".to_string());}
    rename()
}

fn qualified_stage<T,F>(complete:bool,read:F) -> (out:Result<Option<T>,String>)
    where F:FnOnce()->Result<T,String>,
    requires complete ==> read.requires(()),
    ensures if complete {match out {
        Err(e)=>read.ensures((),Err(e)), Ok(Some(t))=>read.ensures((),Ok(t)), Ok(None)=>false,
    }} else {out==Ok::<Option<T>,String>(None)},
{ if complete {Ok(Some(read()?))} else {Ok(None)} }

fn absent_pair<T,M>(known:bool,target:T,metadata:M) -> (out:Result<bool,String>)
    where T:FnOnce()->Result<bool,String>, M:FnOnce()->Result<bool,String>,
    requires known ==> target.requires(()), metadata.requires(()),
    ensures if !known {out==Ok::<bool,String>(false)}
        else {(out.is_err() && target.ensures((),Err(out->Err_0))) ||
            (out==Ok::<bool,String>(false) && target.ensures((),Ok(false))) ||
            (target.ensures((),Ok(true)) && metadata.ensures((),out))},
{ Ok(known && target()? && metadata()?) }


pub fn known_absent_enrollment(cache_only: bool, kind: &str) -> (known: bool)
    ensures known == (!cache_only && (kind@ == "birth"@ || kind@ == "import"@)),
{
    !cache_only && (kind == "birth" || kind == "import")
}

pub fn absent_attachment_conflict(path_matches: bool, branch: &str, branch_matches: bool)
    -> (conflict: bool)
    ensures conflict == (path_matches || (branch@ != "HEAD"@ && branch_matches)),
{
    path_matches || (branch != "HEAD" && branch_matches)
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::verified_owner_publication as publication_policy;

#[cfg(not(verus_keep_ghost))]
const CURRENT_OWNER_SLOT: &str = ".chrono-harness/state/bootstrap-owner-current.json";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8af2b99cbb3231cc5088ef7945c12487377cb74c14add083e421c2304a76a4dc Check owner_adoption_header and adoption_scope before reading the receipt. Use adoption_matches to check the digest before JSON content.
fn adoption_original(
    root: &Path,
    adoption: &Value,
    consumer: Option<&str>,
) -> Result<(Receipt, Value), String> {
    if !publication_policy::owner_adoption_header(adoption["schema"].as_str().unwrap_or_default()) {
        return Err("current owner adoption schema".into());
    }
    let receipt: Receipt = serde_json::from_value(adoption["receipt"].clone())
        .map_err(|e| format!("current owner adoption receipt: {e}"))?;
    if !adoption_scope(
        consumer.is_some(),
        receipt
            .path
            .starts_with(".chrono-harness/state/automatic-cleanup-v2/"),
    ) {
        return Err("current owner adoption receipt outside lifecycle state".into());
    }
    let raw = crate::recovery::state_bytes_for_consumer(root, &receipt.path, consumer)?;
    let mut original = adoption.clone();
    original
        .as_object_mut()
        .ok_or("owner adoption object")?
        .remove("receipt");
    if !adoption_matches(sha256(&raw) == receipt.sha256, || {
        Ok(json(&raw)? == original)
    })? {
        return Err("current owner adoption original changed".into());
    }
    Ok((receipt, original))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 98204cb250ded5935227c648ab06904dcf5be5a068ef6f1b4b9fdf8f467c13ed Forward verified adoption_original and its original paths to the native retained report guard.
fn protect_adoption(
    root: &Path,
    adoption: &Value,
) -> Result<Option<crate::retention::Guard>, String> {
    let (receipt, original) = adoption_original(root, adoption, None)?;
    crate::retention::reference_report(
        root,
        CURRENT_OWNER_SLOT,
        &receipt.path,
        &crate::recovery::original_paths(root, &original)?,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3b5c41053def0b857ea4f8b229598dfa8c603e286be2722746713f555e4409cb Supply native identity, timestamps and lengths around the byte read to stable_observation before hashing.
fn executable_binding(path: &Path) -> Result<Value, String> {
    use std::os::unix::fs::MetadataExt;
    let id = crate::ownership::identity(path)?;
    let before = fs::metadata(path).map_err(|e| e.to_string())?;
    let bytes = fs::read(path).map_err(|e| e.to_string())?;
    let after = fs::metadata(path).map_err(|e| e.to_string())?;
    if !publication_policy::stable_observation(
        &id,
        &crate::ownership::identity(path)?,
        before.len(),
        after.len(),
        before.mtime(),
        after.mtime(),
        before.mtime_nsec(),
        after.mtime_nsec(),
    ) {
        return Err("deployment executable identity changed".into());
    }
    Ok(value!({"identity":id,"sha256":sha256(&bytes),"size":bytes.len()}))
}

// Fixed producer data is checked here before any selected bytes change.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 52b2a1b901b6f3036552649484d45a9de64fd7b10b877410dd6cf300a80fb3b3 Compare native file bytes and the committed Git blob using valid_stage_requirement.
fn stage_registration(
    r: &mut Runner,
    root: &Path,
    head: &str,
    path: &str,
) -> Result<Vec<u8>, String> {
    let bytes = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
    let declared = r.blob(root, head, path)?;
    if !publication_policy::valid_stage_requirement(&publication_policy::StageRequirement::Equal {
        actual: bytes.clone(),
        expected: declared,
    }) {
        return Err(format!(
            "owner stage registration differs from source: {path}"
        ));
    }
    Ok(bytes)
}

// Decoding, serialization, hashing and path/OS observations are interface
// operations. The finite predicates over their results use the required root.
#[cfg(not(verus_keep_ghost))]
// verus-boundary fe0176d0405ebebafafcbe815fc8789d2fa08b9f29f2f1217d0f12ff27e228aa Append the supplied typed StageRequirement and native diagnostic for first_stage_failure.
fn stage_claim(
    checks: &mut Vec<publication_policy::StageCheck>,
    requirement: publication_policy::StageRequirement,
    diagnostic: impl Into<String>,
) {
    checks.push(publication_policy::StageCheck {
        requirement,
        diagnostic: diagnostic.into(),
    });
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a1348dd5882ab9aacbd1f370f088dd8b1eed66b3f4c4f63879470f1af6fdc21f Serialize actual and expected native JSON into an Equal stage_claim.
fn stage_value(
    checks: &mut Vec<publication_policy::StageCheck>,
    actual: &Value,
    expected: &Value,
    diagnostic: impl Into<String>,
) -> Result<(), String> {
    stage_claim(
        checks,
        publication_policy::StageRequirement::Equal {
            actual: serde_json::to_vec(actual).map_err(|e| e.to_string())?,
            expected: serde_json::to_vec(expected).map_err(|e| e.to_string())?,
        },
        diagnostic,
    );
    Ok(())
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct StageToolBinding {
    #[serde(default, deserialize_with = "present_stage_binding")]
    path: Option<String>,
    sha256: String,
    version: String,
    #[serde(default, deserialize_with = "present_stage_binding")]
    allow_relocation: Option<bool>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a1464a464ff1930ef0deffce17f07228815cb8b89d21ddf908ffa7763fdf3b80 Preserve explicitly present typed values by deserializing before wrapping them in Some.
fn present_stage_binding<'de, D, T>(decoder: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: serde::Deserialize<'de>,
{
    T::deserialize(decoder).map(Some)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8261bd15f0e3ce113cc71722d961682fa842e20ebc0a8bd011bfa6c588ba4a2f Use replay_entries on registered source inputs and recover_entries on actual operations with both original streams. Evaluate typed requirements with first_stage_failure.
fn validate_stage(
    r: &mut Runner,
    root: &Path,
    head: &str,
    profile: &str,
    policy: &Value,
    stage: &Value,
) -> Result<(), String> {
    use publication_policy::StageRequirement as Requirement;
    let mut checks = Vec::new();
    let tree = r.oid(root, &format!("{head}^{{tree}}"))?;
    let observed = value!({"commit":head,"tree":tree,"dirty":false,"error":null});
    stage_value(
        &mut checks,
        &stage["source"],
        &value!({"state":"clean","commit":head,"tree":tree,"before":observed,"after":observed}),
        "owner stage requires its original clean source and no installations",
    )?;
    stage_value(
        &mut checks,
        &stage["installed"],
        &value!([]),
        "owner stage requires its original clean source and no installations",
    )?;
    let projects_path = policy["projects"].as_str().ok_or("owner stage projects")?;
    let entrypoint = policy["entrypoint"]["script"]
        .as_str()
        .ok_or("owner stage producer entrypoint")?;
    let mut paths = vec![profile, projects_path, entrypoint];
    if let Some(path) = policy.get("tool_bindings_registry") {
        paths.push(path.as_str().ok_or("owner stage toolchain registry path")?);
    }
    if let Some(path) = policy.get("owner_upgrade") {
        paths.push(path.as_str().ok_or("owner stage upgrade path")?);
    }
    let (_, registrations, registration_bytes) = crate::verified_lifecycle::replay_entries(
        (&mut *r, serde_json::Map::new(), BTreeMap::new()),
        paths.len(),
        |(r, mut registrations, mut originals), i| {
            let path = paths[i];
            let bytes = stage_registration(r, root, head, path)?;
            registrations.insert(path.into(), value!(sha256(&bytes)));
            originals.insert(path, bytes);
            Ok::<_, String>((r, registrations, originals))
        },
    )?;
    stage_value(
        &mut checks,
        &stage["registrations"],
        &Value::Object(registrations),
        "owner stage execution registrations differ",
    )?;
    if let Some(homes) = policy.get("host_environment") {
        stage_value(
            &mut checks,
            &stage["host_environment"],
            homes,
            "owner stage host environment differs",
        )?;
        for (key, path) in homes.as_object().ok_or("owner stage host environment")? {
            let path = path.as_str().ok_or("owner stage host environment path")?;
            relative_path(path)?;
            // This retained path policy is an existing IO boundary.
            if !path.starts_with(".chrono-harness/") {
                return Err("owner stage host environment must be a host path".into());
            }
            stage_value(
                &mut checks,
                &stage["environment"][key],
                &value!(root.join(path)),
                format!("owner stage producer host environment differs: {key}"),
            )?;
        }
    }
    let registry_bindings;
    let bindings = if let Some(path) = policy.get("tool_bindings_registry") {
        stage_value(
            &mut checks,
            &value!([
                policy.get("tool_bindings").is_some(),
                policy.get("native_platform").is_some()
            ]),
            &value!([false, false]),
            "conflicting owner stage binding declarations",
        )?;
        let path = path.as_str().ok_or("owner stage toolchain registry")?;
        if !path.starts_with(".chrono-harness/ci/") {
            return Err("owner stage toolchain registry must be a CI path".into());
        }
        let registry = json(
            registration_bytes
                .get(path)
                .ok_or("owner stage registry input")?,
        )?;
        stage_value(
            &mut checks,
            &registry["schema"],
            &value!("chrono-bootstrap-toolchains/v1"),
            "owner stage toolchain registry differs",
        )?;
        stage_value(
            &mut checks,
            &registry["rust_toolchain"],
            &policy["rust_toolchain"],
            "owner stage toolchain registry differs",
        )?;
        let system = match std::env::consts::OS {
            "macos" => "Darwin",
            "linux" => "Linux",
            _ => return Err("unsupported owner stage native platform".into()),
        };
        let machine = match (std::env::consts::OS, std::env::consts::ARCH) {
            ("macos", "aarch64") => "arm64",
            (_, arch) => arch,
        };
        let tools = registry["platforms"][format!("{system}/{machine}")]["tools"]
            .as_object()
            .ok_or("missing owner stage native toolchain registration")?;
        registry_bindings = Value::Object(tools.iter().map(|(name, item)| (name.clone(),
            value!({"sha256":item["sha256"],"version":item["version"],"allow_relocation":true}))).collect());
        Some(&registry_bindings)
    } else {
        if policy["require_tool_bindings"] == true {
            let system = match std::env::consts::OS {
                "macos" => "Darwin",
                "linux" => "Linux",
                _ => "unsupported",
            };
            let machine = match (std::env::consts::OS, std::env::consts::ARCH) {
                ("macos", "aarch64") => "arm64",
                (_, arch) => arch,
            };
            stage_value(
                &mut checks,
                &value!(policy.get("tool_bindings").is_some()),
                &value!(true),
                "missing owner stage native binding declarations",
            )?;
            stage_value(
                &mut checks,
                &policy["native_platform"],
                &value!({"system":system,"machine":machine}),
                "missing owner stage native binding declarations",
            )?;
        }
        policy.get("tool_bindings")
    };
    let mut selected = BTreeMap::new();
    if let Some(bindings) = bindings {
        let object = bindings
            .as_object()
            .ok_or("owner stage executable bindings")?;
        let rows = stage["executables"]
            .as_array()
            .ok_or("owner stage executable observations")?;
        stage_value(
            &mut checks,
            &value!(object.keys().collect::<Vec<_>>()),
            &value!(["cargo", "rustc"]),
            "owner stage requires exactly Cargo and rustc bindings",
        )?;
        stage_value(
            &mut checks,
            &value!(rows.len()),
            &value!(2),
            "owner stage requires exactly Cargo and rustc bindings",
        )?;
        for (name, row) in ["cargo", "rustc"].into_iter().zip(rows) {
            let binding: StageToolBinding = serde_json::from_value(bindings[name].clone())
                .map_err(|_| "invalid owner stage executable binding")?;
            stage_claim(
                &mut checks,
                Requirement::Digest {
                    bytes: binding.sha256.as_bytes().to_vec(),
                },
                "invalid owner stage executable binding",
            );
            stage_claim(
                &mut checks,
                Requirement::BindingPath {
                    registry: policy.get("tool_bindings_registry").is_some(),
                    has_path: binding.path.is_some(),
                },
                "invalid owner stage executable binding",
            );
            let path = row["path"].as_str().ok_or("owner stage executable path")?;
            stage_claim(
                &mut checks,
                Requirement::AbsolutePath {
                    bytes: path.as_bytes().to_vec(),
                },
                format!("owner stage executable binding differs: {name}"),
            );
            stage_value(
                &mut checks,
                &row["sha256"],
                &value!(binding.sha256),
                format!("owner stage executable binding differs: {name}"),
            )?;
            stage_value(
                &mut checks,
                &row["version"],
                &value!(binding.version),
                format!("owner stage executable binding differs: {name}"),
            )?;
            stage_claim(
                &mut checks,
                Requirement::Relocation {
                    allowed: binding.allow_relocation.unwrap_or(false),
                    actual: path.as_bytes().to_vec(),
                    declared: binding
                        .path
                        .map(|declared| {
                            root.join(declared)
                                .into_os_string()
                                .into_string()
                                .map(String::into_bytes)
                                .map_err(|_| "owner stage executable UTF-8")
                        })
                        .transpose()?,
                },
                "owner stage executable relocation is not permitted",
            );
            selected.insert(name, path);
        }
        // Keep malformed counts from reaching indexed selection construction.
        if let Some(index) = publication_policy::first_stage_failure(&checks) {
            return Err(checks[index].diagnostic.clone());
        }
        stage_value(
            &mut checks,
            &stage["selection"],
            &value!({"cargo":selected["cargo"],"rustc":selected["rustc"],
                "toolchain":policy["rust_toolchain"],"compiler":selected["rustc"]}),
            "owner stage executable selection differs",
        )?;
        stage_value(
            &mut checks,
            &stage["versions"],
            &value!({"cargo":bindings["cargo"]["version"],"rustc":bindings["rustc"]["version"]}),
            "owner stage executable selection differs",
        )?;
        let mut environment = value!({"RUSTUP_TOOLCHAIN":policy["rust_toolchain"],"RUSTC":selected["rustc"],
            "RUSTC_WRAPPER":"","RUSTC_WORKSPACE_WRAPPER":""});
        if let Some(incremental) = policy.get("rust_incremental") {
            environment["CARGO_INCREMENTAL"] = value!(if incremental
                .as_bool()
                .ok_or("owner stage incremental declaration")?
            {
                "1"
            } else {
                "0"
            });
        }
        for (key, value) in environment.as_object().unwrap() {
            stage_value(
                &mut checks,
                &stage["environment"][key],
                value,
                format!("owner stage compiler environment differs: {key}"),
            )?;
        }
    }
    let projects = json(
        registration_bytes
            .get(projects_path)
            .ok_or("owner stage projects input")?,
    )?;
    let mut actions: BTreeMap<&str, Vec<&Value>> = BTreeMap::new();
    for owner in projects["projects"]
        .as_array()
        .ok_or("owner stage projects")?
        .iter()
        .chain(
            projects["scripts"]
                .as_array()
                .ok_or("owner stage scripts")?,
        )
    {
        for action in owner["actions"]
            .as_object()
            .ok_or("owner stage actions")?
            .values()
        {
            let name = action["operation"]
                .as_str()
                .ok_or("owner stage operation")?;
            actions.entry(name).or_default().push(action);
        }
    }
    let mut sequence = Vec::new();
    if let Some(prerequisites) = policy.get("prerequisites") {
        sequence.extend(
            prerequisites
                .as_array()
                .ok_or("owner stage prerequisites")?
                .iter(),
        );
    }
    sequence.extend(
        policy["operations"]
            .as_array()
            .ok_or("owner stage operations")?
            .iter(),
    );
    let names = sequence
        .iter()
        .map(|name| {
            name.as_str()
                .ok_or("owner stage operation name")
                .map(str::to_owned)
        })
        .collect::<Result<Vec<_>, _>>()?;
    stage_claim(
        &mut checks,
        Requirement::Names {
            names,
            nonempty: true,
        },
        "duplicate or empty owner stage operation",
    );
    let actual = stage["operations"]
        .as_array()
        .ok_or("owner stage original operations")?;
    stage_value(
        &mut checks,
        &value!(
            actual
                .iter()
                .map(|row| &row["operation"])
                .collect::<Vec<_>>()
        ),
        &value!(sequence),
        "owner stage producer operations differ",
    )?;
    let mut streams = Vec::new();
    crate::verified_lifecycle::recover_entries(
        (&mut checks, &mut streams),
        actual.len(),
        |(checks, streams), i| {
            let row = &actual[i];
            let name = row["operation"]
                .as_str()
                .ok_or("owner stage operation name")?;
            let declarations = actions
                .get(name)
                .ok_or("owner stage operation is not registered")?;
            stage_value(
                checks,
                &value!(declarations.len()),
                &value!(1),
                format!("duplicate owner stage operation: {name}"),
            )?;
            let action = declarations
                .first()
                .ok_or("owner stage operation is not registered")?;
            let tool = action["tool"]
                .as_str()
                .ok_or("owner stage operation tool")?;
            let program = match selected.get(tool) {
                Some(path) => *path,
                None => policy["tools"][tool]
                    .as_str()
                    .ok_or("owner stage operation executable")?,
            };
            let program = if host_program(Path::new(program).is_absolute(), program.contains('/')) {
                root.join(program)
                    .to_str()
                    .ok_or("owner stage executable UTF-8")?
                    .to_owned()
            } else {
                program.to_owned()
            };
            let mut argv = vec![value!(program)];
            argv.extend(
                action["argv"]
                    .as_array()
                    .ok_or("owner stage operation argv")?
                    .iter()
                    .cloned(),
            );
            let message = format!("owner stage producer operation execution differs: {name}");
            stage_value(checks, &row["tool"], &action["tool"], &message)?;
            stage_value(checks, &row["argv"], &value!(argv), &message)?;
            stage_value(checks, &row["cwd"], &value!(root), &message)?;
            stage_claim(
                checks,
                Requirement::Process {
                    exit: row["exit_code"].as_i64(),
                    pid: row["pid"].as_u64(),
                },
                message,
            );
            if selected.contains_key(tool) {
                stage_value(
                    checks,
                    &row["executable_sha256"],
                    &bindings.unwrap()[tool]["sha256"],
                    "owner stage operation executable differs",
                )?;
            }
            let channels = ["stdout", "stderr"];
            crate::verified_lifecycle::replay_entries(
                (checks, streams),
                channels.len(),
                |(checks, streams), i| {
                    let channel = channels[i];
                    let reference = &row[channel];
                    let path = reference["path"]
                        .as_str()
                        .ok_or("owner stage original stream path")?;
                    let bytes = crate::recovery::state_bytes(root, path)?;
                    streams.push(path.to_owned());
                    let message = format!("owner stage original process stream differs: {path}");
                    stage_value(
                        checks,
                        &reference["sha256"],
                        &value!(sha256(&bytes)),
                        &message,
                    )?;
                    // Decode integer observations, preserving the prior as_u64 contract.
                    stage_value(
                        checks,
                        &value!(reference["size"].as_u64()),
                        &value!(Some(bytes.len() as u64)),
                        message,
                    )?;
                    Ok::<_, String>((checks, streams))
                },
            )
        },
    )?;
    stage_claim(
        &mut checks,
        Requirement::Names {
            names: streams,
            nonempty: false,
        },
        "owner stage original process stream differs: duplicate address",
    );
    match publication_policy::first_stage_failure(&checks) {
        Some(index) => Err(checks[index].diagnostic.clone()),
        None => Ok(()),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 178b584936ef1d75ba5368f94ba7100892466af761ab591904bf252b5d22e2be Decode the checked executable_binding as the publication root's typed Binding.
fn owner_binding(path: &Path) -> Result<publication_policy::Binding, String> {
    serde_json::from_value(executable_binding(path)?).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e49ab7a0d1fd94a43cd11b64da7cf26920afe9884955f9e93101b084c41e63d9 Use immutable_original to select native creation, exact reuse or collision refusal.
fn publication_original(
    path: &Path,
    value: &Value,
    publication: Option<&crate::retention::Publication>,
) -> Result<(), String> {
    let mut raw = serde_json::to_vec_pretty(value).map_err(|e| e.to_string())?;
    raw.push(b'\n');
    let exists = path.exists();
    let original = if exists {
        crate::ownership::identity(path)?;
        fs::read(path).map_err(|e| e.to_string())?
    } else {
        Vec::new()
    };
    match publication_policy::immutable_original(exists, &original, &raw) {
        publication_policy::OriginalAction::Create => match publication {
            Some(publication) => publication.write_file(path, &raw)?,
            None => write_bytes(path, &raw, true)?,
        },
        publication_policy::OriginalAction::Keep => {}
        publication_policy::OriginalAction::Reject => {
            return Err("owner publication original collision".into());
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 856d70cfd4bafc657965601104f2e2aa0da614aa0c1ae98a1e6f60a344dd1784 Feed selected_action, owner_publication_header, valid_intent and valid_publication into publication_matches with native report and retained executable observations.
fn completed_publication(
    record: &Value,
    expected: &publication_policy::Stage,
    target: &Path,
    previous: &Path,
    intent: &Path,
    result_path: &Path,
) -> Result<Value, String> {
    let planned: publication_policy::Intent =
        decode(&fs::read(intent).map_err(|e| e.to_string())?)?;
    let installed = owner_binding(target)?;
    if !matches!(
        publication_policy::selected_action(&installed, &expected.previous, &planned.replacement),
        publication_policy::SelectedAction::Keep
    ) {
        return Err("selected owner drifted after publication intent".into());
    }
    let result = json(&fs::read(result_path).map_err(|e| e.to_string())?)?;
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Completed {
        schema: String,
        stage: Value,
        installed: Value,
        adoption: String,
        task_completion: String,
    }
    let completed: Completed = serde_json::from_value(result.clone()).map_err(|e| e.to_string())?;
    if !publication_matches(
        publication_policy::owner_publication_header(
            &completed.schema,
            &completed.adoption,
            &completed.task_completion,
        ),
        completed.stage == *record,
        completed.installed == value!(installed),
        || {
            Ok(publication_policy::valid_intent(&planned, expected)
                && publication_policy::valid_publication(
                    &installed,
                    &planned.replacement,
                    &owner_binding(previous)?,
                    expected,
                ))
        },
    )? {
        return Err("completed owner publication changed; preserve originals".into());
    }
    Ok(result)
}

/// Return the validated publication for a bootstrap caller holding its own construction report.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 53ba7f1763369cd7cbf7560df6ba25ec2a1b762790e4f76d58edd290d40d3e71 Use valid_owner_input, selected_owner, retained_paths, staged_binding_equal and adopted_original around reads of the deployment slot and original binaries.
pub(crate) fn adopted_owner(args: &[String]) -> Result<Value, String> {
    let (root, selected, match_installed, commit) = match args {
        [_, root, selected] => (root, selected, false, None),
        [_, root, selected, flag] if flag == "--if-installed" => (root, selected, true, None),
        [_, root, selected, flag, commit] if flag == "--if-installed" => {
            (root, selected, true, Some(commit))
        }
        _ => {
            return Err("expected adopted-owner-v1 ROOT SELECTED [--if-installed [COMMIT]]".into());
        }
    };
    let root = Path::new(root);
    if !valid_owner_input(
        root.is_absolute(),
        root.is_dir(),
        selected.starts_with(".chrono-harness/bin/"),
    ) {
        return Err("invalid owner host root or selected path".into());
    }
    let target = no_symlink_parents(root, selected)?;
    let slot = no_symlink_parents(root, CURRENT_OWNER_SLOT)?;
    let current = match fs::read(&slot) {
        Ok(bytes) => json(&bytes)?,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Value::Null),
        Err(error) => return Err(error.to_string()),
    };
    let selected_commit = commit.map(|id| {
        current["schema"] == "chrono-worktree-owner-adoption/v1"
            && current["source_commit"].as_str() == Some(id.as_str())
    });
    if !selected_owner(selected_commit, match_installed, || {
        Ok(current["installed"] == executable_binding(&target)?)
    })? {
        return Ok(Value::Null);
    }
    use crate::retention;
    let role = retention::current_report_role(CURRENT_OWNER_SLOT);
    let (_, original) = adoption_original(root, &current, Some(&role))?;
    // Require the complete adoption that deploy-owner wrote, including the unclaimed terminal handoff.
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Adopted {
        schema: String,
        source_commit: String,
        stage_result: String,
        stage_sha256: String,
        installed: publication_policy::Binding,
        original_owner: publication_policy::Binding,
        #[serde(rename = "original_protection")]
        _original_protection: Value,
        publication: Value,
        #[serde(rename = "terminal_handoff")]
        _terminal_handoff: String,
        #[serde(rename = "task_completion")]
        _task_completion: String,
    }
    let adopted: Adopted = serde_json::from_value(original).map_err(|e| e.to_string())?;
    if !publication_policy::owner_adoption_header(&adopted.schema) {
        return Err("current owner adoption schema".into());
    }
    let record = &adopted.publication["stage"];
    let expected: publication_policy::Stage =
        serde_json::from_value(record.clone()).map_err(|e| e.to_string())?;
    let staged = &expected.staged.path;
    if expected.selected != *selected
        || !publication_policy::retained_paths(staged.as_bytes(), selected.as_bytes())
    {
        return Err("owner adoption retained paths differ".into());
    }
    let _stage_guard = retention::consumer_read_guard(root, staged, &role)?;
    if !publication_policy::staged_binding_equal(
        &owner_binding(&no_symlink_parents(root, staged)?)?,
        &expected.staged,
    ) {
        return Err("adopted owner stage changed".into());
    }
    let directory = staged.rsplit_once('/').ok_or("owner stage directory")?.0;
    let retained = |name: &str| no_symlink_parents(root, &format!("{directory}/{name}"));
    let publication = completed_publication(
        record,
        &expected,
        &target,
        &retained("previous-owner")?,
        &retained("publication-intent.json")?,
        &retained("publication-result.json")?,
    )?;
    if !adopted_original(
        publication == adopted.publication,
        publication["installed"] == value!(adopted.installed),
        record["previous"] == value!(adopted.original_owner),
        || Ok(executable_binding(&target)? == value!(adopted.installed)),
        || Ok(json(&fs::read(&slot).map_err(|e| e.to_string())?)? == current),
    )? {
        return Err("current owner adoption changed".into());
    }
    Ok(
        value!({"source_commit":adopted.source_commit,"stage_result":adopted.stage_result,
        "stage_sha256":adopted.stage_sha256,"installed":adopted.installed,"stage":record,
        "report_slot":CURRENT_OWNER_SLOT}),
    )
}

// Only deploy_owner calls this, while its original admission and every affected
// enrollment remain exclusive. Intent and the retained inode survive interruption
// after rename; publication alone claims neither adoption nor task completion.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 83e18fdd8aec863e28e0d7459a59af9f1ce953d2b2a815b5b9ecd5a84fa15a41 Use qualified_stage, preserve_original, intent_action and selected_action to drive the native publication. Gate rename on replace_prepared and require valid_publication before completion.
fn publish_owner(root: &Path, record: &Value) -> Result<Value, String> {
    let expected: publication_policy::Stage =
        serde_json::from_value(record.clone()).map_err(|e| e.to_string())?;
    let staged_path = expected.staged.path.as_str();
    let selected_path = expected.selected.as_str();
    if !publication_policy::retained_paths(staged_path.as_bytes(), selected_path.as_bytes()) {
        return Err("owner publication requires retained executable paths".into());
    }
    let staged = no_symlink_parents(root, staged_path)?;
    let target = no_symlink_parents(root, selected_path)?;
    if !publication_policy::staged_binding_equal(&owner_binding(&staged)?, &expected.staged) {
        return Err("retained owner stage changed before publication".into());
    }
    let parent = staged_path.rsplit_once('/').ok_or("stage directory")?.0;
    let previous = no_symlink_parents(root, &format!("{parent}/previous-owner"))?;
    let intent = no_symlink_parents(root, &format!("{parent}/publication-intent.json"))?;
    let next = no_symlink_parents(root, &format!("{parent}/publication-next-owner"))?;
    let result_path = no_symlink_parents(root, &format!("{parent}/publication-result.json"))?;
    // A completed publication may only be consumed with its original inputs.
    if let Some(result) = qualified_stage(result_path.is_file(), || {
        completed_publication(record, &expected, &target, &previous, &intent, &result_path)
    })? {
        return Ok(result);
    }
    let publication = crate::retention::Inventory::adopted(root)?
        .map(|inventory| inventory.resume_unfinished_directory("bootstrap-owner-stage", parent))
        .transpose()?
        .flatten();
    let previous_exists = previous.exists();
    let selected_before = if previous_exists {
        None
    } else {
        Some(owner_binding(&target)?)
    };
    match publication_policy::preserve_original(
        previous_exists,
        selected_before.as_ref(),
        &expected.previous,
    ) {
        publication_policy::OriginalAction::Create => match &publication {
            Some(publication) => publication.hard_link_file(&target, &previous)?,
            None => fs::hard_link(&target, &previous).map_err(|e| e.to_string())?,
        },
        publication_policy::OriginalAction::Keep => {}
        publication_policy::OriginalAction::Reject => {
            return Err("selected owner changed before original preservation".into());
        }
    }
    if !publication_policy::binding_equal(&owner_binding(&previous)?, &expected.previous) {
        return Err("retained original owner changed".into());
    }
    let intent_exists = intent.exists();
    let prepared_exists = !intent_exists && next.exists();
    let planned = match publication_policy::intent_action(intent_exists, prepared_exists) {
        publication_policy::IntentAction::Read => {
            json(&fs::read(&intent).map_err(|e| e.to_string())?)?
        }
        publication_policy::IntentAction::Reject => {
            return Err("unqualified prepared owner without publication intent".into());
        }
        publication_policy::IntentAction::Prepare => {
            // Never adopt a replacement whose preparation has no original intent.
            crate::retention::copy_adopted(publication.as_ref(), &staged, &next)?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&next, fs::Permissions::from_mode(0o755))
                    .map_err(|e| e.to_string())?;
            }
            fs::File::open(&next)
                .and_then(|f| f.sync_all())
                .map_err(|e| e.to_string())?;
            let planned = value!({"schema":"chrono-bootstrap-owner-publication-intent/v1",
            "stage":record,"replacement":executable_binding(&next)?});
            publication_original(&intent, &planned, publication.as_ref())?;
            planned
        }
    };
    let planned: publication_policy::Intent = serde_json::from_value(planned)
        .map_err(|_| "owner publication intent binding differs".to_string())?;
    if !publication_policy::valid_intent(&planned, &expected) {
        return Err("owner publication intent binding differs".into());
    }
    if !publication_policy::staged_bytes_equal(&planned.replacement, &expected.staged) {
        return Err("prepared publication owner differs from retained stage".into());
    }
    let current = owner_binding(&target)?;
    match publication_policy::selected_action(&current, &expected.previous, &planned.replacement) {
        publication_policy::SelectedAction::Replace => {
            replace_prepared(
                publication_policy::binding_equal(&owner_binding(&next)?, &planned.replacement),
                || fs::rename(&next, &target).map_err(|e| e.to_string()),
            )?;
        }
        publication_policy::SelectedAction::Keep => {}
        publication_policy::SelectedAction::Reject => {
            return Err("selected owner drifted after publication intent".into());
        }
    }
    let installed = owner_binding(&target)?;
    if !publication_policy::valid_publication(
        &installed,
        &planned.replacement,
        &owner_binding(&previous)?,
        &expected,
    ) {
        return Err("installed owner verification failed".into());
    }
    let result = value!({"schema":"chrono-bootstrap-owner-publication/v1","stage":record,
        "installed":installed,"adoption":"not-claimed","task_completion":"not-claimed"});
    publication_original(&result_path, &result, publication.as_ref())?;
    if let Some(publication) = publication {
        publication.complete(
            value!({"status":"published","adoption":"not-claimed","task_completion":"not-claimed"}),
        )?;
    }
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // verus-boundary b35091f949ce10677acb7a18bd27ac32a1f625b7d095db519c7acf3bd750bb14 Use known_absent_enrollment, absent_pair and absent_attachment_conflict before checking the enrolled policy and Git locks.
    pub(super) fn check_absent_enrollment(
        &self,
        entry: &Entry,
        inventory: &[BTreeMap<String, String>],
    ) -> Result<(), String> {
        absolute(&entry.path, true)?;
        absolute(&entry.attachment.metadata, true)?;
        if !absent_pair(
            known_absent_enrollment(
                entry.cache_only,
                entry.enrollment["kind"].as_str().unwrap_or(""),
            ),
            || retirement::absent(&entry.path),
            || retirement::absent(&entry.attachment.metadata),
        )? {
            return Err(format!(
                "enrollment {} has a partial or unknown attachment; preserve original work",
                entry.path.display()
            ));
        }
        let branch = maintenance::checkout_reference(entry.current_branch());
        if inventory.iter().any(|row| {
            absent_attachment_conflict(
                Path::new(&row["worktree"]) == entry.path,
                &branch,
                row.get("branch") == Some(&branch),
            )
        }) {
            return Err(
                "missing enrollment has another Git attachment; preserve original work".into(),
            );
        }
        self.policy_binding(entry)?;
        self.git_locks(entry, None)
    }

    // verus-boundary 51cda3ffe1528f7f95e5e3251e9de8769fa75712cd5bf668b1c7ad625570fdf1 Bind Git and ledger observations to deployment_source, deployment_enrollment, deployment_namespace, inventory_entry, deployment_reference and stage_origin. Replay exclusions and recheck originals before settle_adoption.
    pub(super) fn deploy_owner(
        &mut self,
        r: &mut Runner,
        root: &Path,
        profile: &str,
        stage_path: &str,
        stage_sha: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        if !deployment_source(
            root == self.inputs.policy.coordinator_root,
            self._gate.lease.is_some(),
        ) {
            return Err("owner deployment requires the original kernel Git-main owner".into());
        }
        let i = self
            .ledger
            .current_entry(root)
            .ok_or("owner deployment requires enrollment")?;
        let e = self.ledger.entries[i].clone();
        if !deployment_enrollment(e.cache_only, &e.status, e.terminal.is_some()) {
            return Err("owner deployment preserves unknown or terminal enrollment".into());
        }
        // Exclusive executable deployment excludes new ordinary entrants. Each already admitted target
        // has its own enrollment SH, including linked checkout descendants.
        let inventory = r.inventory(root)?;
        use crate::verified_lifecycle::{recover_entries, replay_entries};
        let paths = self.enrollment_paths()?;
        let (entries, originals) = replay_entries(
            (Vec::new(), Vec::new()),
            paths.len(),
            |(mut entries, mut originals), i| {
                let path = &paths[i];
                let file = record_directory(&self.directory, &path)?.join("ledger.json");
                let raw = fs::read(&file).map_err(|e| e.to_string())?;
                let ledger: Ledger = decode(&raw)?;
                if !deployment_namespace(
                    ledger.coordinator_root == self.inputs.policy.coordinator_root,
                    ledger.common == self.inputs.common,
                    ledger.entries.iter().any(|entry| entry.path != *path),
                ) {
                    return Err("owner deployment enrollment namespace changed".into());
                }
                entries.extend(
                    ledger
                        .entries
                        .into_iter()
                        .filter(|entry| entry.status != "disposed"),
                );
                originals.push((file, raw));
                Ok::<_, String>((entries, originals))
            },
        )?;
        recover_entries((), inventory.len(), |(), i| {
            let row = &inventory[i];
            let path = Path::new(&row["worktree"]);
            inventory_entry(entries.iter().any(|entry|entry.path==path),row.contains_key("locked"),row.contains_key("prunable"))
                .map_err(|unknown|if unknown {
                    format!("owner deployment affected checkout {} has unknown Git ownership; preserve selected bytes",path.display())
                } else {
                    format!("owner deployment affected checkout {} has no current enrollment; original custodian exclusion required; preserve selected bytes",path.display())
                })
        })?;
        let (_, exclusions) = replay_entries(
            (&mut *r, Vec::new()),
            entries.len(),
            |(r, mut exclusions), i| {
                let entry = &entries[i];
                let lease = self.lease(entry, true)?.ok_or_else(|| format!(
                "owner deployment affected enrollment {} has live inherited consumers; preserve selected bytes", entry.path.display()))?;
                if !entry.uses.is_empty() {
                    return Err(format!(
                        "owner deployment affected enrollment {} has unjoined use inputs; preserve selected bytes",
                        entry.path.display()
                    ));
                }
                let rows = inventory
                    .iter()
                    .filter(|row| Path::new(&row["worktree"]) == entry.path)
                    .collect::<Vec<_>>();
                let checkout = match rows.as_slice() {
                    [row] => {
                        let branch = row.get("branch");
                        let reference = if deployment_reference(
                            branch.is_some(),
                            branch.is_some_and(|b| b.starts_with("refs/heads/")),
                            row.contains_key("detached"),
                        )? {
                            branch
                                .ok_or("owner deployment checkout reference is unknown")?
                                .clone()
                        } else {
                            "HEAD".into()
                        };
                        Some((r.oid(&entry.path, "HEAD")?, reference))
                    }
                    [] => {
                        self.check_absent_enrollment(entry, &inventory)?;
                        None
                    }
                    _ => return Err("owner deployment enrollment inventory is ambiguous".into()),
                };
                exclusions.push((entry, checkout, lease));
                Ok::<_, String>((r, exclusions))
            },
        )?;
        let ledger_path = self.record_directory.join("ledger.json");
        let ledger_bytes = fs::read(&ledger_path).map_err(|e| e.to_string())?;
        if value!(decode::<Ledger>(&ledger_bytes)?) != value!(&self.ledger) {
            return Err(
                "owner deployment original enrollment changed; preserve selected bytes".into(),
            );
        }
        let stable = |r: &mut Runner| -> Result<(), String> {
            self.stable(r)?;
            self.inputs.anchor_stable(r)?;
            recover_entries((), originals.len(), |(), i| {
                let (file, raw) = &originals[i];
                if !crate::facts::equal_bytes(&fs::read(file).map_err(|e| e.to_string())?, raw) {
                    return Err(
                        "owner deployment enrollment changed; preserve originals".to_string()
                    );
                }
                Ok(())
            })?;
            if fs::read(&ledger_path).map_err(|e| e.to_string())? != ledger_bytes
                || r.inventory(root)? != inventory
            {
                return Err(
                    "owner deployment affected enrollment inventory changed; preserve originals"
                        .into(),
                );
            }
            recover_entries(&mut *r, exclusions.len(), |r, i| {
                let (entry, checkout, lease) = &exclusions[i];
                lease.stable()?;
                self.originals().birth_ready(entry)?;
                match checkout {
                    Some((head, _)) if entry.path == root => {
                        self.check_entry(r, entry, head, None)?
                    }
                    Some((head, reference)) => {
                        // Exclude consumers without using their caches or policies.
                        // A branch change does not replace the original physical
                        // attachment or its lease. Observe this checkout only for
                        // deployment; cleanup still uses the unmodified entry.
                        let mut current = Entry::clone(entry);
                        current.checkout_branch = Some(
                            reference
                                .strip_prefix("refs/heads/")
                                .unwrap_or(reference)
                                .to_owned(),
                        );
                        self.check_attachment(r, &current, head, None)?;
                    }
                    None => self.check_absent_enrollment(entry, &inventory)?,
                }
                Ok::<_, String>(r)
            })
        };
        stable(r)?;
        let head = r.oid(root, "HEAD")?;
        let policy = bootstrap_policy(r, root, &self.inputs.registrations, profile)?;
        let declaration = &policy["owner_stage"];
        if !stage_path.starts_with(".chrono-harness/state/bootstrap-") {
            return Err("owner deployment requires an original retained bootstrap report".into());
        }
        let raw = crate::recovery::state_bytes(root, stage_path)?;
        if sha256(&raw) != stage_sha {
            return Err("owner deployment stage report changed".into());
        }
        let stage = json(&raw)?;
        if !stage_origin(
            stage["schema"].as_str().unwrap_or_default(),
            stage["status"].as_str().unwrap_or_default(),
            stage["config"] == profile,
            stage["source"]["state"] == "clean",
            stage["source"]["commit"] == head,
            stage["host_root"] == value!(root),
        ) {
            return Err("owner deployment stage source/configuration differs".into());
        }
        start::cleanliness_at(r, root, &head, self.inputs.registrations.config())?;
        validate_stage(r, root, &head, profile, &policy, &stage)?;
        let record = &stage["owner_stage"];
        if record["selected"] != declaration["selected"] {
            return Err("owner deployment destination differs from declaration".into());
        }
        let staged_path = record["staged"]["path"]
            .as_str()
            .ok_or("staged executable path")?;
        if !staged_path.starts_with(".chrono-harness/bin/owner-stages/") {
            return Err("owner deployment stage must survive cache disposal".into());
        }
        let staged = no_symlink_parents(root, staged_path)?;
        let mut bound = executable_binding(&staged)?;
        bound["path"] = value!(staged_path);
        if bound != record["staged"]
            || fs::canonicalize(std::env::current_exe().map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?
                != staged
        {
            return Err("owner deployment must execute its exact retained candidate bytes".into());
        }
        let selected = no_symlink_parents(
            root,
            declaration["selected"]
                .as_str()
                .ok_or("selected owner path")?,
        )?;
        let owner_identity = value!({"attachment":e.attachment,
            "admission":self._gate.lease.as_ref().unwrap().id(),
            "enrollment":e.ownership.as_ref().ok_or("kernel ownership")?.id,
            "coordinator_root":self.inputs.policy.coordinator_root,"common":self.ledger.common,
            "enrollments":exclusions.iter().map(|(entry, checkout, lease)| value!({
                "path":entry.path,"attachment":entry.attachment,
                "enrolled_branch":entry.branch,
                "current_reference":checkout.as_ref().map(|(_, reference)| reference),
                "head":checkout.as_ref().map(|(head, _)| head),
                "availability":if checkout.is_some() { "present" } else { "absent" },
                "enrollment":{"path":entry.ownership.as_ref().unwrap().path,"id":lease.id()}
            })).collect::<Vec<_>>()});
        report["owner_deployment_identity"] = owner_identity.clone();
        // Stage qualification and publication use the same original Rust owner.
        // No child process or synthetic managed-process receipt is produced.
        stable(r)?;
        let index = no_symlink_parents(root, CURRENT_OWNER_SLOT)?;
        match fs::read(&index) {
            Ok(raw) => drop(protect_adoption(root, &json(&raw)?)?),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.to_string()),
        }
        let publication = publish_owner(root, record)?;
        stable(r)?;
        if publication["schema"] != "chrono-bootstrap-owner-publication/v1"
            || publication["stage"] != *record
            || publication["installed"] != executable_binding(&selected)?
            || publication["installed"]["sha256"] != record["staged"]["sha256"]
            || executable_binding(
                &staged
                    .parent()
                    .ok_or("stage directory")?
                    .join("previous-owner"),
            )? != record["previous"]
        {
            return Err(
                "owner publication original/result identity mismatch; adoption not claimed".into(),
            );
        }
        let mut adoption = value!({"schema":"chrono-worktree-owner-adoption/v1",
            "source_commit":head,"stage_result":stage_path,"stage_sha256":stage_sha,
            "installed":publication["installed"],"original_owner":record["previous"],
            "original_protection":owner_identity,"publication":publication,
            "terminal_handoff":"not-claimed",
            "task_completion":"not-claimed"});
        let receipt = self.originals().immutable_reconciled(
            &format!(
                "owner-adoption-{}.json",
                crate::document::digest(&adoption)?
            ),
            &adoption,
        )?;
        stable(r)?;
        if executable_binding(&selected)? != adoption["installed"] {
            return Err("installed owner changed before adoption".into());
        }
        adoption["receipt"] = value!(receipt);
        // The existing fixed-slot owner extends its root across retries, so a
        // failed pointer publication cannot shed a previous pending original.
        let _slot = settle_adoption(
            protect_adoption(root, &adoption),
            || write_json(&index, &adoption, false).map(|_| ()),
            || crate::retention::settle_report(root, CURRENT_OWNER_SLOT, &receipt.path),
        )?;
        stable(r)?;
        report["owner_deployment"] = adoption;
        Ok(())
    }
}
