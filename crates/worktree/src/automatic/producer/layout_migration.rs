//! 显式转换仍被实际消费者保管的旧分页登记；普通运行不读取旧形状。
#[cfg(not(verus_keep_ghost))]
use super::super::retirement::{Entries, walk_directory};
#[cfg(verus_keep_ghost)]
use super::facts;
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{facts, verified_lifecycle::replay_entries};
use vstd::{prelude::*, string::StringExecFns};

verus! {
/// Old paged stores use a single lowercase SHA-256 digit per bucket.
pub fn page_bucket(name: &[u8]) -> (valid: bool)
    ensures valid == (name.len() == 1 && facts::lowercase_hex(name@[0])),
{
    name.len() == 1 && facts::is_lowercase_hex(name[0])
}

/// Rolling-directory custody cannot be inferred from an old registration.
pub fn accepts_page_record(bucket: &[u8], observed: &[u8], expected: &[u8], rolling: bool,
    has_references: bool, has_lease: bool) -> (valid: bool)
    ensures valid == (bucket.len() == 1 && expected.len() > 0 && bucket@[0] == expected@[0]
        && observed@ == expected@ && !rolling && (has_references || has_lease)),
{
    bucket.len() == 1 && expected.len() > 0 && bucket[0] == expected[0]
        && prepared_registration_matches(observed, expected) && !rolling && (has_references || has_lease)
}

/// An entry has one legitimate role at the source or archive location.
pub enum PageEntry { Bucket, Prepared, ArchiveBinding, Reject }

pub fn page_entry(bucket: bool, source: bool, digest_file: bool, name: &str) -> (role: PageEntry)
    ensures
        (role is Bucket) == bucket,
        (role is Prepared) == (!bucket && source && digest_file),
        (role is ArchiveBinding) == (!bucket && !source
            && (name@ == "binding.json"@ || name@ == "owner.json"@)),
        (role is Reject) == (!bucket && !(source && digest_file)
            && (source || (name@ != "binding.json"@ && name@ != "owner.json"@))),
{
    if bucket { PageEntry::Bucket }
    else if source && digest_file { PageEntry::Prepared }
    else if !source && (name == "binding.json" || name == "owner.json") {
        PageEntry::ArchiveBinding
    } else { PageEntry::Reject }
}

pub fn page_record_bound(schema: &str, owner: &str, expected: &str) -> (ok: bool)
    ensures ok == (schema@ == "chrono-retained-producer-object/v1"@ && owner@ == expected@),
{
    schema == "chrono-retained-producer-object/v1" && owner == expected
}

pub fn page_owner_bound(schema: &str, producer: &str, wanted: &str, layout: &str) -> (ok: bool)
    ensures ok == (schema@ == "chrono-retained-producer/v2"@ && producer@ == wanted@
        && layout@ == "sha256-nibble/v1"@),
{
    schema == "chrono-retained-producer/v2" && producer == wanted
        && layout == "sha256-nibble/v1"
}

/// A missing or non-string JSON field has no string observation.
pub struct PageArchive<'a> {
    pub members: Option<usize>,
    pub schema: Option<&'a str>,
    pub owner_sha256: Option<&'a str>,
    pub records_id: Option<&'a str>,
    pub directory_id: Option<&'a str>,
}

pub open spec fn archive_string(field: Option<&str>, expected: &str) -> bool {
    match field { Some(actual) => actual@ == expected@, None => false }
}

pub fn page_archive_matches(observed: &PageArchive, owner: &str, records: &str, directory: &str)
    -> (valid: bool)
    ensures valid == (observed.members == Some(4usize)
        && archive_string(observed.schema, "chrono-producer-layout-source/v1")
        && archive_string(observed.owner_sha256, owner) && archive_string(observed.records_id, records)
        && archive_string(observed.directory_id, directory)),
{
    match (observed.members, observed.schema, observed.owner_sha256,
        observed.records_id, observed.directory_id) {
        (Some(4), Some(schema), Some(digest), Some(record_id), Some(directory_id)) =>
            schema == "chrono-producer-layout-source/v1"
                && same_page_identity(digest, owner) && same_page_identity(record_id, records)
                && same_page_identity(directory_id, directory),
        _ => false,
    }
}

/// Read the next fallible observation only after the preceding identity matched.
pub fn continue_binding<F: FnOnce() -> Result<bool, String>>(matches: bool, next: F)
    -> (result: Result<bool, String>)
    requires matches ==> next.requires(()),
    ensures if matches { next.ensures((), result) } else { result == Ok::<bool,String>(false) },
{
    if matches { next() } else { Ok(false) }
}

pub fn page_metadata<'a>(path: Option<&'a str>, identity: Option<&'a str>)
    -> (pair: Result<Option<(&'a str, &'a str)>, &'static str>)
    ensures match (path, identity) {
        (Some(p), Some(id)) => pair == Ok::<Option<(&str,&str)>,&str>(Some((p,id))),
        (None, None) => pair == Ok::<Option<(&str,&str)>,&str>(None),
        _ => pair matches Err(e) && e@ == "producer partition original metadata binding is partial"@,
    },
{
    match (path, identity) {
        (Some(p), Some(id)) => Ok(Some((p,id))),
        (None, None) => Ok(None),
        _ => Err("producer partition original metadata binding is partial"),
    }
}

/// The adapter hashes the original object path; the stored name must include its full namespace.
pub fn page_metadata_address(path: &str, object_digest: &str) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == (path@ == "producer-metadata/"@ + object_digest@),
        result matches Err(error) ==> error@ == "producer partition original metadata address differs"@,
{
    let expected = "producer-metadata/".to_string().concat(object_digest);
    if path == expected.as_str() { Ok(()) }
    else { Err("producer partition original metadata address differs") }
}

pub enum PageDirectory { Metadata, Allocation }

pub fn same_page_identity(observed: &str, declared: &str) -> (same: bool)
    ensures same == (observed@ == declared@),
{
    observed == declared
}

pub fn page_directory_binding(kind: PageDirectory, observed: &str, declared: &str)
    -> (result: Result<(), &'static str>)
    ensures result.is_ok() == (observed@ == declared@),
        result matches Err(error) ==> error@ == match kind {
            PageDirectory::Metadata => "producer partition original metadata identity differs"@,
            PageDirectory::Allocation => "producer partition original allocation identity differs"@,
        },
{
    if same_page_identity(observed, declared) { return Ok(()); }
    match kind {
        PageDirectory::Metadata => Err("producer partition original metadata identity differs"),
        PageDirectory::Allocation => Err("producer partition original allocation identity differs"),
    }
}

pub fn unique_page_attachment(previous: Option<String>) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == (previous is None),
        result matches Err(error) ==> error@ == "producer partition source bucket has two attachments"@,
{
    match previous {
        None => Ok(()),
        Some(_) => Err("producer partition source bucket has two attachments"),
    }
}

/// Every declared original must retain its sorted name, physical identity and bytes.
pub fn same_page_member(name: &str, original_name: &str, identity: &str, original_identity: &str,
    bytes: &[u8], original: &[u8]) -> (same: bool)
    ensures same == (name@ == original_name@ && identity@ == original_identity@ && bytes@ == original@),
{
    name == original_name && identity == original_identity
        && prepared_registration_matches(bytes, original)
}

pub fn source_inventory_matches<F: Fn(usize) -> bool>(same_buckets: bool, observed: usize,
    expected: usize, member: F) -> (ok: bool)
    requires forall|i: usize| i < observed ==> member.requires((i,)),
    ensures
        ok ==> same_buckets && observed == expected
            && forall|i: usize| i < observed ==> member.ensures((i,), true),
        !ok && same_buckets && observed == expected ==> exists|i: usize| i < observed && member.ensures((i,), false),
{
    if !same_buckets || observed != expected { return false; }
    let mut i = 0;
    while i < observed
        invariant i <= observed,
            forall|j: usize| j < observed ==> member.requires((j,)),
            forall|j: usize| j < i ==> member.ensures((j,), true),
        decreases observed - i,
    {
        let matched = member(i);
        if !matched { return false; }
        i += 1;
    }
    true
}

/// Only an observed name in the prepared declaration can be read and compared.
pub fn prepared_member<'a>(expected: Option<&'a Vec<u8>>) -> (found: Result<&'a Vec<u8>, &'static str>)
    ensures match expected {
        Some(bytes) => found == Ok::<&Vec<u8>,&str>(bytes),
        None => found matches Err(e) && e@ == "producer partition has unknown prepared registrations"@,
    },
{
    match expected { Some(bytes) => Ok(bytes), None => Err("producer partition has unknown prepared registrations") }
}

/// Observed names have already been checked for membership, and counted once each.
pub fn complete_prepared(observed: usize, declared: usize) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == (observed == declared),
        observed != declared ==> (result matches Err(e) && e@ == "producer partition prepared registration disappeared"@),
{
    if observed == declared { Ok(()) } else { Err("producer partition prepared registration disappeared") }
}

/// A retry may reuse only the exact registration already prepared for this activation.
pub fn prepared_registration_matches(actual: &[u8], expected: &[u8]) -> (matches: bool)
    ensures matches == (actual@ == expected@),
        matches ==> actual.len() == expected.len(),
{
    facts::equal_bytes(actual, expected)
}

pub fn read_original<T,F:FnOnce()->Result<T,String>>(regular:bool, read:F) -> (out:Result<T,String>)
    requires read.requires(()),
    ensures if regular { read.ensures((),out) }
        else { out.is_err() && out->Err_0@ == "producer partition requires physical regular originals"@ },
{
    if !regular { return Err("producer partition requires physical regular originals".to_string()); }
    read()
}

pub fn keep_prepared<F:FnOnce()->Result<(),String>>(existing:Result<Option<bool>,String>, write:F)
    -> (out:Result<(),String>)
    requires write.requires(()),
    ensures match existing {
        Err(e) => out == Err(e), Ok(None) => write.ensures((),out),
        Ok(Some(true)) => out == Ok(()),
        Ok(Some(false)) => out.is_err() && out->Err_0@ == "producer partition cannot replace an unknown registration"@,
    },
{
    match existing? {
        None => write(),
        Some(true) => Ok(()),
        Some(false) => Err("producer partition cannot replace an unknown registration".to_string()),
    }
}

/// Each transition checks the source first, then every prepared registration.
pub fn page_transition<E,P:FnOnce()->Result<(),E>,W:FnOnce()->Result<(),E>>(
    source:Result<(),E>,prepared:P,apply:W) -> (out:Result<(),E>)
    requires prepared.requires(()), apply.requires(()),
    ensures match source {
        Err(e) => out == Err(e),
        Ok(()) => (out.is_err() && prepared.ensures((),out)) ||
            (prepared.ensures((),Ok(())) && apply.ensures((),out)),
    },
{
    source?;
    prepared()?;
    apply()
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PreviousOwner {
    schema: String,
    producer: String,
    directory_id: String,
    records_id: String,
    record_layout: String,
}

// These superseded fields remain in each retained original. They do not grant
// new whole-directory ownership, release references, or become runtime policy.
#[cfg(not(verus_keep_ghost))]
#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
#[allow(dead_code)] // Decode the retained custody contract; only its exclusion addresses are executed.
struct PreviousCustody {
    captures: BTreeMap<String, Value>,
    copy_intents: BTreeMap<String, u64>,
    original_release: Option<String>,
    shared_originals: BTreeMap<String, u64>,
    retiring: bool,
    metadata_directory: Option<String>,
    metadata_identity: Option<String>,
    born_nanos: u64,
    disposable_directory: bool,
    directory_custody: Option<Receipt>,
}

#[cfg(not(verus_keep_ghost))]
struct PreviousRecord {
    name: String,
    bytes: Vec<u8>,
    identity: String,
    object: Object,
    custody: PreviousCustody,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8ea017789a9133ac4dd61f5278706edd5a5445af37978b22ae5ee622cffc4f89 Use read_original to gate native reads on regular metadata.
fn regular(path: &Path) -> Result<Vec<u8>, String> {
    read_original(
        fs::symlink_metadata(path)
            .map_err(|e| e.to_string())?
            .is_file(),
        || fs::read(path).map_err(|e| e.to_string()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bf368736849207c30d053f87d55a672942cbf3e637dbc38ca4526e2ebf003a61 Feed existing physical bytes to keep_prepared and use exclusive native creation on absence.
fn keep(path: &Path, bytes: &[u8]) -> Result<(), String> {
    keep_prepared(
        match fs::symlink_metadata(path) {
            Ok(_) => Ok(Some(prepared_registration_matches(&regular(path)?, bytes))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.to_string()),
        },
        || write_bytes(path, bytes, true),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4cc247510abcd18abcc2fbf4ffd7689a7b53148b6e293aa88712ef144fd972bd Visit both parents and each bucket via replay_entries and walk_directory, applying the exact page binding checks to native declarations.
fn snapshot(
    records: &Path,
    archive: &Path,
    owner_sha: &str,
) -> Result<(BTreeMap<String, String>, Vec<PreviousRecord>), String> {
    let parents = [records, archive];
    let (buckets, mut result) =
        replay_entries((BTreeMap::new(), Vec::new()), parents.len(), |state, i| {
            let parent = parents[i];
            walk_directory(
                Entries(fs::read_dir(parent).map_err(|e| e.to_string())?),
                state,
                |(mut buckets, result), entry| {
                    let entry = entry.map_err(|e| e.to_string())?;
                    let name = entry
                        .file_name()
                        .into_string()
                        .map_err(|_| "producer partition name is not UTF8")?;
                    match page_entry(
                        page_bucket(name.as_bytes()),
                        parent == records,
                        name.strip_suffix(".json").is_some_and(|digest| {
                            crate::verified_owner_publication::valid_stage_digest(digest.as_bytes())
                        }),
                        &name,
                    ) {
                        PageEntry::Bucket => (),
                        PageEntry::Prepared | PageEntry::ArchiveBinding => {
                            return Ok((buckets, result));
                        }
                        PageEntry::Reject => {
                            return Err(
                                "producer partition has unknown metadata; preserve originals"
                                    .into(),
                            );
                        }
                    }
                    let path = no_symlink_parents(parent, &name)?;
                    unique_page_attachment(buckets.insert(name.clone(), directory_id(&path)?))?;
                    let result = walk_directory(
                        Entries(fs::read_dir(&path).map_err(|e| e.to_string())?),
                        result,
                        |mut result, entry| {
                            let entry = entry.map_err(|e| e.to_string())?;
                            let physical = no_symlink_parents(
                                &path,
                                entry
                                    .file_name()
                                    .to_str()
                                    .ok_or("producer partition name is not UTF8")?,
                            )?;
                            let bytes = regular(&physical)?;
                            let mut record: ObjectRecord<Value> = decode(&bytes)?;
                            if !page_record_bound(&record.schema, &record.owner_sha256, owner_sha) {
                                return Err(
                                    "producer partition original owner binding differs".into()
                                );
                            }
                            let object = record
                                .object
                                .as_object_mut()
                                .ok_or("producer partition object is not a map")?;
                            let keys = [
                                "captures",
                                "copy_intents",
                                "original_release",
                                "shared_originals",
                                "retiring",
                                "metadata_directory",
                                "metadata_identity",
                                "born_nanos",
                                "disposable_directory",
                                "directory_custody",
                            ];
                            let (_, custody) = super::super::inventory::inventory_pass(
                                (object, serde_json::Map::new()),
                                keys.len(),
                                |(object, mut custody), i| {
                                    let key = keys[i];
                                    if let Some(value) = object.remove(key) {
                                        custody.insert(key.into(), value);
                                    }
                                    (object, custody)
                                },
                            );
                            let custody: PreviousCustody =
                                serde_json::from_value(Value::Object(custody))
                                    .map_err(|e| e.to_string())?;
                            let object: Object =
                                serde_json::from_value(record.object).map_err(|e| e.to_string())?;
                            let current_name = Store::record_name(&object.path)?;
                            let file = Path::new(&current_name)
                                .file_name()
                                .unwrap()
                                .to_str()
                                .unwrap();
                            if !accepts_page_record(
                                name.as_bytes(),
                                entry.file_name().as_encoded_bytes(),
                                file.as_bytes(),
                                object.rolling.is_some(),
                                !object.consumers.is_empty(),
                                object.cache_lease.is_some(),
                            ) {
                                return Err("producer partition original address differs".into());
                            }
                            result.push(PreviousRecord {
                                name: format!("{name}/{file}"),
                                identity: fingerprint(&physical)?,
                                bytes,
                                object,
                                custody,
                            });
                            Ok(result)
                        },
                    )?;
                    Ok((buckets, result))
                },
            )
        })?;
    result.sort_by(|a, b| a.name.cmp(&b.name));
    Ok((buckets, result))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 38df8f914ca08df78b7fd72c9179bf1be5eb3597675ea78a2ff22403b3bd5e5a Use ordered replay_entries, walk_directory, source_inventory_matches and page_transition around archive moves and final owner publication.
pub(super) fn partition(
    directory: &Path,
    producer: &str,
    candidate: &str,
    bytes: &[u8],
    mut observer: impl FnMut(&str) -> Result<(), String>,
) -> Result<Value, String> {
    let previous: PreviousOwner = decode(bytes)?;
    let records = no_symlink_parents(directory, "producer-records")?;
    if !continue_binding(
        page_owner_bound(
            &previous.schema,
            &previous.producer,
            producer,
            &previous.record_layout,
        ),
        || {
            continue_binding(
                same_page_identity(&previous.directory_id, &directory_id(directory)?),
                || {
                    Ok(same_page_identity(
                        &previous.records_id,
                        &directory_id(&records)?,
                    ))
                },
            )
        },
    )? {
        return Err("producer partition input identity differs; preserve originals".into());
    }
    let gate = DirectoryGate::available(directory)?
        .ok_or("producer partition has live namespace writers")?;
    let owner_path = no_symlink_parents(directory, "objects.json")?;
    let owner_id = fingerprint(&owner_path)?;
    let owner_sha = sha256(bytes);
    let archive_name = format!("producer-partition-source-{owner_sha}");
    let archive = no_symlink_parents(directory, &archive_name)?;
    if !archive.exists() {
        let prepared = tempfile::Builder::new()
            .prefix("producer-partition-prepare-")
            .tempdir_in(directory)
            .map_err(|e| e.to_string())?;
        let binding = value!({"schema":"chrono-producer-layout-source/v1","owner_sha256":owner_sha,
            "records_id":previous.records_id,"directory_id":directory_id(prepared.path())?});
        write_json(&prepared.path().join("binding.json"), &binding, true)?;
        write_bytes(&prepared.path().join("owner.json"), bytes, true)?;
        fs::rename(prepared.path(), &archive).map_err(|e| e.to_string())?;
    }
    let bound_directory = directory_id(&archive)?;
    let binding = value!({"schema":"chrono-producer-layout-source/v1","owner_sha256":owner_sha,
        "records_id":previous.records_id,"directory_id":bound_directory});
    let archive_matches = || -> Result<bool, String> {
        let value = json(&regular(&archive.join("binding.json"))?)?;
        let observed = PageArchive {
            members: value.as_object().map(|object| object.len()),
            schema: value["schema"].as_str(),
            owner_sha256: value["owner_sha256"].as_str(),
            records_id: value["records_id"].as_str(),
            directory_id: value["directory_id"].as_str(),
        };
        continue_binding(
            page_archive_matches(
                &observed,
                &owner_sha,
                &previous.records_id,
                &bound_directory,
            ),
            || {
                Ok(prepared_registration_matches(
                    &regular(&archive.join("owner.json"))?,
                    bytes,
                ))
            },
        )
    };
    if !archive_matches()? {
        return Err("producer partition original archive changed".into());
    }
    let archive_id = directory_id(&archive)?;
    let (buckets, originals) = snapshot(&records, &archive, &owner_sha)?;
    let (directories, leases) = replay_entries(
        (Vec::new(), Vec::new()),
        originals.len(),
        |(mut directories, mut leases), i| {
            let original = &originals[i];
            let object = &original.object;
            if let Some((path, identity)) = page_metadata(
                original.custody.metadata_directory.as_deref(),
                original.custody.metadata_identity.as_deref(),
            )? {
                page_metadata_address(path, &sha256(object.path.as_bytes()))?;
                let path = no_symlink_parents(directory, path)?;
                page_directory_binding(PageDirectory::Metadata, &directory_id(&path)?, identity)?;
                directories.push(
                    DirectoryGate::available(&path)?
                        .ok_or("producer partition has live object metadata writers")?,
                );
            }
            let allocation = no_symlink_parents(directory, &object.path)?;
            match fs::symlink_metadata(&allocation) {
                Ok(_) => {
                    page_directory_binding(
                        PageDirectory::Allocation,
                        &directory_id(&allocation)?,
                        &object.identity,
                    )?;
                    directories.push(
                        DirectoryGate::available(&allocation)?
                            .ok_or("producer partition has live object metadata writers")?,
                    );
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                Err(e) => return Err(e.to_string()),
            }
            if let Some(lease) = &object.cache_lease {
                leases.push(
                    Lease::acquire(
                        &no_symlink_parents(directory, &lease.path)?,
                        Some(&lease.id),
                        false,
                        true,
                        None,
                    )?
                    .ok_or("producer partition has live allocation consumers")?,
                );
            }
            Ok::<_, String>((directories, leases))
        },
    )?;
    let stable = || -> Result<(), String> {
        gate.stable()?;
        let owner_matches = continue_binding(
            same_page_identity(&fingerprint(&owner_path)?, &owner_id),
            || Ok(prepared_registration_matches(&regular(&owner_path)?, bytes)),
        )?;
        let source_matches = continue_binding(owner_matches, || {
            continue_binding(
                same_page_identity(&directory_id(directory)?, &previous.directory_id),
                || {
                    Ok(same_page_identity(
                        &directory_id(&records)?,
                        &previous.records_id,
                    ))
                },
            )
        })?;
        if !continue_binding(source_matches, || {
            continue_binding(
                same_page_identity(&directory_id(&archive)?, &archive_id),
                archive_matches,
            )
        })? {
            return Err("producer partition original owner changed".into());
        }
        replay_entries((), directories.len(), |(), i| directories[i].stable())?;
        replay_entries((), leases.len(), |(), i| leases[i].stable())?;
        replay_entries((), originals.len(), |(), i| {
            Store::stable_in(
                directory,
                producer,
                &previous.directory_id,
                &originals[i].object,
            )
        })?;
        let (current_buckets, current) = snapshot(&records, &archive, &owner_sha)?;
        if !source_inventory_matches(
            current_buckets == buckets,
            current.len(),
            originals.len(),
            |i| {
                let a = &current[i];
                let b = &originals[i];
                same_page_member(
                    &a.name,
                    &b.name,
                    &a.identity,
                    &b.identity,
                    &a.bytes,
                    &b.bytes,
                )
            },
        ) {
            return Err("producer partition source changed during exclusion".into());
        }
        Ok(())
    };
    stable()?;
    let owner = Owner {
        schema: "chrono-retained-producer/v2".into(),
        producer: producer.into(),
        directory_id: previous.directory_id.clone(),
        records_id: previous.records_id.clone(),
    };
    let mut owner_bytes = serde_json::to_vec_pretty(&owner).map_err(|e| e.to_string())?;
    owner_bytes.push(b'\n');
    let (declarations, prepared) = replay_entries(
        (Vec::new(), BTreeMap::new()),
        originals.len(),
        |(mut declarations, mut prepared), i| {
            let original = &originals[i];
            let name = Store::record_name(&original.object.path)?;
            let next = ObjectRecord {
                schema: "chrono-retained-producer-object/v1".into(),
                owner_sha256: sha256(&owner_bytes),
                object: &original.object,
            };
            let next_bytes = serde_json::to_vec(&next).map_err(|e| e.to_string())?;
            keep(&no_symlink_parents(directory, &name)?, &next_bytes)?;
            prepared.insert(
                Path::new(&name).file_name().unwrap().to_owned(),
                next_bytes.clone(),
            );
            declarations.push(value!({"path":name,"sha256":sha256(&next_bytes),
            "original":{"path":format!("{archive_name}/{}",original.name),"sha256":sha256(&original.bytes),
                "length":original.bytes.len(),"identity":original.identity}}));
            Ok::<_, String>((declarations, prepared))
        },
    )?;
    let prepared_stable = || -> Result<(), String> {
        let seen = walk_directory(
            Entries(fs::read_dir(&records).map_err(|e| e.to_string())?),
            BTreeSet::new(),
            |mut seen, entry| {
                let entry = entry.map_err(|e| e.to_string())?;
                if page_bucket(entry.file_name().as_encoded_bytes()) {
                    return Ok(seen);
                }
                let file = entry.file_name();
                let expected = prepared_member(prepared.get(&file))?;
                let actual = regular(&no_symlink_parents(
                    &records,
                    file.to_str().ok_or("producer partition name is not UTF8")?,
                )?)?;
                if !prepared_registration_matches(&actual, expected) {
                    return Err("producer partition prepared registration changed".into());
                }
                seen.insert(file);
                Ok(seen)
            },
        )?;
        complete_prepared(seen.len(), prepared.len())?;
        Ok(())
    };
    prepared_stable()?;
    observer("paged-records-published")?;
    page_transition(stable(), prepared_stable, || {
        replay_entries(buckets.keys(), buckets.len(), |mut keys, _| {
            let name = keys.next().unwrap();
            let path = no_symlink_parents(&records, name)?;
            if path.exists() {
                fs::rename(&path, no_symlink_parents(&archive, name)?)
                    .map_err(|e| e.to_string())?;
            }
            Ok::<_, String>(keys)
        })?;
        Ok(())
    })?;
    observer("paged-buckets-archived")?;
    stable()?;
    prepared_stable()?;
    let record = value!({"schema":"chrono-producer-layout-partition/v1","producer":producer,"candidate":candidate,
        "source":{"path":format!("{archive_name}/owner.json"),"sha256":owner_sha,"length":bytes.len(),
            "identity":fingerprint(&archive.join("owner.json"))?,"original_identity":owner_id},
        "archive":binding,"registrations":declarations,"owner_sha256":sha256(&owner_bytes),
        "historical_custody":"retained-in-originals; no additional deletion eligibility",
        "historical_outcomes":"unchanged","disposal":"not-performed","task_completion":"not-claimed"});
    let receipt = Store::receipt_in(directory, "producer-partition", &record)?;
    page_transition(stable(), prepared_stable, || {
        write_bytes(&owner_path, &owner_bytes, false)
    })?;
    Ok(
        value!({"status":"partitioned","producer":producer,"receipt":receipt,
        "objects":originals.len(),"disposal":"not-performed","historical_outcomes":"unchanged"}),
    )
}
