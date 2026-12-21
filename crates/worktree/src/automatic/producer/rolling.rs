//! 已声明的临时目录按整个分配回收；目录内的测试输入与捕获共用寿命。
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Maintenance needs both an elapsed retention interval and six hours of inactivity.
pub fn temporary_idle(elapsed: Option<u64>, keep: u64) -> (ready: bool)
    ensures ready == match elapsed {
        None => false,
        Some(age) => age >= 21600 && age >= keep,
    },
{
    match elapsed {
        None => false,
        Some(age) => age >= 21600 && age >= keep,
    }
}

pub fn rolling_disposal(owned: bool, expired: bool, released: bool, exclusive: bool) -> (allowed: bool)
    ensures allowed <==> (owned && expired && released && exclusive),
{
    owned && expired && released && exclusive
}

pub fn rolling_keep(finished: bool, failed: bool, diagnostics: bool,
    success: u64, failure: u64, interrupted: u64) -> (seconds: u64)
    ensures
        !finished ==> seconds == interrupted,
        finished && (failed || diagnostics) ==> seconds == failure,
        finished && !failed && !diagnostics ==> seconds == success,
{
    if !finished { interrupted } else if failed || diagnostics { failure } else { success }
}

pub fn clamp_rolling_deadline(since: u64, keep: u64, cap: u64) -> (deadline: u64)
    ensures
        deadline <= cap,
        (since as int + keep as int) >= (cap as int) ==> deadline == cap,
        (since as int + keep as int) < (cap as int) ==> deadline as int == since as int + keep as int,
{
    if since >= cap || keep >= cap - since { cap } else { since + keep }
}
pub fn rolling_deadline(since:u64, keep:u64, cap:Option<u64>, overflow:&'static str)
    -> (out:Result<u64,&'static str>)
    ensures match cap {
        None => if since as int + keep as int > u64::MAX as int { out == Err(overflow) }
            else { out.is_ok() && out->Ok_0 as int == since as int + keep as int },
        Some(c) => out.is_ok() && out->Ok_0 <= c &&
            if since as int + keep as int >= c as int { out->Ok_0 == c }
            else { out->Ok_0 as int == since as int + keep as int },
    },
{
    if let Some(c) = cap { return Ok(clamp_rolling_deadline(since,keep,c)); }
    if keep > u64::MAX - since { return Err(overflow); }
    Ok(since+keep)
}

pub fn allocation_report<T>(allocated:bool,error:Option<&str>,host:Option<T>)
    -> (out:Result<T,String>)
    ensures if !allocated {
        out.is_err() && out->Err_0@ == match error { Some(e) => e@, None => "temporary allocation failed"@ }
    } else { match host {
        None => out.is_err() && out->Err_0@ == "temporary allocation was not published"@,
        Some(t) => out == Ok(t),
    } },
{
    if !allocated {
        return Err(match error { Some(e) => e.to_string(), None => "temporary allocation failed".to_string() });
    }
    match host { Some(t) => Ok(t), None => Err("temporary allocation was not published".to_string()) }
}

pub fn terminal_once<T,F:FnOnce()->Result<T,String>>(slot:&mut Option<T>, read:F)
    -> (out:Result<(),String>)
    requires read.requires(()),
    ensures if old(slot).is_some() { *final(slot) == *old(slot) && out.is_err()
        && out->Err_0@ == "temporary directory already has a terminal handoff"@ }
        else { match out {
            Ok(()) => final(slot).is_some() && read.ensures((),Ok(final(slot)->Some_0)),
            Err(e) => final(slot).is_none() && read.ensures((),Err(e)),
        } },
{
    if slot.is_some() { return Err("temporary directory already has a terminal handoff".to_string()); }
    let terminal = read()?;
    *slot=Some(terminal);
    Ok(())
}

/// Keep the allocation lease until the store is saved and closed.
pub fn publish_terminal<S,L,E,F:FnOnce(S)->Result<(),E>>(store:S,lease:&mut Option<L>,save:F)
    -> (out:Result<(),E>)
    requires save.requires((store,)),
    ensures save.ensures((store,),out),
        *final(lease) == if out.is_ok() { None } else { *old(lease) },
{
    save(store)?;
    *lease=None;
    Ok(())
}

pub fn staged_binding(schema:&str, owner:bool, address:bool) -> (out:Result<(),&'static str>)
    ensures out == if schema@ == "chrono-retained-producer-object/v1"@ && owner && address { Ok(()) }
        else { Err("staged metadata retirement binding differs") },
{
    if schema != "chrono-retained-producer-object/v1" || !owner || !address {
        return Err("staged metadata retirement binding differs");
    }
    Ok(())
}

pub fn staged_rights<L,G,E,F:FnOnce()->Result<Option<G>,E>>(lease:Result<Option<L>,E>, gate:F)
    -> (out:Result<Option<(L,G)>,E>)
    requires gate.requires(()),
    ensures match lease {
        Err(e) => out == Err(e), Ok(None) => out == Ok(None),
        Ok(Some(l)) => match out {
            Err(e) => gate.ensures((),Err(e)), Ok(None) => gate.ensures((),Ok(None)),
            Ok(Some((held,g))) => l == held && gate.ensures((),Ok(Some(g))),
        },
    },
{
    let Some(held)=lease? else { return Ok(None); };
    let Some(g)=gate()? else { return Ok(None); };
    Ok(Some((held,g)))
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;

/// Caller holds the producer's exclusive lease. Keep one iterator per level,
/// never follow links or take custody of a nested checkout or another volume.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn idle_seconds(path: &Path) -> std::io::Result<Option<u64>> {
    use std::os::unix::fs::MetadataExt;
    let root = fs::symlink_metadata(path)?;
    if !root.is_dir() {
        return Ok(None);
    }
    let mut latest = root.modified()?;
    let mut pending = vec![fs::read_dir(path)?];
    while let Some(entries) = pending.last_mut() {
        let Some(entry) = entries.next() else {
            pending.pop();
            continue;
        };
        let entry = entry?;
        let meta = entry.metadata()?;
        if meta.dev() != root.dev()
            || entry
                .file_name()
                .eq_ignore_ascii_case(std::ffi::OsStr::new(".git"))
        {
            return Ok(None);
        }
        latest = latest.max(meta.modified()?);
        if meta.is_dir() {
            pending.push(fs::read_dir(entry.path())?);
        } else if !meta.is_file() && !meta.is_symlink() {
            return Ok(None);
        }
    }
    Ok(latest.elapsed().ok().map(|age| age.as_secs()))
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Policy {
    success_keep_seconds: u64,
    failure_keep_seconds: u64,
    interrupted_keep_seconds: u64,
    metadata_keep_seconds: u64,
}

#[cfg(not(verus_keep_ghost))]
impl Policy {
    // verus-boundary 2f1febb01959abb606828404e7a21e4ade03912934a107b99abfd8774b8d2244 Feed the wall clock and interruption policy to rolling_deadline without a cap.
    pub(super) fn birth_window(&self) -> Result<(u64, u64), String> {
        let born_at = now()?;
        let deadline = rolling_deadline(
            born_at,
            self.interrupted_keep_seconds,
            None,
            "rolling birth deadline overflow",
        )?;
        Ok((born_at, deadline))
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Terminal {
    observed_at: u64,
    failed: bool,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Directory {
    pub(super) metadata: String,
    pub(super) metadata_identity: String,
    pub(super) born_at: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) deadline: Option<u64>,
    pub(super) diagnostics: bool,
    pub(super) terminal: Option<Terminal>,
    pub(super) disposal_intent: Option<Receipt>,
    pub(super) disposed: bool,
    pub(super) disposed_at: Option<u64>,
}

#[cfg(not(verus_keep_ghost))]
impl Directory {
    // verus-boundary d801570a1bbf37486eaa40f25cc4330efa86aac686a90b9253d49c7fb0c02c2c Bind rolling_deadline to the recorded optional birth cap.
    fn expires(&self, since: u64, keep: u64) -> Result<u64, String> {
        rolling_deadline(since, keep, self.deadline, "rolling expiry overflow")
            .map_err(String::from)
    }
}

#[derive(Clone)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Owner {
    root: PathBuf,
    config_path: String,
    producer: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2e73c5a413db48282710ffde40a09cdd08e2406f17069ea61910d4df607ffa61 Read native UNIX seconds and propagate clock errors.
pub(super) fn now() -> Result<u64, String> {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn physical_stable(directory: &Path, object: &Object) -> Result<(), String> {
    let path = no_symlink_parents(directory, &object.path)?;
    if let Some(rolling) = &object.rolling {
        if rolling.metadata != format!("rolling-metadata/{}", sha256(object.path.as_bytes()))
            || directory_id(&no_symlink_parents(directory, &rolling.metadata)?)?
                != rolling.metadata_identity
        {
            return Err("rolling directory metadata differs; preserve allocation".into());
        }
        if let Some(receipt) = &rolling.disposal_intent {
            let bytes = fs::read(no_symlink_parents(directory, &receipt.path)?)
                .map_err(|e| e.to_string())?;
            let intent = json(&bytes)?;
            if sha256(&bytes) != receipt.sha256
                || intent["schema"] != "chrono-rolling-directory-disposal/v1"
                || intent["path"] != object.path
                || intent["identity"] != object.identity
                || intent["birth"] != value!(object.intent)
                || intent["terminal"] != value!(rolling.terminal)
            {
                return Err("rolling directory disposal binding changed".into());
            }
            if matches!(fs::symlink_metadata(&path), Err(e) if e.kind() == std::io::ErrorKind::NotFound)
            {
                return Ok(());
            }
        }
        if rolling.disposed {
            return Err("disposed rolling directory has reappeared".into());
        }
    }
    if directory_id(&path)? != object.identity {
        return Err("producer artifact identity changed; preserve object".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
impl TemporaryHost {
    /// Resolve one committed owner snapshot after the original test child joins,
    /// then inspect every requested store under its own existing exclusion.
    #[cfg(feature = "producer-birth-test")]
    #[doc(hidden)]
    // verus-boundary 7b197368782160620866b51b0bb63af106185f9f5a3406e9dc2d9e9558e4cee6 Resolve registered stores and visit_producer_stores under each native store exclusion.
    pub fn retired_registered_fixture_stores(
        host_root: &Path,
        config_path: &str,
        producers: &[&str],
    ) -> Result<bool, String> {
        let stores = RetainedArtifact::resolve_stores(host_root, config_path, producers, true)?;
        super::visit_producer_stores((), &stores, &|(), index, (directory, _, _)| {
            ((), Self::retired_fixture_store(directory, producers[index]))
        })
        .1
    }

    /// Read the existing producer's retirement state for its private test owner.
    /// The caller must first join all allocators. This neither retires an object
    /// nor grants deletion rights over a shared store or any enclosing checkout.
    #[cfg(feature = "producer-birth-test")]
    #[doc(hidden)]
    pub fn retired_fixture_store(directory: &Path, producer: &str) -> Result<bool, String> {
        match fs::symlink_metadata(directory) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(true),
            Err(error) => return Err(error.to_string()),
            Ok(kind) if !kind.is_dir() || kind.file_type().is_symlink() => {
                return Err("fixture producer namespace is not a physical directory".into());
            }
            Ok(_) => (),
        }
        let Some(gate) = DirectoryGate::available(directory)? else {
            return Ok(false);
        };
        let store = Store::open(directory, producer, false)?;
        let (objects, errors) = store.records()?;
        if !errors.is_empty() {
            return Err("fixture producer registrations are unknown".into());
        }
        let mut metadata_empty = true;
        let mut members_known = true;
        for entry in fs::read_dir(directory).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let kind = entry.file_type().map_err(|e| e.to_string())?;
            use crate::verified_lifecycle::{ProducerNamespaceMember, producer_namespace_member};
            let name = entry.file_name();
            let member = name
                .to_str()
                .map(producer_namespace_member)
                .unwrap_or(ProducerNamespaceMember::Unknown);
            match member {
                ProducerNamespaceMember::Owner => members_known &= kind.is_file(),
                ProducerNamespaceMember::Records => members_known &= kind.is_dir(),
                ProducerNamespaceMember::Metadata => {
                    if !kind.is_dir() {
                        return Ok(false);
                    }
                    metadata_empty &= fs::read_dir(entry.path())
                        .map_err(|e| e.to_string())?
                        .next()
                        .transpose()
                        .map_err(|e| e.to_string())?
                        .is_none();
                }
                ProducerNamespaceMember::Disposals if kind.is_dir() => {
                    let (trash, _) = trash(&store)?;
                    for pending in fs::read_dir(trash).map_err(|e| e.to_string())? {
                        let pending = pending.map_err(|e| e.to_string())?;
                        metadata_empty &= pending.file_name() == "owner.json";
                    }
                }
                _ => members_known = false,
            }
        }
        gate.stable()?;
        store.owner_stable()?;
        Ok(crate::verified_lifecycle::producer_namespace_retired(
            objects.is_empty(),
            metadata_empty,
            members_known,
        ))
    }

    /// 由现役宿主政策取得整个临时目录的所有权，不接管已有分配。
    // verus-boundary 2d4cb96142f99b3a840dcd8aa72dd3c24e58ac12dad53bf0f318bfa84d0006ab Bind loaded_index, allocate_owned and allocation_report to the adopted producer, stable inputs and native publication result.
    pub fn registered_allocate(
        host_root: &Path,
        config_path: &str,
        producer: &str,
        prefix: &str,
    ) -> Result<Self, String> {
        let root = fs::canonicalize(host_root).map_err(|e| e.to_string())?;
        let (config, bytes) = crate::configuration(&root, config_path)?;
        let mut allocated = None;
        let report = start::with_report(
            &root,
            config_path,
            config,
            &bytes,
            "producer-allocation",
            "allocated",
            |r, _, report| {
                let inputs = PolicyInputs::load(r, &root, config_path, &bytes)?
                    .ok_or("temporary allocation owner is not adopted")?;
                let producers = &inputs.policy.retained_producers;
                let index = loaded_index(producers.len(), |i| {
                    let p = &producers[i];
                    p.id == producer && p.temporary
                })
                .ok_or("whole temporary directory ownership is not adopted")?;
                let declaration = &producers[index];
                inputs.stable(r)?;
                let allocation = Self::allocate_owned(
                    &declaration.directory(&inputs.policy.coordinator_root)?,
                    producer,
                    &declaration.generated_outputs,
                    prefix,
                    Some((
                        Owner {
                            root: inputs.policy.coordinator_root.clone(),
                            config_path: inputs.config_path.clone(),
                            producer: producer.into(),
                        },
                        declaration
                            .rolling_directory
                            .as_ref()
                            .ok_or("whole temporary directory ownership is not adopted")?,
                    )),
                )?;
                report["allocation"] = value!(allocation.path());
                allocated = Some(allocation);
                inputs.stable(r)
            },
        )?;
        allocation_report(
            report["status"] == "allocated",
            report["error"].as_str(),
            allocated,
        )
    }

    /// 调用方已加入自身任务并结束原件消费；失败现场按宿主期限保留。
    /// 不改变工作树任务的终态，也不据句柄消失推断测试成功。
    // verus-boundary b675f5f249c2974c24f2e57faa5be9c043f92f440d6ab3c2d0998b3416ab2861 Use loaded_index, stable_allocation, terminal_once and publish_terminal before the native maintenance request.
    pub fn finish(&mut self, failed: bool) -> Result<Value, String> {
        let owner = self
            .owner
            .clone()
            .ok_or("allocation has no whole-directory ownership")?;
        let path = self
            .path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("allocation name UTF8")?
            .to_owned();
        let (config, bytes) = crate::configuration(&owner.root, &owner.config_path)?;
        start::with_report(
            &owner.root,
            &owner.config_path,
            config,
            &bytes,
            "producer-finish",
            "finished",
            |r, _, report| {
                let inputs = PolicyInputs::load(r, &owner.root, &owner.config_path, &bytes)?
                    .ok_or("temporary allocation owner is not adopted")?;
                let producers = &inputs.policy.retained_producers;
                let index = loaded_index(producers.len(), |i| {
                    let p = &producers[i];
                    p.id == owner.producer && p.rolling_directory.is_some()
                })
                .ok_or("rolling directory policy is no longer adopted")?;
                let declaration = &producers[index];
                let directory = declaration.directory(&inputs.policy.coordinator_root)?;
                let mut store = Store::open(&directory, &owner.producer, false)?;
                let i = store.load(&path)?;
                store.stable(&store.state.objects[i])?;
                stable_allocation(self.lease.as_ref(), Lease::stable)?;
                inputs.stable(r)?;
                let record = Arc::make_mut(&mut store.state.objects[i]);
                let rolling = record
                    .rolling
                    .as_mut()
                    .ok_or("whole-directory birth missing")?;
                terminal_once(&mut rolling.terminal, || {
                    Ok(Terminal {
                        observed_at: now()?,
                        failed,
                    })
                })?;
                publish_terminal(store, &mut self.lease, |mut store| store.save(i))?;
                report["producer_objects"] = value!([]);
                report["maintenance_request"] =
                    super::super::service::handoff(&inputs, "producer-finish");
                report["disposal"] = value!("not-attempted");
                Ok(())
            },
        )
    }

    /// 生产者声明有限诊断用途，不建立需要人工释放的永久引用。
    // verus-boundary 9f89db26b37b48a2c4130e380ef709bc1980034cdea70f61b6d7cf94620fb8bc Forward the owned allocation to registered retention after stable_allocation.
    pub fn retain_diagnostic(&self) -> Result<(), String> {
        let owner = self
            .owner
            .as_ref()
            .ok_or("finite diagnostic retention requires whole-directory ownership")?;
        let directory = self.path.parent().ok_or("allocation parent")?;
        stable_allocation(self.lease.as_ref(), Lease::stable)?;
        Self::retain_registered_diagnostic(directory, &owner.producer, &self.path)
    }

    pub fn retain_registered_diagnostic(
        directory: &Path,
        producer: &str,
        allocation: &Path,
    ) -> Result<(), String> {
        let relative = allocation
            .strip_prefix(directory)
            .map_err(|e| e.to_string())?;
        let name = relative.to_str().ok_or("allocation UTF8")?;
        let mut store = Store::open(directory, producer, false)?;
        let i = store.load(name)?;
        store.stable(&store.state.objects[i])?;
        let binding = store.state.objects[i]
            .cache_lease
            .as_ref()
            .ok_or("allocation lease missing")?;
        let held = Lease::acquire(
            &no_symlink_parents(directory, &binding.path)?,
            Some(&binding.id),
            false,
            false,
            None,
        )?
        .ok_or("allocation is being recovered")?;
        held.stable()?;
        Arc::make_mut(&mut store.state.objects[i])
            .rolling
            .as_mut()
            .ok_or("whole directory ownership missing")?
            .diagnostics = true;
        store.save(i)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn drain(
    policy: &ProducerPolicy,
    inputs: &PolicyInputs,
    r: &mut Runner,
    directory: &Path,
    object: &Object,
    held: Option<&Lease>,
) -> Result<Value, String> {
    let rolling = object
        .rolling
        .as_ref()
        .ok_or("rolling directory birth missing")?;
    let protected = |reason: &str| value!({"status":"protected","reason":reason});
    let Some(retention) = policy.rolling_directory.as_ref() else {
        return Ok(protected("whole-directory policy is no longer adopted"));
    };
    let since = rolling
        .terminal
        .as_ref()
        .map_or(rolling.born_at, |t| t.observed_at);
    let keep = crate::verified_lifecycle::rolling_keep(
        rolling.terminal.is_some(),
        rolling.terminal.as_ref().is_some_and(|t| t.failed),
        rolling.diagnostics,
        retention.success_keep_seconds,
        retention.failure_keep_seconds,
        retention.interrupted_keep_seconds,
    );
    // A birth deadline cannot shorten an active task or its diagnostic window.
    let expires = since
        .checked_add(keep.max(21600))
        .ok_or("temporary expiry overflow")?;
    let released = object.consumers.values().all(|c| c.released);
    if !crate::verified_lifecycle::rolling_disposal(
        true,
        now()? >= expires,
        released,
        held.is_some(),
    ) {
        return Ok(protected(
            "retention window, live capability or unreleased actual consumer",
        ));
    }
    let held = held.unwrap();
    let mut store = Store::open(directory, &policy.id, false)?;
    let i = store.load(&object.path)?;
    store.stable(&store.state.objects[i])?;
    if value!(store.state.objects[i]) != value!(object) {
        return Err("rolling allocation changed before disposal".into());
    }
    if rolling.disposed {
        return Ok(
            value!({"status":"already-disposed","physical_absence":"verified",
            "metadata":retire(policy, inputs, r, &mut store, object, held, false)?}),
        );
    }
    let allocation = directory.join(&object.path);
    let idle = || match idle_seconds(&allocation) {
        Ok(age) => Ok(temporary_idle(age, 0)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && rolling.disposal_intent.is_some() => {
            Ok(
                matches!(fs::symlink_metadata(&allocation), Err(missing) if missing.kind() == std::io::ErrorKind::NotFound),
            )
        }
        Err(e) => Err(e.to_string()),
    };
    if !idle()? {
        return Ok(protected("recent directory activity or unsafe member"));
    }
    if rolling.disposal_intent.is_none() {
        let intent = Store::receipt_in(
            directory,
            &format!("{}/disposal-intent", rolling.metadata),
            &value!({"schema":"chrono-rolling-directory-disposal/v1","path":object.path,
                "identity":object.identity,"birth":object.intent,"terminal":rolling.terminal,
                "policy_sha256":sha256(&inputs.policy_bytes)}),
        )?;
        Arc::make_mut(&mut store.state.objects[i])
            .rolling
            .as_mut()
            .unwrap()
            .disposal_intent = Some(intent);
        store.save(i)?;
    }
    let current = store.state.objects[i].clone();
    let record_path = no_symlink_parents(directory, &Store::record_name(&object.path)?)?;
    let record = fs::read(&record_path).map_err(|e| e.to_string())?;
    let name = allocation
        .strip_prefix(&inputs.policy.coordinator_root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("rolling path UTF8")?
        .to_owned();
    let mut result = value!({"automatic_cleanup":true,"artifact_disposals":[],
        "status":"failed","unit":"owned-directory","expires":expires});
    let effect = artifact_disposal::dispose(
        &inputs.policy.coordinator_root,
        &[name.clone()],
        std::slice::from_ref(&allocation),
        &mut result,
        || {
            inputs.stable(r)?;
            held.stable()?;
            store.stable(&current)?;
            if fs::read(&record_path).map_err(|e| e.to_string())? != record {
                return Err("rolling allocation references changed before deletion".into());
            }
            crate::artifact_disposal::source_safe(r, &inputs.policy.coordinator_root, &name)?;
            if !idle()? {
                return Err("temporary allocation changed during disposal".into());
            }
            held.stable()?;
            store.stable(&current)
        },
    );
    match effect {
        Ok(()) => {
            let completed = Arc::make_mut(&mut store.state.objects[i])
                .rolling
                .as_mut()
                .unwrap();
            completed.disposed = true;
            completed.disposed_at = Some(now()?);
            store.save(i)?;
            result["status"] = value!("disposed");
            let completed = store.state.objects[i].clone();
            result["metadata"] = retire(policy, inputs, r, &mut store, &completed, held, false)?;
        }
        Err(error) => result["error"] = value!(error),
    }
    Ok(result)
}

// A constant owner declaration gives this staging directory one narrow purpose:
// complete removal of already retired producer metadata. No per-file catalogue.
#[cfg(not(verus_keep_ghost))]
fn trash(store: &Store) -> Result<(PathBuf, Vec<u8>), String> {
    let path = no_symlink_parents(&store.directory, "rolling-disposals")?;
    let fresh = match fs::create_dir(&path) {
        Ok(()) => true,
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => false,
        Err(e) => return Err(e.to_string()),
    };
    let expected = value!({"schema":"chrono-producer-metadata-disposal/v1",
        "identity":directory_id(&path)?,"owner_sha256":sha256(&store.owner_bytes),
        "children":"exclusively-retired-metadata"});
    let declaration = path.join("owner.json");
    if fresh {
        write_json(&declaration, &expected, true)?;
    }
    let bytes = fs::read(&declaration).map_err(|e| e.to_string())?;
    if json(&bytes)? != expected {
        return Err("metadata disposal namespace differs".into());
    }
    Ok((path, bytes))
}

#[cfg(not(verus_keep_ghost))]
fn empty_trash(store: &Store, inputs: &PolicyInputs, r: &mut Runner) -> Result<usize, String> {
    let (path, owner) = trash(store)?;
    let Some(gate) = DirectoryGate::available(&path)? else {
        return Ok(0);
    };
    let relative = path
        .strip_prefix(&inputs.policy.coordinator_root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("metadata path UTF8")?;
    crate::artifact_disposal::source_safe(r, &inputs.policy.coordinator_root, relative)?;
    let mut count = 0;
    for entry in fs::read_dir(&path).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        if entry.file_name() == "owner.json" {
            continue;
        }
        inputs.stable(r)?;
        store.owner_stable()?;
        gate.stable()?;
        if fs::read(path.join("owner.json")).map_err(|e| e.to_string())? != owner {
            return Err("metadata disposal owner changed".into());
        }
        let kind = entry.file_type().map_err(|e| e.to_string())?;
        if kind.is_dir() {
            fs::remove_dir_all(entry.path())
        } else if kind.is_file() || kind.is_symlink() {
            fs::remove_file(entry.path())
        } else {
            return Err("special file in metadata disposal namespace".into());
        }
        .map_err(|e| e.to_string())?;
        count += 1;
    }
    Ok(count)
}

#[cfg(not(verus_keep_ghost))]
fn retire(
    policy: &ProducerPolicy,
    inputs: &PolicyInputs,
    r: &mut Runner,
    store: &mut Store,
    object: &Object,
    held: &Lease,
    staged: bool,
) -> Result<Value, String> {
    let rolling = object.rolling.as_ref().ok_or("rolling ownership missing")?;
    let retention = policy
        .rolling_directory
        .as_ref()
        .ok_or("rolling policy missing")?;
    let expires = rolling.expires(
        rolling
            .disposed_at
            .ok_or("physical disposal time missing")?,
        retention.metadata_keep_seconds,
    )?;
    if now()? < expires {
        return Ok(value!({"status":"retained","expires":expires}));
    }
    if !rolling.disposed
        || object.consumers.values().any(|c| !c.released)
        || fs::symlink_metadata(store.directory.join(&object.path)).is_ok()
    {
        return Err(
            "metadata retirement requires released consumers and verified physical absence".into(),
        );
    }
    inputs.stable(r)?;
    held.stable()?;
    store.stable(object)?;
    let (trash, owner) = trash(store)?;
    let Some(gate) = DirectoryGate::available(&trash)? else {
        return Ok(value!({"status":"retained","reason":"metadata disposal busy"}));
    };
    let metadata = no_symlink_parents(&store.directory, &rolling.metadata)?;
    let archived = metadata.join("retired-record.json");
    let active = no_symlink_parents(&store.directory, &Store::record_name(&object.path)?)?;
    if !staged {
        let bytes = fs::read(&active).map_err(|e| e.to_string())?;
        let declaration = json(&bytes)?;
        if declaration["object"] != value!(object)
            || declaration["owner_sha256"] != sha256(&store.owner_bytes)
        {
            return Err("allocation record changed before metadata retirement".into());
        }
        crate::artifact_disposal::publish_entry(&active, &archived)?;
    } else if active.exists() {
        return Err("retired allocation has an active declaration".into());
    }
    inputs.stable(r)?;
    held.stable()?;
    store.stable(object)?;
    gate.stable()?;
    if fs::read(trash.join("owner.json")).map_err(|e| e.to_string())? != owner {
        return Err("metadata disposal owner changed".into());
    }
    let destination = trash.join(sha256(object.path.as_bytes()));
    // This atomic handoff moves every receipt and the held allocation lease.
    // Interrupted physical removal is recovered by the constant namespace owner.
    crate::artifact_disposal::publish_entry(&metadata, &destination)?;
    if directory_id(&destination)? != rolling.metadata_identity {
        return Err("retired metadata identity changed".into());
    }
    drop(store.object_guard.take());
    fs::remove_dir_all(&destination).map_err(|e| e.to_string())?;
    match fs::symlink_metadata(&destination) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        _ => return Err("metadata disposal absence not established".into()),
    }
    Ok(value!({"status":"disposed","physical_absence":"verified"}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 210843009f728a584c52741cdba433d8f35566a0b913d54ef93c08d581a737be Walk physical metadata via walk_directory and apply staged_binding and staged_rights before calling retire under both exclusions.
pub(super) fn recover(
    policy: &ProducerPolicy,
    inputs: &PolicyInputs,
    r: &mut Runner,
    directory: &Path,
    report: &mut Value,
) -> Result<(), String> {
    if policy.rolling_directory.is_none() {
        return Ok(());
    }
    let mut store = Store::open(directory, &policy.id, false)?;
    let removed = empty_trash(&store, inputs, r)?;
    let metadata = no_symlink_parents(directory, "rolling-metadata")?;
    let mut recovered = 0;
    if metadata.exists() {
        let entries = fs::read_dir(metadata).map_err(|e| e.to_string())?;
        recovered = super::super::retirement::walk_directory(
            super::super::retirement::Entries(entries),
            (0usize, &mut store, r),
            |(n, store, r), entry| {
                let entry = entry.map_err(|e| e.to_string())?;
                let record = entry.path().join("retired-record.json");
                if !record.exists() {
                    return Ok((n, store, r));
                }
                let declaration = json(&fs::read(&record).map_err(|e| e.to_string())?)?;
                let object: Object = serde_json::from_value(declaration["object"].clone())
                    .map_err(|e| e.to_string())?;
                staged_binding(
                    declaration["schema"].as_str().unwrap_or_default(),
                    declaration["owner_sha256"] == sha256(&store.owner_bytes),
                    object
                        .rolling
                        .as_ref()
                        .is_some_and(|d| directory.join(&d.metadata) == entry.path()),
                )?;
                let binding = object
                    .cache_lease
                    .as_ref()
                    .ok_or("staged allocation lease missing")?;
                let Some((held, gate)) = staged_rights(
                    Lease::acquire(
                        &no_symlink_parents(directory, &binding.path)?,
                        Some(&binding.id),
                        false,
                        true,
                        None,
                    ),
                    || DirectoryGate::available(&entry.path()),
                )?
                else {
                    return Ok((n, store, r));
                };
                store.object_guard = Some(gate);
                retire(policy, inputs, r, store, &object, &held, true)?;
                drop(store.object_guard.take());
                Ok((n + 1, store, r))
            },
        )?
        .0;
    }
    report["rolling_metadata"] =
        value!({"retired_namespaces_removed":removed,"interrupted_handoffs_recovered":recovered});
    Ok(())
}
