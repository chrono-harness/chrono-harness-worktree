//! Host-opted original custody. Without a host policy the worktree writes only its own files.
use vstd::prelude::*;

verus! {
/// The caller uses its own writer only when the host returns Ok(false).
pub(crate) fn publish_accepted<O, E, A, P>(owner: Option<&O>, accepts: A, publish: P)
    -> (answer: Result<bool, E>)
    where A: FnOnce(&O) -> Result<bool, E>, P: FnOnce(&O) -> Result<bool, E>,
    requires forall|o: &O| accepts.requires((o,)),
        forall|o: &O| publish.requires((o,)),
    ensures match owner {
        None => answer == Ok::<bool, E>(false),
        Some(o) => exists|selected: Result<bool, E>| #[trigger] accepts.ensures((o,), selected)
            && match selected {
                Ok(true) => publish.ensures((o,), answer),
                Ok(false) => answer == Ok::<bool, E>(false),
                Err(error) => answer == Err::<bool, E>(error),
            },
    },
{
    let Some(owner) = owner else { return Ok(false); };
    let selected = accepts(owner);
    let ghost observed = selected;
    let answer = match selected {
        Ok(true) => publish(owner),
        Ok(false) => Ok(false),
        Err(error) => Err(error),
    };
    assert(accepts.ensures((owner,), observed));
    assert(match observed {
        Ok(true) => publish.ensures((owner,), answer),
        Ok(false) => answer == Ok::<bool, E>(false),
        Err(error) => answer == Err::<bool, E>(error),
    });
    answer
}
}

#[cfg(not(verus_keep_ghost))]
use crate::retention_session::Session;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle as policy;
#[cfg(not(verus_keep_ghost))]
use serde::de::DeserializeOwned;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    collections::BTreeMap,
    fs,
    io::{ErrorKind, Write},
    os::unix::fs::OpenOptionsExt,
    path::{Path, PathBuf},
    rc::{Rc, Weak},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) const POLICY_PATH: &str = ".chrono-harness/retention.json";

#[cfg(not(verus_keep_ghost))]
::std::thread_local! {
    static SESSIONS: RefCell<BTreeMap<(PathBuf, bool), Weak<RefCell<Session>>>> = RefCell::new(BTreeMap::new());
}

/// Forward active host-original capabilities whenever worktree starts a native child.
/// Duplicates share the original file descriptions, including after this process exits.
#[cfg(not(verus_keep_ghost))]
// verus-boundary bfe3780a7a204742cf0293ab5f839843b17678440bae1fac0d72fba4e29bdc1b Upgrade native weak session handles and pass each descriptor batch through recover_entries before borrowing file descriptors.
pub(crate) fn forward_scope() -> Result<crate::process_fds::Scope, String> {
    use std::os::fd::AsFd;
    let sessions = SESSIONS.with(|all| {
        all.borrow()
            .values()
            .filter_map(Weak::upgrade)
            .collect::<Vec<_>>()
    });
    let mut files = Vec::new();
    policy::recover_entries(&mut files, sessions.len(), |output, i| {
        output.extend(sessions[i].borrow_mut().descriptors()?);
        Ok::<_, String>(output)
    })?;
    let borrowed = files.iter().map(AsFd::as_fd).collect::<Vec<_>>();
    crate::process_fds::Scope::new(&borrowed)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone)]
pub struct Inventory {
    root: PathBuf,
    session: Rc<RefCell<Session>>,
}

#[cfg(not(verus_keep_ghost))]
impl Inventory {
    // verus-boundary 269e2d57ad654252341c1e8ab39791df875c9be535135c5dfeb89cc49988d524 Provide filesystem metadata, canonical root, maintenance mode, weak handles and session operations to retention_inventory and retention_session.
    pub fn adopted(root: &Path) -> Result<Option<Self>, String> {
        policy::retention_inventory(
            fs::symlink_metadata(root.join(POLICY_PATH))
                .map(|_| ())
                .map_err(|e| (e.kind() == ErrorKind::NotFound, e.to_string())),
            || {
                let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
                let session = SESSIONS.with(|all| {
                    let mut all = all.borrow_mut();
                    let key = (
                        root.clone(),
                        crate::maintenance_signal::RoundGuard::active(),
                    );
                    policy::retention_session(
                        all.get(&key).and_then(Weak::upgrade),
                        || {
                            all.retain(|_, weak| weak.strong_count() != 0);
                            Ok((Session::open(&root)?, all))
                        },
                        |(mut session, all)| {
                            session.call::<()>(json!({"operation":"explicit-read-scopes"}))?;
                            Ok((session, all))
                        },
                        |(session, mut all)| {
                            let shared = Rc::new(RefCell::new(session));
                            all.insert(key, Rc::downgrade(&shared));
                            shared
                        },
                    )
                })?;
                Ok(Self { root, session })
            },
        )
    }

    // verus-boundary e2777df222f80e0e9102d110d6a74b025cad9436ae87e8e057de4f9350631c8e Borrow the live native Session and deserialize its operation response.
    fn call<T: DeserializeOwned>(&self, op: Value) -> Result<T, String> {
        self.session.borrow_mut().call(op)
    }
    // verus-boundary 5bfbc5253364ee6d34a1d0beb40b37461678cd7b989ea615b05e8c862750fe36 Encode the inventory RPC envelope around the supplied JSON fact.
    fn fact<T: DeserializeOwned>(&self, fact: Value) -> Result<T, String> {
        self.call(json!({"operation":"inventory","fact":fact}))
    }
    // verus-boundary 9f693bc43c1adcbd237a0c07b3d44becf54f29919c71b783d01f95715887243d Decode the custodian's exact enrolled-path response for a possible cache retry.
    pub(crate) fn enrolled(&self, path: &str) -> Result<bool, String> {
        self.fact(json!({"action":"enrolled","path":path}))
    }
    // verus-boundary f4035d8040422e6b269d02d8a24fc9355545f23b57253ba677a0fbf9a44285ab Encode the publication RPC envelope around the supplied JSON action.
    fn publication<T: DeserializeOwned>(&self, action: Value) -> Result<T, String> {
        self.call(json!({"operation":"publication","action":action}))
    }
    // verus-boundary 8786906db76dd35adfbdbef76b0b517c60a5ee6a05129fc65b6a2b26306819d5 Send the exact native path and original paths in the dependencies request.
    pub fn dependencies_paths(&self, path: &str, originals: &[String]) -> Result<(), String> {
        self.call(json!({"operation":"dependencies","path":path,"originals":originals}))
    }
    // verus-boundary f6c3ab1b3550218e93ac294c547d164196d8b93c76be910524b2190f9180d3df Serialize the role and native path array in the inventory references request.
    pub fn reference_paths(&self, role: &str, paths: &[String]) -> Result<(), String> {
        self.fact(json!({"action":"references","role":role,"paths":paths}))
    }
    // verus-boundary 2bd203090b03fa746b02d8b16b3171200accb07002ba2d4aae3938ccf0e40078 Encode the prune flag on the role and remaining paths in the inventory references request.
    pub fn prune_reference_paths(&self, role: &str, paths: &[String]) -> Result<(), String> {
        self.fact(json!({"action":"references","role":role,"paths":paths,"prune":true}))
    }
    // verus-boundary f57c1bd99a2847f33857b0ae8028dfaa054b8648c81196f819061aee38e21bcb Query the inventory with path, SHA-256 and length and return its decoded publication fact.
    pub fn published_original(
        &self,
        path: &str,
        sha256: &str,
        length: u64,
    ) -> Result<bool, String> {
        self.fact(json!({"action":"published","path":path,"sha256":sha256,"length":length}))
    }
    // verus-boundary 2ece822328d89b3a72c31382b552f2b6485d07f3e92b1be0bfd899e2246f804f Send the producer and path in the status request and return the native JSON reply.
    pub fn producer_status(&self, producer: &str, path: &str) -> Result<Value, String> {
        self.fact(json!({"action":"status","producer":producer,"path":path}))
    }
    // verus-boundary ee2d39e464906d1ba419bd6feff5ce9d6d81092b751cb83d69aa30764ec50a90 Send producer and path to the host and return its acceptance reply.
    pub fn accepts(&self, producer: &str, path: &str) -> Result<bool, String> {
        self.call(json!({"operation":"accepts","producer":producer,"path":path}))
    }
    // verus-boundary 2ef2a49987d3fe1f1d701234a998c70ff448bd504a8cd9a4eee55bad0c1b19d9 Encode a retain-diagnostic publication request for the native path.
    pub fn retain_diagnostic_path(&self, path: &str) -> Result<(), String> {
        self.publication(json!({"kind":"retain-diagnostic","path":path}))
    }
    // verus-boundary 019e487ec07a8fba51aadddeb2be3dff24561f5c5abd340f01c0d5a4a0794c4c Pass the create-referenced acknowledgement to after_check before constructing the native Publication.
    pub fn create_referenced(
        &self,
        producer: &str,
        path: &str,
        role: &str,
        outcome: Value,
    ) -> Result<Publication, String> {
        policy::after_check(
            self.publication(json!({"kind":"create-referenced","path":path,"producer":producer,"reference":role,"outcome":outcome})),
            || Ok(Publication::new(self.clone(), path)),
        )
    }
    // verus-boundary 1d36eb2b79cde594be65278aa2515bb60652f583d47cbe5bb60c45d8dcd37a44 Send the resume-directory request and construct the native handle through selected_publication.
    pub(crate) fn resume_unfinished_directory(
        &self,
        producer: &str,
        path: &str,
    ) -> Result<Option<Publication>, String> {
        policy::selected_publication(
            self.publication(json!({"kind":"resume-directory","path":path,"producer":producer})),
            || Publication::new(self.clone(), path),
        )
    }
    // verus-boundary 07b00ea7af718b0884a6e6de5a4ba55ec21d46667c0ed99eb74a342e1fcb45eb Resolve the native parent, append the original basename and pass root stripping and UTF-8 results to relative_output.
    fn relative(&self, path: &Path) -> Result<String, String> {
        let parent = fs::canonicalize(path.parent().ok_or("missing output parent")?)
            .map_err(|e| e.to_string())?;
        let path = parent.join(path.file_name().ok_or("missing output name")?);
        policy::relative_output(
            path.strip_prefix(&self.root).ok().map(Path::to_str),
            crate::document::relative_path,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
pub struct Guard {
    owner: Inventory,
    close: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
impl Guard {
    // verus-boundary afa0c918ace5fc72b3d4755452c848b3b1e77a1868e486fe7fc2aaf55d6ccafa Store the native inventory and its one-shot JSON release request.
    fn new(owner: Inventory, close: Value) -> Self {
        Self {
            owner,
            close: Some(close),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Guard {
    // verus-boundary 29031b00b8aafa183b0461ded5ddab69f82a60b7a769b60d2299cee0189f1468 Take the native JSON release request once and pass it to with_pending for best-effort owner notification.
    fn drop(&mut self) {
        // EOF releases all remaining capabilities if the owner has already exited.
        let _ = policy::with_pending(self.close.take(), (), |close| {
            self.owner.publication::<()>(close)
        });
    }
}

#[cfg(not(verus_keep_ghost))]
pub type ReadScope = Option<Guard>;

#[cfg(not(verus_keep_ghost))]
// verus-boundary e26ea1408162360cd5856b2d0583e1947f459f3f763a6eea206be6b71b94a8d2 Request scope_fields from the host and store its exact token in the end-scope request.
fn scope(owner: Inventory, request: policy::RetentionScope<'_>) -> Result<Guard, String> {
    let (path, inputs) = policy::scope_fields(request);
    let token: u64 = owner.publication(json!({"kind":"scope","path":path,"inputs":inputs}))?;
    Ok(Guard::new(owner, json!({"kind":"end-scope","token":token})))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 23026ebeec927c586d75f4d8ec9b907a7b38b2c1b58e984404abcbe0cd0fbb30 Use with_pending to acquire an Inputs scope only for an adopted inventory.
pub(crate) fn read_scope(root: &Path) -> Result<ReadScope, String> {
    policy::with_pending(Inventory::adopted(root)?, None, |owner| {
        scope(owner, policy::RetentionScope::Inputs).map(Some)
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0cd5e8d28ce254bd22cb41577e623d2f1103c4619941de64faf6ced5cc88dc6b Supply the native publication path for the Output scope.
pub fn published_output_scope(p: &Publication) -> Result<ReadScope, String> {
    scope(p.owner.clone(), policy::RetentionScope::Output(&p.path)).map(Some)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1546e269ca8dfad8f70b1a3fb6c61ab97307456ee26abb9d2f1ba93a1c7a3953 Supply the native publication path for the Publication scope with its inputs.
pub fn publication_read_scope(p: &Publication) -> Result<ReadScope, String> {
    scope(
        p.owner.clone(),
        policy::RetentionScope::Publication(&p.path),
    )
    .map(Some)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 95a3b84c76efb22ff98256f5644f4f255884c6b5b799390957ab4084fb2bc057 Issue the JSON read request and provide the native release-read guard constructor to held_original.
fn read(root: &Path, path: &str, consumer: Option<&str>) -> Result<Option<Guard>, String> {
    policy::held_original(
        Inventory::adopted(root),
        |owner| owner.publication(json!({"kind":"read","path":path,"consumer":consumer})),
        |owner, token| Guard::new(owner, json!({"kind":"release-read","token":token})),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5a40173845a000bf6b89f5d82eb3527c40656d389dc84fc7bd016b5731dd8d3f Supply the native path without a named reader.
pub(crate) fn read_guard(root: &Path, path: &str) -> Result<Option<Guard>, String> {
    read(root, path, None)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 81ed1160d88f8e11afa5fff9e2d391c377526da512e0865825e83f550ee2f296 Forward the exact consumer identifier to the native read protocol.
pub(crate) fn consumer_read_guard(
    root: &Path,
    path: &str,
    consumer: &str,
) -> Result<Option<Guard>, String> {
    read(root, path, Some(consumer))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c0da660882ba84b5fab269387013fd4ff472c53d49adf61aaef828ff7e53ac89 Supply the SHA-256 of the slot bytes to report_role.
pub(crate) fn current_report_role(slot: &str) -> String {
    policy::report_role(slot, |s| crate::document::sha256(s.as_bytes()))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3e25ada2da56802502590434936284737ce5e50bc75e1c659d0073bd77ee6e6e Encode reference-held with slot, report and inputs and bind its release-read guard through held_original.
pub fn reference_report(
    root: &Path,
    slot: &str,
    path: &str,
    inputs: &[String],
) -> Result<Option<Guard>, String> {
    policy::held_original(
        Inventory::adopted(root),
        |owner| {
            owner.publication(
                json!({"kind":"reference-held","slot":slot,"path":path,"inputs":inputs}),
            )
        },
        |owner, token| Guard::new(owner, json!({"kind":"release-read","token":token})),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary eb50a06b4427c907b023a7cec35dda2f052ec50dfd3de804c63b84e6f59d8680 Provide the adopted host and JSON settle request to with_pending.
pub(crate) fn settle_report(root: &Path, slot: &str, path: &str) -> Result<(), String> {
    policy::with_pending(Inventory::adopted(root)?, (), |owner| {
        owner.publication::<()>(json!({"kind":"settle","slot":slot,"path":path}))
    })
}

#[cfg(not(verus_keep_ghost))]
pub struct Publication {
    owner: Inventory,
    path: String,
    open: bool,
}
#[cfg(not(verus_keep_ghost))]
impl Publication {
    // verus-boundary 347a8c5997b3cdca6cfc4ed05a4af654d889b22dee6972ab326a26cf4de801dd Own the inventory handle and path and initialize the native publication as open.
    fn new(owner: Inventory, path: &str) -> Self {
        Self {
            owner,
            path: path.into(),
            open: true,
        }
    }
    // verus-boundary f19be8e7664fad0e7b6c26275f2233781735c5960baf557bf73d8af8a2b21ec8 Borrow the native UTF-8 suffix at the byte offset checked by publication_offset.
    fn member(&self, path: &Path) -> Result<String, String> {
        let relative = self.owner.relative(path)?;
        let prefix = policy::publication_prefix(&self.path);
        let offset = policy::publication_offset(relative.as_bytes(), prefix.as_bytes());
        policy::publication_member(offset.and_then(|start| relative.get(start..)))
    }
    // verus-boundary 1bb6acef5d020a07f6d41c9cd29ee46adf7b6a92de93dfc6048fa843468c7d54 Submit the native publication path and length to the host admission check.
    pub fn check_length(&self, length: u64) -> Result<(), String> {
        self.owner
            .publication(json!({"kind":"check-length","path":self.path,"length":length}))
    }
    // verus-boundary cd142f5a348c122c4f04235ff88ab47dd579eb3a625c10407ff95da2d64c520b Send the native consumer and path to the owner and return its original descriptor.
    pub fn protect_consumer(&self, consumer: &str) -> Result<Value, String> {
        self.owner
            .publication(json!({"kind":"protect-consumer","path":self.path,"consumer":consumer}))
    }
    // verus-boundary 5b3fa86b2860a50a0d8eb7a390fd8f38633b64d29e5304821056047b6c2ae130 Encode the source path and validated member name for the host hard-link operation.
    pub fn hard_link_file(&self, source: &Path, dest: &Path) -> Result<(), String> {
        self.owner.publication(
            json!({"kind":"hard-link","path":self.path,"source":source,"name":self.member(dest)?}),
        )
    }

    // verus-boundary e9935f24117381b447746fef78816352a94b78b9627966838022d14da9d81d33 Supply checked member, path and length to reserve-write and decode the admitted OS path.
    pub fn reserve_file(&self, dest: &Path, length: u64) -> Result<PathBuf, String> {
        self.owner.publication(json!({"kind":"reserve-write","path":self.path,"name":self.member(dest)?,"length":length}))
    }
    // verus-boundary 8997c0f26b71e2e4e069683997fbe8529f3394d05e1aee1576507f4eb0e03350 Pass the owner reservation, exclusive no-follow open, write_all and sync_all to write_admitted.
    pub fn write_file(&self, dest: &Path, bytes: &[u8]) -> Result<(), String> {
        let admitted = self.reserve_file(dest, bytes.len() as u64);
        policy::write_admitted(
            admitted,
            bytes,
            |path| {
                fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .custom_flags(libc::O_NOFOLLOW)
                    .open(path)
                    .map_err(|e| e.to_string())
            },
            |mut file, original| {
                file.write_all(original).map_err(|e| e.to_string())?;
                Ok(file)
            },
            |file| file.sync_all().map_err(|e| e.to_string()),
        )
    }
    // verus-boundary 41bea373b6af0bceb46ba716bf1783dab3e8985da9ad18d041f30696726039bc Supply relative target and reservation to replacement_address, then no-follow truncation, write_all and sync_all to write_admitted.
    pub fn replace_file(&self, target: &Path, bytes: &[u8]) -> Result<(), String> {
        let admitted = policy::replacement_address(self.owner.relative(target), &self.path, || {
            self.owner.publication::<PathBuf>(
                json!({"kind":"reserve-content","path":self.path,"length":bytes.len()}),
            )
        });
        policy::write_admitted(
            admitted,
            bytes,
            |path| {
                fs::OpenOptions::new()
                    .write(true)
                    .truncate(true)
                    .custom_flags(libc::O_NOFOLLOW)
                    .open(path)
                    .map_err(|e| e.to_string())
            },
            |mut file, original| {
                file.write_all(original).map_err(|e| e.to_string())?;
                Ok(file)
            },
            |file| file.sync_all().map_err(|e| e.to_string()),
        )
    }
    // verus-boundary 6521791644a5b2157f4c9943cf67e8755d966aee56feed04c243910aba5cac3f Supply the native open flag and JSON completion request to finish_publication.
    pub fn complete(mut self, outcome: Value) -> Result<(), String> {
        policy::finish_publication(&mut self.open, || {
            self.owner
                .publication(json!({"kind":"complete","path":self.path,"outcome":outcome}))
        })
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Publication {
    // verus-boundary b55930468fa841e2b03870b682805774486bee18f4bac73f732722830396a5ea Give close_unfinished the actual open flag and the native best-effort close RPC.
    fn drop(&mut self) {
        let _ = policy::close_unfinished(self.open, || {
            self.owner
                .publication::<()>(json!({"kind":"close","path":self.path}))
        });
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 33c9f6290606d7691ab6d07a5a63a1829b39f58cad3468230f051b3167fc37ff Provide native inventory, create-at response, exclusive file and directory operations to create_output and selected_publication.
pub(crate) fn create_adopted(
    root: &Path,
    producer: &str,
    path: &Path,
    directory: bool,
    outcome: Value,
) -> Result<Option<Publication>, String> {
    policy::create_output(
        Inventory::adopted(root),
        directory,
        |owner, directory| {
            let relative = owner.relative(path)?;
            policy::selected_publication(
                owner.publication(json!({"kind":"create-at","path":relative,"producer":producer,"directory":directory,"outcome":outcome})),
                || Publication::new(owner, &relative),
            )
        },
        || fs::create_dir(path).map_err(|e| e.to_string()),
        || {
            fs::File::create_new(path)
                .map(drop)
                .map_err(|e| e.to_string())
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary cfbb2066301771b0537705eef7ce2aed8dd5f1a26b8cb04a702366f4be1d8289 Use output_address before native directory canonicalization, clock, process and atomic sequence formatting.
pub(crate) fn unique_path(directory: &Path, prefix: &str, suffix: &str) -> Result<PathBuf, String> {
    static SEQUENCE: AtomicU64 = AtomicU64::new(0);
    policy::output_address(prefix.as_bytes(), suffix.as_bytes())?;
    let directory = fs::canonicalize(directory).map_err(|e| e.to_string())?;
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    Ok(directory.join(format!(
        "{prefix}{}-{now}-{}{suffix}",
        std::process::id(),
        SEQUENCE.fetch_add(1, Ordering::Relaxed)
    )))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 70328fac3c15a66e7eb036da511d1de4271f7e0adc27973317cc1bf650d71459 Supply host member-copy RPC and ordinary filesystem copy to copy_original.
pub(crate) fn copy_adopted(
    p: Option<&Publication>,
    source: &Path,
    dest: &Path,
) -> Result<(), String> {
    policy::copy_original(
        p,
        |p| {
            p.owner.publication(
                json!({"kind":"copy","path":p.path,"source":source,"name":p.member(dest)?}),
            )
        },
        || {
            fs::copy(source, dest)
                .map(|_| ())
                .map_err(|e| e.to_string())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e8b3fbff08e792d0b54ae84b65139cc9be0f73ccbf87a1a657bb97697e251439 Supply native inventory, acceptance reply and the exact hashed byte stream to publish_accepted.
pub fn publish_owned_original(
    root: &Path,
    producer: &str,
    path: &str,
    bytes: &[u8],
    outcome: Value,
) -> Result<bool, String> {
    publish_accepted(
        Inventory::adopted(root)?.as_ref(),
        |owner| owner.accepts(producer, path),
        |owner| {
            owner.session.borrow_mut().publish_bytes(
                json!({"operation":"publish-stream","producer":producer,"path":path,
                "sha256":crate::document::sha256(bytes),"length":bytes.len(),"outcome":outcome}),
                bytes,
            )
        },
    )
}
