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
pub(crate) struct Inventory {
    root: PathBuf,
    session: Rc<RefCell<Session>>,
}

#[cfg(not(verus_keep_ghost))]
impl Inventory {
    // verus-boundary 5c94865b9d9dd8a31574002b1f4555a599fc2e50d96d092e926911229fc77088 Provide filesystem metadata, canonical root, maintenance mode, weak handles and session operations to retention_inventory and retention_session.
    pub(crate) fn adopted(root: &Path) -> Result<Option<Self>, String> {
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
    // verus-boundary f4035d8040422e6b269d02d8a24fc9355545f23b57253ba677a0fbf9a44285ab Encode the publication RPC envelope around the supplied JSON action.
    fn publication<T: DeserializeOwned>(&self, action: Value) -> Result<T, String> {
        self.call(json!({"operation":"publication","action":action}))
    }
    // verus-boundary f043c4edf6bdf7e3422cd55d2fbc2ed6a20f2884cbcffd10a28cb4ffc38af73e Send the exact native path and original paths in the dependencies request.
    pub(crate) fn dependencies_paths(
        &self,
        path: &str,
        originals: &[String],
    ) -> Result<(), String> {
        self.call(json!({"operation":"dependencies","path":path,"originals":originals}))
    }
    // verus-boundary 6fb1bfe91ec509e434b49962d441004536d685e3408a7c4ab2c57593acd4cce5 Serialize the role and native path array in the inventory references request.
    pub(crate) fn reference_paths(&self, role: &str, paths: &[String]) -> Result<(), String> {
        self.fact(json!({"action":"references","role":role,"paths":paths}))
    }
    // verus-boundary a023e7b73fcc1e4130d52f6db32c85b0c7cf5bff8f557b6a883fa72ec939df18 Encode the prune flag on the role and remaining paths in the inventory references request.
    pub(crate) fn prune_reference_paths(&self, role: &str, paths: &[String]) -> Result<(), String> {
        self.fact(json!({"action":"references","role":role,"paths":paths,"prune":true}))
    }
    // verus-boundary 0a9ba200abb9552c5d9f703eacd82c3a3ceedc595dbb34277a7a22331bce9a18 Query the inventory with path, SHA-256 and length and return its decoded publication fact.
    pub(crate) fn published_original(
        &self,
        path: &str,
        sha256: &str,
        length: u64,
    ) -> Result<bool, String> {
        self.fact(json!({"action":"published","path":path,"sha256":sha256,"length":length}))
    }
    // verus-boundary 13116e2a0d3d011d9cb19aea3e7dae6b80c6cdbd9525803fbc7b87a2da585c8a Send the producer and path in the status request and return the native JSON reply.
    pub(crate) fn producer_status(&self, producer: &str, path: &str) -> Result<Value, String> {
        self.fact(json!({"action":"status","producer":producer,"path":path}))
    }
    // verus-boundary ce4e9b1e624b2682fceb11632c117fd4f9b86bb7e603955a7adaa7fad73cb2c4 Send producer and path to the host and return its acceptance reply.
    pub(crate) fn accepts(&self, producer: &str, path: &str) -> Result<bool, String> {
        self.call(json!({"operation":"accepts","producer":producer,"path":path}))
    }
    // verus-boundary d5661d85483000636e561e1c561c299998fdc2a20920d23619e81555a4a8fc1f Encode a retain-diagnostic publication request for the native path.
    pub(crate) fn retain_diagnostic_path(&self, path: &str) -> Result<(), String> {
        self.publication(json!({"kind":"retain-diagnostic","path":path}))
    }
    // verus-boundary 77ba18882428e5cdb1d9900a6336e2e8a1a3b6aa9a4f8eb4760d8b74d04bac04 Submit the host create-referenced action and wrap the acknowledged path in a native Publication.
    pub(crate) fn create_referenced(
        &self,
        producer: &str,
        path: &str,
        role: &str,
        outcome: Value,
    ) -> Result<Publication, String> {
        self.publication::<()>(json!({"kind":"create-referenced","path":path,"producer":producer,"reference":role,"outcome":outcome}))?;
        Ok(Publication::new(self.clone(), path))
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
pub(crate) struct Guard {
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
pub(crate) type ReadScope = Option<Guard>;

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
// verus-boundary a2277c215a6d205723f5f52d28d3d3a619a89264fa3ece05fa33b0bab10ad81e Supply the native publication path for the Output scope.
pub(crate) fn published_output_scope(p: &Publication) -> Result<ReadScope, String> {
    scope(p.owner.clone(), policy::RetentionScope::Output(&p.path)).map(Some)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 28c09fe8cc109b3d566b8c593e26ee15afb5888bf2e1c0da4e0150e4ee5a42ca Supply the native publication path for the Publication scope with its inputs.
pub(crate) fn publication_read_scope(p: &Publication) -> Result<ReadScope, String> {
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
// verus-boundary 355d78d887c99cdefd19c8ef1d004c05a3b0ede4df2a1b2a04af284be995ca55 Encode reference-held with slot, report and inputs and bind its release-read guard through held_original.
pub(crate) fn reference_report(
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
pub(crate) struct Publication {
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
    // verus-boundary d518d5de688745084c66055f1b32272deea36852be74a8e30ec7cd8c7958330c Strip the exact publication_prefix from the native relative path and pass the suffix to publication_member.
    fn member(&self, path: &Path) -> Result<String, String> {
        let relative = self.owner.relative(path)?;
        policy::publication_member(relative.strip_prefix(&policy::publication_prefix(&self.path)))
    }
    // verus-boundary d47fbdd5f78138dd6ab030c8b34961d7cf80a63b8a0b6066b30a7e291c152b77 Submit the native publication path and length to the host admission check.
    pub(crate) fn check_length(&self, length: u64) -> Result<(), String> {
        self.owner
            .publication(json!({"kind":"check-length","path":self.path,"length":length}))
    }
    // verus-boundary f17395d89abbc64e820c25ad03bde82f4a8ace1ee2691946794c9fe178bb1926 Send the native consumer and path to the owner and return its original descriptor.
    pub(crate) fn protect_consumer(&self, consumer: &str) -> Result<Value, String> {
        self.owner
            .publication(json!({"kind":"protect-consumer","path":self.path,"consumer":consumer}))
    }
    // verus-boundary b54eec5f9cacfb499eae288605dc54d310a3717288916b978ae39962a548eb9d Encode the source path and validated member name for the host hard-link operation.
    pub(crate) fn hard_link_file(&self, source: &Path, dest: &Path) -> Result<(), String> {
        self.owner.publication(
            json!({"kind":"hard-link","path":self.path,"source":source,"name":self.member(dest)?}),
        )
    }

    // verus-boundary ac72af1c3705ecf7f116c5c194c9af7765de70bacefa3b59d68b2c0734a122c0 Supply checked member, path and length to reserve-write and decode the admitted OS path.
    pub(crate) fn reserve_file(&self, dest: &Path, length: u64) -> Result<PathBuf, String> {
        self.owner.publication(json!({"kind":"reserve-write","path":self.path,"name":self.member(dest)?,"length":length}))
    }
    // verus-boundary bfb5f9813492a45a8a55baa1e2606255dc7bd3ec41f449ff8b64957bb9b2156a Pass the owner reservation, exclusive no-follow open, write_all and sync_all to write_admitted.
    pub(crate) fn write_file(&self, dest: &Path, bytes: &[u8]) -> Result<(), String> {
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
    // verus-boundary f1a76b335a8f1a522bf759b06f755ff9e4599c6165d721acc360eb8422ba4e43 Supply relative target and reservation to replacement_address, then no-follow truncation, write_all and sync_all to write_admitted.
    pub(crate) fn replace_file(&self, target: &Path, bytes: &[u8]) -> Result<(), String> {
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
    // verus-boundary 02f6a191f5af36e837c4b85027d0243cb48ed991abfad084c4348843f7b1f971 Supply the native open flag and JSON completion request to finish_publication.
    pub(crate) fn complete(mut self, outcome: Value) -> Result<(), String> {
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
// verus-boundary fceb60e56a31134b4a73f97db15c815b034752a1c3e989139b10e3930e30ff6a Supply native inventory, acceptance reply and the exact hashed byte stream to publish_accepted.
pub(crate) fn publish_owned_original(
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
