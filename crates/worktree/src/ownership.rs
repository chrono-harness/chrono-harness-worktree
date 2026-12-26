//! Enrollment locks protect a worktree and its in-flight Git descendants.
use vstd::prelude::*;

verus! {
/// A lease names exactly the physical object kind which its caller requested.
pub(crate) fn lease_kind(directory: bool, is_file: bool, is_dir: bool) -> (accepted: bool)
    ensures accepted == (is_dir == directory && is_file == !directory),
{
    is_dir == directory && is_file != directory
}

pub(crate) fn lease_identity(expected: Option<&str>, observed: &str) -> (accepted: bool)
    ensures accepted == match expected { Some(value) => value@ == observed@, None => true },
{
    match expected { Some(value) => value == observed, None => true }
}

enum FileRequest<'a, W> {
    Ordinary { expected: Option<&'a str>, create: bool, exclusive: bool, wait: Option<W> },
    Private,
}

fn acquire_file<'a, F, W, T, O, L>(request: FileRequest<'a, W>, open: O, lock: L)
    -> (out: Result<Option<T>, String>)
    where O: FnOnce(Option<&'a str>, bool, u32) -> Result<F, String>,
          L: FnOnce(F, Option<&'a str>, bool, bool, Option<W>) -> Result<Option<T>, String>,
    requires
        forall|id:Option<&'a str>, create:bool, mode:u32| open.requires((id,create,mode)),
        forall|f:F, id:Option<&'a str>, x:bool, w:Option<W>| lock.requires((f,id,false,x,w)),
    ensures match request {
        FileRequest::Ordinary { expected, create, exclusive, wait } =>
            (out.is_err() && open.ensures((expected,create,0o666),Err(out->Err_0))) ||
            (exists|f:F| #[trigger] open.ensures((expected,create,0o666),Ok(f)) &&
                lock.ensures((f,expected,false,exclusive,wait),out)),
        FileRequest::Private =>
            (out.is_err() && open.ensures((None,true,0o600),Err(out->Err_0))) ||
            (exists|f:F| #[trigger] open.ensures((None,true,0o600),Ok(f)) &&
                lock.ensures((f,None,false,true,None),out)),
    },
{
    let (expected, create, mode, exclusive, wait) = match request {
        FileRequest::Ordinary { expected, create, exclusive, wait } =>
            (expected, create, 0o666u32, exclusive, wait),
        FileRequest::Private => (None, true, 0o600u32, true, None),
    };
    let file = open(expected, create, mode)?;
    assert(open.ensures((expected,create,mode),Ok(file)));
    lock(file, expected, false, exclusive, wait)
}

fn acquire_directory<F, W, T, L>(opened: Result<F, String>, exclusive: bool, wait: Option<W>, lock: L)
    -> (out: Result<Option<T>, String>)
    where L: FnOnce(F, Option<&str>, bool, bool, Option<W>) -> Result<Option<T>, String>,
    requires forall|f:F| lock.requires((f,None,true,exclusive,wait)),
    ensures match opened {
        Err(e) => out == Err(e),
        Ok(f) => lock.ensures((f,None,true,exclusive,wait),out),
    },
{
    lock(opened?, None, true, exclusive, wait)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::process_fds::Scope;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle as policy;
#[cfg(not(verus_keep_ghost))]
use std::{
    fs::{self, File, Metadata, OpenOptions, TryLockError},
    io,
    os::{
        fd::AsFd,
        unix::fs::{MetadataExt, OpenOptionsExt},
    },
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary e5df917ba9bddf3c4fffa92353acfdf02299ee6e274abef3c13a5312b25d13aa Format the native file device and inode as the ownership identity.
fn inode(metadata: &Metadata) -> String {
    format!("{}:{}", metadata.dev(), metadata.ino())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 52844e6b63a835d604d2f04f95ac638a8db72d0a709c03aae170d9f784984504 Read no-follow metadata and supply its observed types to lease_kind before formatting the native identity.
pub(crate) fn identity(path: &Path) -> Result<String, String> {
    let metadata = fs::symlink_metadata(path)
        .map_err(|e| format!("ownership identity {}: {e}", path.display()))?;
    if !lease_kind(false, metadata.is_file(), metadata.is_dir()) {
        return Err("ownership lease must be a physical regular file".into());
    }
    Ok(inode(&metadata))
}

#[cfg(not(verus_keep_ghost))]
pub struct Lease {
    file: File,
    path: PathBuf,
    id: String,
    directory: bool,
    // Each duplicate shares the kernel open description. The last close releases the lock.
    _scope: Scope,
}

#[cfg(not(verus_keep_ghost))]
pub struct KernelAttempts<'a, S> {
    pub file: &'a File,
    pub exclusive: bool,
    pub timed_from: Option<Instant>,
    pub sleep: S,
}

#[cfg(not(verus_keep_ghost))]
impl<S: FnMut(Duration)> policy::WaitSource<policy::LeaseEvent, u64> for KernelAttempts<'_, S> {
    // verus-boundary 2ea3eb218dcdd34246d22bfe856e89f2364c15390996418c455a7e9c171fb152 Read one native locking_mode result and sample elapsed nanoseconds only on timed contention.
    fn receive_event(&mut self) -> policy::LeaseEvent {
        use policy::LeaseEvent;
        match policy::locking_mode(
            self.exclusive,
            || self.file.try_lock(),
            || self.file.try_lock_shared(),
        ) {
            Ok(()) => LeaseEvent::Acquired,
            Err(TryLockError::Error(e)) if e.kind() == io::ErrorKind::Interrupted => {
                LeaseEvent::Interrupted
            }
            Err(TryLockError::Error(e)) => LeaseEvent::Failed(e.to_string()),
            Err(TryLockError::WouldBlock) => LeaseEvent::Contended(
                self.timed_from
                    .map_or(0, |began| began.elapsed().as_nanos()),
            ),
        }
    }

    // verus-boundary fdac761c9ab4454b1407eb131f096111a9f1563b84ea260ed7976afa7842e142 Pass wait_lease nanoseconds to the bound sleep function as a Duration.
    fn apply_event(&mut self, nanos: u64) {
        (self.sleep)(Duration::from_nanos(nanos));
    }
}

#[cfg(not(verus_keep_ghost))]
impl Lease {
    // verus-boundary 04e1597f0a0759d8cf17a1b565b380a78c34e8de43164948ba8d2687966b4659 Supply metadata to lease_kind and lease_binding, kernel attempts with std::thread::sleep to wait_lease and post-lock scope registration and path formatting to finish_lease.
    fn lock(
        file: File,
        path: &Path,
        expected: Option<&str>,
        directory: bool,
        exclusive: bool,
        wait: Option<Duration>,
    ) -> Result<Option<Self>, String> {
        let metadata = file.metadata().map_err(|e| e.to_string())?;
        if !lease_kind(directory, metadata.is_file(), metadata.is_dir()) {
            return Err("unexpected ownership lease type".into());
        }
        let id = inode(&metadata);
        policy::lease_binding(expected, &id, || {
            fs::symlink_metadata(path)
                .map(|m| inode(&m))
                .map_err(|e| e.to_string())
        })?;
        let end = policy::wait_lease(
            &mut KernelAttempts {
                file: &file,
                exclusive,
                timed_from: wait.map(|_| Instant::now()),
                sleep: std::thread::sleep,
            },
            wait.map(|limit| limit.as_nanos()),
        );
        policy::finish_lease(
            end,
            || Self::held(file, path, id, directory),
            || {
                format!(
                    "ownership remains busy at {}; kernel ownership was not expired",
                    path.display()
                )
            },
        )
    }

    // verus-boundary a08d6c2c88cc790ee9be13b426d88bf1f500a198a0a4fe52c3752755bb6187e4 Register the live file descriptor and supply the constructed native lease to held_lease for a post-lock stability check.
    fn held(file: File, path: &Path, id: String, directory: bool) -> Result<Self, String> {
        let scope = Scope::new(&[file.as_fd()])?;
        let lease = Self {
            file,
            path: path.to_owned(),
            id,
            directory,
            _scope: scope,
        };
        policy::held_lease(lease, Lease::stable)
    }

    // verus-boundary f924be2500bfb781ba0de8d3697f891c0fae8b11c35dd3365e6751ac01044ab4 Open the regular-file mode with native permissions and forward expected identity, exclusivity and wait to lock.
    pub fn acquire(
        path: &Path,
        expected: Option<&str>,
        create: bool,
        exclusive: bool,
        wait: Option<Duration>,
    ) -> Result<Option<Self>, String> {
        acquire_file(
            FileRequest::Ordinary {
                expected,
                create,
                exclusive,
                wait,
            },
            |id, create, mode| Self::open_lease_file(path, id, create, mode),
            |file, id, directory, exclusive, wait| {
                Self::lock(file, path, id, directory, exclusive, wait)
            },
        )
    }

    // verus-boundary a6a228579256876f3b85d3f00bac508d079f95352e9acf766131f1ea6e864752 Request a new private lease file with mode 0600 and immediate exclusive locking.
    pub(crate) fn private_file(path: &Path) -> Result<Option<Self>, String> {
        acquire_file(
            FileRequest::Private,
            |id, create, mode| Self::open_lease_file(path, id, create, mode),
            |file, id, directory, exclusive, wait| {
                Self::lock(file, path, id, directory, exclusive, wait)
            },
        )
    }

    // verus-boundary 4de39a7e2c348c646222ae56a53efe54b313ebdcebf440b422ef6a7464ed793d Supply no-follow nonblocking OpenOptions, creation errors and original diagnostics to open_ownership.
    fn open_lease_file(
        path: &Path,
        expected: Option<&str>,
        create: bool,
        mode: u32,
    ) -> Result<File, String> {
        let mut options = OpenOptions::new();
        options
            .mode(mode)
            .read(true)
            .write(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
        policy::open_ownership(
            create,
            expected.is_some(),
            || {
                options
                    .clone()
                    .create_new(true)
                    .open(path)
                    .map_err(|e| (e.kind() == io::ErrorKind::AlreadyExists, e.to_string()))
            },
            |retry| {
                options.open(path).map_err(|e| {
                    if retry {
                        e.to_string()
                    } else {
                        format!("ownership lease unavailable; preserve work: {e}")
                    }
                })
            },
        )
    }

    /// Wait for the kernel to release this coordinator's exclusive lock.
    // verus-boundary 8b536122beca72ae9be955b1e88ac71c3fb380c9de9748733a58adad710cb542 Supply file metadata to lease_kind and use kernel blocking lock and held_lease for this coordinator file.
    pub(crate) fn exclusive_blocking(path: &Path) -> Result<Self, String> {
        let file = Self::open_lease_file(path, None, true, 0o666)?;
        let metadata = file.metadata().map_err(|e| e.to_string())?;
        if !lease_kind(false, metadata.is_file(), metadata.is_dir()) {
            return Err("unexpected ownership lease type".into());
        }
        let id = inode(&metadata);
        file.lock().map_err(|e| e.to_string())?;
        Self::held(file, path, id, false)
    }

    // verus-boundary 441c4b523e025fb10f985f6de4a93d6a692c7e9eb1e386529391e631312bf699 Supply native path metadata and device/inode rendering to stable_ownership.
    pub fn stable(&self) -> Result<(), String> {
        let metadata = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        policy::stable_ownership(
            self.directory,
            metadata.is_file(),
            metadata.is_dir(),
            &self.id,
            || inode(&metadata),
        )
    }

    // verus-boundary a8b70179ba5cbf63c32f9ae07d979d508fbbddfee49150eeb1d2e9b254e42145 Pass the current lease stability result and OS handle duplication to checked_capability.
    pub(crate) fn capability(&self) -> Result<File, String> {
        policy::checked_capability(self.stable(), || {
            self.file.try_clone().map_err(|e| e.to_string())
        })
    }

    // verus-boundary dbfc085872b18b5a5a6afc0af08f69f0b2cc4d34f68e426962eab4195d1bfe27 Borrow the native identity captured at lock acquisition.
    pub fn id(&self) -> &str {
        &self.id
    }

    // verus-boundary ef960ebc787b90bc7ca6be1d2794efb00ae390addb9e4f47266e84b2c59d781b Keep the same open file description across an atomic move and check stable_ownership at the new address.
    pub(crate) fn follow_move(&mut self, path: &Path) -> Result<(), String> {
        self.path = path.to_owned();
        self.stable()
    }
}

#[cfg(not(verus_keep_ghost))]
pub struct DirectoryLease(Lease);

#[cfg(not(verus_keep_ghost))]
impl DirectoryLease {
    /// The same local root inode across all users, projects and independent clones.
    /// Never infer permission to clean from a descriptor supplied by the caller.
    // verus-boundary ba275bc75401aeb2a1944939df6e735e7721baa09c77e0a4d8761d483b121e5f Supply the inherited root observation and root blocking lock to machine_lock.
    pub(crate) fn machine_cleanup() -> Result<Self, String> {
        let root = Path::new("/");
        policy::machine_lock(crate::process_fds::carries_directory(root), || {
            Self::blocking(root, true).map_err(|e| format!("machine cleanup lock on /: {e}"))
        })
    }

    // verus-boundary a23005c4b21e804b66174a7bb8313dae984d133297b27a65607e7bdcd80931e0 Pass the native directory to the shared blocking lock.
    pub fn shared(path: &Path) -> Result<Self, String> {
        Self::blocking(path, false)
    }
    // verus-boundary a33481d3e8300bc44098bf0c33cf3d1eae0fd162ecf7d9033d8163794f707e97 Open the no-follow directory, use locking_mode and pass the acquired directory to Lease::held.
    pub(crate) fn blocking(path: &Path, exclusive: bool) -> Result<Self, String> {
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
            .open(path)
            .map_err(|e| e.to_string())?;
        policy::locking_mode(exclusive, || file.lock(), || file.lock_shared())
            .map_err(|e| e.to_string())?;
        let id = inode(&file.metadata().map_err(|e| e.to_string())?);
        Lease::held(file, path, id, true).map(Self)
    }

    // verus-boundary 99420fd6e813a815609aa4b6b7ae33858b773d794840d78de0496a7673d10706 Supply a no-follow directory handle and caller wait policy to the kernel lease loop.
    pub fn acquire(
        path: &Path,
        exclusive: bool,
        wait: Option<Duration>,
    ) -> Result<Option<Self>, String> {
        let directory = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
            .open(path)
            .map_err(|e| format!("directory ownership {}: {e}", path.display()));
        acquire_directory(
            directory,
            exclusive,
            wait,
            |file, id, dir, exclusive, wait| Lease::lock(file, path, id, dir, exclusive, wait),
        )
        .map(|lease| lease.map(Self))
    }

    // verus-boundary aa56993a7b36aaa14e4848777d583be15ebb1a7c47471b1da16b1528d8551335 Forward the held directory lease to the native path stability check.
    pub fn stable(&self) -> Result<(), String> {
        self.0.stable()
    }
    // verus-boundary bff13e972bde6a0680e5b39baa6b1934bc742383b98d3e7f2d16fe87ba621b2b Recheck the directory descriptor's identity at the published address without unlocking it.
    pub(crate) fn follow_move(&mut self, path: &Path) -> Result<(), String> {
        self.0.follow_move(path)
    }
}
