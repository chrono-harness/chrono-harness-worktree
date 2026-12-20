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
pub(crate) struct Lease {
    file: File,
    path: PathBuf,
    id: String,
    directory: bool,
    // Each duplicate shares the kernel open description. The last close releases the lock.
    _scope: Scope,
}

#[cfg(not(verus_keep_ghost))]
struct KernelAttempts<'a> {
    file: &'a File,
    exclusive: bool,
    timed_from: Option<Instant>,
}

#[cfg(not(verus_keep_ghost))]
impl policy::WaitSource<policy::LeaseEvent, u64> for KernelAttempts<'_> {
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

    // verus-boundary aa45e0276c7942aca978a7c526b88f4910db492d8e267df43c704c94c5345c5f Sleep for the nanoseconds supplied by wait_lease.
    fn apply_event(&mut self, nanos: u64) {
        std::thread::sleep(Duration::from_nanos(nanos));
    }
}

#[cfg(not(verus_keep_ghost))]
impl Lease {
    // verus-boundary 4592d0e425b81f59e7243881834c862b7591ec7d942fc4cba4af61afa2165e42 Supply metadata to lease_kind and lease_binding, kernel attempts to wait_lease and post-lock scope registration and path formatting to finish_lease.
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

    // verus-boundary 12d221e4a58e0415d9d43754fd8e5a46e529c4020062cb715d336246329af0ec Open the regular-file mode with native permissions and forward expected identity, exclusivity and wait to lock.
    pub(crate) fn acquire(
        path: &Path,
        expected: Option<&str>,
        create: bool,
        exclusive: bool,
        wait: Option<Duration>,
    ) -> Result<Option<Self>, String> {
        let file = Self::open_lease_file(path, expected, create, 0o666)?;
        Self::lock(file, path, expected, false, exclusive, wait)
    }

    // verus-boundary 8c1983b8b6b872df0a2bf8e28783762c43e41c5c6f79e8e578c2300144fa7cc8 Request a new private lease file with mode 0600 and immediate exclusive locking.
    pub(crate) fn private_file(path: &Path) -> Result<Option<Self>, String> {
        let file = Self::open_lease_file(path, None, true, 0o600)?;
        Self::lock(file, path, None, false, true, None)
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

    // verus-boundary fea1aacb90ba2a671e50bee9583ccd257f5a1cd2749ac2da1f984924211049be Supply native path metadata and device/inode rendering to stable_ownership.
    pub(crate) fn stable(&self) -> Result<(), String> {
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

    // verus-boundary f3ab83f0336b4c367937f8d09bd35926d8a7f52b4a23fc5ecc885be4d61e33a2 Borrow the native identity captured at lock acquisition.
    pub(crate) fn id(&self) -> &str {
        &self.id
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct DirectoryLease(Lease);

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

    // verus-boundary 576ea009032ea53f5edf64e6c305bc8905dd1acb22d10b05997fd7e38beb4c83 Pass the native directory to the shared blocking lock.
    pub(crate) fn shared(path: &Path) -> Result<Self, String> {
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

    // verus-boundary bd82c334a19754d23e7cf82965b050a4d36b2e200bd2288a37470a1a7ebc47be Supply a no-follow directory handle and caller wait policy to the kernel lease loop.
    pub(crate) fn acquire(
        path: &Path,
        exclusive: bool,
        wait: Option<Duration>,
    ) -> Result<Option<Self>, String> {
        let directory = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
            .open(path)
            .map_err(|e| format!("directory ownership {}: {e}", path.display()))?;
        Lease::lock(directory, path, None, true, exclusive, wait).map(|lease| lease.map(Self))
    }

    // verus-boundary b659062afe0f74711eae102225906973fe7d5ffb25360c9f0103caa0cca6e230 Forward the held directory lease to the native path stability check.
    pub(crate) fn stable(&self) -> Result<(), String> {
        self.0.stable()
    }
}
