//! Kernels keep a file-description lease held until its last native descendant closes it.
use std::collections::BTreeSet;
use vstd::prelude::*;

verus! {
pub(crate) fn descriptor_set() -> (seen: BTreeSet<i32>)
    ensures vstd::std_specs::btree::btree_set_inv(&seen), seen@ == Set::<i32>::empty(),
{ BTreeSet::new() }


pub(crate) fn insert_descriptor(seen: &mut BTreeSet<i32>, fd: i32) -> (accepted: bool)
    requires vstd::std_specs::btree::btree_set_inv(old(seen)),
    ensures
        vstd::std_specs::btree::btree_set_inv(final(seen)),
        accepted == (fd >= 3 && !old(seen)@.contains(fd)),
        final(seen)@ == if fd >= 3 { old(seen)@.insert(fd) } else { old(seen)@ },
{
    broadcast use vstd::std_specs::btree::lemma_btree_set_insert_ensures_if_obeys_cmp_concrete_eq;
    fd >= 3 && seen.insert(fd)
}

/// The first duplicate starts at 202. Leave the shell's descriptor 255 available.
pub(crate) fn reserved_copy(fd: i32) -> (reserved: bool)
    ensures reserved == (fd == 255),
{ fd == 255 }
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle as policy;
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    io,
    marker::PhantomData,
    os::{
        fd::{AsRawFd, BorrowedFd, FromRawFd, OwnedFd, RawFd},
        unix::process::CommandExt,
    },
    process::Command,
    rc::Rc,
    sync::Arc,
    sync::atomic::{AtomicU64, Ordering},
};
#[cfg(not(verus_keep_ghost))]
const ENV: &str = "CHRONO_PROCESS_FDS";
#[cfg(not(verus_keep_ghost))]
::std::thread_local! {static SCOPES:RefCell<Vec<(u64, Vec<Arc<OwnedFd>>)>>=const{RefCell::new(Vec::new())};}
#[cfg(not(verus_keep_ghost))]
static NEXT: AtomicU64 = AtomicU64::new(1);
#[cfg(not(verus_keep_ghost))]
// verus-boundary b0644c1504d179fa8148c5263b2f80449b7b8bc3ed7cd0e5dfad6708ea14ff19 Supply fcntl F_DUPFD_CLOEXEC and the OS-owned descriptor to copy_start and copy_capability.
fn owned_copy(fd: RawFd) -> io::Result<OwnedFd> {
    let first = policy::copy_start(fd, || {
        io::Error::other("ownership descriptor aliases stdio")
    })?;
    let duplicate = |min: libc::c_int| {
        let result = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, min) };
        if result < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(unsafe { OwnedFd::from_raw_fd(result) })
    };
    let copy = duplicate(first).map(|file| {
        let number = file.as_raw_fd();
        (file, number)
    });
    policy::copy_capability(copy, duplicate)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct Scope {
    id: u64,
    _thread: PhantomData<Rc<()>>,
}
#[cfg(not(verus_keep_ghost))]
impl Scope {
    // verus-boundary 39332226e6166e5701a8adf3a7b373a2ef80924243f3839fe83827221d5b01dc Use recover_entries to own one shareable CLOEXEC copy per borrowed descriptor before registering the thread-local scope.
    pub(crate) fn new(fds: &[BorrowedFd<'_>]) -> Result<Self, String> {
        let mut copies = Vec::with_capacity(fds.len());
        policy::recover_entries(&mut copies, fds.len(), |all, i| {
            all.push(Arc::new(
                owned_copy(fds[i].as_raw_fd()).map_err(|e| e.to_string())?,
            ));
            Ok::<_, String>(all)
        })?;
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        SCOPES.with(|scopes| scopes.borrow_mut().push((id, copies)));
        Ok(Self {
            id,
            _thread: PhantomData,
        })
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Scope {
    // verus-boundary 63f3c0fc9dacb5308953410b47c4854002364c7882c026a968613ba6c961dc0a Apply keep_capability_scope to the ending thread-local descriptor set.
    fn drop(&mut self) {
        SCOPES.with(|s| {
            s.borrow_mut()
                .retain(|(id, _)| policy::keep_capability_scope(*id, self.id))
        })
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5f82862e429bcf67de2527959984f79b40c97840d8072f5cbe589a892aa9cc14 Supply environment decoding and one split field at a time to descriptor_environment and inherited_descriptors.
fn inherited() -> Result<Vec<RawFd>, String> {
    let value = std::env::var_os(ENV);
    let Some(text) = policy::descriptor_environment(value.as_ref().map(|s| s.to_str()))? else {
        return Ok(vec![]);
    };
    let mut fields = text.split(',');
    policy::inherited_descriptors(&mut crate::NativeAttempts(|()| {
        fields.next().map(|item| item.parse().ok())
    }))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 41f4b528237f31a8d6b8b39240f1d793c3b8c7e9217776d4f4b07e9b2ce65cbc Supply duplicated OS metadata, inherited and scoped handles to carried_directory and directory_identity.
pub(crate) fn carries_directory(path: &std::path::Path) -> Result<bool, String> {
    use std::os::unix::fs::MetadataExt;

    let target = path.metadata().map_err(|e| e.to_string())?;
    let inherited = inherited()?;
    SCOPES.with(|scopes| {
        let scopes = scopes.borrow();
        let inspect = |fd| {
            let metadata = owned_copy(fd)
                .and_then(|copy| std::fs::File::from(copy).metadata())
                .map_err(|e| e.to_string())?;
            Ok(policy::directory_identity(
                metadata.dev(),
                metadata.ino(),
                target.dev(),
                target.ino(),
            ))
        };
        let found = policy::carried_directory(inherited.len(), |i| inspect(inherited[i]));
        policy::search_scopes(found, || {
            policy::carried_directory(scopes.len(), |i| {
                let local = &scopes[i].1;
                policy::carried_directory(local.len(), |j| inspect(local[j].as_raw_fd()))
            })
        })
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9d5d3e95fdf0c3544743672941f90df96873dd8cf1bbfa389c4d0dfab6b24e65 Supply the native Command, shared scope handles, independent copies of borrowed descriptors and child-side fcntl calls to gather_descriptors, forward_carrier and child_flags.
pub(crate) fn forward_command(
    command: &mut Command,
    extra: &[BorrowedFd<'_>],
) -> Result<Option<String>, String> {
    policy::unbound_descriptors(command.get_envs().any(|(key, _)| key == ENV))?;
    let old = inherited()?;
    let inherited =
        policy::replay_entries(Vec::with_capacity(old.len()), old.len(), |mut out, i| {
            out.push(Arc::new(owned_copy(old[i])?));
            Ok::<_, io::Error>(out)
        });
    let copies = policy::gather_descriptors(
        inherited,
        |mut copies| {
            SCOPES.with(|scopes| -> io::Result<()> {
                let scopes = scopes.borrow();
                policy::recover_entries(&mut copies, scopes.len(), |out, i| {
                    let fds = &scopes[i].1;
                    policy::recover_entries(&mut *out, fds.len(), |entries, j| {
                        // The scope already owns a high CLOEXEC descriptor. Keep it
                        // alive even when the command outlives its creating thread.
                        entries.push(Arc::clone(&fds[j]));
                        Ok::<_, io::Error>(entries)
                    })?;
                    Ok(out)
                })
            })?;
            Ok(copies)
        },
        |mut copies| {
            policy::recover_entries(&mut copies, extra.len(), |out, i| {
                out.push(Arc::new(owned_copy(extra[i].as_raw_fd())?));
                Ok::<_, io::Error>(out)
            })?;
            Ok(copies)
        },
    )
    .map_err(|e| e.to_string())?;
    Ok(policy::forward_carrier(
        command,
        copies,
        |command, copies| {
            let carrier = copies
                .iter()
                .map(|fd| fd.as_raw_fd().to_string())
                .collect::<Vec<_>>()
                .join(",");
            command.env(ENV, &carrier);
            // The parent retains CLOEXEC copies in Command. Only modify their child-side flags.
            unsafe {
                command.pre_exec(move || {
                    let set = |fd: RawFd, flags: libc::c_int| {
                        if libc::fcntl(fd, libc::F_SETFD, flags) < 0 {
                            return Err(io::Error::last_os_error());
                        }
                        Ok(())
                    };
                    policy::child_flags(
                        old.len(),
                        copies.len(),
                        |i| set(old[i], libc::FD_CLOEXEC),
                        |i| set(copies[i].as_raw_fd(), 0),
                    )
                });
            }
            carrier
        },
        |command| {
            command.env_remove(ENV);
        },
    ))
}
