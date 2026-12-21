//! Concurrent managed commands declare the checkout paths, index and refs they use.
//! Each live declaration is protected by an inherited kernel capability.
use vstd::prelude::*;

verus! {

fn claim_address(digest:&str) -> (name:String)
    ensures name@=="use-"@ + digest@ + ".json"@,
{
    let mut name="use-".to_string();
    name.push_str(digest);
    name.push_str(".json");
    name
}

/// Observe each pair until the first overlapping pair, or exhaust both lists.
fn any_overlap<T, F: Fn(&T, &T) -> bool>(left: &[T], right: &[T], overlap: &F) -> (found: bool)
    requires forall|a: &T, b: &T| #[trigger] overlap.requires((a, b)),
    ensures
        found ==> exists|i: int, j: int| 0 <= i < left.len() && 0 <= j < right.len()
            && #[trigger] overlap.ensures((&left@[i], &right@[j]), true),
        !found ==> forall|i: int, j: int| 0 <= i < left.len() && 0 <= j < right.len()
            ==> #[trigger] overlap.ensures((&left@[i], &right@[j]), false),
{
    let mut i = 0;
    while i < left.len()
        invariant i <= left.len(),
            forall|a: &T, b: &T| #[trigger] overlap.requires((a, b)),
            forall|k: int, l: int| 0 <= k < i && 0 <= l < right.len()
                ==> #[trigger] overlap.ensures((&left@[k], &right@[l]), false),
        decreases left.len() - i,
    {
        let mut j = 0;
        while j < right.len()
            invariant i < left.len(), j <= right.len(),
                forall|a: &T, b: &T| #[trigger] overlap.requires((a, b)),
                forall|l: int| 0 <= l < j ==> #[trigger] overlap.ensures((&left@[i as int], &right@[l]), false),
            decreases right.len() - j,
        {
            if overlap(&left[i], &right[j]) {
                assert(overlap.ensures((&left@[i as int], &right@[j as int]), true));
                return true;
            }
            j += 1;
        }
        i += 1;
    }
    false
}

#[verifier::prophetic]
pub open spec fn witnessed<T, F: Fn(&T, &T) -> bool>(left: Seq<T>, right: Seq<T>, overlap: F) -> bool {
    exists|i: int, j: int| 0 <= i < left.len() && 0 <= j < right.len()
        && #[trigger] overlap.ensures((&left[i], &right[j]), true)
}

#[verifier::prophetic]
pub open spec fn disjoint<T, F: Fn(&T, &T) -> bool>(left: Seq<T>, right: Seq<T>, overlap: F) -> bool {
    forall|i: int, j: int| 0 <= i < left.len() && 0 <= j < right.len()
        ==> #[trigger] overlap.ensures((&left[i], &right[j]), false)
}

/// Path component comparison is supplied by the native adapter for the two resolved paths.
pub fn conflicting_resources<T, F: Fn(&T, &T) -> bool>(
    reads: &[T], writes: &[T], other_reads: &[T], other_writes: &[T], overlap: F,
) -> (conflicts: bool)
    requires forall|a: &T, b: &T| #[trigger] overlap.requires((a, b)),
    ensures conflicts ==> witnessed(writes@, other_reads@, overlap)
             || witnessed(writes@, other_writes@, overlap) || witnessed(other_writes@, reads@, overlap),
        !conflicts ==> disjoint(writes@, other_reads@, overlap)
             && disjoint(writes@, other_writes@, overlap) && disjoint(other_writes@, reads@, overlap),
{
    any_overlap(writes, other_reads, &overlap)
        || any_overlap(writes, other_writes, &overlap)
        || any_overlap(other_writes, reads, &overlap)
}


pub enum Resource { Checkout, Index, Head, Branch, Ref, Path, DetachedError, Unknown }

pub fn resource_kind(name:&str, detached:bool, attached:bool, reference:bool, path:bool)
    -> (out:Resource)
    ensures out == if name@ == "checkout"@ { Resource::Checkout }
        else if name@ == "git:index"@ { Resource::Index }
        else if name@ == "git:head"@ || (name@ == "git:branch"@ && detached) { Resource::Head }
        else if name@ == "git:branch"@ { if attached { Resource::Branch } else { Resource::DetachedError } }
        else if reference { Resource::Ref } else if path { Resource::Path } else { Resource::Unknown },
{
    if name == "checkout" { return Resource::Checkout; }
    if name == "git:index" { return Resource::Index; }
    if name == "git:head" { return Resource::Head; }
    if name == "git:branch" {
        if detached { return Resource::Head; }
        if attached { return Resource::Branch; }
        return Resource::DetachedError;
    }
    if reference { Resource::Ref } else if path { Resource::Path } else { Resource::Unknown }
}

pub fn checkout_component(part:&str, git:bool) -> (ok:bool)
    ensures ok == (part@ != ""@ && part@ != "."@ && part@ != ".."@ && !git),
{
    part != "" && part != "." && part != ".." && !git
}

pub fn path_overlap(left_contains:bool, right_contains:bool) -> (conflict:bool)
    ensures conflict == (left_contains || right_contains),
{
    left_contains || right_contains
}

pub fn resolve_claim<T,E,F:FnOnce()->Result<Vec<T>,E>>(reads:Result<Vec<T>,E>, writes:F)
    -> (out:Result<(Vec<T>,Vec<T>),E>)
    requires writes.requires(()),
    ensures match reads {
        Err(e) => out == Err(e),
        Ok(r) => match out {
            Err(e) => writes.ensures((),Err(e)),
            Ok((seen,w)) => seen == r && writes.ensures((),Ok(w)),
        },
    },
{
    Ok((reads?,writes()?))
}

pub fn scope_required<F:FnOnce()->Result<bool,String>>(registered:usize, directory:F)
    -> (out:Result<bool,String>)
    requires directory.requires(()),
    ensures if registered > 0 { out == Ok(true) } else { directory.ensures((),out) },
{
    if registered > 0 { Ok(true) } else { directory() }
}

pub fn recover_staging<F:FnOnce()->Result<(),String>>(regular:Option<bool>, remove:F)
    -> (out:Result<(),String>)
    requires remove.requires(()),
    ensures match regular {
        None => out == Ok(()),
        Some(true) => remove.ensures((),out),
        Some(false) => out.is_err() && (out->Err_0)@ == "managed scope staging identity changed"@,
    },
{
    match regular {
        None => Ok(()),
        Some(true) => remove(),
        Some(false) => Err("managed scope staging identity changed".to_string()),
    }
}

pub fn claim_file(prefix:bool, suffix:bool) -> (admit:bool)
    ensures admit == (prefix && suffix),
{
    prefix && suffix
}

pub fn inspect_claim<T,F:FnOnce()->Result<T,String>>(regular:bool, read:F)
    -> (out:Result<T,String>)
    requires read.requires(()),
    ensures if regular { read.ensures((),out) } else { out.is_err() && (out->Err_0)@ == "managed scope record is not a regular file"@ },
{
    if !regular { return Err("managed scope record is not a regular file".to_string()); }
    read()
}

/// The lease remains held across the removal. Only live owners participate
/// in overlap checks, including the case where no new operation is entering.
pub fn sweep_claim<L,E,S:FnOnce(&L)->Result<(),E>,D:FnOnce()->Result<(),E>,C:FnOnce()->Result<(),E>>(
    lease:Result<Option<L>,E>, stable:S, remove:D, conflict:C) -> (out:Result<bool,E>)
    requires forall|l:&L| stable.requires((l,)), remove.requires(()), conflict.requires(()),
    ensures match lease {
        Err(e) => out == Err(e),
        Ok(None) => match out {
            Err(e) => conflict.ensures((),Err(e)), Ok(b) => !b && conflict.ensures((),Ok(())),
        },
        Ok(Some(l)) => match out {
            Err(e) => stable.ensures((&l,),Err(e)) ||
                (stable.ensures((&l,),Ok(())) && remove.ensures((),Err(e))),
            Ok(b) => b && stable.ensures((&l,),Ok(())) && remove.ensures((),Ok(())),
        },
    },
{
    if let Some(held) = lease? {
        stable(&held)?;
        remove()?;
        Ok(true)
    } else {
        conflict()?;
        Ok(false)
    }
}

pub fn publish_claim<L,E,F,H,D,A>(written:Result<(),E>, flush:F, link:H, remove:D, acquire:A)
    -> (out:Result<L,E>)
    where F:FnOnce()->Result<(),E>, H:FnOnce()->Result<(),E>, D:FnOnce()->Result<(),E>, A:FnOnce()->Result<L,E>,
    requires flush.requires(()), link.requires(()), remove.requires(()), acquire.requires(()),
    ensures match written {
        Err(e) => out == Err(e),
        Ok(()) => (out.is_err() && flush.ensures((),Err(out->Err_0))) ||
            (flush.ensures((),Ok(())) && ((out.is_err() && link.ensures((),Err(out->Err_0))) ||
            (link.ensures((),Ok(())) && ((out.is_err() && remove.ensures((),Err(out->Err_0))) ||
            (remove.ensures((),Ok(())) && acquire.ensures((),out)))))),
    },
{
    written?;
    flush()?;
    link()?;
    remove()?;
    acquire()
}

pub fn cleanup_claims<G,E,A:FnOnce()->Result<Option<G>,E>,S:FnOnce(&G)->Result<usize,E>>(
    directory:Result<bool,E>, lock:A, sweep:S) -> (out:Result<usize,E>)
    requires lock.requires(()), forall|g:&G| sweep.requires((g,)),
    ensures match directory {
        Err(e) => out == Err(e),
        Ok(false) => out == Ok(0usize),
        Ok(true) => (out.is_err() && lock.ensures((),Err(out->Err_0))) ||
            (out == Ok(0usize) && lock.ensures((),Ok(None))) ||
            (exists|g:G| #[trigger] lock.ensures((),Ok(Some(g))) && sweep.ensures((&g,),out)),
    },
{
    if !directory? { return Ok(0); }
    let Some(gate) = lock()? else { return Ok(0); };
    sweep(&gate)
}

/// Best-effort release must reacquire the original identity while the
/// admission gate remains held. Another process may still hold the file.
pub fn release_claim<G,L,F,S,D>(gate:Option<G>, lock:F, stable:S, remove:D) -> (removed:bool)
    where F:FnOnce(&G)->Option<L>, S:FnOnce(&L)->bool, D:FnOnce()->bool,
    requires forall|g:&G| lock.requires((g,)), forall|l:&L| stable.requires((l,)), remove.requires(()),
    ensures match gate {
        None => !removed,
        Some(g) => (!removed && lock.ensures((&g,),None)) ||
            (exists|l:L| #[trigger] lock.ensures((&g,),Some(l)) &&
                ((!removed && stable.ensures((&l,),false)) || (stable.ensures((&l,),true) && remove.ensures((),removed)))),
    },
{
    let Some(g) = gate else { return false; };
    let Some(held) = lock(&g) else { return false; };
    stable(&held) && remove()
}

pub fn implicit_claim<T>(top:T, metadata:T, refs:T) -> (out:(Vec<T>,Vec<T>))
    ensures out.0.len() == 0 && out.1@ == seq![top,metadata,refs],
{
    let mut writes = Vec::new();
    writes.push(top);
    writes.push(metadata);
    writes.push(refs);
    (Vec::new(),writes)
}

pub fn decode_claim<T,E,F:FnOnce()->Result<T,E>,D:FnOnce()->E>(
    observed:&str, expected:&str, mismatch:D, decode:F) -> (out:Result<T,E>)
    requires mismatch.requires(()), decode.requires(()),
    ensures if observed@ == expected@ { decode.ensures((),out) }
        else { out.is_err() && mismatch.ensures((),out->Err_0) },
{
    if observed != expected { return Err(mismatch()); }
    decode()
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    document::{no_symlink_parents, relative_path},
    ownership::{DirectoryLease, Lease},
    start::CheckoutIdentity,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
};

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Scope {
    pub reads: Vec<String>,
    pub writes: Vec<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Claim {
    operation: String,
    token: String,
    reads: Vec<PathBuf>,
    writes: Vec<PathBuf>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6000d845eedfd795df441736eb509c1839f1dc245c468fe25203d0842681c1c1 Resolve resource_kind and checkout_component against physical checkout and Git paths.
fn resolve(checkout: &CheckoutIdentity, resource: &str) -> Result<PathBuf, String> {
    match resource_kind(
        resource,
        checkout.branch == "HEAD",
        checkout.branch.starts_with("refs/"),
        resource.starts_with("git:refs/"),
        resource.starts_with("path:"),
    ) {
        Resource::Checkout => Ok(checkout.top.clone()),
        Resource::Index => Ok(checkout.metadata.join("index")),
        Resource::Head => Ok(checkout.metadata.join("HEAD")),
        Resource::Branch => no_symlink_parents(&checkout.common, &checkout.branch),
        Resource::DetachedError => Err("expected an attached Git ref".into()),
        Resource::Ref => no_symlink_parents(&checkout.common, &resource[4..]),
        Resource::Path => {
            let name = &resource[5..];
            if !name
                .split('/')
                .all(|part| checkout_component(part, part.eq_ignore_ascii_case(".git")))
            {
                return Err(format!("invalid checkout resource {resource:?}"));
            }
            no_symlink_parents(&checkout.top, name)
        }
        Resource::Unknown => Err(format!("unknown managed command resource {resource:?}")),
    }
}

/// Compare the actual resolved resources from two independently running commands.
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 879000bc58b6944e1a0f0ec826e51de93d5cd4b45a9103dabd1a17140bb9b541 Observe Path prefix components for path_overlap and conflicting_resources.
pub fn conflicting_paths(
    reads: &[PathBuf],
    writes: &[PathBuf],
    other_reads: &[PathBuf],
    other_writes: &[PathBuf],
) -> bool {
    conflicting_resources(reads, writes, other_reads, other_writes, |left, right| {
        path_overlap(left.starts_with(right), right.starts_with(left))
    })
}

#[cfg(not(verus_keep_ghost))]
impl Claim {
    // verus-boundary cb49e4cda10b38b043e22e9913f83d8ab9b784d21d74833aa5c641c90259b323 Resolve native checkout paths for replay_entries, resolve_claim and implicit_claim.
    fn resolve(
        operation: &str,
        token: &str,
        scope: Option<&Scope>,
        checkout: &CheckoutIdentity,
    ) -> Result<Self, String> {
        let addresses = |names: &[String]| {
            crate::verified_lifecycle::replay_entries(
                Vec::with_capacity(names.len()),
                names.len(),
                |mut resolved, i| {
                    resolved.push(resolve(checkout, &names[i])?);
                    Ok::<_, String>(resolved)
                },
            )
        };
        let (reads, writes) = match scope {
            Some(scope) => resolve_claim(addresses(&scope.reads), || addresses(&scope.writes))?,
            None => implicit_claim(
                checkout.top.clone(),
                checkout.metadata.clone(),
                checkout.common.join("refs"),
            ),
        };
        Ok(Self {
            operation: operation.into(),
            token: token.into(),
            reads,
            writes,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 972b2d6b84a999c0eaaab8ea29ec21bfa04c89ff8a74a9ddb54d272e53cfd1eb Hash the exact serialized claim bytes for claim_address.
fn record_name(bytes: &[u8]) -> String {
    claim_address(&crate::document::sha256(bytes))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 52a591c83184b23e0dea2bc5cb3fee8a1b90ef96f78d507aafc46e5b8d469e11 Supply filesystem entries, JSON claims and live leases to walk_directory, decode_claim and sweep_claim.
fn sweep(dir: &Path, requested: Option<&Claim>) -> Result<usize, String> {
    let pending = dir.join("publishing");
    let staging = match fs::symlink_metadata(&pending) {
        Ok(m) => Some(m.is_file()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(_) => Some(false),
    };
    recover_staging(staging, || {
        fs::remove_file(&pending).map_err(|e| e.to_string())
    })?;
    let entries = fs::read_dir(dir).map_err(|e| e.to_string())?;
    super::retirement::walk_directory(
        super::retirement::Entries(entries),
        0usize,
        |expired, item| {
            let item = item.map_err(|e| e.to_string())?;
            let name = item.file_name();
            let Some(name) = name
                .to_str()
                .filter(|s| claim_file(s.starts_with("use-"), s.ends_with(".json")))
            else {
                return Ok(expired);
            };
            let path = item.path();
            let bytes = inspect_claim(
                item.file_type().map_err(|e| e.to_string())?.is_file(),
                || fs::read(&path).map_err(|e| e.to_string()),
            )?;
            let previous: Claim = decode_claim(
                name,
                &record_name(&bytes),
                || {
                    format!(
                        "managed scope record identity differs at {}",
                        path.display()
                    )
                },
                || {
                    serde_json::from_slice(&bytes)
                        .map_err(|e| format!("managed scope record {}: {e}", path.display()))
                },
            )?;
            let removed = sweep_claim(
                Lease::acquire(&path, None, false, true, None),
                |lease| lease.stable(),
                || fs::remove_file(&path).map_err(|e| e.to_string()),
                || {
                    if requested.is_some_and(|request| {
                        conflicting_paths(
                            &request.reads,
                            &request.writes,
                            &previous.reads,
                            &previous.writes,
                        )
                    }) {
                        return Err(format!(
                            "managed operation overlaps a live read/write scope held by {}",
                            previous.operation
                        ));
                    }
                    Ok(())
                },
            )?;
            Ok(expired + usize::from(removed))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
pub struct Active {
    directory: PathBuf,
    path: PathBuf,
    lease: Option<Lease>,
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Active {
    // verus-boundary 8d97c30824c8d9eabaf7145c04e06b5fd9be301fcd4bab5b379ab28f3dc41139 Release the launcher handle and reacquire its inode under the directory gate for release_claim.
    fn drop(&mut self) {
        let Some(owned) = self.lease.take() else {
            return;
        };
        let identity = owned.id().to_owned();
        drop(owned);
        // A surviving child can still hold the inode after the launcher returns.
        release_claim(
            DirectoryLease::acquire(&self.directory, true, None)
                .ok()
                .flatten(),
            |_| {
                Lease::acquire(&self.path, Some(&identity), false, true, None)
                    .ok()
                    .flatten()
            },
            |lease| lease.stable().is_ok(),
            || fs::remove_file(&self.path).is_ok(),
        );
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8e674e184b77e8bed1f68097e5f4c6ce02fbf2e7c2ac2d82eb7a6e171004d912 Bind scope_required and publish_claim to the admission lock, staging file and kernel lease.
pub fn enter(
    directory: &Path,
    registered: &BTreeMap<String, Scope>,
    checkout: impl FnOnce() -> Result<CheckoutIdentity, String>,
    operation: &str,
    token: &str,
) -> Result<Option<Active>, String> {
    let directory = directory.join("operation-scopes");
    if !scope_required(registered.len(), || {
        directory.try_exists().map_err(|e| e.to_string())
    })? {
        return Ok(None);
    }
    relative_path(token)?;
    let requested = Claim::resolve(operation, token, registered.get(operation), &checkout()?)?;
    fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
    let _gate = DirectoryLease::blocking(&directory, true)?;
    sweep(&directory, Some(&requested))?;
    let bytes = serde_json::to_vec(&requested).map_err(|e| e.to_string())?;
    let path = directory.join(record_name(&bytes));
    // This sole staging name is protected by the short admission lock. A terminated
    // publisher can leave at most one partial record, recoverable by maintain.
    let pending = directory.join("publishing");
    let mut body = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&pending)
        .map_err(|e| format!("managed scope staging: {e}"))?;
    let lease = publish_claim(
        body.write_all(&bytes).map_err(|e| e.to_string()),
        || body.flush().map_err(|e| e.to_string()),
        || fs::hard_link(&pending, &path).map_err(|e| e.to_string()),
        || fs::remove_file(&pending).map_err(|e| e.to_string()),
        || {
            Lease::acquire(&path, None, false, true, None)?
                .ok_or_else(|| "new semantic scope was already held".to_string())
        },
    )?;
    Ok(Some(Active {
        directory,
        path,
        lease: Some(lease),
    }))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7e0dc2d2c4cb6e5f3fdf20db394041afa2363c81bc10122384ab5d9523ef7020 Observe a physical directory and hold its exclusive gate for cleanup_claims.
pub fn cleanup(directory: &Path) -> Result<usize, String> {
    let dir = directory.join("operation-scopes");
    let directory = match fs::symlink_metadata(&dir) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e.to_string()),
        Ok(m) if !m.is_dir() => Err("managed scope directory identity changed".into()),
        Ok(_) => Ok(true),
    };
    cleanup_claims(
        directory,
        || DirectoryLease::acquire(&dir, true, None),
        |_| sweep(&dir, None),
    )
}
