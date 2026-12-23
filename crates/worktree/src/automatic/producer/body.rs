//! Copied fixture inputs have a cache lifetime; their original bytes have evidence custody.
//! Membership comes from the actual copy producer or a finite current-custodian plan.
#[cfg(verus_keep_ghost)]
use super::automatic_verification::scope::{GitMarker, git_marker};
#[cfg(not(verus_keep_ghost))]
use crate::automatic::scope::{GitMarker, git_marker};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn copy_recipe(trimmed:&str) -> (out:Result<(),&'static str>)
    ensures out == if trimmed@ == ""@ { Err("copy producer recipe is required") } else { Ok(()) },
{
    if trimmed == "" { Err("copy producer recipe is required") } else { Ok(()) }
}

fn copy_lease<T>(observed:Result<Option<T>,String>) -> (out:Result<T,String>)
    ensures match observed {
        Err(e) => out == Err::<T,String>(e),
        Ok(Some(lease)) => out == Ok::<T,String>(lease),
        Ok(None) => out.is_err() && out->Err_0@ == "copy allocation is being recovered"@,
    },
{
    match observed? {
        Some(lease) => Ok(lease),
        None => Err("copy allocation is being recovered".to_string()),
    }
}

/// Admission uses the registered length and digest of the copy, including for equal-length replacements.
pub(crate) fn copied_content_matches(digest: &str, length: u64, wanted: &str, wanted_length: u64) -> (matches: bool)
    ensures matches == (digest@ == wanted@ && length == wanted_length),
{
    digest == wanted && length == wanted_length
}

/// First copies establish their own content. Moves and custody transfers must
/// still match their earlier observation at the point of original selection.
pub(crate) fn selected_input(read: Result<(String,u64),String>, expected: Option<(&str,u64)>)
    -> (out: Result<(String,u64),String>)
    ensures match (read,expected) {
        (Ok((digest,n)),Some((wanted,size))) if digest@ != wanted@ || n != size =>
            out matches Err(e) && e@ == "copied input no longer matches the enrolled content"@,
        _ => out == read,
    },
{
    let (digest,n) = read?;
    if let Some((wanted,size)) = expected {
        if !copied_content_matches(digest.as_str(),n,wanted,size) {
            return Err("copied input no longer matches the enrolled content".to_string());
        }
    }
    Ok((digest,n))
}

/// A changed member takes precedence. Only an unchanged member needs its retained original rechecked.
pub(crate) fn admit_copy<M: FnOnce() -> Result<bool, String>, O: FnOnce() -> Result<bool, String>>(
    same_identity: bool, member: M, original: O,
) -> (result: Result<(), String>)
    requires same_identity ==> member.requires(()),
        (same_identity && member.ensures((), Ok::<bool,String>(true))) ==> original.requires(()),
    ensures
        !same_identity ==> (result matches Err(e) && e@ == "copied body differs or is partial; preserve original member"@),
        same_identity ==> (
            (result matches Err(e) && member.ensures((), Err::<bool,String>(e)))
            || (member.ensures((), Ok::<bool,String>(false)) && (result matches Err(e) && e@ == "copied body differs or is partial; preserve original member"@))
            || (member.ensures((), Ok::<bool,String>(true)) && (
                (result matches Err(e) && original.ensures((), Err::<bool,String>(e)))
                || (original.ensures((), Ok::<bool,String>(false)) && (result matches Err(e) && e@ == "copied input original changed before removal"@))
                || (original.ensures((), Ok::<bool,String>(true)) && result.is_ok())
            ))
        ),
{
    if !same_identity || !member()? {
        return Err("copied body differs or is partial; preserve original member".to_string());
    }
    if !original()? { return Err("copied input original changed before removal".to_string()); }
    Ok(())
}

pub(crate) fn protected_source(committed: bool, staged: bool) -> (keep: bool)
    ensures keep == (committed || staged),
{
    committed || staged
}

/// Protect the copy before the removal callback can unlink it.
/// Only the declared root can supply tree and index membership.
pub(crate) fn allow_untracked<F:FnOnce()->Result<(bool,bool),String>>(
    same_root:bool, read:F,
) -> (out:Result<(),String>)
    requires same_root ==> read.requires(()),
    ensures if !same_root {
        out matches Err(e) && e@ == "copied body Git root differs"@
    } else {
        exists|seen:Result<(bool,bool),String>| #[trigger] read.ensures((),seen) &&
            match seen {
                Err(e) => out == Err(e),
                Ok((in_tree,in_index)) => if in_tree || in_index {
                    out matches Err(e) && e@ == "copied body is committed or staged source; preserve it"@
                } else { out == Ok(()) },
            }
    },
{
    if !same_root { return Err("copied body Git root differs".to_string()); }
    let (committed,staged) = read()?;
    if protected_source(committed,staged) {
        return Err("copied body is committed or staged source; preserve it".to_string());
    }
    Ok(())
}

pub fn copy_member(bound:bool, disposed:bool, evidence:bool) -> (ok:bool)
    ensures ok == (bound && !disposed && !evidence),
{
    bound && !disposed && !evidence
}

pub fn hook_allowed(git:bool, hook:bool, leaf:bool, components:usize) -> (ok:bool)
    ensures ok == (!git || (hook && leaf && components == 1)),
{
    !git || (hook && leaf && components == 1)
}

pub fn nested_binding(registry:bool,identity:bool,intent:bool) -> (valid:bool)
    ensures valid == (registry && identity && intent),
{
    registry && identity && intent
}

pub fn transfer_binding(registry:bool,owner:bool,identity:bool,intent:bool,
    lease:bool,disposed:bool,evidence:bool) -> (ok:bool)
    ensures ok == (registry && owner && identity && intent && lease && !disposed && !evidence),
{
    owner && nested_binding(registry,identity,intent) && copy_member(lease,disposed,evidence)
}

pub fn same_registration(original:bool, digest:bool, length:bool, git:bool,
    leases:bool, nested:bool) -> (same:bool)
    ensures same == (original && digest && length && git && leases && nested),
{
    original && digest && length && git && leases && nested
}

pub fn regular_input<T,F:FnOnce()->Result<T,String>>(regular:bool,error:&'static str,read:F)
    -> (out:Result<T,String>)
    requires read.requires(()),
    ensures if regular { read.ensures((),out) } else { out.is_err() && out->Err_0@ == error@ },
{
    if !regular { return Err(error.to_string()); }
    read()
}

/// Never pair a digest with a byte count from a different observation.
fn measured_input(length:u64, read:Result<(String,u64),String>) -> (out:Result<(String,u64),String>)
    ensures match read {
        Err(e) => out == Err::<(String,u64),String>(e),
        Ok(pair) => if pair.1 == length { out == Ok::<(String,u64),String>(pair) }
            else { out.is_err() && out->Err_0@ == "copied fixture input length changed; preserve it"@ },
    },
{
    let pair = read?;
    if pair.1 != length { return Err("copied fixture input length changed; preserve it".to_string()); }
    Ok(pair)
}

/// Both an existing original and the winner of a publication race need verification.
fn retained_original<T,P,V>(exists:bool, publish:P, verify:V) -> (out:Result<T,String>)
    where P:FnOnce()->Result<(),String>, V:FnOnce()->Result<T,String>,
    requires !exists ==> publish.requires(()), verify.requires(()),
    ensures if exists { verify.ensures((),out) }
        else { (out.is_err() && publish.ensures((),Err(out->Err_0))) ||
            (publish.ensures((),Ok(())) && verify.ensures((),out)) },
{
    if !exists { publish()?; }
    verify()
}

pub fn check_original<F:FnOnce()->Result<bool,String>>(first:Result<bool,String>, second:F,
    message:&'static str) -> (out:Result<(),String>)
    requires second.requires(()),
    ensures match first {
        Err(e) => out == Err(e),
        Ok(false) => out.is_err() && out->Err_0@ == message@,
        Ok(true) => match out {
            Ok(()) => second.ensures((),Ok(true)),
            Err(e) => second.ensures((),Err(e)) || (e@ == message@ && second.ensures((),Ok(false))),
        },
    },
{
    if !first? || !second()? { return Err(message.to_string()); }
    Ok(())
}

pub fn publish_original<E>(publication:Result<(),(bool,E)>) -> (out:Result<(),E>)
    ensures out == match publication { Err((false,e)) => Err(e), _ => Ok(()) },
{
    match publication { Err((false,e)) => Err(e), _ => Ok(()) }
}

pub fn relocate_source<F:FnOnce()->Result<bool,String>>(exists:bool, matches:F) -> (out:Result<bool,String>)
    requires matches.requires(()),
    ensures if exists { matches.ensures((),out) } else { out == Ok(false) },
{
    if !exists { return Ok(false); }
    matches()
}

pub fn custody_plan(schema:&str, head:bool, released:bool, reason:bool, objects:usize) -> (ok:bool)
    ensures ok == (schema@ == "chrono-fixture-body-custody/v1"@ && head && released && reason && objects > 0),
{
    schema == "chrono-fixture-body-custody/v1" && head && released && reason && objects > 0
}

pub fn custody_selection(fresh:bool, members:usize) -> (ok:bool)
    ensures ok == (fresh && members > 0),
{
    fresh && members > 0
}

/// Only a missing marker permits disposal without checking the tree and index.
pub fn root_checkout<F:FnOnce()->Result<(bool,bool),(bool,String)>>(
    directory:bool, git:F,
) -> (out:Result<bool,String>)
    requires directory ==> git.requires(()),
    ensures if directory {
        exists|obs:Result<(bool,bool),(bool,String)>| #[trigger] git.ensures((),obs) &&
            match obs {
                Err((missing,e)) => if missing {out == Ok(false)} else {out == Err(e)},
                Ok((dir,file)) => if dir || file {out == Ok(true)}
                    else {out matches Err(e) && e@ == "nonphysical Git marker"@},
            }
    } else {out matches Err(e) && e@ == "copied body source root is unavailable"@},
{
    if !directory { return Err("copied body source root is unavailable".to_string()); }
    let observation = git();
    assert(git.ensures((),observation));
    match observation {
        Err((missing,e)) => if missing { Ok(false) } else { Err(e) },
        Ok((dir,file)) => match git_marker(dir,file) {
            GitMarker::Invalid => Err("nonphysical Git marker".to_string()),
            GitMarker::Primary | GitMarker::Linked => Ok(true),
        },
    }
}

pub fn body_intent(digest:bool,schema:&str,allocation:bool,identity:bool,producer:bool,
    member:bool,original:bool,content:bool,length:bool,root:bool,leases:bool,nested:bool) -> (valid:bool)
    ensures valid == (digest && schema@ == "chrono-fixture-copied-input/v1"@ && allocation && identity &&
        producer && member && original && content && length && root && leases && nested),
{
    digest && schema == "chrono-fixture-copied-input/v1" && allocation && identity && producer && member
        && same_registration(original,content,length,root,leases,nested)
}

pub fn verify_original<F:FnOnce()->Result<bool,String>>(known:bool,read:F) -> (out:Result<bool,String>)
    requires read.requires(()),
    ensures if known { out == Ok(false) } else { match out {
        Ok(update) => update && read.ensures((),Ok(true)),
        Err(e) => read.ensures((),Err(e)) || (read.ensures((),Ok(false)) &&
            e@ == "copied input original unavailable or changed"@),
    } },
{
    if known { return Ok(false); }
    if !read()? { return Err("copied input original unavailable or changed".to_string()); }
    Ok(true)
}

pub fn copied_file(kind:Result<Option<bool>,String>) -> (out:Result<bool,String>)
    ensures match kind {
        Err(e) => out == Err(e), Ok(None) => out == Ok(false), Ok(Some(true)) => out == Ok(true),
        Ok(Some(false)) => out.is_err() && out->Err_0@ == "copied body is not a regular file; preserve original member"@,
    },
{
    match kind? {
        None => Ok(false), Some(true) => Ok(true),
        Some(false) => Err("copied body is not a regular file; preserve original member".to_string()),
    }
}

pub fn removed_body<F:FnOnce()->bool>(effect:Result<(),String>,absent:F) -> (out:Result<(),String>)
    requires absent.requires(()),
    ensures match effect {
        Err(e) => out == Err(e),
        Ok(()) => match out {
            Ok(()) => absent.ensures((),true),
            Err(e) => absent.ensures((),false) && e@ == "removed member absence unverified"@,
        },
    },
{
    effect?;
    if !absent() { return Err("removed member absence unverified".to_string()); }
    Ok(())
}

pub fn body_status(failed:bool,protected:bool) -> (status:&'static str)
    ensures status == if failed { "failed" } else if protected { "protected" } else { "recovered" },
{
    if failed { "failed" } else if protected { "protected" } else { "recovered" }
}
}
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::replay_entries;

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Body {
    intent: Receipt,
    original: String,
    sha256: String,
    length: u64,
    git_root: Option<String>,
    #[serde(default)]
    leases: Vec<CacheLease>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    nested_consumers: Vec<NestedConsumer>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct NestedConsumer {
    directory: String,
    producer: String,
    registry_identity: String,
    allocation: String,
    identity: String,
    intent: Receipt,
}

// The exclusive nested lease prevents new reference publication while this
// reads the exact existing registry. No directory/object discovery is involved.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7d36ff782610a9c42c44f9144104fd96acc6ac21e2437c5eeec4e6b9c400eefc Traverse exact declarations through visit_producer_stores, loaded_index, nested_binding and all_released under the held leases.
fn nested_released(
    allocation: &Path,
    member: &str,
    bindings: &[NestedConsumer],
    leases: &[CacheLease],
) -> Result<bool, String> {
    if bindings.len() != leases.len() {
        return Err("nested fixture custody requires exact registry reference bindings".into());
    }
    visit_producer_stores((), bindings, &|(), _, binding| {
        (
            (),
            (|| {
                let directory = no_symlink_parents(allocation, &binding.directory)?;
                let mut store = Store::open(&directory, &binding.producer, false)?;
                store.load(&binding.allocation)?;
                let index = loaded_index(store.state.objects.len(), |i| {
                    store.state.objects[i].path == binding.allocation
                })
                .ok_or("nested diagnostic allocation is not registered")?;
                let object = &store.state.objects[index];
                if !nested_binding(
                    store.state.directory_id == binding.registry_identity,
                    object.identity == binding.identity,
                    value!(object.intent) == value!(binding.intent),
                ) {
                    return Err(
                        "nested diagnostic producer binding changed; preserve member".into(),
                    );
                }
                let root = Path::new(&binding.directory).join(&binding.allocation);
                if !Path::new(member).starts_with(&root) {
                    return Err("copied body lies outside its nested diagnostic allocation".into());
                }
                let lease = object
                    .cache_lease
                    .as_ref()
                    .ok_or("nested diagnostic has no kernel lease")?;
                let lease_path = Path::new(&binding.directory).join(&lease.path);
                if loaded_index(leases.len(), |i| {
                    Path::new(&leases[i].path) == lease_path && leases[i].id == lease.id
                })
                .is_none()
                {
                    return Err("nested diagnostic reference is not bound to its held lease".into());
                }
                store.stable(object)?;
                Ok(all_released(object.consumers.values()))
            })(),
        )
    })
    .1
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 969198db79b15a029e87543dffa02e2e05998fe2eae185018cf641f1954288b1 Delegate rechecks to the same copy input reader without an observation hook.
fn input(path: &Path) -> Result<(String, u64), String> {
    input_observed(path, || {})
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 71ca37e85879ad9a07a715f4b1b749f68b07eb7f777a5ab935c67a94fc45fa08 Pass lstat and a non-following open to observed_file_identity. measured_input checks the stream length.
fn input_observed(path: &Path, observed: impl FnOnce()) -> Result<(String, u64), String> {
    use std::os::unix::fs::OpenOptionsExt;
    let m = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    observed();
    regular_input(
        m.is_file(),
        "copied fixture input must be a regular file; preserve it",
        || {
            let read = crate::document::observed_file_identity(path, &m, || {
                fs::OpenOptions::new()
                    .read(true)
                    .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                    .open(path)
            });
            measured_input(m.len(), read)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a6c96b8226f67af6e1f50336ac87763afa6c17411d793bfcc900bb2dcf56ab56 Supply retained_original with native staging, no-clobber publication and winner rechecks through check_original and publish_original.
fn original(
    directory: &Path,
    source: &Path,
    expected: Option<(&str, u64)>,
    observer: &mut impl FnMut(&str),
) -> Result<(String, String, u64, String), String> {
    let (digest, length) = selected_input(
        input_observed(source, || observer("copy-source-metadata")),
        expected,
    )?;
    let name = format!("body-inputs/{digest}.bin");
    let path = no_symlink_parents(directory, &name)?;
    fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
    let identity = retained_original(
        path.exists(),
        || {
            let temporary = tempfile::NamedTempFile::new_in(path.parent().unwrap())
                .map_err(|e| e.to_string())?;
            fs::copy(source, temporary.path()).map_err(|e| e.to_string())?;
            check_original(
                input(source).map(|(d, n)| copied_content_matches(&d, n, &digest, length)),
                || {
                    input(temporary.path())
                        .map(|(d, n)| copied_content_matches(&d, n, &digest, length))
                },
                "copied input changed during original custody transfer",
            )?;
            temporary.as_file().sync_all().map_err(|e| e.to_string())?;
            observer("copy-original-publish");
            // A concurrent publication is accepted only after verifying its actual bytes below.
            publish_original(
                temporary
                    .persist_noclobber(&path)
                    .map(drop)
                    .map_err(|e| (e.error.kind() == std::io::ErrorKind::AlreadyExists, e)),
            )
            .map_err(|e| e.to_string())
        },
        || {
            let identity = fingerprint(&path)?;
            check_original(
                input(&path).map(|(d, n)| copied_content_matches(&d, n, &digest, length)),
                || Ok(fingerprint(&path)? == identity),
                "retained copied-input original differs; preserve bodies",
            )?;
            Ok(identity)
        },
    )?;
    Ok((name, digest, length, identity))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9882774edd207fb26032d657778fea3bb9a6523aafd3c478c1a818fe1a8e8d39 Bind copy_member, hook_allowed, transfer_binding and same_registration to the original custody transfer and native registration.
fn register(
    store: Store,
    i: usize,
    member: &str,
    source: &Path,
    expected: Option<(&str, u64)>,
    git_root: Option<String>,
    leases: Vec<CacheLease>,
    nested_consumers: Vec<NestedConsumer>,
    provenance: Value,
    lease: &Lease,
    require_released: bool,
    mut observer: impl FnMut(&str),
) -> Result<PathBuf, String> {
    relative_path(member)?;
    if provenance.is_null() {
        return Err("copied body requires real producer provenance".into());
    }
    let object = &store.state.objects[i];
    store.stable(object)?;
    if !copy_member(
        object.cache_lease.as_ref().map(|b| b.id.as_str()) == Some(lease.id()),
        object.disposed,
        object.evidence.contains_key(member),
    ) {
        return Err(
            "copied body needs temporary ownership and cannot replace original evidence".into(),
        );
    }
    let mut hook_leaf = None;
    if let Some(root) = &git_root {
        if root != "." {
            relative_path(root)?;
        }
        let relative = if root == "." {
            member
        } else {
            member
                .strip_prefix(&format!("{root}/"))
                .ok_or("body lies outside declared Git root")?
        };
        hook_leaf = relative.strip_prefix(".git/hooks/");
    }
    if !hook_allowed(
        Path::new(member)
            .components()
            .any(|part| part.as_os_str() == ".git"),
        hook_leaf.is_some(),
        hook_leaf.is_some_and(|leaf| !leaf.is_empty()),
        hook_leaf.map_or(0, |leaf| Path::new(leaf).components().count()),
    ) {
        return Err("Git identity and unretained commits cannot be fixture bodies".into());
    }
    if require_released && !all_released(object.consumers.values()) {
        return Err("fixture allocation has an unreleased diagnostic consumer".into());
    }
    let directory = store.directory.clone();
    let producer = store.state.producer.clone();
    let registry_identity = store.state.directory_id.clone();
    let owner_identity = store.state.owner_id.clone();
    let allocation = object.path.clone();
    let allocation_identity = object.identity.clone();
    let producer_intent = object.intent.clone();
    let cache_lease = object.cache_lease.clone();
    // Allocation ownership protects the copy, while unrelated allocations and
    // references must remain able to use the shared registry during file IO.
    lease.stable()?;
    drop(store);
    observer("copy-original-entered");
    let (name, digest, length, original_identity) =
        original(&directory, source, expected, &mut observer)?;
    observer("copy-original-prepared");
    lease.stable()?;
    let mut store = Store::open(&directory, &producer, false)?;
    store.load(&allocation)?;
    let i = loaded_index(store.state.objects.len(), |i| {
        store.state.objects[i].path == allocation
    })
    .ok_or("copy allocation disappeared during original custody transfer")?;
    let object = &store.state.objects[i];
    if !transfer_binding(
        store.state.directory_id == registry_identity,
        store.state.owner_id == owner_identity,
        object.identity == allocation_identity,
        value!(object.intent) == value!(producer_intent),
        value!(object.cache_lease) == value!(cache_lease),
        object.disposed,
        object.evidence.contains_key(member),
    ) {
        return Err("copy allocation binding changed during original custody transfer".into());
    }
    store.stable(object)?;
    if require_released && !all_released(object.consumers.values()) {
        return Err("fixture allocation has an unreleased diagnostic consumer".into());
    }
    if fingerprint(&no_symlink_parents(&directory, &name)?)? != original_identity {
        return Err("retained copied-input original changed before registration".into());
    }
    if let Some(existing) = object.bodies.get(member) {
        if !same_registration(
            existing.original == name,
            existing.sha256 == digest,
            existing.length == length,
            existing.git_root == git_root,
            value!(existing.leases) == value!(leases),
            value!(existing.nested_consumers) == value!(nested_consumers),
        ) {
            return Err("copied body registration changed; preserve member".into());
        }
        return Ok(store.directory.join(name));
    }
    let intent = store.receipt(
        "fixture-body-intent",
        &value!({
            "schema":"chrono-fixture-copied-input/v1", "allocation":object.path,
            "identity":object.identity, "producer_intent":object.intent,
            "member":member, "original":name, "sha256":digest, "length":length,
            "git_root":git_root, "leases":leases, "nested_consumers":nested_consumers, "provenance":provenance,
            "lifetime":"last-supported-holder-and-current-consumer-release",
            "original_custody":"retained", "historical_producer_outcome":"unchanged"
        }),
    )?;
    Arc::make_mut(&mut store.state.objects[i]).bodies.insert(
        member.into(),
        Body {
            intent,
            original: name.clone(),
            sha256: digest,
            length,
            git_root,
            leases,
            nested_consumers,
        },
    );
    lease.stable()?;
    store.save(i)?;
    Ok(store.directory.join(name))
}

#[cfg(not(verus_keep_ghost))]
impl TemporaryHost {
    /// A real fixture move carries only its already enrolled copy members.
    /// Publish destination membership before rename; originals and old intents survive.
    // verus-boundary 774f756d1d29d594c9ec170ec85792f3291f7e3f45b013141df661110efd449e Forward the declared move to relocate_observed without a test observer.
    pub fn relocate_copies(
        directory: &Path,
        producer: &str,
        old_root: &Path,
        new_root: &Path,
    ) -> Result<(), String> {
        Self::relocate_observed(directory, producer, old_root, new_root, |_| {})
    }

    #[cfg(feature = "producer-birth-test")]
    #[doc(hidden)]
    // verus-boundary b8382dab004a6ab0cb48ce03a6f3f716151af7b1f5305a106728a7ca885da2bb Supply a deterministic test observer after the enrolled source check.
    pub fn relocate_copies_with_observer(
        directory: &Path,
        producer: &str,
        old_root: &Path,
        new_root: &Path,
        observer: impl Fn(&Path),
    ) -> Result<(), String> {
        Self::relocate_observed(directory, producer, old_root, new_root, observer)
    }

    // verus-boundary 06df794b384506ed321cfd74ca496f3980ca8608f3af063b29709450c88d8729 Project the native record and paths into replay_entries and relocate_source before registering the copy.
    fn relocate_observed(
        directory: &Path,
        producer: &str,
        old_root: &Path,
        new_root: &Path,
        observed: impl Fn(&Path),
    ) -> Result<(), String> {
        let old = old_root
            .strip_prefix(directory)
            .map_err(|e| e.to_string())?;
        let object = old
            .components()
            .next()
            .and_then(|p| p.as_os_str().to_str())
            .ok_or("copy relocation allocation UTF-8")?;
        let allocation = directory.join(object);
        let old_relative = old_root
            .strip_prefix(&allocation)
            .map_err(|e| e.to_string())?;
        let new_relative = new_root
            .strip_prefix(&allocation)
            .map_err(|e| e.to_string())?;
        let mut store = Store::open(directory, producer, false)?;
        store.load(object)?;
        let index = loaded_index(store.state.objects.len(), |i| {
            store.state.objects[i].path == object
        })
        .ok_or("relocation allocation is not enrolled")?;
        let record = &store.state.objects[index];
        store.stable(record)?;
        if record.rolling.is_some() {
            return Ok(());
        }
        let bodies = record.bodies.clone();
        drop(store);
        replay_entries(bodies.iter(), bodies.len(), |mut entries, _| {
            let (member, body) = entries.next().unwrap();
            if !body.leases.is_empty() {
                return Err(
                    "copy relocation with nested custody requires an explicit bound migration"
                        .into(),
                );
            }
            let Ok(tail) = Path::new(member).strip_prefix(old_relative) else {
                return Ok::<_, String>(entries);
            };
            let source = allocation.join(member);
            // Changed/missing inputs retain their prior diagnostics and never
            // acquire reconstructible membership at a new path.
            if !relocate_source(source.exists(), || {
                input(&source)
                    .map(|(d, n)| copied_content_matches(&d, n, &body.sha256, body.length))
            })? {
                return Ok::<_, String>(entries);
            }
            let root = body.git_root.as_deref().map(|root| {
                let relative = if root == "." {
                    PathBuf::new()
                } else {
                    PathBuf::from(root)
                };
                allocation.join(match relative.strip_prefix(old_relative) {
                    Ok(tail) => new_relative.join(tail),
                    Err(_) => relative,
                })
            });
            observed(&source);
            Self::register_copy_observed(
                directory,
                producer,
                &source,
                &new_root.join(tail),
                root.as_deref(),
                "actual enrolled fixture copy relocation",
                Some((&body.sha256, body.length)),
                |_| {},
            )?;
            Ok(entries)
        })?;
        Ok(())
    }

    /// Declare a real copy before it is produced. The returned original is retained
    /// independently of this allocation and can be used by the existing copy route.
    /// No outcome or diagnostic consumer is released by this operation.
    // verus-boundary 599662f44302c883e3875b4922304ba56d3b50775d4b8e4c146f751b050ea299 Forward the real copy arguments to register_copy_observed without an observer.
    pub fn register_copy(
        directory: &Path,
        producer: &str,
        source: &Path,
        destination: &Path,
        git_root: Option<&Path>,
        recipe: &str,
    ) -> Result<PathBuf, String> {
        Self::register_copy_observed(
            directory,
            producer,
            source,
            destination,
            git_root,
            recipe,
            None,
            |_| {},
        )
    }

    /// Deterministic scheduling of the real copy transfer in dedicated tests.
    #[cfg(feature = "producer-birth-test")]
    #[doc(hidden)]
    // verus-boundary 4b7218ea1fb03f44e27b46a4847893c5e36e64ad607d3a8e47270fed0ba3a49a Forward the same real copy arguments with a deterministic test observer.
    pub fn register_copy_with_observer(
        directory: &Path,
        producer: &str,
        source: &Path,
        destination: &Path,
        git_root: Option<&Path>,
        recipe: &str,
        observer: impl FnMut(&str),
    ) -> Result<PathBuf, String> {
        Self::register_copy_observed(
            directory,
            producer,
            source,
            destination,
            git_root,
            recipe,
            None,
            observer,
        )
    }

    // verus-boundary 8dcde39de124579689b3ca216e79df17aee0160744597b29d9df6b4fef952d07 Use copy_recipe, loaded_index and copy_lease for the native allocation and check whole-directory source files with regular_input before lease release.
    fn register_copy_observed(
        directory: &Path,
        producer: &str,
        source: &Path,
        destination: &Path,
        git_root: Option<&Path>,
        recipe: &str,
        expected: Option<(&str, u64)>,
        mut observer: impl FnMut(&str),
    ) -> Result<PathBuf, String> {
        copy_recipe(recipe.trim())?;
        let relative = destination
            .strip_prefix(directory)
            .map_err(|e| e.to_string())?;
        let mut parts = relative.components();
        let object = parts
            .next()
            .and_then(|p| p.as_os_str().to_str())
            .ok_or("copy allocation UTF-8")?;
        let member = parts.as_path().to_str().ok_or("copy member UTF-8")?;
        let mut store = Store::open(directory, producer, false)?;
        store.load(object)?;
        let i = loaded_index(store.state.objects.len(), |i| {
            store.state.objects[i].path == object
        })
        .ok_or("copy destination has no exact allocation registration")?;
        let binding = store.state.objects[i]
            .cache_lease
            .as_ref()
            .ok_or("copy has no allocation lease")?;
        let lease = copy_lease(Lease::acquire(
            &no_symlink_parents(directory, &binding.path)?,
            Some(&binding.id),
            false,
            false,
            None,
        ))?;
        let allocation = directory.join(object);
        if store.state.objects[i].rolling.is_some() {
            store.stable(&store.state.objects[i])?;
            no_symlink_parents(&allocation, member)?;
            regular_input(
                fs::symlink_metadata(source)
                    .map_err(|e| e.to_string())?
                    .is_file(),
                "whole-directory fixture input must be a regular file",
                || lease.stable(),
            )?;
            // Whole-directory custody already covers future copies, including
            // their evidence window; do not duplicate each input in body-inputs.
            return Ok(source.to_owned());
        }
        let git_root = git_root
            .map(|root| -> Result<String, String> {
                if root == allocation {
                    Ok(".".into())
                } else {
                    root.strip_prefix(&allocation)
                        .map_err(|e| e.to_string())?
                        .to_str()
                        .map(str::to_owned)
                        .ok_or("copy Git root UTF-8".into())
                }
            })
            .transpose()?;
        let retained = register(
            store,
            i,
            member,
            source,
            expected,
            git_root,
            vec![],
            vec![],
            value!({"route":"actual-copy-producer", "recipe":recipe,"source":source}),
            &lease,
            false,
            &mut observer,
        )?;
        lease.stable()?;
        Ok(retained)
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Custody {
    schema: String,
    head: String,
    current_consumers_released: bool,
    reason: String,
    objects: Vec<Selection>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Selection {
    producer: String,
    allocation: String,
    identity: String,
    intent: Receipt,
    members: Vec<Member>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Member {
    path: String,
    sha256: String,
    length: u64,
    git_root: Option<String>,
    recipe: String,
    #[serde(default)]
    leases: Vec<CacheLease>,
    #[serde(default)]
    nested_consumers: Vec<NestedConsumer>,
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // verus-boundary e6b4a5d9631ea657939525efdc29e31b2e62f773fa19cf6f13192f850e145f2b Bind custody_plan, custody_selection, inventory_pass, replay_entries and drain_result to current policy, exact leases and original member IO.
    pub(in crate::automatic) fn adopt_fixture_bodies(
        &self,
        r: &mut Runner,
        target: &Path,
        plan_path: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        if target != self.inputs.policy.coordinator_root {
            return Err("fixture custody requires surviving coordinator".into());
        }
        let bytes = crate::recovery::state_bytes(target, plan_path)?;
        let plan: Custody = decode(&bytes)?;
        if !custody_plan(
            &plan.schema,
            plan.head == self.inputs.anchor_head,
            plan.current_consumers_released,
            !plan.reason.trim().is_empty(),
            plan.objects.len(),
        ) {
            return Err(
                "fixture custody must bind current HEAD and actual current consumer disposition"
                    .into(),
            );
        }
        let custody = Store::receipt_in(&self.directory, "fixture-custody-input", &json(&bytes)?)?;
        report["fixture_body_adoption"] = value!([]);
        let count = plan.objects.len();
        let (_, _, _, _, failures) = super::super::inventory::inventory_pass(
            (
                plan.objects.into_iter(),
                BTreeSet::new(),
                r,
                report,
                Vec::new(),
            ),
            count,
            |(mut selections, mut seen, r, report, mut failures), _| {
                let selected = selections.next().unwrap();
                let outcome = (|| -> Result<(), String> {
                    if !custody_selection(
                        seen.insert((selected.producer.clone(), selected.allocation.clone())),
                        selected.members.len(),
                    ) {
                        return Err("duplicate or empty fixture custody selection".into());
                    }
                    let producers = &self.inputs.policy.retained_producers;
                    let index = loaded_index(producers.len(), |i| {
                        producers[i].id == selected.producer && producers[i].fixture_bodies
                    })
                    .ok_or("fixture body class is not adopted for this producer")?;
                    let policy = &producers[index];
                    let directory = policy.directory(target)?;
                    let mut store = Store::open(&directory, &selected.producer, false)?;
                    store.load(&selected.allocation)?;
                    let i = loaded_index(store.state.objects.len(), |i| {
                        store.state.objects[i].path == selected.allocation
                    })
                    .ok_or("unknown allocation is never imported by fixture custody")?;
                    let object = &store.state.objects[i];
                    if object.identity != selected.identity
                        || value!(object.intent) != value!(selected.intent)
                    {
                        return Err(
                            "custody selection does not bind original producer identity".into()
                        );
                    }
                    store.stable(object)?;
                    let binding = object
                        .cache_lease
                        .as_ref()
                        .ok_or("fixture custody has no kernel owner")?;
                    let lease = Lease::acquire(
                        &no_symlink_parents(&directory, &binding.path)?,
                        Some(&binding.id),
                        false,
                        true,
                        None,
                    )?
                    .ok_or("fixture allocation still has supported holders")?;
                    if !all_released(object.consumers.values()) {
                        return Err(
                            "fixture allocation has an unreleased diagnostic consumer".into()
                        );
                    }
                    drop(store);
                    let allocation = directory.join(&selected.allocation);
                    let count = selected.members.len();
                    let _ = replay_entries(
                        (selected.members.into_iter(), &mut *r),
                        count,
                        |(mut entries, r), _| {
                            let member = entries.next().unwrap();
                            let physical = no_symlink_parents(&allocation, &member.path)?;
                            if input(&physical)? != (member.sha256.clone(), member.length) {
                                return Err(format!("custody member differs: {}", member.path));
                            }
                            protect_source(
                                r,
                                &allocation,
                                &member.path,
                                member.git_root.as_deref(),
                            )?;
                            relative_path(&member.recipe)?;
                            let _dependencies = replay_entries(
                                Vec::new(),
                                member.leases.len(),
                                |mut dependencies, i| {
                                    let binding = &member.leases[i];
                                    dependencies.push(
                                        Lease::acquire(
                                            &no_symlink_parents(&allocation, &binding.path)?,
                                            Some(&binding.id),
                                            false,
                                            true,
                                            None,
                                        )?
                                        .ok_or("nested registered consumer remains live")?,
                                    );
                                    Ok::<_, String>(dependencies)
                                },
                            )?;
                            if !nested_released(
                                &allocation,
                                &member.path,
                                &member.nested_consumers,
                                &member.leases,
                            )? {
                                return Err(
                                    "nested registered diagnostic consumer remains unreleased"
                                        .into(),
                                );
                            }
                            let source =
                                r.blob(target, &self.inputs.anchor_head, &member.recipe)?;
                            self.stable(r)?;
                            lease.stable()?;
                            let mut store = Store::open(&directory, &selected.producer, false)?;
                            store.load(&selected.allocation)?;
                            let i = loaded_index(store.state.objects.len(), |i| {
                                store.state.objects[i].path == selected.allocation
                            })
                            .ok_or("custody allocation disappeared during original transfer")?;
                            let object = &store.state.objects[i];
                            if object.identity != selected.identity
                                || value!(object.intent) != value!(selected.intent)
                            {
                                return Err(
                                    "custody selection changed during original transfer".into()
                                );
                            }
                            register(
                                store,
                                i,
                                &member.path,
                                &physical,
                                Some((&member.sha256, member.length)),
                                member.git_root,
                                member.leases,
                                member.nested_consumers,
                                value!({"route":"current-custodian-transition", "custody":custody,
                        "reason":plan.reason, "recipe":member.recipe,"recipe_sha256":sha256(&source),
                        "member_identity":crate::ownership::identity(&physical)?,
                        "candidate":self.inputs.anchor_head, "past_outcome":"unchanged"}),
                                &lease,
                                true,
                                |_| {},
                            )?;
                            Ok::<_, String>((entries, r))
                        },
                    )?;
                    Ok(())
                })();
                let mut row = value!({"producer":selected.producer,"allocation":selected.allocation,
                "disposal":"not-performed","historical_outcome":"unchanged"});
                match outcome {
                    Ok(()) => row["status"] = value!("adopted"),
                    Err(error) => {
                        failures.push(error.clone());
                        row["status"] = value!("failed");
                        row["error"] = value!(error);
                    }
                }
                report["fixture_body_adoption"]
                    .as_array_mut()
                    .unwrap()
                    .push(row);
                (selections, seen, r, report, failures)
            },
        );
        drain_result(failures.len(), || failures.join("; "))
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9de897b7dd14a3cd7118dea0598f9866875f54d1dabbae3a4d81ab4227d77fd7 Supply physical marker metadata to root_checkout and the checkout root match with tree and live index membership to allow_untracked.
fn protect_source(
    r: &mut Runner,
    allocation: &Path,
    member: &str,
    root: Option<&str>,
) -> Result<(), String> {
    if let Some(root) = root {
        let directory = if root == "." {
            allocation.to_owned()
        } else {
            no_symlink_parents(allocation, root)?
        };
        let metadata = fs::symlink_metadata(&directory).map_err(|e| e.to_string())?;
        // The producer explicitly names this possible Git root. Absence here
        // does not discover a parent or import any other worktree.
        if !root_checkout(metadata.is_dir(), || {
            fs::symlink_metadata(directory.join(".git"))
                .map(|m| (m.is_dir(), m.is_file()))
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()))
        })? {
            return Ok(());
        }
        let observed = r.checkout_identity(&directory)?;
        allow_untracked(observed.top == directory, || {
            let relative = allocation
                .join(member)
                .strip_prefix(&directory)
                .map_err(|e| e.to_string())?
                .to_str()
                .ok_or("copied body source path UTF-8")?
                .to_owned();
            let tree = r.tree(&directory, &observed.head)?;
            let index = start::paths(r.git(&directory, &["ls-files", "-z"])?)?;
            Ok((tree.contains_key(&relative), index.contains(&relative)))
        })?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3cd7e97a2a707c7fae5e69ad63cd33a94942191509f79261adf0389fddb5992b Use inventory_pass, body_intent, verify_original, visit_producer_stores, copied_file, admit_copy, removed_body and body_status with actual receipt and disposal IO.
pub(super) fn drain(
    policy: &ProducerPolicy,
    inputs: &PolicyInputs,
    r: &mut Runner,
    directory: &Path,
    object: &Object,
    registry_id: &str,
    lease: &Lease,
    originals: &mut BTreeMap<PathBuf, String>,
) -> Result<Value, String> {
    let allocation = directory.join(&object.path);
    let row = value!({"class":"copied-input/v1", "members":[],"original_custody":"retained"});
    let (_, _, _, mut row, failures, protected) = super::super::inventory::inventory_pass(
        (object.bodies.iter(), r, originals, row, Vec::new(), false),
        object.bodies.len(),
        |(mut bodies, r, originals, mut row, mut failures, protected), _| {
            let (member, body) = bodies.next().unwrap();
            let outcome = (|| -> Result<Value, String> {
                if !policy.fixture_bodies {
                    return Err("copied fixture class no longer adopted".into());
                }
                let bytes = fs::read(no_symlink_parents(directory, &body.intent.path)?)
                    .map_err(|e| e.to_string())?;
                let intent = json(&bytes)?;
                if !body_intent(
                    sha256(&bytes) == body.intent.sha256,
                    intent["schema"].as_str().unwrap_or_default(),
                    intent["allocation"] == object.path,
                    intent["identity"] == object.identity,
                    intent["producer_intent"] == value!(object.intent),
                    intent["member"] == *member,
                    intent["original"] == body.original,
                    intent["sha256"] == body.sha256,
                    intent["length"] == body.length,
                    intent["git_root"] == value!(body.git_root),
                    intent["leases"] == value!(body.leases),
                    intent
                        .get("nested_consumers")
                        .cloned()
                        .unwrap_or_else(|| value!([]))
                        == value!(body.nested_consumers),
                ) {
                    return Err("copied body intent binding changed".into());
                }
                let original = no_symlink_parents(directory, &body.original)?;
                let original_id = fingerprint(&original)?;
                if verify_original(originals.get(&original) == Some(&original_id), || {
                    let (digest, length) = input(&original)?;
                    Ok(copied_content_matches(
                        &digest,
                        length,
                        &body.sha256,
                        body.length,
                    ))
                })? {
                    originals.insert(original.clone(), original_id.clone());
                }
                let (dependencies, ready) =
                    visit_producer_stores(Vec::new(), &body.leases, &|mut held, _, binding| {
                        let acquired =
                            no_symlink_parents(&allocation, &binding.path).and_then(|path| {
                                Lease::acquire(&path, Some(&binding.id), false, true, None)
                            });
                        let ready = acquired.map(|lease| match lease {
                            Some(lease) => {
                                held.push(lease);
                                true
                            }
                            None => false,
                        });
                        (held, ready)
                    });
                if !ready? {
                    let binding = &body.leases[dependencies.len()];
                    return Ok(
                        value!({"path":member,"status":"protected","reason":"live explicitly bound nested consumer","lease":binding.path}),
                    );
                }
                if !nested_released(&allocation, member, &body.nested_consumers, &body.leases)? {
                    return Ok(
                        value!({"path":member,"status":"protected","reason":"unreleased explicitly bound nested diagnostic consumer"}),
                    );
                }
                let path = no_symlink_parents(&allocation, member)?;
                if !copied_file(match fs::symlink_metadata(&path) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
                    Err(e) => Err(e.to_string()),
                    Ok(m) => Ok(Some(m.is_file() && !m.file_type().is_symlink())),
                })? {
                    return Ok(value!({"path":member,"status":"already-absent"}));
                }
                if let Some(expected) = intent["provenance"]["member_identity"].as_str() {
                    if crate::ownership::identity(&path)? != expected {
                        return Err(
                            "legacy copied member identity changed; preserve replacement".into(),
                        );
                    }
                }
                let footprint = artifact_disposal::artifact_footprint(&path)?;
                let before_id = crate::ownership::identity(&path)?;
                let effect = value!({"schema":"chrono-fixture-body-disposal-intent/v1", "allocation":object.path,
                "identity":object.identity,"member":member,"member_identity":before_id,"body_intent":body.intent,
                "footprint_before":footprint, "physical_release_bytes":Value::Null});
                let intent = Store::receipt_in(directory, "fixture-body-disposal-intent", &effect)?;
                let mut result = value!({"path":member,"intent":intent,"footprint_before":footprint,"status":"failed","original":body.original,"physical_release_bytes":Value::Null});
                let report_root = body
                    .git_root
                    .as_ref()
                    .map(|root| {
                        if root == "." {
                            allocation.clone()
                        } else {
                            allocation.join(root)
                        }
                    })
                    .unwrap_or_else(|| allocation.clone());
                let report_member = path
                    .strip_prefix(&report_root)
                    .map_err(|e| e.to_string())?
                    .to_str()
                    .ok_or("report overlap path UTF-8")?;
                let _retention = crate::removal::Guard::one(&report_root, report_member)?;
                let effect = crate::artifact_disposal::dispose_entry(
                    &allocation,
                    member,
                    // Custody's durable member identity is device:inode. Its
                    // already verified regular-file meaning supplies the shared
                    // effect owner's type tag; keep the old intent unchanged.
                    &format!("{before_id}:file"),
                    || {
                        // The shared effect owner calls this immediately before
                        // unlink and rechecks physical identity afterwards. Keep
                        // all live admission here instead of repeating content and
                        // Git reads on both sides of intent publication.
                        admit_copy(
                            crate::ownership::identity(&path)? == before_id,
                            || {
                                let (digest, length) = input(&path)?;
                                Ok(copied_content_matches(
                                    &digest,
                                    length,
                                    &body.sha256,
                                    body.length,
                                ))
                            },
                            || Ok(fingerprint(&original)? == original_id),
                        )?;
                        protect_source(r, &allocation, member, body.git_root.as_deref())?;
                        inputs.stable(r)?;
                        lease.stable()?;
                        Store::stable_in(directory, &policy.id, registry_id, object)?;
                        replay_entries((), dependencies.len(), |(), i| dependencies[i].stable())?;
                        if let Some(retention) = &_retention {
                            retention.stable()?;
                        }
                        Ok(())
                    },
                );
                match removed_body(
                    effect.map_err(|e| e.to_string()),
                    || matches!(fs::symlink_metadata(&path), Err(e) if e.kind()==std::io::ErrorKind::NotFound),
                ) {
                    Ok(()) => {
                        result["status"] = value!("verified-absent");
                        result["footprint_after"] =
                            value!(artifact_disposal::artifact_footprint(&path)?);
                    }
                    Err(e) => result["error"] = value!(e.to_string()),
                }
                result["receipt"] = value!(Store::receipt_in(
                    directory,
                    "fixture-body-disposal-result",
                    &result
                )?);
                Ok(result)
            })();
            let result = match outcome {
                Ok(result) => result,
                Err(error) => value!({"path":member,"status":"failed","error":error}),
            };
            if result["status"] == "failed" {
                failures.push(result["error"].clone());
            }
            let protected = protected || result["status"] == "protected";
            row["members"].as_array_mut().unwrap().push(result);
            (bodies, r, originals, row, failures, protected)
        },
    );
    row["status"] = value!(body_status(!failures.is_empty(), protected));
    row["failures"] = value!(failures);
    Ok(row)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 50ac989801244f3a0c3ba2b2959c321fd078e0a325380eed3e5b65ae0c85ec08 Read native Unix identity and generation fields only for regular_input.
pub(super) fn fingerprint(path: &Path) -> Result<String, String> {
    let m = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        regular_input(
            m.is_file(),
            "retained original is not a regular file",
            || {
                Ok(format!(
                    "{}:{}:{}:{}:{}:{}:{}:{}",
                    m.dev(),
                    m.ino(),
                    m.len(),
                    m.mode(),
                    m.mtime(),
                    m.mtime_nsec(),
                    m.ctime(),
                    m.ctime_nsec()
                ))
            },
        )
    }
    #[cfg(not(unix))]
    {
        let _ = m;
        Err("copied-input recovery needs kernel ownership".into())
    }
}
