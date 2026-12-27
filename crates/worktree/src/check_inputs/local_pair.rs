//! Gather the two originals used by an ordinary full local check.
#[cfg(verus_keep_ghost)]
use super::prepared::Scope;
#[cfg(not(verus_keep_ghost))]
use crate::prepared::Scope;
use vstd::prelude::*;

verus! {

fn workspace_binding<'a,W,D>(root:Result<String,String>, leaf:Option<&'a str>,
    workspace:W, digest:D) -> (out:Result<String,String>)
    where W:FnOnce()->Result<String,String>, D:FnOnce(&'static str,String,&'a str,String)->Result<String,String>,
    requires workspace.requires(()),
        forall|r:String,n:&'a str,w:String| digest.requires(("chrono-input-workspace/v1",r,n,w)),
    ensures match root {
        Err(e) => out == Err(e),
        Ok(r) => match leaf {
            None => out.is_err() && (out->Err_0)@ == "workspace name"@,
            Some(name) => (out.is_err() && workspace.ensures((),Err(out->Err_0))) ||
                (exists|w:String| #[trigger] workspace.ensures((),Ok(w)) &&
                    digest.ensures(("chrono-input-workspace/v1",r,name,w),out)),
        },
    },
{
    let root = root?;
    let name = match leaf {
        None => return Err("workspace name".to_string()),
        Some(name) => name,
    };
    let directory = workspace()?;
    assert(workspace.ensures((),Ok(directory)));
    digest("chrono-input-workspace/v1",root,name,directory)
}

fn prior_side<F: FnOnce() -> bool>(candidate: bool, base: F) -> (side: Option<&'static str>)
    requires !candidate ==> base.requires(()),
    ensures if candidate { side == Some("candidate") } else {
        (base.ensures((),true) && side == Some("base")) || (base.ensures((),false) && side.is_none())
    },
{
    if candidate { Some("candidate") } else if base() { Some("base") } else { None }
}

fn prior_matches(commit:Option<&str>, entry:Option<&str>, base:&str, profile:&str,
    same_config:bool) -> (ok:bool)
    ensures ok == (commit.is_some() && entry.is_some() &&
        commit.unwrap()@ == base@ && entry.unwrap()@ == profile@ && same_config),
{
    endpoint_matches(commit,entry,base,profile) && same_config
}

fn baseline_identity(config: bool, snapshot: bool, platform: bool,
    selected: bool, effective: bool) -> (valid: bool)
    ensures valid == (config && snapshot && platform && (selected ==> effective)),
{ config && snapshot && platform && (!selected || effective) }

/// An ineligible report permits fresh capture. Conflicting evidence from
/// an otherwise eligible report is a hard error, never a fallback.
fn reuse_baseline<F:FnOnce()->bool>(eligible:bool, identity:F) -> (out:Result<bool,String>)
    requires eligible ==> identity.requires(()),
    ensures if !eligible { out == Ok::<bool,String>(false) } else {
        (identity.ensures((),true) && out == Ok::<bool,String>(true)) ||
        (identity.ensures((),false) && out.is_err() &&
            (out->Err_0)@ == "E_INPUT_IDENTITY: retained baseline differs from the successful local report or current platform"@)
    },
{
    if !eligible { return Ok(false); }
    if !identity() {
        return Err("E_INPUT_IDENTITY: retained baseline differs from the successful local report or current platform".to_string());
    }
    Ok(true)
}

pub fn output_arguments(mut args:Vec<String>, output:&str, adopted:bool, consumer:&str)
    -> (out:Vec<String>)
    ensures ({
        let n = args@.len() as int;
        &&& out@.take(n) == args@
        &&& out.len() == n + if adopted { 4int } else { 2int }
        &&& out@[n]@ == "--output"@
        &&& out@[n+1]@ == output@
        &&& adopted ==> out@[n+2]@ == "--report-consumer"@ && out@[n+3]@ == consumer@
    }),
{
    let ghost prefix = args@;
    args.push("--output".to_string());
    args.push(output.to_string());
    if adopted {
        args.push("--report-consumer".to_string());
        args.push(consumer.to_string());
    }
    assert(args@.take(prefix.len() as int) =~= prefix);
    args
}

fn capture_exit<E,F: FnOnce() -> E>(failure: Option<E>, code: i32, nonzero: F)
    -> (out: Result<(),E>)
    requires nonzero.requires(()),
    ensures match failure {
        Some(e) => out == Err::<(),E>(e),
        None => if code == 0 { out.is_ok() } else { out.is_err() && nonzero.ensures((),out->Err_0) },
    },
{
    if let Some(error) = failure { return Err(error); }
    if code != 0 { return Err(nonzero()); }
    Ok(())
}

fn capture_reply<T>(adopted: bool, reply: T, result: T) -> (retained: T)
    ensures retained == if adopted { result } else { reply },
{ if adopted { result } else { reply } }

fn capture_matches<E,F: FnOnce() -> E>(equal: bool, error: F) -> (out: Result<(),E>)
    requires !equal ==> error.requires(()),
    ensures out.is_ok() == equal, out.is_err() ==> error.ensures((),out->Err_0),
{ if equal { Ok(()) } else { Err(error()) } }

/// DELTA captures always read their requested pair. Full captures may consult
/// history only if an old tool-relative package is no longer present.
fn reuse_candidate<T,E,F>(scoped: bool, changed: bool, read: F) -> (out: Result<Option<T>,E>)
    where F: FnOnce() -> Result<Option<T>,E>,
    requires read.requires(()),
    ensures if !scoped && changed { read.ensures((),out) } else { out == Ok::<Option<T>,E>(None) },
{
    if !scoped && changed { read() } else { Ok(None) }
}

fn verified_prior<T,E,F>(prior: Option<T>, verify: F) -> (out: Result<Option<T>,E>)
    where F: FnOnce(T) -> Result<bool,E>, T: Copy,
    requires forall|p:T| verify.requires((p,)),
    ensures match prior {
        None => out == Ok::<Option<T>,E>(None),
        Some(p) => (out.is_err() && verify.ensures((p,),Err(out->Err_0))) ||
            (out == Ok::<Option<T>,E>(Some(p)) && verify.ensures((p,),Ok(true))) ||
            (out == Ok::<Option<T>,E>(None) && verify.ensures((p,),Ok(false))),
    },
{
    if let Some(original) = prior {
        if verify(original)? { return Ok(Some(original)); }
    }
    Ok(None)
}

/// The ordered hashes (base, candidate) are the immutable pair key.
fn endpoint_keys<K,E,F>(read: F) -> (keys: Result<[K;2],E>)
    where F: Fn(bool) -> Result<K,E>,
    requires read.requires((false,)), read.requires((true,)),
    ensures match keys {
        Ok(pair) => read.ensures((true,),Ok(pair@[0])) && read.ensures((false,),Ok(pair@[1])),
        Err(e) => read.ensures((true,),Err(e)) ||
            ((exists|k:K| #[trigger] read.ensures((true,),Ok(k))) && read.ensures((false,),Err(e))),
    },
{
    let base = read(true)?;
    assert(read.ensures((true,),Ok(base)));
    let candidate = read(false)?;
    Ok([base,candidate])
}

fn dispose_capture<T,E,D,F>(result: Result<T,E>, finish: F) -> (out: (Result<T,E>,D))
    where F: FnOnce(bool) -> D,
    requires finish.requires((result.is_ok(),)),
    ensures out.0 == result && finish.ensures((result.is_ok(),),out.1),
{
    let disposal = finish(result.is_ok());
    (result,disposal)
}


fn initialize_workspace<E,W,S>(write: W, stable: S) -> (out: Result<(),E>)
    where W: FnOnce() -> Result<(),E>, S: FnOnce() -> Result<(),E>,
    requires write.requires(()), stable.requires(()),
    ensures (out.is_err() && write.ensures((),out)) ||
        ((exists|r:Result<(),E>| #[trigger] write.ensures((),r) && r.is_ok()) && stable.ensures((),out)),
{
    let written = write();
    assert(write.ensures((),written));
    if written.is_err() { return written; }
    stable()
}

pub fn finish_workspace<E,P,R>(success: bool, preserve: P, release: R) -> (out: Result<bool,E>)
    where P: FnOnce() -> Result<(),E>, R: FnOnce() -> Result<bool,E>,
    requires preserve.requires(()), release.requires(()),
    ensures if success { release.ensures((),out) } else { match out {
        Ok(removed) => !removed && exists|r:Result<(),E>| #[trigger] preserve.ensures((),r) && r.is_ok(),
        Err(e) => preserve.ensures((),Err(e)),
    }},
{
    if success { return release(); }
    let kept = preserve();
    assert(preserve.ensures((),kept));
    kept?;
    Ok(false)
}

fn owner_marker(regular: bool, length: u64, expected: u64) -> (valid: bool)
    ensures valid == (regular && length == expected),
{ regular && length == expected }

fn idle_owner<E,F>(owned: bool, keep: Option<u64>, check: F) -> (out: Result<bool,E>)
    where F: FnOnce(u64) -> Result<bool,E>,
    requires forall|seconds:u64| check.requires((seconds,)),
    ensures if owned && keep.is_some() { check.ensures((keep->Some_0,),out) }
        else { out == Ok::<bool,E>(owned) },
{
    match keep {
        Some(seconds) if owned => check(seconds),
        _ => Ok(owned),
    }
}

/// The second ownership and age check runs under the removal guard.
pub fn remove_workspace<G,E,V,S,L,B,D>(eligible: V, source: S, lock: L, recheck: B, delete: D)
    -> (out: Result<bool,E>)
    where V: FnOnce() -> Result<bool,E>, B: FnOnce() -> Result<bool,E>, S: FnOnce() -> Result<(),E>,
          L: FnOnce() -> Result<G,E>, D: FnOnce(G) -> Result<(),E>,
    requires eligible.requires(()), recheck.requires(()), source.requires(()),
        lock.requires(()), forall|g:G| delete.requires((g,)),
    ensures (out != Ok::<bool,E>(true) && eligible.ensures((),out)) ||
        (eligible.ensures((),Ok(true)) && (
            (out.is_err() && source.ensures((),Err(out->Err_0))) ||
            ((exists|r:Result<(),E>| #[trigger] source.ensures((),r) && r.is_ok()) && (
                (out.is_err() && lock.ensures((),Err(out->Err_0))) ||
                (exists|g:G| #[trigger] lock.ensures((),Ok(g)) && (
                    (out != Ok::<bool,E>(true) && recheck.ensures((),out)) ||
                    (recheck.ensures((),Ok(true)) && match out {
                        Ok(done) => done && exists|r:Result<(),E>| #[trigger] delete.ensures((g,),r) && r.is_ok(),
                        Err(e) => delete.ensures((g,),Err(e)),
                    })
                ))
            ))
        )),
{
    if !eligible()? { return Ok(false); }
    let safe = source();
    assert(source.ensures((),safe));
    safe?;
    let guard = lock()?;
    assert(lock.ensures((),Ok(guard)));
    if !recheck()? { return Ok(false); }
    let deleted = delete(guard);
    assert(delete.ensures((guard,),deleted));
    deleted?;
    Ok(true)
}

fn workspace_candidate(directory: bool, capture_name: bool) -> (inspect: bool)
    ensures inspect == (directory && capture_name),
{ directory && capture_name }

fn expired_workspace<E,F>(result: Result<bool,E>, disappeared: F) -> (out: Result<bool,E>)
    where F: FnOnce() -> bool,
    requires disappeared.requires(()),
    ensures match result {
        Ok(removed) => out == Ok::<bool,E>(removed),
        Err(e) => (disappeared.ensures((),true) && out == Ok::<bool,E>(false))
            || (disappeared.ensures((),false) && out == Err::<bool,E>(e)),
    },
{
    match result {
        Err(_) if disappeared() => Ok(false),
        other => other,
    }
}

/// Directory iteration errors stop the walk. A refusal for one directory
/// stays in visit order and does not prevent reclaiming its siblings.
fn record_expiry(count:usize, mut failures:Vec<String>, result:Result<bool,String>)
    -> (out:Result<(usize,Vec<String>),String>)
    ensures match result {
        Ok(false) => out == Ok::<(usize,Vec<String>),String>((count,failures)),
        Ok(true) => if count == usize::MAX {
            out.is_err() && (out->Err_0)@ == "workspace removal count overflow"@
        } else {
            out.is_ok() && out.unwrap().0 == count + 1 && out.unwrap().1 == failures
        },
        Err(e) => out.is_ok() && out.unwrap().0 == count && out.unwrap().1@ == failures@.push(e),
    },
{
    match result {
        Ok(false) => Ok((count,failures)),
        Ok(true) if count == usize::MAX => Err("workspace removal count overflow".to_string()),
        Ok(true) => Ok((count+1,failures)),
        Err(e) => {
            failures.push(e);
            Ok((count,failures))
        }
    }
}

fn expiry_summary<F>(count:usize, failures:Vec<String>, render:F) -> (out:Result<usize,String>)
    where F:FnOnce(usize,Vec<String>)->String,
    requires render.requires((count,failures)),
    ensures if failures.len()==0 { out==Ok::<usize,String>(count) }
        else { out.is_err() && render.ensures((count,failures),out->Err_0) },
{
    if failures.is_empty() { Ok(count) } else { Err(render(count,failures)) }
}

/// Remove both credential lists only after both sets of inherited names.
fn environment_steps<T:Copy>(base:T, candidate:T) -> (steps:[(T,bool);4])
    ensures steps@ == seq![(base,true),(candidate,true),(base,false),(candidate,false)],
{
    [(base,true),(candidate,true),(base,false),(candidate,false)]
}

fn apply_name<'a,S,I,R>(state:S, inherit:bool, name:Option<&'a str>, read:I, remove:R)
    -> (out:Result<S,String>)
    where I:FnOnce(S,&'a str)->S, R:FnOnce(S,&'a str)->S,
    requires forall|k:&'a str| read.requires((state,k)) && remove.requires((state,k)),
    ensures match name {
        None => out.is_err() && (out->Err_0)@ == if inherit { "invalid input environment name"@ }
            else { "invalid input credential name"@ },
        Some(k) => out.is_ok() && if inherit { read.ensures((state,k),out.unwrap()) }
            else { remove.ensures((state,k),out.unwrap()) },
    },
{
    match name {
        None if inherit => Err("invalid input environment name".to_string()),
        None => Err("invalid input credential name".to_string()),
        Some(k) if inherit => Ok(read(state,k)),
        Some(k) => Ok(remove(state,k)),
    }
}

/// A named unit and collection share the same fixed DELTA projection.
pub fn input_capture_scope<'a>(scoped: bool, unit: Option<&'a str>) -> (args: Option<(&'a str,&'a str)>)
    ensures args == if !scoped { None } else { match unit {
        Some(name) => Some(("--unit", name)), None => Some(("--scope", "collection")),
    } },
{
    if !scoped { None } else { match unit {
        Some(name) => Some(("--unit", name)), None => Some(("--scope", "collection")),
    } }
}

/// The manifest stays in the report. Both captures receive the collection flag.
pub(crate) fn capture_selector(scope:Option<&Scope>) -> (out:Option<(&str,&str)>)
    ensures match scope {
        None => out.is_none(),
        Some(Scope::Unit { unit }) => out matches Some((flag,value))
            && flag@ == "--unit"@ && value@ == unit@,
        Some(Scope::Collect { .. }) => out == Some(("--scope", "collection")),
    },
{
    let name = match scope {
        Some(Scope::Unit { unit }) => Some(unit.as_str()),
        _ => None,
    };
    input_capture_scope(scope.is_some(), name)
}

/// The checkout under observation need not be the producer of current Git facts.
pub fn capture_arguments<'a>(
    historical: bool, root: &'a str, profile: &'a str, base: &'a str, candidate: &'a str,
    selector: Option<(&'a str, &'a str)>,
) -> (args: Vec<&'a str>)
    ensures args@ == seq![
        if selector is Some { "capture-delta" } else { "capture" },
        "--host-root", ".", "--config", profile, "--commit",
        if historical { base } else { candidate },
    ] + (if historical || selector is Some {
        seq!["--base", base, "--candidate", candidate]
    } else { seq![] }) + (if historical { seq!["--candidate-root", root] } else { seq![] })
      + (match selector { Some((flag, value)) => seq![flag, value], None => seq![] }),
{
    let mut args = Vec::new();
    args.push(if selector.is_some() { "capture-delta" } else { "capture" });
    args.push("--host-root");
    args.push(".");
    args.push("--config");
    args.push(profile);
    args.push("--commit");
    args.push(if historical { base } else { candidate });
    if historical || selector.is_some() {
        args.push("--base");
        args.push(base);
        args.push("--candidate");
        args.push(candidate);
    }
    if historical {
        args.push("--candidate-root");
        args.push(root);
    }
    if let Some((flag, value)) = selector {
        args.push(flag);
        args.push(value);
    }
    args
}

pub fn endpoint_matches(commit: Option<&str>, profile: Option<&str>, oid: &str, entry: &str) -> (accepted: bool)
    ensures accepted == (commit is Some && profile is Some && commit->Some_0@ == oid@ && profile->Some_0@ == entry@),
{
    match (commit, profile) {
        (Some(c), Some(p)) => c == oid && p == entry,
        _ => false,
    }
}
/// A complete local report binds its successful verdict to the prior acquisition.
pub fn full_local_baseline(context_matches: bool, commit_matches: bool, status: Option<&str>,
    configured_judges: bool, local: bool, full_scope: bool) -> (accepted: bool)
    ensures accepted == (context_matches && commit_matches && configured_judges && local && full_scope
        && status is Some && (status->Some_0@ == "pass"@ || status->Some_0@ == "warn"@)),
{
    context_matches && commit_matches && configured_judges && local && full_scope &&
        match status { Some(s) => s == "pass" || s == "warn", None => false }
}


}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::WORKSPACES;
#[cfg(not(verus_keep_ghost))]
pub use native::capture;
#[cfg(not(verus_keep_ghost))]
pub use native::{InputWorkspace, expire_input_workspaces};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::automatic::directory_id;
    use crate::document::{decode, digest, file_identity, no_symlink_parents, sha256};
    use crate::ownership::DirectoryLease;
    use crate::prepared::Scope;
    use crate::process::{CommandSpec, resolve_program, run_bulk};
    use crate::retention::{self, Guard, Inventory};
    use crate::start::Runner;
    use serde_json::{Value, json};
    use std::{
        collections::BTreeMap,
        fs, io,
        path::{Path, PathBuf},
        time::SystemTime,
    };

    const BASE_SNAPSHOT: &str = ".chrono-harness/state/local-base.json";
    pub(crate) const WORKSPACES: &str = ".chrono-harness/state/input-workspaces";

    pub struct InputWorkspace<'a> {
        root: &'a Path,
        path: PathBuf,
        lease: DirectoryLease,
    }

    // verus-boundary 4866502ea5c1f908b63bd865a6b16ce72d58cb9f41198648b4801863c6be388d Bind directory identities, UTF-8 leaf and canonical JSON digest to workspace_binding.
    fn owner(root: &Path, path: &Path) -> Result<String, String> {
        super::workspace_binding(
            directory_id(root),
            path.file_name().and_then(|name| name.to_str()),
            || directory_id(path),
            |schema, root, name, workspace| digest(&json!([schema, root, name, workspace])),
        )
    }

    impl<'a> InputWorkspace<'a> {
        // verus-boundary aeea2a501771c6bb6de286a91af68dd7de2e59e9ac0a4c49eb976a950cde4c87 Use initialize_workspace to write the exclusive marker and check the shared lease before keeping the native temporary directory.
        pub fn allocate(root: &'a Path) -> Result<Self, String> {
            let parent = no_symlink_parents(root, WORKSPACES)?;
            fs::create_dir_all(&parent).map_err(|e| e.to_string())?;
            let stage = tempfile::Builder::new()
                .prefix("capture-")
                .tempdir_in(parent)
                .map_err(|e| e.to_string())?;
            let lease = DirectoryLease::shared(stage.path())?;
            let binding = owner(root, stage.path())?;
            use std::io::Write;
            super::initialize_workspace(
                || {
                    fs::File::create_new(stage.path().join("owner"))
                        .and_then(|mut file| file.write_all(binding.as_bytes()))
                        .map_err(|e| e.to_string())
                },
                || lease.stable(),
            )?;
            Ok(Self {
                root,
                path: stage.keep(),
                lease,
            })
        }

        // verus-boundary 70823234fe6d7dc28eb61bcb014b16b9129ad9741ff504080a08f0496630bdfb Borrow the native path held by this workspace.
        pub fn path(&self) -> &Path {
            &self.path
        }

        // verus-boundary a5f59964dcc772da05ebb76d2c78ce412c181f7cd98bc22c21cfce977de4063a Use finish_workspace after the native lease check to touch failed captures or release the shared lease before reclaim.
        pub fn finish(self, success: bool) -> Result<bool, String> {
            self.lease.stable()?;
            super::finish_workspace(
                success,
                || {
                    fs::File::open(&self.path)
                        .and_then(|file| file.set_modified(SystemTime::now()))
                        .map_err(|e| e.to_string())
                },
                || {
                    // A child can outlive its launcher and retain the shared directory capability.
                    drop(self.lease);
                    reclaim(self.root, &self.path, None, |_| Ok(()))
                },
            )
        }
    }

    // verus-boundary 56de631b6266e47368b736d08f53118018f2321c0dca75e30d9773f1fef88c58 Apply owner_marker and idle_owner to native lease, marker and age facts, then remove_workspace to bracket source validation and guarded removal with both eligibility checks.
    fn reclaim(
        root: &Path,
        path: &Path,
        keep: Option<u64>,
        mut source_safe: impl FnMut(&str) -> Result<(), String>,
    ) -> Result<bool, String> {
        let relative = path
            .strip_prefix(root)
            .ok()
            .and_then(|p| p.to_str())
            .ok_or("workspace outside checkout")?;
        no_symlink_parents(root, relative)?;
        let Some(lease) = DirectoryLease::acquire(path, true, None)? else {
            return Ok(false);
        };
        let binding = owner(root, path)?;
        let marker = path.join("owner");
        let eligible = || -> Result<bool, String> {
            lease.stable()?;
            no_symlink_parents(root, relative)?;
            match fs::symlink_metadata(&marker) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
                Err(e) => return Err(e.to_string()),
                Ok(m) if !super::owner_marker(m.is_file(), m.len(), binding.len() as u64) => {
                    return Ok(false);
                }
                Ok(_) => (),
            }
            let owned = owner(root, path)? == binding
                && fs::read(&marker).map_err(|e| e.to_string())? == binding.as_bytes();
            super::idle_owner(owned, keep, |seconds| {
                use crate::automatic::producer::rolling::{idle_seconds, temporary_idle};
                let age = idle_seconds(path).map_err(|e| e.to_string())?;
                lease.stable()?;
                Ok(temporary_idle(age, seconds))
            })
        };
        super::remove_workspace(
            eligible,
            || source_safe(relative),
            || {
                let guard = crate::removal::Guard::one(root, relative)?;
                if let Some(guard) = &guard {
                    guard.stable()?;
                }
                Ok(guard)
            },
            eligible,
            |_guard| fs::remove_dir_all(path).map_err(|e| e.to_string()),
        )
    }

    // verus-boundary ede18d7f3f5c14974239a2009c556cbcc258cc0ca0a4781c676f28bdf86ba1ac Pass native directory observations to walk_directory and workspace_candidate. Use expired_workspace on each reclaim, record_expiry for the tally and expiry_summary for the final result.
    pub fn expire_input_workspaces(
        root: &Path,
        keep: u64,
        mut source_safe: impl FnMut(&str) -> Result<(), String>,
    ) -> Result<usize, String> {
        let directory = no_symlink_parents(root, WORKSPACES)?;
        let entries = match fs::read_dir(directory) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(0),
            Err(e) => return Err(e.to_string()),
            Ok(entries) => entries,
        };
        use crate::automatic::retirement::{Entries, walk_directory};
        let (count, failures, _) = walk_directory(
            Entries(entries),
            (0, Vec::new(), &mut source_safe),
            |(count, failures, safe), entry| {
                let entry = entry.map_err(|e| e.to_string())?;
                if !super::workspace_candidate(
                    entry.file_type().map_err(|e| e.to_string())?.is_dir(),
                    entry
                        .file_name()
                        .to_str()
                        .is_some_and(|name| name.starts_with("capture-")),
                ) {
                    return Ok((count, failures, safe));
                }
                let path = entry.path();
                // Another capture may already have removed its own directory.
                let reclaimed = reclaim(root, &path, Some(keep), &mut *safe);
                let result = super::expired_workspace(reclaimed, || {
                    matches!(fs::symlink_metadata(&path), Err(e) if e.kind() == io::ErrorKind::NotFound)
                })
                .map_err(|error| format!("{}: {error}", path.display()));
                let (count, failures) = super::record_expiry(count, failures, result)?;
                Ok((count, failures, safe))
            },
        )?;
        super::expiry_summary(count, failures, |count, failures| {
            format!("removed {count}, preserved: {}", failures.join("; "))
        })
    }

    struct RetainedEndpoint {
        snapshot: Value,
        side: &'static str,
        context_digest: String,
        _pair_guard: Option<Guard>,
    }

    // verus-boundary 0d287fc6586aa06099385168675eb373c28e645a6305906e2f11f18eb34dc366 Read the guarded pair and supply commit, path and config digest facts to prior_matches and prior_side in candidate-first order.
    fn prior_endpoint(
        root: &Path,
        context_path: &str,
        base: &str,
        profile: &str,
        config: &Value,
    ) -> Result<Option<RetainedEndpoint>, String> {
        let context = no_symlink_parents(root, context_path)?;
        let bytes = match fs::read(context) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.to_string()),
        };
        let context: Value = decode(&bytes)?;
        let Some(pair_path) = context["retained_inputs"].as_str() else {
            return Ok(None);
        };
        crate::prepared::artifact_path(pair_path)?;
        let guard = retention::read_guard(root, pair_path)?;
        let pair: Value =
            decode(&fs::read(no_symlink_parents(root, pair_path)?).map_err(|e| e.to_string())?)?;
        let configured = digest(config)?;
        let matches = |side: &str| {
            let end = &pair[side];
            super::prior_matches(
                end["commit"].as_str(),
                end["config_path"].as_str(),
                base,
                profile,
                end["config_digest"] == configured,
            )
        };
        let Some(side) = super::prior_side(matches("candidate"), || matches("base")) else {
            return Ok(None);
        };
        Ok(Some(RetainedEndpoint {
            snapshot: pair[side].clone(),
            side,
            context_digest: digest(&context)?,
            _pair_guard: guard,
        }))
    }

    // Runner publishes the latest complete local report at this path. Its request
    // contains the exact pair read by the judges and the preparation's scope.
    // verus-boundary 7ff1817b4c706889648b38532df0ff791b5547f0213f767aab07a34172590b7c Feed decoded report eligibility to full_local_baseline and distinguish reuse, fallback and conflicting evidence via reuse_baseline and baseline_identity.
    fn full_baseline(
        root: &Path,
        retained: &RetainedEndpoint,
        captured: &Value,
        selected_config: &str,
    ) -> Result<bool, String> {
        let path = ".chrono-harness/state/report.json";
        let bytes = match fs::read(no_symlink_parents(root, path)?) {
            Ok(bytes) => bytes,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
            Err(error) => return Err(error.to_string()),
        };
        let report: Value = decode(&bytes)?;
        let prior = &retained.snapshot;
        let preparation = &report["preparation"]["result"];
        let eligible = super::full_local_baseline(
            report["context_digest"] == retained.context_digest,
            report[retained.side] == prior["commit"],
            report["status"].as_str(),
            report["scope"] == "configured-judges",
            preparation["source"] == "local",
            preparation.get("scope") == Some(&Value::Null),
        );
        super::reuse_baseline(eligible, || {
            super::baseline_identity(
                report["request"]["config_path"] == prior["config_path"],
                report["request"]["observations"]["retained"][retained.side] == *prior,
                prior["selection"]["platform"] == captured["selection"]["platform"],
                prior.get("selection").is_some(),
                prior["effective_config_path"] == selected_config,
            )
        })
    }

    struct Inputs {
        command: CommandSpec,
        digest: String,
    }

    impl Inputs {
        // verus-boundary 4849eff8ff3a4e5ecfa05991747116d806813d2a8dfeb392abbd252bbaaec364 Bind the original command and input to run_bulk, record the process, then verify its reply after capture_exit and compare capture_reply with the published original using capture_matches.
        fn produce(
            &self,
            cwd: &Path,
            args: &[&str],
            output: &str,
            consumer: &str,
            report: &mut Value,
        ) -> Result<Option<Guard>, String> {
            let mut cmd = self.command.clone();
            let adopted = Inventory::adopted(cwd)?
                .map(|owner| owner.accepts("full-original", output))
                .transpose()?
                .unwrap_or(false);
            cmd.args = super::output_arguments(
                args.iter().map(|arg| (*arg).to_owned()).collect(),
                output,
                adopted,
                consumer,
            );
            let _scope = retention::forward_scope()?;
            let (result, exchange) =
                run_bulk(cwd, cmd, &[], &self.digest, chrono_bulk::MAX_BYTES as usize)?;
            report["input_processes"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "cwd":cwd, "argv":result.argv, "executable_sha256":result.sha256,
                    "exit_code":result.exit_code, "signal":result.exit_signal,
                    "failure":result.failure, "stderr":result.stderr,
                    "stdout_sha256":result.stdout_sha256
                }));
            super::capture_exit(result.failure, result.exit_code, || {
                format!(
                    "{} exited {}: {}",
                    args[0],
                    result.exit_code,
                    result.stderr.trim_end()
                )
            })?;
            let guard = if adopted {
                retention::consumer_read_guard(cwd, output, consumer)?
            } else {
                None
            };
            let reply: Value = decode(&exchange.finish(result.stdout_bytes)?)?;
            let retained = super::capture_reply(adopted, &reply, &reply["result"]);
            let original: Value =
                decode(&fs::read(no_symlink_parents(cwd, output)?).map_err(|e| e.to_string())?)?;
            super::capture_matches(*retained == original, || {
                format!("{} reply differs from {output}", args[0])
            })?;
            Ok(guard)
        }
    }

    // verus-boundary e5de314b06e0e59f917f7d22f1221f87c9d04fa22babb7e3091dbec4fc51564e Replay environment_steps and apply_name over native JSON, environment and map operations. Bind capture_selector, capture_arguments, registered_address, reuse_candidate and verified_prior to both endpoints. Use endpoint_keys before pair publication and dispose_capture for independent cleanup.
    pub fn capture(
        r: &mut Runner,
        root: &Path,
        profile: &str,
        context_path: &str,
        base: &str,
        candidate: &str,
        config: &Value,
        scope: Option<&Scope>,
        program: &str,
        token: &str,
        report: &mut Value,
    ) -> Result<(String, Option<Guard>), String> {
        let base_config =
            crate::host_config::read_policy(profile, true, |path| r.blob(root, base, path))?;
        let baseline = &base_config.values[&base_config.selected];
        use crate::verified_lifecycle::replay_entries;
        let steps = super::environment_steps(baseline, config);
        let mut env = replay_entries(BTreeMap::new(), steps.len(), |env, i| {
            let (cfg, inherit) = steps[i];
            let keys = if inherit {
                cfg["environment"]["inherit"]
                    .as_array()
                    .ok_or("missing input environment")?
                    .as_slice()
            } else {
                cfg["environment"]["credential_environment"]
                    .as_array()
                    .map_or(&[][..], Vec::as_slice)
            };
            replay_entries(env, keys.len(), |env, j| {
                super::apply_name(
                    env,
                    inherit,
                    keys[j].as_str(),
                    |mut env, key| {
                        if let Ok(value) = std::env::var(key) {
                            env.insert(key.to_owned(), value);
                        }
                        env
                    },
                    |mut env, key| {
                        env.remove(key);
                        env
                    },
                )
            })
        })?;
        let path = resolve_program(root, program, r.environment.get("PATH").map(String::as_str))?;
        if let Some(path) = r.environment.get("PATH") {
            env.entry("PATH".into()).or_insert_with(|| path.clone());
        }
        let inputs = Inputs {
            digest: file_identity(&path)?.0,
            command: CommandSpec {
                program: path
                    .to_str()
                    .ok_or("input executable must be UTF-8")?
                    .into(),
                args: vec![],
                env,
                timeout_seconds: r.config.timeout_seconds,
                output_limit_bytes: r.config.output_limit_bytes,
            },
        };
        let stage = InputWorkspace::allocate(root)?;
        let relative = stage
            .path()
            .strip_prefix(root)
            .unwrap()
            .to_str()
            .ok_or("non-UTF-8 input workspace")?;
        let snapshot = format!("{relative}/candidate.json");
        let checkout = stage.path().join("base");
        let checkout_arg = checkout.to_str().ok_or("non-UTF-8 input checkout")?;
        report["input_workspace"] = json!(relative);
        report["input_processes"] = json!([]);
        // An independent shared clone has no persistent worktree registration in the host.
        // It checks out data only. Every command executed during capture comes from the candidate installation.
        let root_arg = root.to_str().ok_or("non-UTF-8 input root")?;
        let result = (|| {
            let selector = super::capture_selector(scope);
            let args = |historical| {
                super::capture_arguments(historical, root_arg, profile, base, candidate, selector)
            };
            let _candidate_guard = inputs.produce(root, &args(false), &snapshot, token, report)?;
            let candidate_snapshot: Value = decode(
                &fs::read(no_symlink_parents(root, &snapshot)?).map_err(|e| e.to_string())?,
            )?;
            let old_inputs = baseline["environment"]["inputs"].as_array();
            let new_inputs = config["environment"]["inputs"].as_array();
            let package_changed = old_inputs.zip(new_inputs).is_some_and(|(old, new)| {
                crate::automatic::retirement::registered_address(old.len(), |index| {
                    let input = &old[index];
                    input.get("relative_to_tool").is_some() && !new.contains(input)
                })
            });
            let retained = super::reuse_candidate(scope.is_some(), package_changed, || {
                prior_endpoint(root, context_path, base, profile, baseline)
            })?;
            let reusable = super::verified_prior(retained.as_ref(), |original| {
                full_baseline(root, original, &candidate_snapshot, &base_config.selected)
            })?;
            let base_file;
            let base_root;
            let _base_guard;
            if let Some(original) = reusable {
                base_file = format!("{relative}/baseline.json");
                base_root = root;
                fs::write(
                    no_symlink_parents(root, &base_file)?,
                    serde_json::to_vec(&original.snapshot).map_err(|e| e.to_string())?,
                )
                .map_err(|e| e.to_string())?;
                _base_guard = None;
                report["retained_base_context_digest"] = json!(original.context_digest);
            } else {
                r.git(
                    root,
                    &[
                        "-c",
                        "core.hooksPath=/dev/null",
                        "clone",
                        "--shared",
                        "--no-checkout",
                        "--template=",
                        "--",
                        root_arg,
                        checkout_arg,
                    ],
                )?;
                r.git(
                    &checkout,
                    &[
                        "-c",
                        "core.hooksPath=/dev/null",
                        "checkout",
                        "--detach",
                        base,
                    ],
                )?;
                // Fresh historical capture reads the detached tree, without installed tool links.
                base_file = BASE_SNAPSHOT.to_owned();
                base_root = checkout.as_path();
                _base_guard = inputs.produce(base_root, &args(true), &base_file, token, report)?;
            }
            let keys = super::endpoint_keys(|historical| {
                let (cwd, file, oid) = if historical {
                    (base_root, base_file.as_str(), base)
                } else {
                    (root, snapshot.as_str(), candidate)
                };
                let raw = fs::read(no_symlink_parents(cwd, file)?).map_err(|e| e.to_string())?;
                let original: Value = decode(&raw)?;
                if !super::endpoint_matches(
                    original["commit"].as_str(),
                    original["config_path"].as_str(),
                    oid,
                    profile,
                ) {
                    return Err(format!("wrong endpoint or profile in {file}"));
                }
                Ok(sha256(&raw))
            })?;
            let pair = format!(
                ".chrono-harness/state/inputs/local/{}.json",
                sha256(keys.concat().as_bytes())
            );
            let parent = no_symlink_parents(root, &pair)?
                .parent()
                .unwrap()
                .to_owned();
            fs::create_dir_all(&parent).map_err(|e| e.to_string())?;
            // Equal snapshots select one immutable pair even when two local checks finish together.
            let _publication = crate::ownership::DirectoryLease::blocking(&parent, true)?;
            let guard = inputs.produce(
                root,
                &[
                    "pair",
                    "--host-root",
                    ".",
                    "--base-root",
                    base_root.to_str().ok_or("non-UTF-8 baseline root")?,
                    "--base-snapshot",
                    &base_file,
                    "--candidate-snapshot",
                    &snapshot,
                ],
                &pair,
                token,
                report,
            )?;
            Ok((pair, guard))
        })();
        let (result, disposal) = super::dispose_capture(result, |success| stage.finish(success));
        report["input_workspace_disposal"] = match disposal {
            Ok(removed) => json!({"removed":removed}),
            Err(error) => json!({"error":error}),
        };
        result
    }
}
