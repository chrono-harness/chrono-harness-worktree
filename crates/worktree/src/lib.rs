//! Produce real Git worktrees and observations; governance remains with the judges.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {

fn sync_default_branch_by_default() -> (enabled:bool)
    ensures enabled == true,
{ true }

fn start_mode(command: Option<&str>, count: usize) -> (mode: Option<bool>)
    ensures mode == match command {
        Some(c) => if c@ == "start"@ && (count == 11 || count == 13) { Some(false) }
            else if c@ == "reconstruct"@ && (count == 13 || count == 15) { Some(true) } else { None },
        None => None,
    },
{
    match command {
        Some(c) if c == "start" && (count == 11 || count == 13) => Some(false),
        Some(c) if c == "reconstruct" && (count == 13 || count == 15) => Some(true),
        _ => None,
    }
}

fn start_option(plan: bool, key: &str, value: &str, duplicate: bool) -> (valid: bool)
    ensures valid == (!duplicate && value@ != ""@ && (key@ == "--host-root"@
        || key@ == "--config"@ || key@ == "--kind"@ || key@ == "--name"@
        || key@ == "--path"@ || key@ == "--base"@ || (plan && key@ == "--plan"@))),
{
    !duplicate && value != "" && (key == "--host-root" || key == "--config" ||
        key == "--kind" || key == "--name" || key == "--path" || key == "--base"
        || (plan && key == "--plan"))
}

fn start_arguments(reconstruction: bool, count: usize, base: bool, feature: bool) -> (valid: bool)
    ensures valid == ((!base || feature) &&
        count == (if reconstruction { 13int } else { 11int }) + (if base { 2int } else { 0int })),
{
    (!base || feature) && count == (if reconstruction { 13usize } else { 11usize })
        + (if base { 2usize } else { 0usize })
}

fn valid_branch(kind: &str, name: &str) -> (ok: bool)
    ensures ok == ((kind@ == "feature"@ || kind@ == "integration"@) && name@ != ""@),
{ (kind == "feature" || kind == "integration") && name != "" }

fn read_configuration<'a,P,T,H,S,R,D>(path:&'a str, relative:Result<(),String>,
    under:H, resolve:S, read:R, decode:D) -> (out:Result<T,String>)
    where H:FnOnce(&'a str,&'static str)->bool, S:FnOnce(&'a str)->Result<P,String>,
        R:FnOnce(P)->Result<Vec<u8>,String>, D:FnOnce(Vec<u8>)->Result<T,String>,
    requires under.requires((path,".chrono-harness/")), resolve.requires((path,)),
        forall|p:P| read.requires((p,)), forall|bytes:Vec<u8>| decode.requires((bytes,)),
    ensures match relative {
        Err(e) => out == Err(e),
        Ok(()) => (under.ensures((path,".chrono-harness/"),false) && out.is_err() &&
                (out->Err_0)@ == "worktree configuration must be under .chrono-harness"@) ||
            (under.ensures((path,".chrono-harness/"),true) &&
                ((out.is_err() && resolve.ensures((path,),Err(out->Err_0))) ||
                (exists|p:P| #[trigger] resolve.ensures((path,),Ok(p)) &&
                    ((out.is_err() && read.ensures((p,),Err(out->Err_0))) ||
                    (exists|bytes:Vec<u8>| #[trigger] read.ensures((p,),Ok(bytes)) &&
                        decode.ensures((bytes,),out)))))),
    },
{
    relative?;
    if !under(path,".chrono-harness/") {
        return Err("worktree configuration must be under .chrono-harness".to_string());
    }
    let file = resolve(path)?;
    assert(resolve.ensures((path,),Ok(file)));
    let bytes = read(file)?;
    assert(read.ensures((file,),Ok(bytes)));
    decode(bytes)
}

fn configured_inputs(schema: &str, present: bool, decoded: bool) -> (allowed: bool)
    ensures if schema@ == "chrono-worktree-config/v1"@ { allowed == !present }
        else { allowed == (schema@ != "chrono-worktree-config/v2"@ || decoded) },
{
    if schema == "chrono-worktree-config/v1" { !present }
    else { schema != "chrono-worktree-config/v2" || decoded }
}

fn policy_fields(schema: &str, remote: &str, option: bool, control: bool,
    host: bool, state: bool, directory: bool) -> (ok: bool)
    ensures ok == ((schema@ == "chrono-worktree-config/v1"@ || schema@ == "chrono-worktree-config/v2"@
        || schema@ == "chrono-worktree-config/v3"@) && remote@ != ""@ && !option && !control
        && host && state && directory),
{
    (schema == "chrono-worktree-config/v1" || schema == "chrono-worktree-config/v2"
        || schema == "chrono-worktree-config/v3") && remote != "" && !option && !control
        && host && state && directory
}

fn cleanup_input(registered: bool, transient: bool) -> (ok: bool)
    ensures ok == (registered && !transient),
{ registered && !transient }

fn immutable_limit(limit: usize) -> (ok: bool)
    ensures ok == (1 <= limit <= 67108864),
{ limit > 0 && limit <= 64 * 1024 * 1024 }

fn immutable_entry(path:Result<(),String>,limit:usize) -> (out:Result<(),String>)
    ensures match path {
        Err(e)=>out==Err(e),
        Ok(())=>if 1<=limit<=67108864 {out.is_ok()} else {
            out.is_err() && out->Err_0@=="invalid declared immutable input limit"@
        },
    },
{
    path?;
    if immutable_limit(limit) {Ok(())}
    else {Err("invalid declared immutable input limit".to_string())}
}

fn installed_path<T,F: FnOnce() -> Option<T>>(name: T, on_path: bool, adjacent: F) -> (out: T)
    requires !on_path ==> adjacent.requires(()),
    ensures if on_path { out == name } else {
        adjacent.ensures((),Some(out)) || (adjacent.ensures((),None) && out == name)
    },
{
    if !on_path {
        if let Some(local) = adjacent() { return local; }
    }
    name
}

pub open spec fn compact_args(args:Seq<String>) -> bool {
    ((args.len() == 5 || args.len() == 6) &&
        args[0]@ == "checkpoint"@ && args[1]@ == "--host-root"@
        && args[3]@ == "--message-file"@ && (args.len() == 5 || args[5]@ == "--wait-for-maintenance"@)
        || args.len() == 7 && args[1]@ == "--host-root"@ && args[3]@ == "--branch"@
        && ((args[0]@ == "publish"@ && args[5]@ == "--commit"@) ||
            (args[0]@ == "finalize"@ && args[5]@ == "--writers-joined"@)))
}

fn compact_publication(args: &[String]) -> (compact: bool)
    ensures compact == compact_args(args@),
{
    if args.len() < 5 || args[1].as_str() != "--host-root" { return false; }
    let op = args[0].as_str();
    if op == "checkpoint" {
        proof {
            reveal_strlit("checkpoint"); reveal_strlit("publish"); reveal_strlit("finalize");
            assert("checkpoint"@.len() != "publish"@.len() && "checkpoint"@.len() != "finalize"@.len());
        }
        return args[3].as_str() == "--message-file" && (args.len() == 5 ||
            (args.len() == 6 && args[5].as_str() == "--wait-for-maintenance"));
    }
    args.len() == 7 && args[3].as_str() == "--branch" &&
        ((op == "publish" && args[5].as_str() == "--commit") ||
         (op == "finalize" && args[5].as_str() == "--writers-joined"))
}
enum Route { Cleanup, Publication, Sync, Allocation, Detached, Service, Automatic, Maintenance, Creation }

fn report_route(cmd: &str) -> (route: Route)
    ensures route ==
    if cmd@ == "remove-named"@ ||
        cmd@ == "remove-exact"@ ||
        cmd@ == "preview-expired"@ ||
        cmd@ == "sweep-expired"@ ||
        cmd@ == "host-maintenance"@ { Route::Cleanup } else
    if cmd@ == "checkpoint"@ ||
        cmd@ == "publish"@ ||
        cmd@ == "finalize"@ ||
        cmd@ == "mark-stale"@ { Route::Publication } else
    if cmd@ == "sync-default"@ { Route::Sync } else
    if cmd@ == "allocate"@ { Route::Allocation } else
    if cmd@ == "checkout-detached"@ { Route::Detached } else
    if cmd@ == "maintenance-service"@ { Route::Service } else
    if cmd@ == "finish"@ ||
        cmd@ == "maintain"@ ||
        cmd@ == "status"@ ||
        cmd@ == "import"@ ||
        cmd@ == "migrate"@ ||
        cmd@ == "use"@ ||
        cmd@ == "check"@ ||
        cmd@ == "bootstrap"@ ||
        cmd@ == "deploy-owner"@ { Route::Automatic } else
    if cmd@ == "inspect-rebind"@ ||
        cmd@ == "rebind"@ ||
        cmd@ == "resume-rebind"@ ||
        cmd@ == "resume-start"@ ||
        cmd@ == "recover"@ ||
        cmd@ == "recover-interrupted"@ ||
        cmd@ == "cleanup"@ ||
        cmd@ == "reconcile-cleanup"@ ||
        cmd@ == "cleanup-fetch"@ ||
        cmd@ == "cleanup-fetch-interrupted"@ ||
        cmd@ == "cleanup-remote"@ ||
        cmd@ == "retire-evidence"@ { Route::Maintenance } else { Route::Creation },
{
    if cmd == "remove-named" ||
        cmd == "remove-exact" ||
        cmd == "preview-expired" ||
        cmd == "sweep-expired" ||
        cmd == "host-maintenance" { Route::Cleanup } else
    if cmd == "checkpoint" ||
        cmd == "publish" ||
        cmd == "finalize" ||
        cmd == "mark-stale" { Route::Publication } else
    if cmd == "sync-default" { Route::Sync } else
    if cmd == "allocate" { Route::Allocation } else
    if cmd == "checkout-detached" { Route::Detached } else
    if cmd == "maintenance-service" { Route::Service } else
    if cmd == "finish" ||
        cmd == "maintain" ||
        cmd == "status" ||
        cmd == "import" ||
        cmd == "migrate" ||
        cmd == "use" ||
        cmd == "check" ||
        cmd == "bootstrap" ||
        cmd == "deploy-owner" { Route::Automatic } else
    if cmd == "inspect-rebind" ||
        cmd == "rebind" ||
        cmd == "resume-rebind" ||
        cmd == "resume-start" ||
        cmd == "recover" ||
        cmd == "recover-interrupted" ||
        cmd == "cleanup" ||
        cmd == "reconcile-cleanup" ||
        cmd == "cleanup-fetch" ||
        cmd == "cleanup-fetch-interrupted" ||
        cmd == "cleanup-remote" ||
        cmd == "retire-evidence" { Route::Maintenance } else { Route::Creation }
}

/// The event worker locks only after observing a pending datagram.
/// Manifest options are resolved separately by the manifest parser.
pub open spec fn needs_cleanup(command:Seq<char>,force:bool) -> bool {
    (command == "maintain"@ || command == "host-maintenance"@
        || command == "remove-named"@ || command == "remove-exact"@
        || command == "sweep-expired"@ || (command == "clean-lanes"@ && force)
        || command == "cleanup"@ || command == "cleanup-fetch"@
        || command == "cleanup-fetch-interrupted"@ || command == "cleanup-remote"@
        || command == "retire-evidence"@)
}

pub fn direct_cleanup(command: &str, force: bool) -> (needed: bool)
    ensures needed == needs_cleanup(command@,force),
{
    command == "maintain" || command == "host-maintenance"
        || command == "remove-named" || command == "remove-exact"
        || command == "sweep-expired" || (command == "clean-lanes" && force)
        || command == "cleanup" || command == "cleanup-fetch"
        || command == "cleanup-fetch-interrupted" || command == "cleanup-remote"
        || command == "retire-evidence"
}

#[doc(hidden)]
pub fn machine_lease<T,E,F:FnOnce()->Result<T,E>>(args:&[String], acquire:F)
    -> (out:Result<Option<T>,E>)
    requires acquire.requires(()),
    ensures if args.len()>0 && needs_cleanup(args@[0]@,args@[args.len()-1]@=="--force"@) {
        match out {
            Ok(Some(t)) => acquire.ensures((),Ok(t)),
            Ok(None) => false,
            Err(e) => acquire.ensures((),Err(e)),
        }
    } else { out == Ok::<Option<T>,E>(None) },
{
    if args.len()>0 && direct_cleanup(args[0].as_str(),args[args.len()-1].as_str()=="--force") {
        return Ok(Some(acquire()?));
    }
    Ok(None)
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
#[doc(hidden)]
pub enum Entry {
    Acquire, Initialize, Common, Contributor, Prepared, Disk, Admission, Pending,
    Notify, Status, Install, Uninstall, Version, Help, ChineseHelp, Adopt, Inputs, Manifest, Lanes,
    Report,
}

pub open spec fn first_entry(cmd:Seq<char>, n:int) -> Entry {
    if cmd == "acquire-maintenance-lease"@ { Entry::Acquire } else
    if cmd == "with-initialization-lease"@ { Entry::Initialize } else
    if cmd == "require-common-dir"@ { Entry::Common } else
    if cmd == "allocate-contributor"@ { Entry::Contributor } else
    if cmd == "resume-registered"@ || cmd == "create-prepared"@ || cmd == "resume-prepared"@ { Entry::Prepared } else
    if cmd == "check-disk"@ { Entry::Disk } else
    if cmd == "allocation-admission"@ { Entry::Admission } else
    if cmd == "agent-pending"@ { Entry::Pending } else
    if cmd == "host-maintenance-notify"@ { Entry::Notify } else
    if cmd == "host-maintenance-status"@ { Entry::Status } else
    if cmd == "host-maintenance-install"@ { Entry::Install } else
    if cmd == "host-maintenance-uninstall"@ { Entry::Uninstall } else
    if n == 1 && cmd == "--version"@ { Entry::Version } else
    if n == 1 && cmd == "--help"@ { Entry::Help } else
    if n == 1 && cmd == "--help=zh-CN"@ { Entry::ChineseHelp } else
    if cmd == "adopted-owner-v1"@ { Entry::Adopt } else
    if cmd == "check-inputs"@ { Entry::Inputs } else
    if cmd == "clean-manifest"@ { Entry::Manifest } else
    if cmd == "clean-lanes"@ { Entry::Lanes } else { Entry::Report }
}

pub open spec fn has_tail(entry:Entry) -> bool {
    matches!(entry, Entry::Acquire | Entry::Initialize | Entry::Common | Entry::Contributor | Entry::Disk | Entry::Admission | Entry::Pending | Entry::Notify | Entry::Status | Entry::Install | Entry::Uninstall | Entry::Manifest | Entry::Lanes)
}

/// Some handlers consume the command name as part of their own grammar.
#[doc(hidden)]
pub fn command_entry(args:&[String]) -> (out:(Entry,&[String]))
    ensures if args.len()==0 { out.0 == Entry::Report && out.1@ == args@ }
        else { out.0 == first_entry(args@[0]@,args.len() as int)
            && out.1@ == if has_tail(out.0) { args@.subrange(1,args.len() as int) } else { args@ } },
{
    if args.len()==0 { return (Entry::Report,args); }
    let cmd = args[0].as_str();
    let tail = args.split_at(1).1;
    if cmd == "acquire-maintenance-lease" { return (Entry::Acquire,tail); }
    if cmd == "with-initialization-lease" { return (Entry::Initialize,tail); }
    if cmd == "require-common-dir" { return (Entry::Common,tail); }
    if cmd == "allocate-contributor" { return (Entry::Contributor,tail); }
    if cmd == "resume-registered" || cmd == "create-prepared" || cmd == "resume-prepared" { return (Entry::Prepared,args); }
    if cmd == "check-disk" { return (Entry::Disk,tail); }
    if cmd == "allocation-admission" { return (Entry::Admission,tail); }
    if cmd == "agent-pending" { return (Entry::Pending,tail); }
    if cmd == "host-maintenance-notify" { return (Entry::Notify,tail); }
    if cmd == "host-maintenance-status" { return (Entry::Status,tail); }
    if cmd == "host-maintenance-install" { return (Entry::Install,tail); }
    if cmd == "host-maintenance-uninstall" { return (Entry::Uninstall,tail); }
    if args.len() == 1 && cmd == "--version" { return (Entry::Version,args); }
    if args.len() == 1 && cmd == "--help" { return (Entry::Help,args); }
    if args.len() == 1 && cmd == "--help=zh-CN" { return (Entry::ChineseHelp,args); }
    if cmd == "adopted-owner-v1" { return (Entry::Adopt,args); }
    if cmd == "check-inputs" { return (Entry::Inputs,args); }
    if cmd == "clean-manifest" { return (Entry::Manifest,tail); }
    if cmd == "clean-lanes" { return (Entry::Lanes,tail); }
    (Entry::Report,args)
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
#[doc(hidden)]
pub enum Special { Receipt, Publication, Legacy, Round, Report }

#[doc(hidden)]
pub fn special_entry(args:&[String]) -> (out:(Special,&[String]))
    ensures ({
        let n = args@.len();
        let summary = n>0 && args@[n-1]@ == "--summary"@;
        let c = args@[0]@;
        if summary && (c == "remove-named"@ || c == "preview-expired"@ || c == "sweep-expired"@) {
            out.0 == Special::Receipt && out.1@ == args@.subrange(0,n-1)
        } else if summary && compact_args(args@.subrange(0,n-1)) {
            out.0 == Special::Publication && out.1@ == args@.subrange(0,n-1)
        } else if n==4 && c=="host-maintenance"@ && args@[1]@=="--host-root"@ && args@[3]@=="--legacy"@ {
            out.0 == Special::Legacy && out.1@ == args@.subrange(2,3)
        } else if summary && c=="host-maintenance"@ {
            out.0 == Special::Round && out.1@ == args@.subrange(0,n-1)
        } else { out.0 == Special::Report && out.1@ == args@ }
    }),
{
    if args.len()==0 { return (Special::Report,args); }
    let cmd = args[0].as_str();
    let summary = args[args.len()-1].as_str()=="--summary";
    let prefix = args.split_at(args.len()-1).0;
    if summary {
        if cmd=="remove-named" || cmd=="preview-expired" || cmd=="sweep-expired" {
            return (Special::Receipt,prefix);
        }
        if compact_publication(prefix) { return (Special::Publication,prefix); }
    }
    if args.len()==4 && cmd=="host-maintenance" && args[1].as_str()=="--host-root"
        && args[3].as_str()=="--legacy" {
        return (Special::Legacy,prefix.split_at(2).1);
    }
    if summary && cmd=="host-maintenance" { return (Special::Round,prefix); }
    (Special::Report,args)
}

pub fn successful_report_status(status: Option<&str>) -> (successful: bool)
    ensures successful == match status {
        None => false,
        Some(text) => text@ == "committed"@ || text@ == "unchanged"@ || text@ == "confirmed"@ || text@ == "stale"@ || text@ == "created"@ || text@ == "succeeded"@ || text@ == "reused"@ || text@ == "claimed"@
                || text@ == "reconstructed"@
                || text@ == "recovered"@
                || text@ == "cleaned"@
                || text@ == "observed"@
                || text@ == "rebound"@
                || text@ == "finished"@
                || text@ == "maintained"@
                || text@ == "maintenance-requested"@
                || text@ == "maintenance-queue-empty"@
                || text@ == "imported"@
                || text@ == "migrated"@
                || text@ == "owner-deployed"@
                || text@ == "used"@,
    },
{
    match status {
        None => false,
        Some(text) => text == "committed" || text == "unchanged" || text == "confirmed" || text == "stale" || text == "created" || text == "succeeded" || text == "reused" || text == "claimed"
            || text == "reconstructed"
            || text == "recovered"
            || text == "cleaned"
            || text == "observed"
            || text == "rebound"
            || text == "finished"
            || text == "maintained"
            || text == "maintenance-requested"
            || text == "maintenance-queue-empty"
            || text == "imported"
            || text == "migrated"
            || text == "owner-deployed"
            || text == "used",
    }
}
}

#[cfg(not(verus_keep_ghost))]
mod artifact_disposal;
#[cfg(not(verus_keep_ghost))]
pub use artifact_disposal::{ArtifactFootprint, artifact_footprint};
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use artifact_disposal::{artifact_generation, dispose_generations};
#[cfg(not(verus_keep_ghost))]
mod automatic;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use automatic::age::{last_write, read_index, snapshot, verify_ignored};
#[cfg(feature = "producer-birth-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub use automatic::inventory::worktree_action as inventory_worktree_action;
#[cfg(feature = "producer-birth-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub use automatic::inventory::{finish_inventory_writer, inventory_writer};
#[cfg(feature = "producer-birth-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub use automatic::{prepare_enrollment_directory, write_inventory_record};

#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use automatic::inventory::compact_retention_record as compact_inventory_retention_record;
#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
pub use automatic::operation_scopes::conflicting_paths;
#[cfg(not(verus_keep_ghost))]
pub use automatic::{RetainedArtifact, TemporaryHost};
#[cfg(not(verus_keep_ghost))]
mod check_inputs;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use check_inputs::local_pair::{InputWorkspace, expire_input_workspaces};
#[cfg(not(verus_keep_ghost))]
pub use check_inputs::observation_age::check as check_observation_age;
#[cfg(not(verus_keep_ghost))]
mod document;
#[cfg(not(verus_keep_ghost))]
mod evidence_retirement;
#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
pub use evidence_retirement::SelectedEntries;
#[cfg(not(verus_keep_ghost))]
pub mod facts;
#[cfg(not(verus_keep_ghost))]
mod host_config;
#[cfg(not(verus_keep_ghost))]
pub mod log_retention;
#[cfg(not(verus_keep_ghost))]
mod maintenance;
#[cfg(not(verus_keep_ghost))]
mod maintenance_signal;
#[cfg(not(verus_keep_ghost))]
pub use maintenance_signal::Policy as MaintenancePolicy;
#[cfg(not(verus_keep_ghost))]
mod child_io;
#[cfg(not(verus_keep_ghost))]
mod ownership;
#[cfg(not(verus_keep_ghost))]
mod prepared;
#[cfg(not(verus_keep_ghost))]
pub mod process;
#[cfg(not(verus_keep_ghost))]
mod process_fds;
#[cfg(not(verus_keep_ghost))]
mod rebind;
#[cfg(not(verus_keep_ghost))]
mod rebind_inputs;
#[cfg(not(verus_keep_ghost))]
mod rebind_resume;
#[cfg(not(verus_keep_ghost))]
mod rebind_steps;
#[cfg(not(verus_keep_ghost))]
mod reconstruct;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use reconstruct::{
    Action as ReconstructionAction, apply_patch as apply_reconstruction_patch,
    complete_reconstruction, plan_choices, reconstruction_paths, reconstruction_source,
    staged_subset,
};
#[cfg(not(verus_keep_ghost))]
mod recovery;
#[cfg(not(verus_keep_ghost))]
mod registration;
#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
pub use registration::{registered_nonartifact_paths, registered_snapshot_request};
#[cfg(not(verus_keep_ghost))]
mod remote;
#[cfg(not(verus_keep_ghost))]
mod removal;
#[cfg(not(verus_keep_ghost))]
mod retention;
#[cfg(not(verus_keep_ghost))]
mod retention_session;
#[cfg(not(verus_keep_ghost))]
mod start;
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_attention;
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_lifecycle;

#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
pub struct NativeAttempts<F>(pub F);

#[cfg(not(verus_keep_ghost))]
impl<A, T, F: FnMut(A) -> T> verified_lifecycle::AttemptSource<A, T> for NativeAttempts<F> {
    // verus-boundary 7c348fc118e54d2ff62d52b120a4129278d1538916e70cd4ec122c2b463ce5d1 Invoke one native observation with the input selected by the verified loop.
    fn attempt(&mut self, arg: A) -> T {
        (self.0)(arg)
    }
}

#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
// verus-boundary a584622033a840f11bcc29f6d684335bf9287dad120bb878991af45f20e0dfbe Supply the remaining slice and native interruption flag to write_complete and translate the stall error.
pub fn write_stream(
    bytes: &[u8],
    mut write: impl FnMut(&[u8]) -> std::io::Result<usize>,
) -> std::io::Result<()> {
    use std::io::ErrorKind;
    let mut source = NativeAttempts(|at: usize| {
        let result = write(&bytes[at..]);
        let interrupted = matches!(&result, Err(e) if e.kind() == ErrorKind::Interrupted);
        (result, interrupted)
    });
    verified_lifecycle::write_complete(bytes.len(), &mut source)
        .map_err(|error| error.unwrap_or_else(|| ErrorKind::WriteZero.into()))
}

#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
// verus-boundary 36de503e00ff648ddcd5d65d135b3ed3bd0b9bc17661ec910d62b0aad86f94ee Bind JSON serialization, newline write and flush on the diagnostic pipe to diagnostic_frame.
pub fn diagnostic_line(
    writer: &mut impl std::io::Write,
    value: &serde_json::Value,
) -> std::io::Result<()> {
    let encoded = serde_json::to_writer(&mut *writer, value).map_err(std::io::Error::from);
    verified_lifecycle::diagnostic_frame(
        encoded.map(|()| writer),
        |sink| sink.write_all(b"\n").map(|()| sink),
        |sink| sink.flush(),
    )
}
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_owner_publication;
#[cfg(not(verus_keep_ghost))]
use crate::document::{no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, PartialEq, Eq)]
pub struct CliOutput {
    pub exit_code: u8,
    pub stdout: String,
    pub stderr: String,
}
#[cfg(not(verus_keep_ghost))]
mod allocation;
#[cfg(not(verus_keep_ghost))]
mod contributor;
#[cfg(not(verus_keep_ghost))]
mod default_branch;
#[cfg(not(verus_keep_ghost))]
mod fetch_recovery;
#[cfg(not(verus_keep_ghost))]
mod host_cleanup;
#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
pub use host_cleanup::select_exact;
#[cfg(not(verus_keep_ghost))]
mod host_service;
#[cfg(not(verus_keep_ghost))]
mod publication;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Git {
    pub program: String,
    #[serde(
        default,
        rename = "expected_version",
        deserialize_with = "no_git_version"
    )]
    _version: (),
    #[serde(default, rename = "sha256", deserialize_with = "no_git_digest")]
    _digest: (),
}

// A deployed null is an empty declaration. No value can reach the executor.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d82c44a832c51a81f57414cfc1771799d70530ae296f664a990a2d75ac5d1723 Use native serde unit deserialization for the optional null declaration and report the version field on failure.
fn no_git_version<'de, D: serde::Deserializer<'de>>(input: D) -> Result<(), D::Error> {
    <()>::deserialize(input).map_err(|_| {
        serde::de::Error::custom("remove git.expected_version from worktree configuration")
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5881de1a4e506284aa3948115156bef0648ffd2d4eb3f386de1e0d562e6a1aef Use native serde unit deserialization for the optional null declaration and report the digest field on failure.
fn no_git_digest<'de, D: serde::Deserializer<'de>>(input: D) -> Result<(), D::Error> {
    <()>::deserialize(input)
        .map_err(|_| serde::de::Error::custom("remove git.sha256 from worktree configuration"))
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
// verus-boundary 6e1dde5749caab317699f93239a3880c933a3b5a2c09f02068406e62ec6108dc Drain the thread-local test instrumentation for native file identity observations.
pub fn identity_reads() -> Vec<(PathBuf, u64)> {
    document::IDENTITY_READS.with(|reads| reads.take())
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
// verus-boundary 07df43734fcd4e1ae5911364060bf6760c74074e05cb656ea628d35316944f6e Exercise the bounded native Git version observation with the supplied environment and serialize its receipt for tests.
pub fn observe_git(
    root: &Path,
    program: &str,
    env: &BTreeMap<String, String>,
) -> Result<serde_json::Value, String> {
    let observed = process::tool(root, program, &["--version".into()], env, 5, 1024)?;
    serde_json::to_value(observed).map_err(|error| error.to_string())
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
#[doc(hidden)]
// verus-boundary 21479c3a1f775c29b1dde276852242eaa0f5c9e3bc763450bca43cfb9a71b627 Expose the selected path from the native policy reader to the test consumer.
pub fn selected_policy(
    entry: &str,
    historical: bool,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<String, String> {
    host_config::read_policy(entry, historical, read).map(|resolved| resolved.selected)
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Environment {
    pub inherit: Vec<String>,
    pub values: BTreeMap<String, String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct MaintenanceOperation {
    pub program: String,
    pub args: Vec<String>,
}

/// The coordinator supplies the executable. The last argument names the linked checkout.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct LinkedScratchMaintenance {
    pub directory: String,
    pub program: String,
    pub args: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Deserialize, serde::Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum IgnoredKind {
    File,
    Symlink,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IgnoredPath {
    path: String,
    kind: IgnoredKind,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Config {
    #[serde(default)]
    pub(crate) allocation: Option<allocation::Policy>,
    pub schema: String,
    #[serde(default)]
    pub automatic_cleanup: Option<String>,
    #[serde(default)]
    pub agent_identity_env: Option<String>,
    #[serde(default)]
    pub check_inputs: Option<check_inputs::Policy>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub registration_program: Option<String>,
    #[serde(default)]
    pub diagnostics_program: Option<String>,
    #[serde(default)]
    pub maintenance_operations: BTreeMap<String, MaintenanceOperation>,
    #[serde(default)]
    pub linked_scratch_maintenance: Option<LinkedScratchMaintenance>,
    #[serde(default)]
    pub preserve_ignored_in_place: Vec<IgnoredPath>,
    pub host_config: String,
    pub remote: String,
    #[serde(default = "sync_default_branch_by_default")]
    pub sync_default_branch: bool,
    #[serde(default)]
    pub initial_remote_default: bool,
    pub git: Git,
    pub environment: Environment,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
    #[serde(default)]
    pub immutable_input_limits: BTreeMap<String, usize>,
    pub report_directory: String,
}
#[cfg(not(verus_keep_ghost))]
mod identity {
    #[derive(Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct AgentIdentity {
        pub(super) id: String,
        pub(super) environment: String,
    }
}
#[cfg(all(not(verus_keep_ghost), not(feature = "producer-birth-test")))]
pub(crate) use identity::AgentIdentity;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
#[doc(hidden)]
pub use identity::AgentIdentity;
#[cfg(not(verus_keep_ghost))]
impl AgentIdentity {
    // verus-boundary ed4b01534688cc24e9bcd5366fe8bee11db89d898fb270f0d2c0001b32df3933 Borrow the serialized identity strings as UTF-8 bytes for agent_record.
    fn valid(&self) -> bool {
        verified_attention::agent_pending::agent_record(
            self.id.as_bytes(),
            self.environment.as_bytes(),
        )
    }
    // verus-boundary 6ca2811b4c9445b459913c0eb5eda1d0358eee7b9d54c3c3c1b94cae8980ea5c Supply native environment reads to observe_agent and serialize its known or unknown result.
    pub fn context(config: &Config) -> serde_json::Value {
        use serde_json::json;
        use verified_attention::agent_pending::{AgentContext, observe_agent};
        match observe_agent(config.agent_identity_env.as_deref(), |name| {
            std::env::var(name).ok()
        }) {
            AgentContext::Unconfigured => {
                json!({"status":"unknown","reason":"agent identity input is not configured"})
            }
            AgentContext::InvalidName => {
                json!({"status":"unknown","reason":"configured agent environment name is invalid"})
            }
            AgentContext::Known(name, id) => {
                json!({"status":"known","identity":Self {id,environment:name.to_owned()}})
            }
            AgentContext::Unavailable(name) => {
                json!({"status":"unknown","reason":"configured agent identity is missing or invalid","environment":name})
            }
        }
    }
    // verus-boundary 3e8bf53497d260f910f19449738e78a230b87a47fdab376e778e87b8ef563fde Decode JSON only on request from reported_agent and return the record with its agent_record verdict.
    pub fn from_report(report: &serde_json::Value) -> Result<Option<Self>, String> {
        verified_attention::agent_pending::reported_agent(
            report["agent"]["status"].as_str(),
            || {
                let identity: Self = serde_json::from_value(report["agent"]["identity"].clone())
                    .map_err(|error| format!("invalid current agent identity: {error}"))?;
                let valid = identity.valid();
                Ok((identity, valid))
            },
            "current agent identity is invalid".into(),
        )
    }
}
#[cfg(not(verus_keep_ghost))]
pub struct Start {
    pub root: PathBuf,
    pub config_path: String,
    pub kind: String,
    pub base: Option<String>,
    pub name: String,
    pub destination: PathBuf,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e83b192f9adadd9efc47e434c48c1134adcdab9b09900a9b5491f1e3dd4882b0 Bind start_mode, start_arguments and start_option to decoded arguments and map the checked pairs to canonical native paths.
fn arguments(args: &[String]) -> Result<(Start, Option<String>), String> {
    let Some(reconstruction) = start_mode(args.first().map(String::as_str), args.len()) else {
        return Err("usage: chrono-worktree start|reconstruct --host-root ROOT --config PATH --kind feature|integration --name TASK --path DESTINATION [--base INTEGRATION_BRANCH] [--plan STATE_PATH (required for reconstruct)]".into());
    };
    let pairs = args[1..].chunks_exact(2);
    let values =
        verified_lifecycle::replay_entries(BTreeMap::new(), pairs.len(), |mut values, i| {
            let key = args[1 + 2 * i].as_str();
            let value = args[2 + 2 * i].as_str();
            if !start_option(
                reconstruction,
                key,
                value,
                values.insert(key, value).is_some(),
            ) {
                return Err(String::from(
                    "E_WORKTREE_ARGUMENT: unknown, repeated or empty argument",
                ));
            }
            Ok(values)
        })?;
    if !start_arguments(
        reconstruction,
        args.len(),
        values.contains_key("--base"),
        values.get("--kind") == Some(&"feature"),
    ) {
        return Err("E_WORKTREE_ARGUMENT: missing required argument or non-feature --base".into());
    }
    let root = fs::canonicalize(values["--host-root"]).map_err(|e| e.to_string())?;
    Ok((
        Start {
            destination: root.join(values["--path"]),
            root,
            config_path: values["--config"].into(),
            kind: values["--kind"].into(),
            base: values.get("--base").map(|v| (*v).to_string()),
            name: values["--name"].into(),
        },
        values.get("--plan").map(|v| (*v).to_string()),
    ))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c1e31e60a103fa8bc0d4bc49cae9eaeac850ab94ed072c838645f2a4b453b28a Bind native dispatch to machine_lease and command_entry. Supply current_exe for scheduled_root and append the worker observation to the original maintenance diagnostics.
pub fn run(args: &[String]) -> CliOutput {
    let _machine = match machine_lease(args, ownership::DirectoryLease::machine_cleanup) {
        Ok(lease) => lease,
        Err(error) => {
            return CliOutput {
                exit_code: 2,
                stdout: String::new(),
                stderr: format!("E_WORKTREE: {error}\n"),
            };
        }
    };
    let (entry, args) = command_entry(args);
    match entry {
        Entry::Acquire => return allocation::acquire_maintenance(args),
        Entry::Initialize => return allocation::initialization_command(args),
        Entry::Common => return publication::require_common_dir(args),
        Entry::Prepared => return allocation::contributor_allocation(args),
        Entry::Disk => return allocation::disk_check(args),
        Entry::Admission => return allocation::admission(args),
        Entry::Pending => return verified_attention::agent_pending::run(args),
        Entry::Notify => return host_cleanup::notify(args),
        Entry::Status => return host_cleanup::status(args),
        Entry::Install => return host_service::install(args),
        Entry::Uninstall => return host_service::uninstall(args),
        Entry::Manifest => return host_cleanup::clean_manifest(args),
        Entry::Lanes => return host_cleanup::clean_lanes(args),
        Entry::Contributor => {
            return contributor::dispatch(args).unwrap_or_else(|error| CliOutput {
                exit_code: 2,
                stdout: String::new(),
                stderr: format!("E_WORKTREE: {error}\n"),
            });
        }
        Entry::Version => {
            return CliOutput {
                exit_code: 0,
                stdout: concat!("chrono-worktree ", env!("CARGO_PKG_VERSION"), "\n").into(),
                stderr: String::new(),
            };
        }
        Entry::Help | Entry::ChineseHelp => {
            let guidance = if matches!(entry, Entry::ChineseHelp) {
                include_str!("help.zh-CN.txt")
            } else {
                include_str!("help.txt")
            };
            let commands = "chrono-worktree sync-default --host-root ROOT\nchrono-worktree acquire-maintenance-lease --host-root ROOT\nchrono-worktree require-common-dir (--anchor CHECKOUT | --common-dir DIR) --path TARGET\nchrono-worktree agent-pending --host-root ROOT --stale-key KEY --identity-env ENV[=NAMESPACE]... [--hint TEXT] [--tree-hint TEMPLATE] [--incomplete-hint TEXT]\nchrono-worktree host-maintenance-notify --host-root ROOT\nchrono-worktree host-maintenance-status --host-root ROOT\nchrono-worktree host-maintenance-install --host-root ROOT --label-prefix PREFIX (--worker-pin PATH | --worker-source-pin PATH) [--legacy | --scope ABSOLUTE_JSON]\nchrono-worktree host-maintenance-uninstall --host-root ROOT --label-prefix PREFIX\nchrono-worktree host-maintenance --host-root ROOT [--summary|--legacy]\nchrono-worktree remove-exact --host-root ROOT --path ABSOLUTE_PATH --expected-head OID\nchrono-worktree remove-named --host-root ROOT --names NAMES\nchrono-worktree remove-named --legacy --host-root ROOT --names NAMES [--force] --summary\nchrono-worktree clean-lanes --host-root ROOT --base REV [--report-base LABEL] [--force]\nchrono-worktree clean-lanes --legacy --host-root ROOT --base REV [--report-base LABEL] --force\nchrono-worktree clean-manifest --manifest FILE [--host-root REPO | --source REPO] [--root DIR] [--min-age-min N] [--base REV] [--delete]\nchrono-worktree preview-expired --host-root ROOT --base REV [--report-base LABEL] --summary\nchrono-worktree sweep-expired --host-root ROOT --base REV\nchrono-worktree sweep-expired --legacy --host-root ROOT --base REV [--report-base LABEL] --summary\nchrono-worktree sweep-expired --host-root ROOT --base REV [--report-base LABEL] --summary\nchrono-worktree checkpoint --host-root ROOT --message-file FILE [--wait-for-maintenance] [--summary]\nchrono-worktree publish --host-root ROOT --branch BRANCH --commit REV [--summary]\nchrono-worktree finalize --host-root ROOT --branch BRANCH --writers-joined 0|1 [--summary]\nchrono-worktree mark-stale --host-root ROOT --path WORKTREE\nchrono-worktree resume-prepared --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1 [--identity-env ENV[=NAMESPACE]]... --preparation PROGRAM [ARG...]\nchrono-worktree create-prepared --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact --allow-low-disk 0|1 [--identity-env ENV[=NAMESPACE]]... --preparation PROGRAM [ARG...]\nchrono-worktree resume-registered --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any|first-registered --allow-low-disk 0|1 [--identity-env ENV[=NAMESPACE]]... --resume-check PROGRAM [ARG...]\nchrono-worktree with-initialization-lease --host-root ROOT --path PATH [--refusal-file FILE] -- PROGRAM [ARG...]\nchrono-worktree check-disk --minimum-available-percent N --low-disk-remedy TEXT --allow-low-disk 0|1 [--reuse-any 0|1] --path PATH [--path PATH]...\nchrono-worktree allocation-admission --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1 --minimum-available-percent N --low-disk-remedy TEXT\nchrono-worktree allocate-contributor --host-root ROOT --routes FILE --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1\nchrono-worktree allocate --host-root ROOT --kind KIND --name NAME --path PATH --base REV --selection exact|any --allow-low-disk 0|1 [--identity-env ENV[=NAMESPACE]]...\nchrono-worktree checkout-detached --host-root ROOT --commit OID --path DESTINATION\nchrono-worktree start --host-root ROOT --config PATH --kind feature|integration --name TASK --path DESTINATION [--base INTEGRATION_BRANCH]\nchrono-worktree reconstruct --host-root ROOT --config PATH --kind feature|integration --name TASK --path DESTINATION [--base INTEGRATION_BRANCH] --plan STATE_PATH\nchrono-worktree inspect-rebind|rebind|resume-rebind|recover|recover-interrupted|cleanup|reconcile-cleanup|cleanup-fetch|cleanup-fetch-interrupted|cleanup-remote|retire-evidence --host-root ROOT --config PATH --plan STATE_PATH\nchrono-worktree finish [--path WORKTREE] [--dispose-evidence] [--artifacts-only] [--retained-commit OID]\nchrono-worktree maintain [--host-root PRIMARY] [--scope ABSOLUTE_JSON [--scope-sha256 HEX]]\nchrono-worktree maintenance-service [--host-root COORDINATOR]\nchrono-worktree status [--path WORKTREE]\nchrono-worktree import --path WORKTREE\nchrono-worktree migrate --path WORKTREE [--adopt-cleanup-policy] [--adopt-cache STATE_PATH] [--adopt-fixtures STATE_PATH] [--partition-producer ID]\nchrono-worktree use [--path WORKTREE] --operation REGISTERED_OPERATION\nchrono-worktree resume-start --host-root ROOT --config PATH --plan STATE_PATH\n";
            return CliOutput {
                exit_code: 0,
                stdout: format!("{commands}{guidance}"),
                stderr: String::new(),
            };
        }

        Entry::Adopt => {
            return match automatic::adopted_owner(args) {
                Ok(report) => CliOutput {
                    exit_code: 0,
                    stdout: format!("{report}\n"),
                    stderr: String::new(),
                },
                Err(error) => CliOutput {
                    exit_code: 2,
                    stdout: String::new(),
                    stderr: format!("E_OWNER_ADOPTION: {error}\n"),
                },
            };
        }

        Entry::Inputs => {
            return match check_inputs::dispatch(args) {
                Ok(stdout) => CliOutput {
                    exit_code: 0,
                    stdout,
                    stderr: String::new(),
                },
                Err(e) => CliOutput {
                    exit_code: 2,
                    stdout: String::new(),
                    stderr: format!("E_WORKTREE_INPUTS: {e}\n"),
                },
            };
        }

        Entry::Report => (),
    }
    let diagnostic = if host_service::scheduled_root(args).is_some() {
        match std::env::current_exe()
            .map_err(|e| e.to_string())
            .and_then(|path| host_service::worker_report(args, &path))
        {
            Ok(None) => None,
            Ok(Some(value)) => Some(value),
            Err(reason) => Some(serde_json::json!({"status":"unknown","reason":reason})),
        }
    } else {
        None
    };
    let mut output = run_report(args);
    if let Some(reason) = diagnostic.as_ref().and_then(|v| v["log_error"].as_str()) {
        output
            .stderr
            .push_str(&format!("W_WORKTREE_LOG_ROTATION: {reason}\n"));
    }
    if let Some(value) = diagnostic.filter(|v| v["status"] != "current") {
        output
            .stderr
            .push_str(&format!("W_WORKTREE_WORKER_PIN: {value}\n"));
        if let Some(command) = value["refresh_command"].as_str() {
            output.stderr.push_str(&format!("{command}\n"));
        }
    }
    output
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 494830d9fb4b1a72547ee9b79e3a42c8f7e438dfe7659382305d105a2954a54b Bind special_entry, report_route and successful_report_status to the native handlers and CLI serialization.
fn run_report(args: &[String]) -> CliOutput {
    let (special, args) = special_entry(args);
    match special {
        Special::Receipt => return host_cleanup::receipt(args),
        Special::Publication => return publication::summary(args),
        Special::Legacy => return host_cleanup::legacy_round(std::path::Path::new(&args[0])),
        Special::Round => return host_cleanup::round_receipt(args),
        Special::Report => (),
    }
    let result = match report_route(args.first().map_or("", String::as_str)) {
        Route::Cleanup => host_cleanup::run(args),
        Route::Publication => publication::run(args),
        Route::Sync => default_branch::run(&args[1..]),
        Route::Allocation => allocation::run(args),
        Route::Detached => start::detached(args),
        Route::Service => automatic::service::dispatch(args),
        Route::Automatic => automatic::dispatch(args),
        Route::Maintenance => maintenance::run(args),
        Route::Creation => arguments(args).and_then(|(options, plan)| match plan {
            Some(path) => reconstruct(options, &path),
            None => start(options),
        }),
    };
    match result {
        Ok(report) => CliOutput {
            exit_code: if successful_report_status(report["status"].as_str()) {
                0
            } else {
                2
            },
            stdout: format!("{}\n", serde_json::to_string(&report).unwrap()),
            stderr: automatic::attention_reminder(&report),
        },
        Err(error) => CliOutput {
            exit_code: 2,
            stdout: String::new(),
            stderr: format!("E_WORKTREE: {error}\n"),
        },
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary cf0ef79fe7485041255305958198dc7db5d9a645004382ac3721a496434d53f5 Bind read_configuration to the native path, byte prefix, symlink check, file read and configuration parser.
fn configuration(root: &Path, config_path: &str) -> Result<(Config, Vec<u8>), String> {
    read_configuration(
        config_path,
        relative_path(config_path),
        |path, prefix| verified_owner_publication::has_prefix(path.as_bytes(), prefix.as_bytes()),
        |path| no_symlink_parents(root, path),
        |path| fs::read(path).map_err(|e| e.to_string()),
        parse_configuration,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a7998cc343c3b482af3548d36794bec6e4cbdbd48a29a56eabe69ad4d40e51fa Bind consume_value to one strict JSON document and native Config decoding. Supply key presence and decoded policy presence to configured_inputs after validation, then check policy_fields, cleanup_input and immutable_limit before resolving registered paths.
fn parse_configuration(bytes: Vec<u8>) -> Result<(Config, Vec<u8>), String> {
    let (config, present) = document::consume_value(document::json(&bytes), |value| {
        // An explicit null is present for v1 but decodes to None for v2.
        let present = value.get("check_inputs").is_some();
        let config: Config = serde_json::from_value(value).map_err(|e| e.to_string())?;
        Ok((config, present))
    })?;
    if let Some(p) = &config.check_inputs {
        check_inputs::validate(p)?;
    }
    automatic::age::validate_ignored(
        &config.preserve_ignored_in_place,
        config
            .linked_scratch_maintenance
            .as_ref()
            .map(|s| s.directory.as_str())
            .as_slice(),
    )?;
    if !configured_inputs(&config.schema, present, config.check_inputs.is_some()) {
        return Err("worktree v2 requires check_inputs; v1 does not accept it".into());
    }
    if !policy_fields(
        &config.schema,
        &config.remote,
        config.remote.starts_with('-'),
        config.remote.contains(['\0', '\n', '\r']),
        config.host_config.starts_with(".chrono-harness/"),
        config
            .report_directory
            .starts_with(".chrono-harness/state/"),
        config.report_directory.ends_with('/'),
    ) {
        return Err("invalid worktree configuration or branch kind/name".into());
    }
    if let Some(path) = &config.automatic_cleanup {
        relative_path(path)?;
        if !cleanup_input(
            path.starts_with(".chrono-harness/"),
            path.starts_with(".chrono-harness/state/"),
        ) {
            return Err("automatic cleanup policy must be a tracked .chrono-harness input".into());
        }
    }
    let entries = config.immutable_input_limits.iter();
    verified_lifecycle::recover_entries(
        entries,
        config.immutable_input_limits.len(),
        |mut entries, _| {
            let (path, limit) = entries.next().expect("one entry for each immutable input");
            immutable_entry(relative_path(path), *limit)?;
            Ok::<_, String>(entries)
        },
    )?;
    relative_path(&config.host_config)?;
    relative_path(config.report_directory.trim_end_matches('/'))?;
    Ok((config, bytes))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ef4cbcd14bbf0db1a758396f3f05fc0813783c866e948bcd11111bb9e7390470 Apply valid_branch before loading the native configuration and calling creation without a plan.
pub fn start(options: Start) -> Result<serde_json::Value, String> {
    if !valid_branch(&options.kind, &options.name) {
        return Err("invalid worktree branch kind/name".into());
    }
    let (config, bytes) = configuration(&options.root, &options.config_path)?;
    start::create(options, config, bytes, None)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 13ddbd59cadcaa8275faa43affd45d4d8007b90f073f1f1a62e18b77b541f61c Apply valid_branch before reading the native plan and passing it to creation under the registered configuration.
pub fn reconstruct(options: Start, plan_path: &str) -> Result<serde_json::Value, String> {
    if !valid_branch(&options.kind, &options.name) {
        return Err("invalid worktree branch kind/name".into());
    }
    let (config, bytes) = configuration(&options.root, &options.config_path)?;
    let plan = reconstruct::read(&options.root, plan_path)?;
    start::create(options, config, bytes, Some(plan))
}

#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use automatic::scope::exercise_scope;
#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::{compact_git, maintain_host_operations};

#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use maintenance::verify_completed_checkout;

#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use maintenance_signal::announce_adopted as announce_maintenance;

#[doc(hidden)]
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::serve as serve_maintenance_socket;

#[doc(hidden)]
#[cfg(feature = "producer-birth-test")]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::with_observer as with_maintenance_observer;

#[doc(hidden)]
#[cfg(all(unix, feature = "producer-birth-test"))]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::run_with_socket as run_maintenance_service_socket;

#[doc(hidden)]
#[cfg(all(unix, feature = "producer-birth-test"))]
#[cfg(not(verus_keep_ghost))]
pub use automatic::service::validate_activation as validate_maintenance_activation;

#[cfg(not(verus_keep_ghost))]
// verus-boundary d98990543de7d560fa2d7dfe29cb55b0d9231151972805c1a56696af6cd385a6 Supply native PATH file observations and absolute sibling lookup to installed_path.
pub fn installed_tool(name: &str) -> std::path::PathBuf {
    use std::path::{Path, PathBuf};
    let name = Path::new(name);
    let on_path = std::env::var_os("PATH").is_some_and(|paths| {
        let mut candidates = std::env::split_paths(&paths).map(|dir| dir.join(name));
        verified_lifecycle::first_reply(&mut NativeAttempts(|()| {
            process::program_candidate(candidates.next(), |p| p.is_file())
        }))
        .is_some()
    });
    installed_path(name.to_owned(), on_path, || {
        std::env::args_os()
            .next()
            .map(PathBuf::from)
            .and_then(|arg| {
                arg.parent()
                    .filter(|dir| !dir.as_os_str().is_empty())
                    .map(Path::to_owned)
            })
            .and_then(|dir| std::path::absolute(dir).ok())
            .map(|dir| dir.join(name))
    })
}
