//! Clean removal of attached, registered contributor checkouts.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "host_legacy_round.rs"]
mod host_legacy_round;
#[cfg(verus_keep_ghost)]
pub use host_legacy_round::preview_lanes_expired;
#[cfg(not(verus_keep_ghost))]
pub use native::preview_lanes_expired;

#[cfg(verus_keep_ghost)]
#[path = "host_manifest.rs"]
mod manifest;
#[cfg(verus_keep_ghost)]
pub use manifest::manifest_eligible;
#[cfg(not(verus_keep_ghost))]
pub use native::manifest_eligible;

verus! {
pub fn host_argument(args:&[String]) -> (out:Result<&str,String>)
    ensures if args.len()==2 && args@[0]@ == "--host-root"@ {
        out.is_ok() && out->Ok_0@ == args@[1]@
    } else { out.is_err() && out->Err_0@ == "expected --host-root ROOT"@ },
{
    if args.len()==2 && args[0].as_str()=="--host-root" { Ok(args[1].as_str()) }
    else { Err("expected --host-root ROOT".to_string()) }
}

pub fn allocation_queue<P,T,F>(enrolled:bool, allocation:Option<P>, resolve:F)
    -> (out:Result<T,String>)
    where F:FnOnce(P) -> Result<T,String>,
    requires !enrolled && allocation.is_some() ==> resolve.requires((allocation.unwrap(),)),
    ensures if enrolled { out.is_err() && out->Err_0@ == "cleanup is assigned to the enrolled worktree owner"@ }
    else { match allocation {
        None => out.is_err() && out->Err_0@ == "host allocation policy is missing"@,
        Some(p) => resolve.ensures((p,),out),
    }},
{
    if enrolled { return Err("cleanup is assigned to the enrolled worktree owner".to_string()); }
    match allocation {
        Some(p) => resolve(p),
        None => Err("host allocation policy is missing".to_string()),
    }
}

pub fn request_id(bytes:[u8;16]) -> (out:[u8;16])
    ensures out@[6] == (bytes@[6] & 0x0fu8) | 0x40u8,
        out@[8] == (bytes@[8] & 0x3fu8) | 0x80u8,
        forall|i:int| 0<=i<16 && i!=6 && i!=8 ==> #[trigger] out@[i] == bytes@[i],
{
    let mut id=bytes;
    id[6]=(id[6] & 0x0f) | 0x40;
    id[8]=(id[8] & 0x3f) | 0x80;
    id
}

pub fn submit_request<F>(id:[u8;16], installed:bool, create:F) -> (out:Result<bool,String>)
    where F:FnOnce([u8;16]) -> Result<(),String>,
    requires create.requires((id,)),
    ensures match out {
        Ok(b) => b == installed && create.ensures((id,),Ok(())),
        Err(e) => create.ensures((id,),Err(e)),
    },
{
    create(id)?;
    Ok(installed)
}

/// Age is measured in elapsed whole seconds from the registered commit.
pub fn clean_lanes_expired(now: u64, head: u64, cutoff: u64) -> (expired: bool)
    ensures expired == (now as int - head as int > cutoff as int),
{
    now.saturating_sub(head) > cutoff
}


/// The report label is metadata. Git receives the original sweep command and base.
pub fn host_sweep_summary_command(args: &[String]) -> (command: &[String])
    ensures command@ == if args.len() == 7 && (args@[0]@ == "sweep-expired"@ || args@[0]@ == "preview-expired"@)
        && args@[1]@ == "--host-root"@ && args@[3]@ == "--base"@
        && args@[5]@ == "--report-base"@ && args@[6]@.len() > 0 {
        args@.subrange(0, 5)
    } else { args@ },
{
    if args.len() == 7 && (args[0].as_str() == "sweep-expired" || args[0].as_str() == "preview-expired")
        && args[1].as_str() == "--host-root" && args[3].as_str() == "--base"
        && args[5].as_str() == "--report-base" && !args[6].is_empty() {
        args.split_at(5).0
    } else {
        args
    }
}

/// Each observation is required before dispatching native removal. The leases
/// are retained by the caller across the Git operation.
pub fn host_removal_allowed(eligible: bool, leased: bool, attached: bool, pending_source: bool) -> (allowed: bool)
    ensures allowed == (eligible && leased && attached && !pending_source),
{
    eligible && leased && attached && !pending_source
}

/// Named selections return the first refusal in argument order.
pub fn host_name_batch_exit(first: u8, next: u8) -> (exit: u8)
    ensures first != 0 ==> exit == first,
            first == 0 ==> exit == next,
            (exit == 0) == (first == 0 && next == 0),
{
    if first == 0 { next } else { first }
}

/// A failed worker takes precedence over a started round. Busy is a successful observation.
pub fn host_round_outcome(successful: bool, started: bool) -> (out: (u8, &'static str))
    ensures !successful ==> out.0 == 1 && out.1@ == "failed"@,
            successful && started ==> out.0 == 0 && out.1@ == "succeeded"@,
            successful && !started ==> out.0 == 0 && out.1@ == "busy"@,
{
    if !successful { (1, "failed") }
    else if started { (0, "succeeded") }
    else { (0, "busy") }
}

/// A queue read preserves the submitted document on the stream selected by its result.
pub fn host_status_stream<S>(result: Result<S, S>, empty: S) -> (out: (u8, S, S))
    ensures match result {
        Ok(document) => out == (0u8, document, empty),
        Err(reason) => out == (1u8, empty, reason),
    },
{
    match result {
        Ok(document) => (0, document, empty),
        Err(reason) => (1, empty, reason),
    }
}

/// A lease or an absent service never suppresses a successfully published request.
pub fn host_notification_outcome(published: bool) -> (result: (u8, &'static str))
    ensures published ==> result.0 == 0 && result.1@ == "queued"@,
            !published ==> result.0 == 1 && result.1@ == "unavailable"@,
{
    if published { (0, "queued") } else { (1, "unavailable") }
}
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
pub use native::select_exact;
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    Directory, clean_lanes, clean_manifest, enqueue, legacy_round, notify, primary_checkout,
    queue_for_checkout, receipt, round_receipt, run, status,
};

#[cfg(not(verus_keep_ghost))]
#[path = ""]
mod native {
    use crate::allocation::Policy;
    use crate::ownership::Lease;
    use crate::publication::committed_configuration;
    use crate::start::{CheckoutIdentity, Runner};
    use serde_json::{Value, json};
    use std::os::unix::fs::MetadataExt;
    use std::{
        collections::{BTreeMap, BTreeSet},
        path::{Path, PathBuf},
        time::{SystemTime, UNIX_EPOCH},
    };
    type Row = BTreeMap<String, String>;
    const CONFIG: &str = ".chrono-harness/worktree.json";
    const SIX_HOURS: u64 = 6 * 60 * 60;
    const AGE_RETAINED: &str = "HEAD age below removal threshold";
    const HOST_AGE_RETAINED: &str = "HEAD age below configured host removal threshold";

    enum Outcome {
        Retained(String),
        Removed,
        WouldRemove,
    }

    // verus-boundary 317780fbc969c2f2ca64875e5dbdad61bb28c28ff40e93c98e1d5ef727558709 Encode the host_argument and enqueue outcome using host_notification_outcome for the notification JSON response.
    pub(crate) fn notify(args: &[String]) -> crate::CliOutput {
        let published = super::host_argument(args).and_then(|root| enqueue(Path::new(root)));
        let (exit_code, status) = super::host_notification_outcome(published.is_ok());
        let receipt = match published {
            Ok(installed) => json!({"status":status,"service_installed":installed}),
            Err(reason) => json!({"status":status,"reason":reason}),
        };
        crate::CliOutput {
            exit_code,
            stdout: format!("{receipt}\n"),
            stderr: String::new(),
        }
    }

    // verus-boundary b90ac1e1f350e86c58f063c122f06fe171cde5982ae647340f2488d237dbdbd0 Read the primary committed configuration and bind allocation_queue to the configured queue directory.
    pub(crate) fn queue_for_checkout(root: &Path) -> Result<PathBuf, String> {
        let common = crate::publication::git_common_dir(root, None)?;
        // The primary checkout owns the worker even when the caller is on another branch.
        let (config, _) = committed_configuration(&common)?;
        super::allocation_queue(
            config.automatic_cleanup.is_some(),
            config.allocation,
            |policy| policy.queue_directory(&common),
        )
    }

    // verus-boundary 514061183fe4a529762786717645029b26ae799e7551e5d8a226ba384844ec8c Supply OS entropy and native exclusive file creation to request_id and submit_request.
    pub(crate) fn enqueue(root: &Path) -> Result<bool, String> {
        use std::io::Read;
        use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};

        let state = queue_for_checkout(root)?;
        let requests = crate::document::no_symlink_parents(&state, "requests")?;
        std::fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&requests)
            .map_err(|e| e.to_string())?;
        let installed = state.join("service.json").is_file();
        let mut id = [0u8; 16];
        std::fs::File::open("/dev/urandom")
            .and_then(|mut random| random.read_exact(&mut id))
            .map_err(|e| e.to_string())?;
        // The queue protocol uses the simple hexadecimal form of a version 4 UUID.
        super::submit_request(super::request_id(id), installed, |id| {
            std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(requests.join(hex::encode(id)))
                .map(|_| ())
                .map_err(|e| e.to_string())
        })
    }

    fn optional_record(state: &Path, name: &str) -> Result<Value, String> {
        let path = crate::document::no_symlink_parents(state, name)?;
        match std::fs::read(&path) {
            Ok(bytes) => {
                serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Value::Null),
            Err(e) => Err(format!("{}: {e}", path.display())),
        }
    }

    fn read_status(root: &Path) -> Result<Value, String> {
        let state = queue_for_checkout(root)?;
        let service = optional_record(&state, "service.json")?;
        let last_run = optional_record(&state, "status.json")?;
        let requests = crate::document::no_symlink_parents(&state, "requests")?;
        let pending = match std::fs::read_dir(&requests) {
            Ok(mut entries) => entries
                .try_fold(0usize, |n, entry| entry.map(|_| n + 1))
                .map_err(|e| e.to_string())?,
            Err(e)
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                ) =>
            {
                0
            }
            Err(e) => return Err(e.to_string()),
        };
        Ok(json!({"service":service,"last_run":last_run,"pending":pending}))
    }

    // verus-boundary 910b1b341287278ce0a6cf6de2fd826bb444bcc6c7f26647f34809b88767f11f Bind host_argument and the native status read to host_status_stream and JSON output.
    pub(crate) fn status(args: &[String]) -> crate::CliOutput {
        let result = super::host_argument(args).and_then(|root| read_status(Path::new(root)));
        let document = result
            .map(|receipt| format!("{receipt}\n"))
            .map_err(|reason| {
                let receipt = json!({"status":"failed","reason":reason});
                format!("{receipt}\n")
            });
        let (exit_code, stdout, stderr) = super::host_status_stream(document, String::new());
        crate::CliOutput {
            exit_code,
            stdout,
            stderr,
        }
    }

    #[derive(Clone, Copy)]
    enum Selection<'a> {
        Expired,
        Names(&'a str),
        Exact(&'a str, &'a str),
    }

    pub(crate) fn run(args: &[String]) -> Result<Value, String> {
        let args: Vec<_> = args.iter().map(String::as_str).collect();
        let (operation, root, selection, base) = match args.as_slice() {
            [cmd @ "remove-named", "--host-root", root, "--names", names] => {
                (*cmd, *root, Selection::Names(names), None)
            }
            [
                cmd @ "remove-exact",
                "--host-root",
                root,
                "--path",
                path,
                "--expected-head",
                head,
            ] => (*cmd, *root, Selection::Exact(path, head), None),
            [
                cmd @ ("sweep-expired" | "preview-expired"),
                "--host-root",
                root,
                "--base",
                base,
            ] => (*cmd, *root, Selection::Expired, Some(*base)),
            [cmd @ "host-maintenance", "--host-root", root] => {
                (*cmd, *root, Selection::Expired, Some("HEAD"))
            }
            _ => return Err("invalid host cleanup arguments".into()),
        };
        run_cleanup(operation, Path::new(root), selection, base)
    }

    fn bare_primary_identity(
        r: &mut Runner,
        root: &Path,
        primary: &Path,
    ) -> Result<(PathBuf, String), String> {
        if primary.canonicalize().map_err(|e| e.to_string())? != root {
            return Err("maintenance worker must run from the bare primary".into());
        }
        let observed = r.text(
            root,
            &[
                "rev-parse",
                "--is-bare-repository",
                "--path-format=absolute",
                "--git-common-dir",
                "--absolute-git-dir",
            ],
        )?;
        let fields: Vec<_> = observed.lines().collect();
        let ["true", common, metadata] = fields.as_slice() else {
            return Err("invalid bare primary Git identity".into());
        };
        let (common, metadata) = (Path::new(common), Path::new(metadata));
        if !common.is_absolute() || !metadata.is_absolute() {
            return Err("bare primary Git directories must be absolute".into());
        }
        let common = common.canonicalize().map_err(|e| e.to_string())?;
        if metadata.canonicalize().map_err(|e| e.to_string())? != common {
            return Err("bare primary Git directory differs from its common directory".into());
        }
        Ok((common, r.oid(root, "HEAD^{commit}")?))
    }

    fn run_cleanup(
        operation: &str,
        root: &Path,
        selection: Selection<'_>,
        base: Option<&str>,
    ) -> Result<Value, String> {
        let full = operation == "clean-lanes";
        let explicit = !matches!(selection, Selection::Expired);
        let root = root.canonicalize().map_err(|e| e.to_string())?;
        let (config, bytes) = committed_configuration(&root)?;
        if config.automatic_cleanup.is_some() {
            return Err("cleanup is assigned to the enrolled worktree owner".into());
        }
        let policy = config
            .allocation
            .clone()
            .ok_or("host allocation policy is missing")?;
        crate::start::with_report(
            &root,
            CONFIG,
            config,
            &bytes,
            operation,
            "cleaned",
            |r, _, report| {
                let inventory = r.inventory(&root)?;
                let primary = inventory.first().ok_or("empty worktree inventory")?;
                let main = Path::new(
                    primary
                        .get("worktree")
                        .ok_or("primary worktree path missing")?,
                );
                let worker = operation == "host-maintenance";
                let (common, head) = if worker && primary.contains_key("bare") {
                    bare_primary_identity(r, &root, main)?
                } else {
                    let source = r.checkout_identity(&root)?;
                    if source.top.canonicalize().map_err(|e| e.to_string())? != root {
                        return Err("cleanup checkout or committed policy changed".into());
                    }
                    if worker && root != main {
                        return Err("maintenance worker must run from the main checkout".into());
                    }
                    (
                        source.common.canonicalize().map_err(|e| e.to_string())?,
                        source.head,
                    )
                };
                if r.blob(&root, &head, CONFIG)? != bytes {
                    return Err("cleanup checkout or committed policy changed".into());
                }
                if let Some(base) = base {
                    r.oid(&root, &format!("{base}^{{commit}}"))?;
                }
                let selected = match selection {
                    Selection::Expired => linked_checkouts(&inventory, &root, main),
                    Selection::Names(names) => {
                        select(&inventory, &root, main, Some(names), report)?
                    }
                    Selection::Exact(path, head) => {
                        report["expected_head"] = json!(head);
                        report["expected_path"] = json!(path);
                        vec![select_exact(&inventory, &root, main, path, head)?]
                    }
                };
                let Some(coordinator) = policy.coordinator_lease(&common)? else {
                    report["round_started"] = json!(false);
                    report["requests_consumed"] = json!(0);
                    if explicit || full {
                        report["classified_exit"] = json!(73);
                        report["items"]=json!(selected.iter().map(|row|json!({"path":row.get("worktree"),"outcome":"retained","reason":"host maintenance is busy"})).collect::<Vec<_>>());
                        return Err("host maintenance is busy".into());
                    }
                    return Ok(());
                };
                report["round_started"] = json!(true);
                let queue = if worker {
                    Some(Requests::open(&policy.queue_directory(&common)?)?)
                } else {
                    None
                };
                let mut results = Vec::new();
                let mut classified_exit = 0u64;
                for row in selected {
                    let path = Path::new(&row["worktree"]);
                    let mut item =
                        json!({"path":path,"head":row.get("HEAD"),"branch":row.get("branch")});
                    match remove(
                        r,
                        &root,
                        &common,
                        path,
                        row,
                        &policy,
                        explicit,
                        operation == "preview-expired",
                        if full { SIX_HOURS } else { 0 },
                        &coordinator,
                        &mut item,
                    ) {
                        Ok(Outcome::WouldRemove) => item["outcome"] = json!("would_remove"),
                        Ok(Outcome::Removed) => item["outcome"] = json!("removed"),
                        Ok(Outcome::Retained(reason)) => {
                            if explicit {
                                classified_exit = classified_exit.max(73);
                            }
                            item["outcome"] = json!("retained");
                            item["reason"] = json!(reason);
                        }
                        Err(reason) => {
                            classified_exit = 74;
                            item["outcome"] = json!("failed");
                            item["reason"] = json!(reason);
                            item["root_exists"] = json!(path.try_exists().ok());
                        }
                    }
                    results.push(item);
                }
                report["retained_ignored_repository"] =
                    json!(common.join("chrono-worktree-retained-files.git"));
                report["items"] = json!(results);
                report["classified_exit"] = json!(classified_exit);
                if let Some(queue) = queue {
                    coordinator.stable()?;
                    let consumed = queue.finish(report, classified_exit == 0)?;
                    report["requests_consumed"] = json!(consumed);
                    report["event"] = json!("worktree_maintenance");
                }
                if classified_exit != 0 {
                    return Err("one or more requested worktrees retained".into());
                }
                Ok(())
            },
        )
    }

    fn read_inventory(root: &Path) -> Result<Vec<Row>, String> {
        let inventory = crate::publication::bootstrap_git(
            root,
            &[
                "--no-replace-objects",
                "worktree",
                "list",
                "--porcelain",
                "-z",
            ],
        )?;
        crate::start::parse_inventory(std::str::from_utf8(&inventory).map_err(|e| e.to_string())?)
    }

    pub(crate) fn primary_checkout(root: &Path) -> Result<String, String> {
        let rows = read_inventory(root)?;
        let primary = rows
            .first()
            .and_then(|row| row.get("worktree"))
            .ok_or("empty worktree inventory")?;
        Ok(primary.clone())
    }

    fn read_git(root: &Path, args: &[&str]) -> Result<String, String> {
        let mut command = vec!["--no-replace-objects"];
        command.extend_from_slice(args);
        let bytes = crate::publication::bootstrap_git(root, &command)?;
        String::from_utf8(bytes).map_err(|_| "Git output is not UTF-8".into())
    }

    // Resolve a missing checkout pointer from the independent Git backlink.
    fn linked_admin(common: &Path, pointer: &Path) -> Result<Option<PathBuf>, String> {
        let registrations = crate::document::no_symlink_parents(common, "worktrees")?;
        let mut matches = Vec::new();
        for entry in std::fs::read_dir(&registrations).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            if !entry.file_type().map_err(|e| e.to_string())?.is_dir() {
                continue;
            }
            let metadata = entry.path();
            let backlink = crate::document::no_symlink_parents(&metadata, "gitdir")?;
            if std::fs::read_to_string(backlink)
                .is_ok_and(|s| Path::new(s.trim_end_matches('\n')) == pointer)
            {
                matches.push(metadata);
            }
        }
        Ok(if matches.len() == 1 {
            matches.pop()
        } else {
            None
        })
    }

    fn preview_head<'a>(common: &Path, path: &Path, row: &'a Row) -> Result<&'a str, String> {
        let head = row.get("HEAD").ok_or("registration_changed")?;
        crate::facts::full_oid(head)?;
        let pointer = path.join(".git");
        match pointer.symlink_metadata() {
            Ok(_) => {
                attached_identity(common, path, row, |path| {
                    crate::start::checkout_identity(path, |args| read_git(path, args))
                })
                .map_err(|_| "repository_identity")?;
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                if let Ok(metadata) = path.symlink_metadata() {
                    let parent = path.parent().ok_or("repository_identity")?;
                    if !metadata.is_dir()
                        || metadata.dev() != parent.metadata().map_err(|e| e.to_string())?.dev()
                    {
                        return Err("repository_identity".into());
                    }
                }
                if ["HEAD", "objects", "refs"]
                    .iter()
                    .all(|name| path.join(name).symlink_metadata().is_ok())
                {
                    return Err("foreign_repository".into());
                }
                let metadata = linked_admin(common, &pointer)?.ok_or("git_backlink")?;
                for name in ["HEAD", "commondir"] {
                    let file = crate::document::no_symlink_parents(&metadata, name)?;
                    if !file.is_file() {
                        return Err("repository_identity".into());
                    }
                }
                let observed = read_git(
                    &metadata,
                    &["rev-parse", "--path-format=absolute", "--git-common-dir"],
                )?;
                if Path::new(observed.trim_end()) != common {
                    return Err("repository_identity".into());
                }
                if read_git(
                    &metadata,
                    &["rev-parse", "--verify", "--end-of-options", "HEAD^{commit}"],
                )?
                .trim_end()
                    != head
                {
                    return Err("registration_changed".into());
                }
            }
            Err(error) => return Err(error.to_string()),
        }
        Ok(head)
    }

    #[path = "host_legacy_round.rs"]
    mod legacy;
    use super::clean_lanes_expired;
    pub(crate) use legacy::legacy_round;
    pub use legacy::preview_lanes_expired;
    use legacy::{LegacySelection, dispose_registered, legacy_explicit};
    #[path = "host_manifest.rs"]
    mod manifest;
    pub(crate) use manifest::clean_manifest;
    pub use manifest::manifest_eligible;

    fn preview_lanes(root: &Path, base: &str) -> Result<Value, String> {
        let root = root.canonicalize().map_err(|error| error.to_string())?;
        let caller = crate::start::checkout_identity(&root, |args| read_git(&root, args))?;
        if caller
            .top
            .canonicalize()
            .map_err(|error| error.to_string())?
            != root
        {
            return Err("host root must be a checkout root".into());
        }
        let common = caller
            .common
            .canonicalize()
            .map_err(|error| error.to_string())?;
        let rows = read_inventory(&root)?;
        let main = Path::new(&rows.first().ok_or("empty worktree inventory")?["worktree"]);
        crate::facts::full_oid(
            read_git(
                main,
                &[
                    "rev-parse",
                    "--verify",
                    "--end-of-options",
                    &format!("{base}^{{commit}}"),
                ],
            )?
            .trim(),
        )?;
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?;
        let mut items = Vec::new();
        let mut failed = false;
        for row in rows.iter().skip(1) {
            let path = Path::new(&row["worktree"]);
            let observation = (|| -> Result<(&str, &str), String> {
                if nested_checkout(&rows, path) {
                    return Err("nested_worktree".into());
                }
                let registered = preview_head(&common, path, row)?;
                let head = read_git(main, &["show", "-s", "--format=%ct", registered])?;
                let timestamp = head
                    .trim()
                    .parse::<u64>()
                    .map_err(|error| error.to_string())?;
                Ok(
                    if super::preview_lanes_expired(
                        now.as_secs(),
                        now.subsec_nanos() != 0,
                        timestamp,
                        SIX_HOURS,
                    ) {
                        ("would_remove", "head_older_than_6h")
                    } else {
                        ("retained", AGE_RETAINED)
                    },
                )
            })();
            let item = match observation {
                Ok((outcome, reason)) => json!({"path":path,"outcome":outcome,"reason":reason}),
                Err(reason) => {
                    failed = true;
                    json!({"path":path,"outcome":"failed","reason":reason})
                }
            };
            items.push(item);
        }
        Ok(if failed {
            json!({"status":"failed","items":items,"classified_exit":74})
        } else {
            json!({"status":"cleaned","items":items})
        })
    }

    pub(crate) fn clean_lanes(args: &[String]) -> crate::CliOutput {
        let (force, args) = match args.split_last() {
            Some((last, rest)) if last == "--force" => (true, rest),
            _ => (false, args),
        };
        let (legacy, args) = match args.split_first() {
            Some((first, rest)) if force && first == "--legacy" => (true, rest),
            _ => (false, args),
        };
        let args: Vec<_> = args.iter().map(String::as_str).collect();
        let (root, base, label) = match args.as_slice() {
            ["--host-root", root, "--base", base] if !base.is_empty() => (*root, *base, *base),
            ["--host-root", root, "--base", base, "--report-base", label]
                if !base.is_empty() && !label.is_empty() => (*root, *base, *label),
            _ => return crate::CliOutput {
                exit_code: 64,
                stdout: String::new(),
                stderr: "usage: chrono-worktree clean-lanes --host-root ROOT --base REV [--report-base LABEL] [--force]\n       chrono-worktree clean-lanes --legacy --host-root ROOT --base REV [--report-base LABEL] --force\n".into(),
            },
        };
        let result = if legacy {
            legacy_explicit(Path::new(root), None, Some(base), true)
        } else if force {
            run_cleanup(
                "clean-lanes",
                Path::new(root),
                Selection::Expired,
                Some(base),
            )
        } else {
            preview_lanes(Path::new(root), base)
        };
        let report = match result {
            Ok(report) => report,
            Err(error) => {
                return crate::CliOutput {
                    exit_code: 74,
                    stdout: String::new(),
                    stderr: format!("CLEAN_LANES_FAILED {}\n", error.trim_end()),
                };
            }
        };
        let success = report["status"] == "cleaned";
        let exit_code = report["classified_exit"]
            .as_u64()
            .unwrap_or(if success { 0 } else { 74 }) as u8;
        let mut stdout = String::new();
        let mut count = 0;
        for item in report["items"].as_array().into_iter().flatten() {
            let (action, reason) = match (item["outcome"].as_str(), item["reason"].as_str()) {
                (Some("removed" | "would_remove"), _) => (
                    item["outcome"].as_str().unwrap(),
                    Some("head_older_than_6h"),
                ),
                (Some("retained"), Some(AGE_RETAINED)) => {
                    ("skipped", Some("head_not_older_than_6h"))
                }
                (Some("retained"), reason) => ("skipped", reason),
                (Some("skipped"), reason) => ("skipped", reason),
                (_, reason) => ("failed", reason),
            };
            let line = json!({"event":"clean_lanes_item","kind":"stale_worktree","path":item["path"],
                "branch":null,"head":null,"action":action,"reason":reason});
            stdout.push_str(&format!("{line}\n"));
            count += 1;
        }
        let mut summary = json!({"event":"clean_lanes_summary","status":if success {"succeeded"} else {"failed"},
            "mode":if force {"force"} else {"dry_run"},"scope":"full","item_count":count,"base_revision":label});
        if let Some(path) = report["report_path"].as_str() {
            summary["report_path"] = json!(path);
        }
        stdout.push_str(&format!("{summary}\n"));
        crate::CliOutput {
            exit_code,
            stdout,
            stderr: report["error"]
                .as_str()
                .map(|error| format!("{}\n", error.trim_end()))
                .unwrap_or_default(),
        }
    }

    pub(crate) fn round_receipt(args: &[String]) -> crate::CliOutput {
        let result = (|| -> Result<Value, String> {
            let [operation, option, root] = args else {
                return Err("expected --host-root ROOT".into());
            };
            if operation != "host-maintenance" || option != "--host-root" {
                return Err("expected --host-root ROOT".into());
            }
            let primary = primary_checkout(Path::new(root))?;
            run(&[operation.clone(), option.clone(), primary])
        })();
        match result {
            Ok(report) => {
                let successful = crate::successful_report_status(report["status"].as_str());
                let started = report["round_started"].as_bool().unwrap_or(false);
                let (exit_code, status) = super::host_round_outcome(successful, started);
                let receipt = json!({
                    "event":"worktree_maintenance","status":status,
                    "items":report.get("items").cloned().unwrap_or_else(|| json!([])),
                    "requests_consumed":report.get("requests_consumed").cloned().unwrap_or_else(|| json!(0)),
                    "report_path":report["report_path"],"error":report["error"]
                });
                crate::CliOutput {
                    exit_code,
                    stdout: format!("{receipt}\n"),
                    stderr: String::new(),
                }
            }
            Err(reason) => {
                let receipt = json!({"status":"failed","reason":reason});
                crate::CliOutput {
                    exit_code: 1,
                    stdout: String::new(),
                    stderr: format!("{receipt}\n"),
                }
            }
        }
    }

    pub(crate) fn receipt(args: &[String]) -> crate::CliOutput {
        let named = args.first().is_some_and(|op| op == "remove-named");
        let legacy = args.get(1).is_some_and(|arg| arg == "--legacy");
        let result = if legacy {
            let words: Vec<_> = args.iter().map(String::as_str).collect();
            match words.as_slice() {
                [
                    "remove-named",
                    "--legacy",
                    "--host-root",
                    root,
                    "--names",
                    names,
                ] => legacy_explicit(Path::new(root), Some(names), None, false),
                [
                    "remove-named",
                    "--legacy",
                    "--host-root",
                    root,
                    "--names",
                    names,
                    "--force",
                ] => legacy_explicit(Path::new(root), Some(names), None, true),
                [
                    "sweep-expired",
                    "--legacy",
                    "--host-root",
                    root,
                    "--base",
                    base,
                ] if !base.is_empty() => legacy_explicit(Path::new(root), None, Some(base), false),
                [
                    "sweep-expired",
                    "--legacy",
                    "--host-root",
                    root,
                    "--base",
                    base,
                    "--report-base",
                    report_base,
                ] if !base.is_empty() && !report_base.is_empty() => {
                    legacy_explicit(Path::new(root), None, Some(base), false)
                }
                _ => Err("invalid explicit cleanup arguments".into()),
            }
        } else {
            run(super::host_sweep_summary_command(args))
        };
        let report = match result {
            Ok(report) => report,
            Err(error) if legacy && !named => {
                return crate::CliOutput {
                    exit_code: 74,
                    stdout: String::new(),
                    stderr: format!("CLEAN_LANES_FAILED {}\n", error.trim_end()),
                };
            }
            Err(error) => json!({"status":"failed","error":error,"classified_exit":69}),
        };
        let success = report["status"] == "cleaned";
        let code = report["classified_exit"]
            .as_u64()
            .unwrap_or(if success { 0 } else { 69 }) as u8;
        let mut lines = String::new();
        let mut counts = [0u64; 3];
        for item in report["items"].as_array().into_iter().flatten() {
            let outcome = item["outcome"].as_str().unwrap_or("failed");
            let mut entry = item.clone();
            if named {
                if entry["name"].is_null() {
                    entry["name"] = json!(
                        item["path"]
                            .as_str()
                            .and_then(|path| Path::new(path).file_name())
                            .and_then(|p| p.to_str())
                    );
                }
                entry["error"] = item["reason"].clone();
                if legacy {
                    entry = json!({"name":entry["name"],"path":item["path"],
                        "outcome":if outcome == "main_or_invoking_worktree" { "main_worktree" } else { outcome },
                        "error":if outcome == "removed" { Value::Null } else { item["reason"].clone() }});
                }
                if !entry["retained_ignored_ref"].is_null() {
                    entry["retained_ignored_repository"] =
                        report["retained_ignored_repository"].clone();
                }
            } else {
                entry["event"] = json!("clean_lanes_item");
                entry["kind"] = json!("stale_worktree");
                entry["action"] = json!(outcome);
                if legacy {
                    entry.as_object_mut().unwrap().remove("outcome");
                    entry["branch"] = Value::Null;
                    entry["head"] = Value::Null;
                }
            }
            counts[match outcome {
                "removed" => 0,
                "failed" => 1,
                _ => 2,
            }] += 1;
            lines.push_str(&format!("{entry}\n"));
        }
        if named {
            lines.push_str(&format!(
                "WORKTREE_REMOVE_RESULT exit={code} removed={} failed={} refused={}\n",
                counts[0], counts[1], counts[2]
            ));
        } else {
            let mode = if args.first().is_some_and(|cmd| cmd == "preview-expired") {
                "dry_run"
            } else {
                "force"
            };
            let mut summary = json!({"event":"clean_lanes_summary","status":if success{"succeeded"}else{"failed"},"mode":mode,"scope":"lanes_only","item_count":counts.iter().sum::<u64>(),"base_revision":args.last()});
            if !legacy {
                summary["report_path"] = report["report_path"].clone();
            }
            lines.push_str(&format!("{summary}\n"));
        }
        crate::CliOutput {
            exit_code: code,
            stdout: lines,
            stderr: report["error"]
                .as_str()
                .map(|s| format!("{s}\n"))
                .unwrap_or_default(),
        }
    }

    struct Requests {
        root: PathBuf,
        markers: Vec<(PathBuf, u64, u64)>,
    }

    impl Requests {
        fn open(root: &Path) -> Result<Self, String> {
            use std::os::unix::fs::MetadataExt;
            let directory = crate::document::no_symlink_parents(root, "requests")?;
            std::fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
            let mut markers = Vec::new();
            for entry in std::fs::read_dir(directory).map_err(|e| e.to_string())? {
                let entry = entry.map_err(|e| e.to_string())?;
                let name = entry.file_name();
                let Some(name) = name.to_str() else {
                    continue;
                };
                if name.len() != 32 || !name.bytes().all(|b| b.is_ascii_hexdigit()) {
                    continue;
                }
                let meta = entry.path().symlink_metadata().map_err(|e| e.to_string())?;
                if meta.is_file() && meta.len() == 0 && meta.nlink() == 1 {
                    markers.push((entry.path(), meta.dev(), meta.ino()));
                }
            }
            Ok(Self {
                root: root.to_owned(),
                markers,
            })
        }
        fn finish(self, report: &Value, success: bool) -> Result<usize, String> {
            use std::os::unix::fs::MetadataExt;
            let publish = |consumed: usize| -> Result<(), String> {
                use std::io::Write;
                let state = json!({"event":"worktree_maintenance","status":if success{"succeeded"}else{"failed"},"items":report["items"],"report_path":report["report_path"],"requests_consumed":consumed});
                let mut file =
                    tempfile::NamedTempFile::new_in(&self.root).map_err(|e| e.to_string())?;
                serde_json::to_writer(file.as_file_mut(), &state).map_err(|e| e.to_string())?;
                file.write_all(b"\n").map_err(|e| e.to_string())?;
                file.as_file().sync_all().map_err(|e| e.to_string())?;
                file.persist(self.root.join("status.json"))
                    .map_err(|e| e.to_string())?;
                Ok(())
            };
            publish(0)?;
            if !success || self.markers.is_empty() {
                return Ok(0);
            }
            for (path, dev, ino) in &self.markers {
                let meta = path.symlink_metadata().map_err(|e| e.to_string())?;
                if meta.dev() != *dev || meta.ino() != *ino || !meta.is_file() || meta.len() != 0 {
                    return Err("queued event identity changed".into());
                }
            }
            for (path, _, _) in &self.markers {
                std::fs::remove_file(path).map_err(|e| e.to_string())?;
            }
            publish(self.markers.len())?;
            Ok(self.markers.len())
        }
    }

    fn now_seconds() -> Result<u64, String> {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|duration| duration.as_secs())
            .map_err(|e| e.to_string())
    }

    fn nested_checkout(rows: &[Row], path: &Path) -> bool {
        rows.iter().any(|row| {
            let other = Path::new(&row["worktree"]);
            other != path && other.starts_with(path)
        })
    }

    fn linked_checkouts<'a>(rows: &'a [Row], root: &Path, main: &Path) -> Vec<&'a Row> {
        rows.iter()
            .filter(|row| {
                let path = Path::new(&row["worktree"]);
                path != root && path != main
            })
            .collect()
    }

    pub fn select_exact<'a>(
        rows: &'a [Row],
        root: &Path,
        main: &Path,
        path: &str,
        head: &str,
    ) -> Result<&'a Row, String> {
        crate::facts::full_oid(head)?;
        let target = Path::new(path);
        if !target.is_absolute() || target == root || target == main {
            return Err("expected an absolute path to a different linked checkout".into());
        }
        let mut matches = rows
            .iter()
            .filter(|row| row.get("worktree").is_some_and(|p| p == path));
        let row = matches.next().ok_or("requested path is not registered")?;
        if matches.next().is_some() || row.contains_key("prunable") || row.contains_key("locked") {
            return Err("expected one live unlocked registration".into());
        }
        if row.get("HEAD").map(String::as_str) != Some(head) {
            return Err("checkout no longer matches the confirmed HEAD".into());
        }
        Ok(row)
    }

    fn select<'a>(
        rows: &'a [Row],
        root: &Path,
        main: &Path,
        names: Option<&str>,
        report: &mut Value,
    ) -> Result<Vec<&'a Row>, String> {
        let Some(names) = names else {
            return Ok(linked_checkouts(rows, root, main));
        };
        let mut seen = BTreeSet::new();
        let mut targets = Vec::new();
        let mut outcomes = Vec::new();
        let mut first_exit = 0;
        for name in names.split_whitespace().filter(|name| seen.insert(*name)) {
            let matches: Vec<_> = rows
                .iter()
                .filter(|row| {
                    row.get("worktree")
                        .is_some_and(|p| Path::new(p).file_name().is_some_and(|v| v == name))
                })
                .collect();
            let (code, outcome, path, reason) = match matches.as_slice() {
                [] => (
                    65,
                    "not_found",
                    None,
                    "no registered worktree has this directory name".into(),
                ),
                [row] => {
                    let path = Path::new(&row["worktree"]);
                    if path == main {
                        (
                            67,
                            "main_or_invoking_worktree",
                            Some(path),
                            "the main checkout cannot be removed".into(),
                        )
                    } else if path == root {
                        (
                            67,
                            "main_or_invoking_worktree",
                            Some(path),
                            "the invoking checkout cannot be removed".into(),
                        )
                    } else {
                        targets.push(*row);
                        (
                            0,
                            "batch_refused",
                            Some(path),
                            "another name in the batch was refused".into(),
                        )
                    }
                }
                _ => {
                    let paths = matches
                        .iter()
                        .map(|row| row["worktree"].as_str())
                        .collect::<Vec<_>>();
                    (
                        66,
                        "ambiguous",
                        None,
                        format!("matches multiple registered paths: {}", paths.join(", ")),
                    )
                }
            };
            first_exit = super::host_name_batch_exit(first_exit, code);
            outcomes.push(json!({"name":name,"path":path,"outcome":outcome,"reason":reason}));
        }
        if seen.is_empty() {
            first_exit = 64;
        }
        if first_exit != 0 {
            report["classified_exit"] = json!(first_exit);
            report["items"] = json!(outcomes);
            return Err("requested checkout names could not all be resolved".into());
        }
        Ok(targets)
    }

    fn attached_identity(
        common: &Path,
        path: &Path,
        row: &Row,
        observe: impl FnOnce(&Path) -> Result<CheckoutIdentity, String>,
    ) -> Result<(CheckoutIdentity, bool), String> {
        if path.canonicalize().map_err(|e| e.to_string())? != path {
            return Err("checkout path changed".into());
        }
        let id = observe(path)?;
        let pointer = path.join(".git");
        if !pointer
            .symlink_metadata()
            .map_err(|e| e.to_string())?
            .is_file()
        {
            return Err("linked checkout needs its physical registration pointer".into());
        }
        let backlink =
            std::fs::read_to_string(id.metadata.join("gitdir")).map_err(|e| e.to_string())?;
        if Path::new(backlink.trim_end_matches('\n')) != pointer {
            return Err("checkout registration backlink changed".into());
        }
        let detached =
            id.branch == "HEAD" && row.contains_key("detached") && !row.contains_key("branch");
        if id.top.canonicalize().map_err(|e| e.to_string())? != path
            || id.common.canonicalize().map_err(|e| e.to_string())? != common
            || row.get("HEAD") != Some(&id.head)
            || (!detached
                && (!id.branch.starts_with("refs/heads/") || row.get("branch") != Some(&id.branch)))
        {
            return Err("worktree identity differs from registration".into());
        }
        Ok((id, detached))
    }

    const ALLOCATION_PENDING: &str = "chrono-worktree-allocation-pending";

    // Ownership leases exclude a running initializer. A stale marker for this
    // exact saved commit is the owner's explicit release of the attached branch.
    fn allocation_released(
        r: &mut Runner,
        root: &Path,
        metadata: &Path,
        branch: Option<&str>,
        head: &str,
        policy: &Policy,
        named: bool,
    ) -> Result<bool, String> {
        let path = metadata.join(ALLOCATION_PENDING);
        let file = match path.symlink_metadata() {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(true),
            Err(e) => return Err(e.to_string()),
        };
        let Some(branch) = branch.filter(|name| name.starts_with("refs/heads/")) else {
            return Ok(false);
        };
        if !named || !file.is_file() || file.len() != (branch.len() + head.len() + 2) as u64 {
            return Ok(false);
        }
        let bytes = std::fs::read(&path).map_err(|e| e.to_string())?;
        let base = std::str::from_utf8(&bytes).ok().and_then(|text| {
            text.strip_prefix(branch)?
                .strip_prefix('\n')?
                .strip_suffix('\n')
        });
        let Some(base) = base.filter(|oid| *oid != head && crate::facts::full_oid(oid).is_ok())
        else {
            return Ok(false);
        };
        let key = policy.stale_key(branch.trim_start_matches("refs/heads/"))?;
        if crate::allocation::config_value(r, root, &key)?.as_deref() != Some(head) {
            return Ok(false);
        }
        let ancestry = r.command(root, &["merge-base", "--is-ancestor", base, head])?;
        match ancestry.exit_code {
            0 => Ok(true),
            1 => Ok(false),
            _ => Err(format!(
                "cannot verify saved allocation ancestry: {}",
                ancestry.stderr
            )),
        }
    }

    fn remove(
        r: &mut Runner,
        root: &Path,
        common: &Path,
        path: &Path,
        row: &Row,
        policy: &Policy,
        named: bool,
        preview: bool,
        age_floor: u64,
        coordinator: &Lease,
        item: &mut Value,
    ) -> Result<Outcome, String> {
        let Some(checkout) = policy.initialization_lease(common, path)? else {
            return Ok(Outcome::Retained("checkout initialization is busy".into()));
        };
        let inventory = r.inventory(root)?;
        if !inventory.contains(row) || nested_checkout(&inventory, path) {
            return Err("registration changed or contains a nested checkout".into());
        }
        if row.contains_key("locked") {
            return Ok(Outcome::Retained("locked registration".into()));
        }
        if row.contains_key("prunable") {
            if named {
                return recover_registration(
                    r,
                    root,
                    common,
                    path,
                    row,
                    policy,
                    coordinator,
                    &checkout,
                    item,
                );
            }
            return Ok(Outcome::Retained(
                "prunable registration requires named recovery".into(),
            ));
        }
        let (id, detached) =
            attached_identity(common, path, row, |path| r.checkout_identity(path))?;
        let pointer = path.join(".git");
        for marker in [
            "MERGE_HEAD",
            "CHERRY_PICK_HEAD",
            "REVERT_HEAD",
            "rebase-merge",
            "rebase-apply",
            "BISECT_START",
            "sequencer",
            "index.lock",
        ] {
            if id
                .metadata
                .join(marker)
                .try_exists()
                .map_err(|e| e.to_string())?
            {
                return Ok(Outcome::Retained(format!("unfinished operation: {marker}")));
            }
        }
        if !allocation_released(
            r,
            root,
            &id.metadata,
            Some(&id.branch),
            &id.head,
            policy,
            named,
        )? {
            return Ok(Outcome::Retained(format!(
                "unfinished operation: {ALLOCATION_PENDING}"
            )));
        }
        let eligible = if named {
            true
        } else {
            let now = now_seconds()?;
            let timestamp = r
                .text(path, &["show", "-s", "--format=%ct", &id.head])?
                .trim()
                .parse::<u64>()
                .map_err(|e| e.to_string())?;
            if age_floor != 0
                && super::clean_lanes_expired(now, timestamp, age_floor)
                && !super::clean_lanes_expired(now, timestamp, policy.maximum_age_seconds)
            {
                return Ok(Outcome::Retained(HOST_AGE_RETAINED.into()));
            }
            super::clean_lanes_expired(now, timestamp, policy.maximum_age_seconds.max(age_floor))
        };
        if !eligible {
            return Ok(Outcome::Retained(AGE_RETAINED.into()));
        }
        // Git can suppress modified files marked assume-unchanged or skip-worktree.
        let limit = policy
            .index_observation_limit_bytes
            .unwrap_or(r.config.output_limit_bytes);
        if limit == 0 || limit > 64 * 1024 * 1024 {
            return Err("invalid Git index observation limit".into());
        }
        let flags = r.index_observation(path, &["ls-files", "-v", "-z"], limit)?;
        if flags
            .split(|b| *b == 0)
            .any(|record| record.first().is_some_and(|c| *c != b'H'))
        {
            return Ok(Outcome::Retained(
                "index contains hidden, unmerged, or sparse paths".into(),
            ));
        }
        let other = r.git(
            path,
            &[
                "-c",
                "core.fsmonitor=false",
                "status",
                "--porcelain=v1",
                "-z",
                "--untracked-files=all",
                "--ignore-submodules=none",
            ],
        )?;
        if !other.is_empty() {
            return Ok(Outcome::Retained(
                "pending tracked or untracked source".into(),
            ));
        }
        let custody =
            crate::document::no_symlink_parents(common, "chrono-worktree-retained-files.git")?;
        let files = match ignored_files(r, path, &policy.retained_ignored_directories, limit) {
            Ok(observation) => observation,
            Err(reason)
                if reason.starts_with("ignored file requires preservation")
                    || reason.starts_with("ignored path needs its original checkout") =>
            {
                return Ok(Outcome::Retained(reason));
            }
            Err(error) => return Err(error),
        };
        // Preview checks the same declared ignored paths without creating a custody
        // repository, retaining refs, journaling intent or calling Git removal.
        if preview {
            coordinator.stable()?;
            checkout.stable()?;
            return Ok(Outcome::WouldRemove);
        }
        let original = store_ignored(r, path, &custody, files)?;
        if let Some(tree) = &original {
            let reference = format!("refs/chrono-worktree/retained-ignored/{tree}");
            retain_ref(r, &custody, &reference, tree)?;
            item["retained_ignored_repository"] = json!(custody);
            item["retained_ignored_ref"] = json!(reference);
        }
        let retained_head = if detached {
            let name = format!("refs/chrono-worktree/retained-head/{}", id.head);
            retain_ref(r, root, &name, &id.head)?;
            name
        } else {
            id.branch.clone()
        };
        // A checkout-private HEAD reflog vanishes with the registration. Keep
        // locally unique past tips when the current retained head cannot reach them.
        let reflog = r.text(path, &["reflog", "show", "--format=%H", "HEAD"])?;
        let unique: BTreeSet<_> = reflog.lines().collect();
        for oid in unique {
            crate::facts::full_oid(oid)?;
            if oid == id.head {
                continue;
            }
            let relation = r.command(root, &["merge-base", "--is-ancestor", oid, &id.head])?;
            match relation.exit_code {
                0 => (),
                1 => retain_ref(
                    r,
                    root,
                    &format!("refs/chrono-worktree/retained-head/{oid}"),
                    oid,
                )?,
                _ => return Err("could not verify reflog retention".into()),
            }
        }
        let stable = r.checkout_identity(path)?;
        let attached =
            id.head == stable.head && id.branch == stable.branch && id.metadata == stable.metadata;
        let pending = {
            let files = ignored_files(r, path, &policy.retained_ignored_directories, limit)?;
            original != store_ignored(r, path, &custody, files)?
        };
        let leased = coordinator.stable().is_ok() && checkout.stable().is_ok();
        if !super::host_removal_allowed(eligible, leased, attached, pending) {
            return Err("pending source, changed lease or changed attachment".into());
        }
        if !allocation_released(
            r,
            root,
            &stable.metadata,
            Some(&stable.branch),
            &stable.head,
            policy,
            named,
        )? {
            return Ok(Outcome::Retained(format!(
                "unfinished operation: {ALLOCATION_PENDING}"
            )));
        }
        let relative = path.to_str().ok_or("non-UTF8 checkout")?;
        let stamp = RemovalIntent::new(
            path,
            &id.metadata,
            &id.head,
            &retained_head,
            item["retained_ignored_ref"].as_str(),
        )?;
        stamp.save(&id.metadata)?;
        let timeout = policy
            .removal_timeout_seconds
            .unwrap_or(r.config.timeout_seconds);
        if let Err(error) = r.remove_host_checkout(root, relative, timeout) {
            item["git_directory"] = json!(id.metadata);
            item["git_pointer_exists"] = json!(pointer.try_exists().ok());
            item["retained_head_ref"] = json!(retained_head);
            item["registration"] = json!(r.inventory(root).ok().and_then(|rows| {
                rows.into_iter()
                    .find(|entry| entry.get("worktree") == row.get("worktree"))
            }));
            return Err(error);
        }
        if path.try_exists().map_err(|e| e.to_string())?
            || r.inventory(root)?.iter().any(|row| {
                row.get("worktree")
                    .is_some_and(|p| PathBuf::from(p) == path)
            })
            || r.oid(root, &retained_head)? != id.head
        {
            return Err("removal or retained branch could not be confirmed".into());
        }
        Ok(Outcome::Removed)
    }

    const INTENT: &str = "chrono-worktree-host-removal.json";

    #[derive(serde::Serialize, serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RemovalIntent {
        path: PathBuf,
        head: String,
        retained_head: String,
        ignored_ref: Option<String>,
        checkout_identity: (u64, u64),
        registration_identity: (u64, u64),
    }

    fn directory_identity(path: &Path) -> Result<(u64, u64), String> {
        let meta = path.symlink_metadata().map_err(|e| e.to_string())?;
        if !meta.is_dir() {
            return Err("expected physical checkout directory".into());
        }
        Ok((meta.dev(), meta.ino()))
    }

    impl RemovalIntent {
        fn new(
            path: &Path,
            metadata: &Path,
            head: &str,
            retained_head: &str,
            ignored_ref: Option<&str>,
        ) -> Result<Self, String> {
            Ok(Self {
                path: path.to_owned(),
                head: head.to_owned(),
                retained_head: retained_head.to_owned(),
                ignored_ref: ignored_ref.map(str::to_owned),
                checkout_identity: directory_identity(path)?,
                registration_identity: directory_identity(metadata)?,
            })
        }

        fn save(&self, metadata: &Path) -> Result<(), String> {
            let path = crate::document::no_symlink_parents(metadata, INTENT)?;
            let mut file = tempfile::NamedTempFile::new_in(metadata).map_err(|e| e.to_string())?;
            serde_json::to_writer(file.as_file_mut(), self).map_err(|e| e.to_string())?;
            file.as_file().sync_all().map_err(|e| e.to_string())?;
            file.persist(path).map_err(|e| e.to_string())?;
            Ok(())
        }
    }

    /// A failed native removal can unlink .git before it finishes deleting the
    /// payload. Preserve every remaining byte and let Git remove only the now
    /// absent worktree registration. A prunable row alone never authorizes this.
    fn recover_registration(
        r: &mut Runner,
        root: &Path,
        common: &Path,
        path: &Path,
        row: &Row,
        policy: &Policy,
        coordinator: &Lease,
        checkout: &Lease,
        item: &mut Value,
    ) -> Result<Outcome, String> {
        let refused = |reason: &str| Ok(Outcome::Retained(reason.into()));
        let parent = path.parent().ok_or("checkout has no physical parent")?;
        if parent.canonicalize().map_err(|e| e.to_string())? != parent {
            return refused("checkout parent changed");
        }
        let residue = match path.symlink_metadata() {
            Ok(m) if m.is_dir() => true,
            Ok(_) => return refused("checkout is not a physical directory"),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => return Err(e.to_string()),
        };
        let pointer = path.join(".git");
        match pointer.symlink_metadata() {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Ok(_) => return refused("checkout contains a Git pointer or replacement repository"),
            Err(e) => return Err(e.to_string()),
        }
        let Some(metadata) = linked_admin(common, &pointer)? else {
            return refused("registration backlink must uniquely identify this checkout");
        };
        let metadata = metadata.as_path();
        let intent_path = crate::document::no_symlink_parents(metadata, INTENT)?;
        let bytes = match std::fs::read(&intent_path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return refused("registration has no interrupted host removal");
            }
            Err(e) => return Err(e.to_string()),
        };
        let intent: RemovalIntent = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
        if intent.path != path
            || intent.registration_identity != directory_identity(metadata)?
            || (residue && intent.checkout_identity != directory_identity(path)?)
        {
            return refused("interrupted removal identifies a different checkout");
        }
        let native_common = r.text(
            metadata,
            &["rev-parse", "--path-format=absolute", "--git-common-dir"],
        )?;
        let head = row.get("HEAD").ok_or("registration has no HEAD")?;
        let branch = row.get("branch");
        if Path::new(native_common.trim_end()) != common || r.oid(metadata, "HEAD")? != *head {
            return refused("registered source identity changed");
        }
        let observed = r.command(metadata, &["symbolic-ref", "--quiet", "HEAD"])?;
        let retained = match (branch, observed.exit_code) {
            (Some(branch), 0)
                if branch.starts_with("refs/heads/") && observed.stdout.trim_end() == branch =>
            {
                branch.clone()
            }
            (None, 1) if row.contains_key("detached") => {
                format!("refs/chrono-worktree/retained-head/{head}")
            }
            _ => return refused("registered branch differs from its metadata"),
        };
        if intent.head != *head
            || intent.retained_head != retained
            || r.oid(root, &retained)? != *head
        {
            return refused("registered HEAD needs its retained reference");
        }
        if let Some(reference) = &intent.ignored_ref {
            let tree = reference
                .strip_prefix("refs/chrono-worktree/retained-ignored/")
                .ok_or("invalid retained ignored tree")?;
            crate::facts::full_oid(tree)?;
            let custody =
                crate::document::no_symlink_parents(common, "chrono-worktree-retained-files.git")?;
            if r.oid(&custody, reference)? != tree {
                return Err("ignored tree retention changed".into());
            }
            item["retained_ignored_repository"] = json!(custody);
            item["retained_ignored_ref"] = json!(reference);
        }
        // Even an interrupted index transaction is retained in the original
        // registration until its owner has completed it.
        for name in [
            "index.lock",
            "MERGE_HEAD",
            "CHERRY_PICK_HEAD",
            "REVERT_HEAD",
            "rebase-merge",
            "rebase-apply",
            "BISECT_START",
            "sequencer",
        ] {
            if metadata
                .join(name)
                .try_exists()
                .map_err(|e| e.to_string())?
            {
                return refused("checkout metadata contains an unfinished operation");
            }
        }
        if !allocation_released(
            r,
            root,
            metadata,
            branch.map(String::as_str),
            head,
            policy,
            true,
        )? {
            return refused("checkout metadata contains an unfinished allocation");
        }
        // Preserve the entire administration directory as well: the index and
        // HEAD reflog can contain work that a branch reference does not cover.
        let keeper = tempfile::Builder::new()
            .prefix(".chrono-worktree-recovery-")
            .tempdir_in(parent)
            .map_err(|e| e.to_string())?
            .keep();
        item["recovery_directory"] = json!(keeper);
        copy_metadata(metadata, &keeper.join("git-metadata"))?;
        if !r.inventory(root)?.contains(row) || r.oid(metadata, "HEAD")? != *head {
            return Err("registration changed during metadata preservation".into());
        }
        coordinator.stable()?;
        checkout.stable()?;
        if residue {
            if !matches!(pointer.symlink_metadata(),Err(e) if e.kind()==std::io::ErrorKind::NotFound)
                || directory_identity(path)? != intent.checkout_identity
            {
                return Err("checkout changed before preservation".into());
            }
            std::fs::rename(path, keeper.join("checkout")).map_err(|e| e.to_string())?;
        }
        let pending_source =
            !matches!(path.symlink_metadata(), Err(e) if e.kind()==std::io::ErrorKind::NotFound);
        let leased = coordinator.stable().is_ok() && checkout.stable().is_ok();
        let attached = r.inventory(root)?.contains(row)
            && r.oid(metadata, "HEAD")? == *head
            && directory_identity(metadata)? == intent.registration_identity;
        if !super::host_removal_allowed(true, leased, attached, pending_source) {
            return Err("checkout or registration changed before unregistering".into());
        }
        let relative = path.to_str().ok_or("non-UTF8 checkout")?;
        r.git(root, &["worktree", "remove", "--", relative])?;
        if r.inventory(root)?
            .iter()
            .any(|entry| entry.get("worktree") == row.get("worktree"))
            || r.oid(root, &retained)? != *head
        {
            return Err("registration recovery could not be confirmed".into());
        }
        Ok(Outcome::Removed)
    }

    fn copy_metadata(source: &Path, destination: &Path) -> Result<(), String> {
        std::fs::create_dir(destination).map_err(|e| e.to_string())?;
        for entry in std::fs::read_dir(source).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let target = destination.join(entry.file_name());
            let file_type = entry.file_type().map_err(|e| e.to_string())?;
            if file_type.is_dir() {
                copy_metadata(&entry.path(), &target)?;
            } else if file_type.is_file() {
                std::fs::copy(entry.path(), target).map_err(|e| e.to_string())?;
            } else {
                return Err("checkout metadata contains a non-regular path".into());
            }
        }
        Ok(())
    }

    fn retain_ref(r: &mut Runner, root: &Path, reference: &str, oid: &str) -> Result<(), String> {
        let exists = r.command(root, &["show-ref", "--verify", "--quiet", reference])?;
        match exists.exit_code {
            0 => (),
            1 => {
                r.git(
                    root,
                    &[
                        "update-ref",
                        "--no-deref",
                        reference,
                        oid,
                        &"0".repeat(oid.len()),
                    ],
                )?;
            }
            _ => return Err("could not inspect retained ref".into()),
        }
        if r.command(root, &["symbolic-ref", "--quiet", reference])?
            .exit_code
            != 1
            || r.oid(root, reference)? != oid
        {
            return Err("retention ref identity changed".into());
        }
        Ok(())
    }

    #[derive(Default)]
    pub(crate) struct Directory {
        entries: BTreeMap<String, (String, String)>,
        directories: BTreeMap<String, Directory>,
    }

    impl Directory {
        pub(crate) fn insert(&mut self, path: &str, mode: &str, oid: &str) -> Result<(), String> {
            if let Some((first, rest)) = path.split_once('/') {
                return self
                    .directories
                    .entry(first.to_owned())
                    .or_default()
                    .insert(rest, mode, oid);
            }
            if self
                .entries
                .insert(path.to_owned(), (mode.to_owned(), oid.to_owned()))
                .is_some()
            {
                return Err("duplicate retained file".into());
            }
            Ok(())
        }

        pub(crate) fn store(self, r: &mut Runner, path: &Path) -> Result<String, String> {
            let mut input = Vec::new();
            for (name, (mode, oid)) in self.entries {
                input.extend_from_slice(format!("{mode} blob {oid}\t{name}\0").as_bytes());
            }
            for (name, dir) in self.directories {
                let oid = dir.store(r, path)?;
                input.extend_from_slice(format!("040000 tree {oid}\t{name}\0").as_bytes());
            }
            let result = r.input(path, &["mktree", "-z"], &input)?;
            if result.exit_code != 0 {
                return Err(format!(
                    "could not store retained file tree: {}",
                    result.stderr
                ));
            }
            let oid = result.stdout.trim();
            crate::facts::full_oid(oid)?;
            Ok(oid.to_owned())
        }
    }

    fn ignored_files(
        r: &mut Runner,
        path: &Path,
        roots: &[String],
        limit: usize,
    ) -> Result<Vec<(String, &'static str)>, String> {
        use std::os::unix::fs::PermissionsExt;
        for root in roots {
            crate::document::relative_path(root)?;
        }
        let data = r.index_observation(
            path,
            &[
                "ls-files",
                "--others",
                "--ignored",
                "--exclude-standard",
                "-z",
            ],
            limit,
        )?;
        let text = std::str::from_utf8(&data)
            .map_err(|_| "ignored path is not UTF-8; checkout retained")?;
        let mut files = Vec::new();
        for name in text.split_terminator('\0') {
            if !roots
                .iter()
                .any(|prefix| Path::new(name).starts_with(prefix))
            {
                return Err(format!(
                    "ignored file requires preservation in the checkout: {name}"
                ));
            }
            let file = crate::document::no_symlink_parents(path, name)?;
            let metadata = file.symlink_metadata().map_err(|e| e.to_string())?;
            if !metadata.is_file() {
                return Err(format!("ignored path needs its original checkout: {name}"));
            }
            files.push((
                name.to_owned(),
                if metadata.permissions().mode() & 0o111 != 0 {
                    "100755"
                } else {
                    "100644"
                },
            ));
        }
        Ok(files)
    }

    fn store_ignored(
        r: &mut Runner,
        path: &Path,
        custody: &Path,
        files: Vec<(String, &'static str)>,
    ) -> Result<Option<String>, String> {
        if files.is_empty() {
            return Ok(None);
        }
        // Ignored bytes belong to this clone. The host repository's refs and
        // transport never have access to this independent object database.
        if !custody.try_exists().map_err(|e| e.to_string())? {
            let format = r.text(path, &["rev-parse", "--show-object-format"])?;
            let custody_path = custody.to_str().ok_or("non-UTF8 local custody path")?;
            r.git(
                path,
                &[
                    "init",
                    "--bare",
                    "--template=",
                    &format!("--object-format={}", format.trim()),
                    "--",
                    custody_path,
                ],
            )?;
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(custody, std::fs::Permissions::from_mode(0o700))
                .map_err(|e| e.to_string())?;
        }
        let actual = r.text(custody, &["rev-parse", "--absolute-git-dir"])?;
        if Path::new(actual.trim_end()) != custody
            || r.text(custody, &["rev-parse", "--is-bare-repository"])?
                .trim()
                != "true"
        {
            return Err("ignored custody must be its own bare local repository".into());
        }
        let mut tree = Directory::default();
        for batch in files.chunks(64) {
            let mut argv = vec!["hash-object", "-w", "--no-filters", "--"];
            let paths = batch
                .iter()
                .map(|(name, _)| path.join(name))
                .collect::<Vec<_>>();
            for file in &paths {
                argv.push(file.to_str().ok_or("non-UTF8 ignored file")?);
            }
            let result = r.text(custody, &argv)?;
            let ids: Vec<_> = result.lines().collect();
            if ids.len() != batch.len() {
                return Err("ignored blob count mismatch".into());
            }
            for ((name, mode), oid) in batch.iter().zip(ids) {
                crate::facts::full_oid(oid)?;
                tree.insert(name, mode, oid)?;
            }
        }
        Ok(Some(tree.store(r, custody)?))
    }
}
