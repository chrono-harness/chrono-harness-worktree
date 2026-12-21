#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::*;

verus! {
pub fn legacy_inventory<T,F>(empty_names:bool,inventory:F) -> (out:Result<Option<Vec<T>>,String>)
    where F:FnOnce()->Result<Vec<T>,String>,
    requires !empty_names ==> inventory.requires(()),
    ensures if empty_names { out==Ok(None) } else {
        match out {
            Ok(None)=>false,
            Ok(Some(rows))=>rows.len()>0 && inventory.ensures((),Ok(rows)),
            Err(e)=>inventory.ensures((),Err(e)) ||
                (e@=="empty worktree inventory"@ && exists|rows:Vec<T>| #[trigger] inventory.ensures((),Ok(rows)) && rows.len()==0),
        }
    },
{
    if empty_names { return Ok(None); }
    let rows=inventory()?;
    if rows.len()==0 { return Err("empty worktree inventory".to_string()); }
    Ok(Some(rows))
}

/// Only a due checkout with two stable leases and a revalidated
/// registration can proceed through pointer repair to Git removal.
pub fn guarded_disposal<C,L,V,P,D>(due:bool,coordinator:C,checkout:L,verify:V,repair:P,remove:D)
    -> (out:Disposition)
    where C:FnOnce()->Result<(),String>,L:FnOnce()->Result<(),String>,V:FnOnce()->Result<(),String>,
        P:FnOnce()->Result<(),String>,D:FnOnce()->Disposition,
    requires coordinator.requires(()),checkout.requires(()),verify.requires(()),repair.requires(()),remove.requires(()),
    ensures if !due { out==Ok(("retained","head_not_older_than_6h")) } else {
        (out.is_err() && coordinator.ensures((),Err(out->Err_0))) ||
        (coordinator.ensures((),Ok(())) && (
            (out.is_err() && checkout.ensures((),Err(out->Err_0))) ||
            (checkout.ensures((),Ok(())) && (
                (out.is_err() && verify.ensures((),Err(out->Err_0))) ||
                (verify.ensures((),Ok(())) && (
                    (out.is_err() && repair.ensures((),Err(out->Err_0))) ||
                    (repair.ensures((),Ok(())) && remove.ensures((),out))
                ))
            ))
        ))
    },
{
    if !due { return Ok(("retained","head_not_older_than_6h")); }
    coordinator()?;
    checkout()?;
    verify()?;
    repair()?;
    remove()
}

pub fn explicit_item(named:bool,result:Disposition) -> (out:(&'static str,String,bool,bool))
    ensures match result {
        Ok((state,reason))=>out.1@==reason@ && !out.3 &&
            if state@=="removed"@ { out.0@=="removed"@ && !out.2 }
            else if named { out.0@=="identity_refused"@ && out.2 }
            else { out.0@=="skipped"@ && !out.2 },
        Err(e)=>out.1==e && if named && super::identity_refusal(e@) {
            out.0@=="identity_refused"@ && out.2 && !out.3
        } else { out.0@=="failed"@ && !out.2 && out.3 },
    },
{
    match result {
        Ok((state,reason)) if state=="removed"=>("removed",reason.to_string(),false,false),
        Ok((_,reason)) if named=>("identity_refused",reason.to_string(),true,false),
        Ok((_,reason))=>("skipped",reason.to_string(),false,false),
        Err(e) if named && super::refused_identity(e.as_str())=>("identity_refused",e,true,false),
        Err(e)=>("failed",e,false,true),
    }
}

pub fn consume_request<F>(dev:u64,ino:u64,read:Result<Option<(u64,u64)>,String>,unlink:F)
    -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires unlink.requires(()),
    ensures match read {
        Err(e)=>out==Err(e),
        Ok(None)=>out==Ok(()),
        Ok(Some((d,i)))=>if dev==d && ino==i { unlink.ensures((),out) }
            else { out.is_err() && out->Err_0@=="queued event identity changed"@ },
    },
{
    let (d,i)=match read? {Some(pair)=>pair,None=>return Ok(())};
    if d!=dev || i!=ino { return Err("queued event identity changed".to_string()); }
    unlink()
}

pub fn settle_requests<L,C>(code:u64,count:usize,stable:L,consume:C)
    -> (out:Result<(&'static str,usize),String>)
    where L:FnOnce()->Result<(),String>,C:FnOnce()->Result<(),String>,
    requires stable.requires(()),code==0 ==> consume.requires(()),
    ensures (out.is_err() && stable.ensures((),Err(out->Err_0))) ||
        (stable.ensures((),Ok(())) && if code!=0 { out==Ok(("failed",0usize)) }
            else { match out {
                Ok(pair)=>pair==("succeeded",count) && consume.ensures((),Ok(())),
                Err(e)=>consume.ensures((),Err(e)),
            }}),
{
    stable()?;
    if code!=0 { return Ok(("failed",0)); }
    consume()?;
    Ok(("succeeded",count))
}

pub fn maintenance_output<T>(result:Result<(bool,T),T>,empty:T) -> (out:(u8,T,T))
    ensures out==match result {
        Ok((failed,value))=>(if failed {1u8} else {0u8},value,empty),
        Err(error)=>(1u8,empty,error),
    },
{
    match result {
        Ok((failed,value))=>(if failed {1} else {0},value,empty),
        Err(error)=>(1,empty,error),
    }
}

pub type Disposition=Result<(&'static str,&'static str),String>;

pub fn leased_disposition<L,F>(lease:Option<L>,operate:F) -> (out:Disposition)
    where F:FnOnce(L)->Disposition,
    requires lease.is_some() ==> operate.requires((lease.unwrap(),)),
    ensures match lease {
        None=>out==Ok(("retained","initialization_in_progress")),
        Some(l)=>operate.ensures((l,),out),
    },
{
    match lease { None=>Ok(("retained","initialization_in_progress")), Some(l)=>operate(l) }
}

pub fn legacy_identity<T,N,H>(primary:bool,main:bool,registered:bool,nested:N,observe:H)
    -> (out:Result<T,String>)
    where N:FnOnce()->bool,H:FnOnce()->Result<T,String>,
    requires nested.requires(()),observe.requires(()),
    ensures if !primary || main || !registered { out.is_err() && out->Err_0@=="repository_identity"@ }
        else { (nested.ensures((),true) && out.is_err() && out->Err_0@=="nested_worktree"@) ||
            (nested.ensures((),false) && observe.ensures((),out)) },
{
    if !primary || main || !registered { return Err("repository_identity".to_string()); }
    if nested() { return Err("nested_worktree".to_string()); }
    observe()
}

pub fn legacy_due<F>(clock:Option<(u64,bool)>,cutoff:u64,timestamp:F) -> (out:Result<bool,String>)
    where F:FnOnce()->Result<u64,String>,
    requires clock.is_some() ==> timestamp.requires(()),
    ensures match clock {
        None=>out==Ok(true),
        Some((now,fraction))=>(out.is_err() && timestamp.ensures((),Err(out->Err_0))) ||
            exists|t:u64| #[trigger] timestamp.ensures((),Ok(t)) &&
                out==Ok(now>t+cutoff || (now==t+cutoff && fraction)),
    },
{
    match clock {
        None=>Ok(true),
        Some((now,fraction))=>Ok(preview_lanes_expired(now,fraction,timestamp()?,cutoff)),
    }
}

pub fn repair_pointer<P,W,C>(directory:bool,present:P,write:W,check:C) -> (out:Result<(),String>)
    where P:FnOnce()->Result<bool,String>, W:FnOnce()->Result<(),String>, C:FnOnce()->Result<(),String>,
    requires present.requires(()),write.requires(()),check.requires(()),
    ensures if !directory { out==Ok(()) } else {
        (out.is_err() && present.ensures((),Err(out->Err_0))) ||
        (present.ensures((),Ok(true)) && out==Ok(())) ||
        (present.ensures((),Ok(false)) && ((out.is_err() && write.ensures((),out)) ||
            (write.ensures((),Ok(())) && check.ensures((),out))))
    },
{
    if !directory || present()? { return Ok(()); }
    write()?;
    check()
}

pub fn legacy_delete<T,U>(named:bool,force:bool,timed:T,unlimited:U) -> (out:Result<(),String>)
    where T:FnOnce(u64)->Result<(),String>,U:FnOnce()->Result<(),String>,
    requires timed.requires((1800u64,)),unlimited.requires(()),
    ensures if named && !force { timed.ensures((1800u64,),out) } else { unlimited.ensures((),out) },
{
    if named && !force { timed(1800) } else { unlimited() }
}

pub fn removal_confirmed<F>(named:bool,present:bool,registered:F) -> (out:Disposition)
    where F:FnOnce()->Result<bool,String>,
    requires !present ==> registered.requires(()),
    ensures match out {
        Ok((state,reason))=>!present && registered.ensures((),Ok(false)) && state@=="removed"@ &&
            reason@==if named {"requested_by_name"@} else {"head_older_than_6h"@},
        Err(e)=>(!present && registered.ensures((),Err(e))) ||
            (e@=="registration_changed"@ && (present || registered.ensures((),Ok(true)))),
    },
{
    if present || registered()? { return Err("registration_changed".to_string()); }
    Ok(("removed",if named {"requested_by_name"} else {"head_older_than_6h"}))
}

/// Git records commits in whole seconds, but the preview's clock can be
/// between two seconds. At the cutoff, any elapsed fraction is significant.
pub fn preview_lanes_expired(now: u64, between_seconds: bool, head: u64, cutoff: u64) -> (expired: bool)
    ensures expired == (now as int - head as int > cutoff as int
        || (between_seconds && now as int - head as int == cutoff as int)),
{
    super::clean_lanes_expired(now, head, cutoff)
        || (between_seconds && now >= head && now - head == cutoff)
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy)]
pub(super) enum LegacySelection {
    Expired(std::time::Duration),
    Named { force: bool },
}

// Explicit cleanup and the queue worker share identity checks and physical disposal.
// Only the worker owns requests and writes the maintenance status.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 06230afdb83d7b9fa52a62155e19e580b00386ec05ba9b0bb6a52a010e34fcbe Use leased_disposition to retain busy initializations or pass the actual checkout lease to disposal.
fn legacy_disposition(
    main: &Path,
    common: &Path,
    policy: &Policy,
    coordinator: &Lease,
    row: &Row,
    selection: LegacySelection,
) -> Result<(&'static str, &'static str), String> {
    let path = Path::new(&row["worktree"]);
    leased_disposition(policy.initialization_lease(common, path)?, |checkout| {
        dispose_registered(main, common, coordinator, &checkout, row, selection)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f73e52f17a8e8f1bf5bbd5b3cc07d015a47c72ac37644180e12c4bc34902d6f Bind inventory, clock, locks, pointer repair, Git and filesystem observations to legacy_identity, legacy_due, guarded_disposal, repair_pointer, legacy_delete and removal_confirmed.
pub(super) fn dispose_registered(
    main: &Path,
    common: &Path,
    coordinator: &Lease,
    checkout: &Lease,
    row: &Row,
    selection: LegacySelection,
) -> Result<(&'static str, &'static str), String> {
    use std::io::Write;
    let path = Path::new(&row["worktree"]);
    let check = |expected: &Row| -> Result<&str, String> {
        let inventory = read_inventory(main)?;
        let primary = inventory
            .first()
            .and_then(|entry| entry.get("worktree"))
            .is_some_and(|p| Path::new(p) == main);
        legacy_identity(
            primary,
            path == main,
            primary && path != main && inventory.iter().skip(1).any(|entry| entry == expected),
            || nested_checkout(&inventory, path),
            || preview_head(common, path, row),
        )
    };
    let head = check(row)?;
    let (clock, force) = match selection {
        LegacySelection::Expired(now) => (Some((now.as_secs(), now.subsec_nanos() != 0)), false),
        LegacySelection::Named { force } => (None, force),
    };
    let due = legacy_due(clock, SIX_HOURS, || {
        read_git(main, &["show", "-s", "--format=%ct", head])?
            .trim()
            .parse::<u64>()
            .map_err(|e| e.to_string())
    })?;
    guarded_disposal(
        due,
        || coordinator.stable(),
        || checkout.stable(),
        || check(row).map(|_| ()),
        || {
            let pointer = path.join(".git");
            repair_pointer(
                path.is_dir(),
                || pointer.try_exists().map_err(|e| e.to_string()),
                || {
                    let admin = linked_admin(common, &pointer)?.ok_or("git_backlink")?;
                    let mut rebuilt = std::fs::OpenOptions::new()
                        .write(true)
                        .create_new(true)
                        .open(&pointer)
                        .map_err(|e| e.to_string())?;
                    writeln!(rebuilt, "gitdir: {}", admin.display()).map_err(|e| e.to_string())?;
                    Ok(())
                },
                || {
                    // Repair removes Git's "prunable" observation. Recheck every other
                    // field, including HEAD, branch, lock and worktree path.
                    let mut repaired = row.clone();
                    repaired.remove("prunable");
                    check(&repaired).map(|_| ())
                },
            )
        },
        || {
            let args = [
                "--no-replace-objects",
                "worktree",
                "remove",
                "--force",
                "--force",
                "--",
                &row["worktree"],
            ];
            legacy_delete(
                clock.is_none(),
                force,
                |timeout| {
                    crate::publication::bootstrap_git_with_timeout(main, &args, Some(timeout))
                        .map(|_| ())
                },
                || {
                    let mut command = std::process::Command::new("git");
                    command
                        .current_dir(main)
                        .env_clear()
                        .env("PATH", std::env::var_os("PATH").ok_or("missing PATH")?)
                        .args(args);
                    crate::process_fds::forward_command(&mut command, &[])?;
                    let removed = command.output().map_err(|e| e.to_string())?;
                    if !removed.status.success() {
                        return Err(String::from_utf8_lossy(&removed.stderr)
                            .trim_end()
                            .to_owned());
                    }
                    Ok(())
                },
            )?;
            removal_confirmed(
                clock.is_none(),
                path.try_exists().map_err(|e| e.to_string())?,
                || {
                    Ok(read_inventory(main)?
                        .iter()
                        .any(|entry| entry.get("worktree") == row.get("worktree")))
                },
            )
        },
    )
}

// Resolve the calling checkout before removing any registration. A linked
// checkout may itself have been selected. The coordinator survives the batch.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8521a307f980c07f7840273ee2ee154f97b94d4eeec6bb45e3cebe7a201a24a7 Bind legacy_inventory, select, cleanup_authority, explicit_item and round_items to native Git selection, policy, leases and JSON.
pub(super) fn legacy_explicit(
    root: &Path,
    names: Option<&str>,
    base: Option<&str>,
    force: bool,
) -> Result<Value, String> {
    let rows = match legacy_inventory(
        names.is_some_and(|s| s.split_whitespace().next().is_none()),
        || read_inventory(root),
    ) {
        Ok(None) => return Ok(json!({"status":"failed","classified_exit":64,"items":[]})),
        Ok(Some(rows)) => rows,
        Err(reason) => {
            let Some(names) = names else {
                return Err(reason);
            };
            let mut seen = BTreeSet::new();
            let items = names.split_whitespace()
                .filter(|name| seen.insert(*name))
                .map(|name| json!({"name":name,"path":null,"outcome":"inventory_unavailable","reason":reason}))
                .collect::<Vec<_>>();
            return Ok(json!({"status":"failed","classified_exit":69,"items":items}));
        }
    };
    let main = Path::new(&rows[0]["worktree"]);
    let mut report = json!({"status":"failed"});
    let selected = match select(&rows, main, main, names, &mut report) {
        Ok(targets) => targets,
        Err(_) => return Ok(report),
    };
    let selection = if let Some(base) = base {
        let anchor = read_git(
            main,
            &[
                "rev-parse",
                "--verify",
                "--end-of-options",
                &format!("{base}^{{commit}}"),
            ],
        )?;
        crate::facts::full_oid(anchor.trim_end())?;
        LegacySelection::Expired(
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(|e| e.to_string())?,
        )
    } else {
        LegacySelection::Named { force }
    };
    let common = PathBuf::from(
        read_git(
            main,
            &["rev-parse", "--path-format=absolute", "--git-common-dir"],
        )?
        .trim_end_matches('\n'),
    );
    let (configuration, _) = committed_configuration(main)?;
    let policy = super::super::cleanup_authority(
        configuration.automatic_cleanup.is_some(),
        configuration.allocation,
    )?;
    let coordinator = policy.wait_for_coordinator(&common)?;
    let (items, code) = super::super::round_items((), selected.len(), names.is_some(), |(), i| {
        let row = selected[i];
        let result = legacy_disposition(main, &common, &policy, &coordinator, row, selection);
        let (state, reason, refused, failed) = explicit_item(names.is_some(), result);
        (
            (),
            json!({"path":row["worktree"],"outcome":state,"reason":reason}),
            refused,
            failed,
        )
    });
    coordinator.stable()?;
    Ok(
        json!({"status":if code == 0 {"cleaned"} else {"failed"},"items":items,"classified_exit":code}),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5e24b4c6bf889c969aae2e835de18806c3c72d5bb3504691cc2eba4e0f390186 Feed inventory and lease observations to round_items, settle_requests, event_pass and consume_request before persisting the native JSON status.
fn legacy_maintenance(root: &Path) -> Result<Value, String> {
    use std::fs;
    use std::io::Write;
    use std::os::unix::fs::DirBuilderExt;
    let main = PathBuf::from(primary_checkout(root)?);
    let common = PathBuf::from(
        read_git(
            &main,
            &["rev-parse", "--path-format=absolute", "--git-common-dir"],
        )?
        .trim_end_matches('\n'),
    );
    let state = queue_for_checkout(&main)?;
    let (configuration, _) = committed_configuration(&main)?;
    let policy = configuration
        .allocation
        .ok_or("host allocation policy is missing")?;
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&state)
        .map_err(|e| e.to_string())?;
    let Some(coordinator) = policy.coordinator_lease(&common)? else {
        return Ok(json!({"event":"worktree_maintenance","status":"busy","requests_consumed":0}));
    };
    let directory = crate::document::no_symlink_parents(&state, "requests")?;
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&directory)
        .map_err(|e| e.to_string())?;
    let mut requests = Vec::new();
    for entry in fs::read_dir(&directory).map_err(|e| e.to_string())? {
        let path = entry.map_err(|e| e.to_string())?.path();
        let identity = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        requests.push((path, identity.dev(), identity.ino()));
    }
    let rows = read_inventory(&main)?;
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?;
    let (items, code) =
        super::super::round_items((), rows.len().saturating_sub(1), false, |(), i| {
            let row = &rows[i + 1];
            let outcome = legacy_disposition(
                &main,
                &common,
                &policy,
                &coordinator,
                row,
                LegacySelection::Expired(now),
            );
            let failed = outcome.is_err();
            let item = match outcome {
                Ok((outcome, reason)) => {
                    json!({"path":row["worktree"],"outcome":outcome,"reason":reason})
                }
                Err(error) => json!({"path":row["worktree"],"outcome":"failed","reason":error}),
            };
            ((), item, false, failed)
        });
    let (status, consumed) = settle_requests(
        code,
        requests.len(),
        || coordinator.stable(),
        || {
            super::super::event_pass(&requests, |(path, dev, ino)| {
                let observed = super::super::pending_marker(
                    fs::symlink_metadata(path)
                        .map(|meta| (meta.dev(), meta.ino()))
                        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
                );
                consume_request(*dev, *ino, observed, || {
                    fs::remove_file(path).map_err(|e| e.to_string())
                })
            })
        },
    )?;
    let result = json!({"event":"worktree_maintenance","status":status,
        "items":items,"thresholds":{"reuse_seconds":14400,"remove_seconds":SIX_HOURS},
        "requests_consumed":consumed});
    let mut output = tempfile::NamedTempFile::new_in(&state).map_err(|e| e.to_string())?;
    serde_json::to_writer(output.as_file_mut(), &result).map_err(|e| e.to_string())?;
    writeln!(output).map_err(|e| e.to_string())?;
    output
        .persist(state.join("status.json"))
        .map_err(|e| e.to_string())?;
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 37d9275e218497b1f83252d4f9956e653f61c90e0d241f5cff0181eecdea16e6 Use maintenance_output to route serialized status or failure bytes to the original CLI streams.
pub(crate) fn legacy_round(root: &Path) -> crate::CliOutput {
    let result = legacy_maintenance(root)
        .map(|value| (value["status"] == "failed", format!("{value}\n")))
        .map_err(|error| format!("{}\n", json!({"status":"failed","reason":error})));
    let (exit_code, stdout, stderr) = maintenance_output(result, String::new());
    crate::CliOutput {
        exit_code,
        stdout,
        stderr,
    }
}
