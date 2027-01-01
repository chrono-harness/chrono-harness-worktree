//! Install and remove the user service for the clone’s host worker.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "host_enroll.rs"]
mod host_enroll;
#[cfg(verus_keep_ghost)]
pub use host_enroll::service_update_allowed;
#[cfg(not(verus_keep_ghost))]
pub use native::service_update_allowed;

verus! {
/// Existing receipts authorize only this manager and this clone's exact label and unit paths.
pub fn service_record_matches(manager: bool, target: bool, paths: bool) -> (accepted: bool)
    ensures accepted == (manager && target && paths),
{
    manager && target && paths
}

pub open spec fn label_byte(b:u8, first:bool) -> bool {
    48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122 ||
        (!first && (b == 46 || b == 95 || b == 45))
}

pub fn service_arguments(host:&str, namespace:&str, prefix:&[u8]) -> (ok:bool)
    ensures ok == (host@ == "--host-root"@ && namespace@ == "--label-prefix"@
        && 0 < prefix.len() <= 120 && forall|i:int| 0 <= i < prefix.len() ==>
            label_byte(#[trigger] prefix@[i],i == 0)),
{
    if host != "--host-root" || namespace != "--label-prefix" || prefix.len() == 0 ||
        prefix.len() > 120 { return false; }
    let mut i = 0usize;
    while i < prefix.len()
        invariant i <= prefix.len(),
            forall|j:int| 0 <= j < i ==> label_byte(#[trigger] prefix@[j],j == 0),
        decreases prefix.len() - i,
    {
        let b = prefix[i];
        if !((b >= b'0' && b <= b'9') || (b >= b'A' && b <= b'Z')
            || (b >= b'a' && b <= b'z')
            || (i != 0 && (b == b'.' || b == b'_' || b == b'-'))) {
            assert(!label_byte(prefix@[i as int],i == 0));
            return false;
        }
        i += 1;
    }
    true
}

pub fn service_state<T,F,G>(enrolled:bool, timer:F, queue:G) -> (out:Result<T,String>)
    where F:FnOnce() -> Result<T,String>, G:FnOnce() -> Result<T,String>,
    requires enrolled ==> timer.requires(()), !enrolled ==> queue.requires(()),
    ensures if enrolled { timer.ensures((),out) } else { queue.ensures((),out) },
{
    if enrolled { timer() } else { queue() }
}

pub fn service_platform(home:bool, mac:bool, linux:bool) -> (out:Result<&'static str,String>)
    ensures if !home { out.is_err() && out->Err_0@ == "user home is missing"@ }
        else if mac { out.is_ok() && out->Ok_0@ == "launchd"@ }
        else if linux { out.is_ok() && out->Ok_0@ == "systemd"@ }
        else { out.is_err() && out->Err_0@ == "host maintenance requires launchd or systemd --user"@ },
{
    if !home { return Err("user home is missing".to_string()); }
    if mac { Ok("launchd") }
    else if linux { Ok("systemd") }
    else { Err("host maintenance requires launchd or systemd --user".to_string()) }
}

pub fn queue_trigger(enrolled:bool) -> (watch:bool)
    ensures watch == !enrolled,
{
    !enrolled
}

pub fn systemd_units(enrolled:bool) -> (units:Vec<&'static str>)
    ensures if enrolled { units@ == seq!["service","timer"] }
        else { units@ == seq!["service","path","timer"] },
{
    let mut units = Vec::new();
    units.push("service");
    if queue_trigger(enrolled) { units.push("path"); }
    units.push("timer");
    units
}

pub fn trigger_args<'a>(enrolled:bool, operation:&'a str, path:&'a str, timer:&'a str)
    -> (args:Vec<&'a str>)
    ensures if enrolled { args@ == seq!["--user",operation,"--now",timer] }
        else { args@ == seq!["--user",operation,"--now",path,timer] },
{
    let mut args = Vec::new();
    args.push("--user");
    args.push(operation);
    args.push("--now");
    if queue_trigger(enrolled) { args.push(path); }
    args.push(timer);
    args
}

pub fn service_process<T,F>(code:i32, value:T, failure:F) -> (out:Result<T,String>)
    where F:FnOnce(i32) -> String,
    requires code != 0 ==> failure.requires((code,)),
    ensures if code == 0 { out == Ok(value) }
        else { out.is_err() && failure.ensures((code,),out->Err_0) },
{
    if code == 0 { Ok(value) } else { Err(failure(code)) }
}

pub fn unlink_result<E>(result:Result<(),(bool,E)>) -> (out:Result<(),E>)
    ensures match result {
        Ok(()) | Err((true,_)) => out == Ok(()),
        Err((false,e)) => out == Err(e),
    },
{
    match result {
        Ok(()) | Err((true,_)) => Ok(()),
        Err((false,e)) => Err(e),
    }
}

/// A failed bootout is recoverable only after a failed print reporting this label absent.
pub fn bootout_result<P,F>(code:i32, reason:String, print:P, failure:F)
    -> (out:Result<(),String>)
    where P:FnOnce() -> Result<(i32,bool),String>, F:FnOnce(i32,String) -> String,
    requires code != 0 ==> print.requires(()) && failure.requires((code,reason)),
    ensures if code == 0 { out == Ok(()) } else {
        (out.is_err() && print.ensures((),Err(out->Err_0))) ||
        (exists|status:i32,absent:bool| #[trigger] print.ensures((),Ok((status,absent))) &&
            if status != 0 && absent { out == Ok(()) }
            else { out.is_err() && failure.ensures((code,reason),out->Err_0) })
    },
{
    if code == 0 { return Ok(()); }
    let (status,absent) = print()?;
    if status == 0 || !absent { return Err(failure(code,reason)); }
    Ok(())
}

/// launchd uses one manager call. systemd must finish the first command
/// before enabling triggers or stopping the service.
pub fn manage_service<L,A,B>(manager:&str, launch:L, first:A, second:B)
    -> (out:Result<(),String>)
    where L:FnOnce() -> Result<(),String>, A:FnOnce() -> Result<(),String>,
        B:FnOnce() -> Result<(),String>,
    requires launch.requires(()), first.requires(()), second.requires(()),
    ensures if manager@ == "launchd"@ { launch.ensures((),out) } else {
        (out.is_err() && first.ensures((),out)) ||
            (first.ensures((),Ok(())) && second.ensures((),out))
    },
{
    if manager == "launchd" { return launch(); }
    first()?;
    second()
}

#[verifier::prophetic]
pub open spec fn unit_removed<T,D:Fn(&T) -> Result<(),String>>(remove:D, unit:&T) -> bool {
    exists|r:Result<(),String>| #[trigger] remove.ensures((unit,),r) && r.is_ok()
}

pub fn remove_units<T,D>(units:&[T], record:&T, remove:D) -> (out:Result<(),String>)
    where D:Fn(&T) -> Result<(),String>,
    requires forall|t:T| remove.requires((&t,)),
    ensures
        (out.is_err() && exists|i:usize| i < units.len() &&
            #[trigger] remove.ensures((&units@[i as int],),out) &&
            forall|j:usize| j < i ==> unit_removed(remove,&units@[j as int])) ||
        ((forall|j:usize| j < units.len() ==> unit_removed(remove,&units@[j as int])) &&
            remove.ensures((record,),out)),
{
    let mut i = 0usize;
    while i < units.len()
        invariant i <= units.len(),
            forall|t:T| remove.requires((&t,)),
            forall|j:usize| j < i ==> unit_removed(remove,&units@[j as int]),
        decreases units.len() - i,
    {
        let result = remove(&units[i]);
        assert(remove.ensures((&units@[i as int],),result));
        if result.is_err() { return result; }
        assert(unit_removed(remove,&units@[i as int]));
        i += 1;
    }
    remove(record)
}

/// Authorize the stop against the original receipt. Check lease stability and
/// re-read those same bytes before touching any files.
pub fn retire_service<S,L,R,D>(bound:bool, original:&[u8], stop:S, stable:L, read:R, delete:D)
    -> (out:Result<(),String>)
    where S:FnOnce() -> Result<(),String>, L:FnOnce() -> Result<(),String>,
        R:FnOnce() -> Result<Vec<u8>,String>, D:FnOnce() -> Result<(),String>,
    requires bound ==> stop.requires(()) && stable.requires(()) && read.requires(()) && delete.requires(()),
    ensures if !bound {
        out.is_err() && out->Err_0@ ==
            "registered service differs from this clone's manager, target or unit paths"@
    } else {
        (out.is_err() && stop.ensures((),out)) ||
        (stop.ensures((),Ok(())) && (
            (out.is_err() && stable.ensures((),out)) ||
            (stable.ensures((),Ok(())) && (
                (out.is_err() && read.ensures((),Err(out->Err_0))) ||
                (exists|b:Vec<u8>| #[trigger] read.ensures((),Ok(b)) &&
                    if b@ == original@ { delete.ensures((),out) }
                    else { out.is_err() && out->Err_0@ == "service registration changed during removal"@ })
            ))
        ))
    },
{
    if !bound {
        return Err("registered service differs from this clone's manager, target or unit paths".to_string());
    }
    stop()?;
    stable()?;
    let bytes = read()?;
    assert(read.ensures((),Ok(bytes)));
    if bytes.as_slice() != original {
        assert(bytes@ != original@);
        return Err("service registration changed during removal".to_string());
    }
    assert(bytes@ == original@);
    delete()
}

pub fn service_output<T,S,F>(result:Result<T,String>, success:S, failure:F)
    -> (out:(u8,String,String))
    where S:FnOnce(T) -> String, F:FnOnce(String) -> String,
    requires match result { Ok(v) => success.requires((v,)), Err(e) => failure.requires((e,)) },
    ensures match result {
        Ok(v) => out.0 == 0 && success.ensures((v,),out.1) && out.2@ == ""@,
        Err(e) => out.0 == 1 && failure.ensures((e,),out.2) && out.1@ == ""@,
    },
{
    match result {
        Ok(v) => (0,success(v),"".to_string()),
        Err(e) => (1,"".to_string(),failure(e)),
    }
}

}

#[cfg(not(verus_keep_ghost))]
#[path = ""]
mod native {
    use crate::document::{no_symlink_parents, sha256};
    use crate::ownership::Lease;
    use crate::process::{CommandSpec, run_process};
    use serde::Deserialize;
    use serde_json::json;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::{env, fs, io};

    #[derive(Deserialize)]
    struct ServiceRecord {
        manager: String,
        target: String,
        files: Vec<PathBuf>,
        scope: Option<String>,
        scope_sha256: Option<String>,
        worker_pin: Option<String>,
        loaded_program: Option<PathBuf>,
        loaded_sha256: Option<String>,
        provider: Option<String>,
    }

    // verus-boundary e6a0e777db202a5dc45ca0e81a4b266227c6a24c1ff926dcd5d3bed09a6ce0c9 Run the native manager with the user bus environment and bounded output.
    fn manager_result(
        root: &Path,
        program: &str,
        args: &[&str],
    ) -> Result<crate::process::ProcessResult, String> {
        let mut environment = [
            "PATH",
            "HOME",
            "XDG_RUNTIME_DIR",
            "DBUS_SESSION_BUS_ADDRESS",
        ]
        .into_iter()
        .filter_map(|k| env::var(k).ok().map(|v| (k.to_owned(), v)))
        .collect::<std::collections::BTreeMap<_, _>>();
        environment.insert("LC_ALL".into(), "C".into());
        let command = CommandSpec {
            program: program.into(),
            args: args.iter().map(|s| s.to_string()).collect(),
            timeout_seconds: 45,
            output_limit_bytes: 1024 * 1024,
            env: environment,
        };
        run_process(root, &command, &[])
    }

    // verus-boundary d5749758d493e6a5591923baf88e47f222632a5ee99a89730b81040655974760 Project the native manager's status and original stderr for bootout and stop.
    pub fn manager_call(
        root: &Path,
        program: &str,
        args: &[&str],
    ) -> Result<(i32, String), String> {
        let result = manager_result(root, program, args)?;
        Ok((result.exit_code, result.stderr))
    }

    // verus-boundary 5b4e640ebbe7b674ffbc2ed0ae379c77777c9497ac800f94a495dfb0b466c18e Supply native manager stdout or the original failure to service_process.
    fn manager_output(root: &Path, program: &str, args: &[&str]) -> Result<String, String> {
        let result = manager_result(root, program, args)?;
        super::service_process(result.exit_code, result.stdout, |code| {
            format!("{program} exited {code}: {}", result.stderr.trim())
        })
    }

    // verus-boundary beb7a07677dc58131ed6b87c95f86409419fbc5d84110333caedfdd9fae28ac9 Format the original manager diagnostic for service_process.
    pub fn stop(root: &Path, program: &str, args: &[&str]) -> Result<(), String> {
        let (code, reason) = manager_call(root, program, args)?;
        super::service_process(code, (), |code| {
            format!("{program} exited {code}: {}", reason.trim())
        })
    }

    // verus-boundary 132a47ec1d1f81c499ec1ee6d7a602966af2735f8d08a35f6c4f5ab11e508126 Bind unlink_result to filesystem removal, NotFound and path-specific diagnostics.
    fn remove_file(path: &Path) -> Result<(), String> {
        super::unlink_result(fs::remove_file(path).map_err(|e| {
            (
                e.kind() == io::ErrorKind::NotFound,
                format!("{}: {e}", path.display()),
            )
        }))
    }

    struct ServiceLayout {
        state: PathBuf,
        enrolled: bool,
        label: String,
        manager: &'static str,
        target: String,
        files: Vec<PathBuf>,
    }

    // verus-boundary 824a06205cc199e884ca1ff6fb621fb3b0f8b6fd24b92298c7c6133441c17597 Supply native Git, profile, home, UID and path data to service_arguments, service_state, service_platform and systemd_units.
    fn layout(args: &[String]) -> Result<ServiceLayout, String> {
        let [host, root, namespace, prefix] = args else {
            return Err("expected --host-root ROOT --label-prefix PREFIX".into());
        };
        if !super::service_arguments(host, namespace, prefix.as_bytes()) {
            return Err("invalid host service arguments".into());
        }
        let common = crate::publication::git_common_dir(Path::new(root), None)?;
        let (config, _) = crate::publication::committed_configuration(&common)?;
        let enrolled = config.automatic_cleanup.is_some();
        let state = super::service_state(
            enrolled,
            || no_symlink_parents(&common, "chrono-worktree-timer"),
            || {
                config
                    .allocation
                    .ok_or("host allocation policy is missing")?
                    .queue_directory(&common)
            },
        )?;
        let label = format!("{prefix}.{}", &sha256(state.as_os_str().as_bytes())[..16]);
        let home = env::var_os("HOME")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute());
        let manager = super::service_platform(
            home.is_some(),
            cfg!(target_os = "macos"),
            cfg!(target_os = "linux"),
        )?;
        let home = home.ok_or("user home is missing")?;
        let (target, files) = if manager == "launchd" {
            // getuid observes the same real user as the historical launchd registration.
            let uid = unsafe { libc::getuid() };
            (
                format!("gui/{uid}/{label}"),
                vec![
                    home.join("Library/LaunchAgents")
                        .join(format!("{label}.plist")),
                ],
            )
        } else {
            let units = home.join(".config/systemd/user");
            (
                label.clone(),
                super::systemd_units(enrolled)
                    .into_iter()
                    .map(|ext| units.join(format!("{label}.{ext}")))
                    .collect(),
            )
        };
        Ok(ServiceLayout {
            state,
            enrolled,
            label,
            manager,
            target,
            files,
        })
    }

    // verus-boundary 1f867401c9ba05a538538565e12e51a2a864b0d0cbcd575c71e98e1bb7373bd2 Render native unit names and dispatch trigger_args via systemctl.
    fn systemd_triggers(layout: &ServiceLayout, operation: &str) -> Result<(), String> {
        let path = format!("{}.path", layout.label);
        let timer = format!("{}.timer", layout.label);
        let args = super::trigger_args(layout.enrolled, operation, &path, &timer);
        stop(&layout.state, "systemctl", &args)
    }

    // verus-boundary 484525705bf785fc3089a229d0fa959e76648873339a3bd97c9d5e00e1778681 Run launchctl for the original target and bind its exact missing-label diagnostic to bootout_result.
    fn bootout(
        layout: &ServiceLayout,
        failure: impl FnOnce(i32, String) -> String,
    ) -> Result<(), String> {
        let (code, reason) =
            manager_call(&layout.state, "launchctl", &["bootout", &layout.target])?;
        super::bootout_result(
            code,
            reason,
            || {
                let (printed, detail) =
                    manager_call(&layout.state, "launchctl", &["print", &layout.target])?;
                let missing = format!("Could not find service \"{}\" in domain", layout.label);
                Ok((printed, detail.contains(&missing)))
            },
            failure,
        )
    }

    // verus-boundary 5d16438057c2b9872e286990d2d04a83ebad12772c37b66ef8bb6722c22e78b9 Bind manager and path identity, native lease, original registration and unlink calls to retire_service, manage_service and remove_units.
    fn remove(args: &[String]) -> Result<(), String> {
        let layout = layout(args)?;
        let ServiceLayout {
            state,
            label,
            manager,
            target,
            files,
            ..
        } = &layout;
        let record_path = no_symlink_parents(&state, "service.json")?;
        let lock = Lease::exclusive_blocking(&no_symlink_parents(&state, "service-control.lock")?)?;
        let original =
            fs::read(&record_path).map_err(|e| format!("{}: {e}", record_path.display()))?;
        let recorded: ServiceRecord =
            serde_json::from_slice(&original).map_err(|e| e.to_string())?;
        let bound = super::service_record_matches(
            recorded.manager == *manager,
            recorded.target == *target,
            recorded.files == *files,
        );
        super::retire_service(
            bound,
            &original,
            || {
                super::manage_service(
                    manager,
                    || {
                        bootout(&layout, |code, reason| {
                            format!("launchctl bootout exited {code}: {}", reason.trim())
                        })
                    },
                    || systemd_triggers(&layout, "disable"),
                    || {
                        stop(
                            state,
                            "systemctl",
                            &["--user", "stop", &format!("{label}.service")],
                        )
                    },
                )
            },
            || lock.stable(),
            || fs::read(&record_path).map_err(|e| e.to_string()),
            || super::remove_units(files, &record_path, |p| remove_file(p)),
        )
    }

    #[path = "host_enroll.rs"]
    pub mod enroll;
    use super::service_record_matches;
    pub(crate) use enroll::install;
    pub use enroll::service_update_allowed;

    // verus-boundary 903dc4bfdaf814cda4ee490360a426259c902b4587d37576fe20a401eea739fd Encode service_output as the native uninstall CLI response.
    pub(crate) fn uninstall(args: &[String]) -> crate::CliOutput {
        let (exit_code, stdout, stderr) = super::service_output(
            remove(args),
            |()| format!("{}\n", json!({"status":"uninstalled"})),
            |reason| format!("{}\n", json!({"status":"failed","reason":reason})),
        );
        crate::CliOutput {
            exit_code,
            stdout,
            stderr,
        }
    }
}
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use native::{enroll, manager_call, stop};
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    enroll::{scheduled_root, worker_report},
    install, uninstall,
};
