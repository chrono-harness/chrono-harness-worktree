//! Interpret the diagnostics owner's expiry result for worktree maintenance.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::accept_log_report;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::accept_log_report;

#[cfg(not(verus_keep_ghost))]
use crate::process::CommandSpec;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

verus! {

fn expiry_reply<E,D,F>(exit: i32, decode: D, contradictory: F)
    -> (out: Result<Option<LogRetention>,E>)
    where D: FnOnce() -> Result<Option<LogRetention>,E>, F: FnOnce() -> E,
    requires decode.requires(()), contradictory.requires(()),
    ensures match out {
        Ok(logs) => decode.ensures((),Ok(logs)) && match logs {
            None => exit == 0,
            Some(r) => if r.errors.len() == 0 { exit == 0 } else { exit == 1 },
        },
        Err(e) => decode.ensures((),Err(e)) || (contradictory.ensures((),e) &&
            exists|logs:Option<LogRetention>| #[trigger] decode.ensures((),Ok(logs)) &&
                match logs {
                    None => exit != 0,
                    Some(r) => if r.errors.len() == 0 { exit != 0 } else { exit != 1 },
                }),
    },
{
    let logs = decode()?;
    assert(decode.ensures((),Ok(logs)));
    match accept_owner_report(exit,logs) {
        Ok(result) => Ok(result),
        Err(()) => Err(contradictory()),
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, serde::Deserialize, serde::Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct LogRetention {
    pub removed: usize,
    pub legacy: usize,
    pub busy: bool,
    pub errors: Vec<String>,
}

/// A partial expiry must retain the original counters, busy indication and ordered errors.
pub fn accept_owner_report(exit: i32, report: Option<LogRetention>)
    -> (result: Result<Option<LogRetention>, ()>)
    ensures
        result.is_ok() == match report {
            None => exit == 0,
            Some(logs) => if logs.errors.len() == 0 { exit == 0 } else { exit == 1 },
        },
        result.is_ok() ==> result == Ok::<_, ()>(report),
{
    let has_errors = match &report {
        None => false,
        Some(logs) => !logs.errors.is_empty(),
    };
    accept_log_report(exit, report, has_errors)
}
}

/// Invoke the installed log owner, preserving partial results and original diagnostics.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 75e1437424f5e3f3400f7056c96740ac92bea5383c2f4974b4586feaba93dea4 Pass native expiry exit and stderr to log_owner_can_report before expiry_reply decodes the original counters and validates the error list.
pub fn expire(
    root: &Path,
    executable: &str,
    timeout_seconds: u64,
    output_limit_bytes: usize,
    environment: &BTreeMap<String, String>,
    run: impl FnOnce(&CommandSpec) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<Option<LogRetention>, String> {
    let command = CommandSpec {
        program: executable.into(),
        args: vec![
            "expire-logs-v1".into(),
            root.to_str().ok_or("log root must be UTF-8")?.into(),
        ],
        env: environment.clone(),
        timeout_seconds,
        output_limit_bytes,
    };
    let (exit, stdout, stderr) = run(&command)?;
    if !crate::verified_lifecycle::log_owner_can_report(exit, stderr.is_empty()) {
        return Err(format!(
            "log owner exited {exit}: {}",
            String::from_utf8_lossy(&stderr).trim_end()
        ));
    }
    expiry_reply(
        exit,
        || crate::document::decode(&stdout),
        || format!("log owner exit {exit} contradicts its expiry report"),
    )
}
