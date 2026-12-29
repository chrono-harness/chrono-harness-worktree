#[cfg(not(verus_keep_ghost))]
use crate::process::CommandSpec;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

use vstd::prelude::*;

verus! {

fn complete_identity(branch: bool, role: bool, target: bool, feature: bool, integration: bool)
    -> (complete: bool)
    ensures complete == (branch && role && target && feature && integration),
{ branch && role && target && feature && integration }

fn workflow_verdict<F>(exit: i32, stdout: &[u8], message: &str, stale_prefix: bool, invalid: F)
    -> (out: Result<bool,String>)
    where F: FnOnce() -> String,
    requires invalid.requires(()),
    ensures if stdout.len() == 0 && exit == 0 && message@ == ""@ {
        out == Ok::<bool,String>(true)
    } else if stdout.len() == 0 && exit == 1 && stale_prefix {
        out == Ok::<bool,String>(false)
    } else if stdout.len() == 0 && exit == 2 && message@ != ""@ {
        out.is_err() && out->Err_0@ == message@
    } else { out.is_err() && invalid.ensures((),out->Err_0) },
{
    let reply = observation_age_reply(exit, stdout.len() == 0, message == "", stale_prefix);
    age_result(reply, message, invalid)
}

pub enum ObservationAgeReply { Fresh, Stale, Diagnostic, Invalid }

pub fn observation_age_reply(exit: i32, stdout_empty: bool, message_empty: bool,
    stale_diagnostic: bool) -> (reply: ObservationAgeReply)
    ensures match reply {
        ObservationAgeReply::Fresh => exit == 0 && stdout_empty && message_empty,
        ObservationAgeReply::Stale => exit == 1 && stdout_empty && stale_diagnostic,
        ObservationAgeReply::Diagnostic => exit == 2 && stdout_empty && !message_empty,
        ObservationAgeReply::Invalid => !stdout_empty || (
            !(exit == 0 && message_empty) && !(exit == 1 && stale_diagnostic)
            && !(exit == 2 && !message_empty)),
    },
{
    if stdout_empty && exit == 0 && message_empty { ObservationAgeReply::Fresh }
    else if stdout_empty && exit == 1 && stale_diagnostic { ObservationAgeReply::Stale }
    else if stdout_empty && exit == 2 && !message_empty { ObservationAgeReply::Diagnostic }
    else { ObservationAgeReply::Invalid }
}

pub(crate) fn age_result<F>(reply: ObservationAgeReply, message: &str, invalid: F)
    -> (answer: Result<bool, String>)
    where F: FnOnce() -> String,
    requires invalid.requires(()),
    ensures match reply {
        ObservationAgeReply::Fresh => answer == Ok::<bool, String>(true),
        ObservationAgeReply::Stale => answer == Ok::<bool, String>(false),
        ObservationAgeReply::Diagnostic => answer is Err && answer->Err_0@ == message@,
        ObservationAgeReply::Invalid => answer is Err && invalid.ensures((), answer->Err_0),
    },
{
    match reply {
        ObservationAgeReply::Fresh => Ok(true),
        ObservationAgeReply::Stale => Ok(false),
        ObservationAgeReply::Diagnostic => Err(message.to_owned()),
        ObservationAgeReply::Invalid => Err(invalid()),
    }
}
}

/// Query the configured workflow command and distinguish stale observations from failed checks.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f5d772ec59c4293303a276dcac84f5df8836abf99405d517db25c7dd338faff3 Bind workflow and context through complete_identity, read the current clock, invoke the configured command and supply decoded stderr, has_prefix, exit and stdout to workflow_verdict.
pub fn check(
    context: &Value,
    workflow: &Value,
    program: &str,
    timeout_seconds: u64,
    output_limit_bytes: usize,
    environment: &BTreeMap<String, String>,
    run: impl FnOnce(&CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<bool, String> {
    let mut input = json!({
        "context": {
            "observed_at": &context["observed_at"],
            "branch_started_at": &context["branch_started_at"],
        },
        "workflow": {"staleness": {"max_age_hours": &workflow["staleness"]["max_age_hours"]}},
    });
    if complete_identity(
        context["branch_ref"].is_string(),
        context["run_kind"].is_string(),
        workflow["target_branch"].is_string(),
        workflow["feature_prefix"].is_string(),
        workflow["integration_prefix"].is_string(),
    ) {
        input["context"]["branch_ref"] = context["branch_ref"].clone();
        input["context"]["run_kind"] = context["run_kind"].clone();
        input["workflow"]["target_branch"] = workflow["target_branch"].clone();
        input["workflow"]["feature_prefix"] = workflow["feature_prefix"].clone();
        input["workflow"]["integration_prefix"] = workflow["integration_prefix"].clone();
        let now = time::OffsetDateTime::now_utc().unix_timestamp_nanos();
        input["current_observation"] = json!({"unix_timestamp_nanos":now.to_string()});
    }
    let command = CommandSpec {
        program: program.into(),
        args: vec!["check-observation-age".into()],
        env: environment.clone(),
        timeout_seconds,
        output_limit_bytes,
    };
    let (code, stdout, stderr) = run(
        &command,
        &serde_json::to_vec(&input).map_err(|e| e.to_string())?,
    )?;
    let diagnostic = String::from_utf8(stderr).map_err(|e| e.to_string())?;
    let message = diagnostic.strip_suffix('\n').unwrap_or(&diagnostic);
    workflow_verdict(
        code,
        &stdout,
        message,
        crate::verified_owner_publication::has_prefix(message.as_bytes(), b"E_BRANCH_STALE:"),
        || format!("workflow age check returned {code}: {message}; stdout={stdout:?}"),
    )
}
