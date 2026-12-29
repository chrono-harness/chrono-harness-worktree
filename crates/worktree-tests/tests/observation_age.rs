#[cfg(verus_keep_ghost)]
use super::policy;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn age_reply_result(message: &str, malformed: String) {
    use policy::observation_age::{age_result, ObservationAgeReply};
    let invalid = || -> (text: String) ensures text@ == malformed@, { malformed.clone() };
    let fresh = age_result(ObservationAgeReply::Fresh, message, invalid);
    let stale = age_result(ObservationAgeReply::Stale, message, invalid);
    let diagnostic = age_result(ObservationAgeReply::Diagnostic, message, invalid);
    let bad = age_result(ObservationAgeReply::Invalid, message, invalid);
    assert(fresh == Ok::<bool, String>(true) && stale == Ok::<bool, String>(false));
    assert(diagnostic is Err && diagnostic->Err_0@ == message@);
    assert(bad is Err && bad->Err_0@ == malformed@);
}

fn observation_uses_the_owners_exit_and_both_original_times() {
    use policy::ObservationAgeReply::*;
    let fresh = policy::observation_age_reply(0, true, true, false);
    let stale = policy::observation_age_reply(1, true, false, true);
    let diagnostic = policy::observation_age_reply(2, true, false, false);
    let extra = policy::observation_age_reply(0, false, true, false);
    let unexplained = policy::observation_age_reply(1, true, true, false);
    let empty = policy::observation_age_reply(2, true, true, false);
    assert(matches!(fresh, Fresh) && matches!(stale, Stale) && matches!(diagnostic, Diagnostic));
    assert(matches!(extra, Invalid) && matches!(unexplained, Invalid) && matches!(empty, Invalid));
    let same = policy::reuse_cached_observation(true, true, true);
    let expired = policy::reuse_cached_observation(false, true, true);
    let late = policy::reuse_cached_observation(true, true, false);
    let changed = policy::reuse_cached_observation(true, false, true);
    assert(same && !expired && !late && !changed);
}

fn extra_stdout_invalidates_any_age_verdict(exit: i32, empty: bool, stale: bool) {
    let reply = policy::observation_age_reply(exit, false, empty, stale);
    assert(matches!(reply, policy::ObservationAgeReply::Invalid));
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_worktree::check_observation_age;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
#[test]
fn passes_only_complete_branch_identity_to_the_age_judge() {
    let context = json!({"observed_at":"end", "branch_started_at":"start",
        "branch_ref":"team/ui/filters", "run_kind":"integration"});
    let mut workflow = json!({"target_branch":"trunk", "integration_prefix":"team/",
        "feature_prefix":"topic/", "staleness":{"max_age_hours":24}});
    for complete in [true, false] {
        if !complete {
            workflow.as_object_mut().unwrap().remove("feature_prefix");
        }
        assert!(
            check_observation_age(
                &context,
                &workflow,
                "workflow",
                9,
                2048,
                &BTreeMap::new(),
                |_, raw| {
                    let mut sent = serde_json::from_slice::<Value>(raw).unwrap();
                    if complete {
                        let now = sent
                            .as_object_mut()
                            .unwrap()
                            .remove("current_observation")
                            .unwrap();
                        assert!(
                            now["unix_timestamp_nanos"]
                                .as_str()
                                .unwrap()
                                .parse::<i128>()
                                .unwrap()
                                > 0
                        );
                        assert_eq!(sent, json!({"context":context,"workflow":workflow}));
                    } else {
                        assert_eq!(
                            sent,
                            json!({"context":{"observed_at":"end","branch_started_at":"start"},
                        "workflow":{"staleness":{"max_age_hours":24}}})
                        );
                    }
                    Ok((0, vec![], vec![]))
                },
            )
            .unwrap()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn calls_the_selected_workflow_and_distinguishes_staleness_from_failure() {
    let environment = BTreeMap::from([("PATH".into(), "/opt/tools".into())]);
    let context = json!({"branch_started_at":"start", "observed_at":"end", "extra":42});
    let workflow = json!({"staleness":{"max_age_hours":1.5}, "extra":42});
    for (code, out, err, expected) in [
        (0, "", "", Ok(true)),
        (0, "", "\n", Ok(true)),
        (
            0,
            "",
            "\n\n",
            Err("workflow age check returned 0: \n; stdout=[]".into()),
        ),
        (
            1,
            "",
            "E_BRANCH_STALE",
            Err("workflow age check returned 1: E_BRANCH_STALE; stdout=[]".into()),
        ),
        (2, "", "diagnostic\n\n", Err("diagnostic\n".into())),
        (1, "", "E_BRANCH_STALE: age_ns=123\n", Ok(false)),
        (
            2,
            "",
            "",
            Err("workflow age check returned 2: ; stdout=[]".into()),
        ),
        (
            1,
            "x",
            "E_BRANCH_STALE: old",
            Err("workflow age check returned 1: E_BRANCH_STALE: old; stdout=[120]".into()),
        ),
        (
            2,
            "",
            "E_BRANCH_CONTEXT: original error\n",
            Err("E_BRANCH_CONTEXT: original error".to_string()),
        ),
        (
            1,
            "",
            "unrelated",
            Err("workflow age check returned 1: unrelated; stdout=[]".to_string()),
        ),
        (
            0,
            "x",
            "",
            Err("workflow age check returned 0: ; stdout=[120]".to_string()),
        ),
    ] {
        let result = check_observation_age(
            &context,
            &workflow,
            "/opt/workflow",
            9,
            2048,
            &environment,
            |spec, input| {
                assert_eq!(spec.program, "/opt/workflow");
                assert_eq!(spec.args, ["check-observation-age"]);
                assert_eq!(spec.env, environment);
                assert_eq!((spec.timeout_seconds, spec.output_limit_bytes), (9, 2048));
                assert_eq!(
                    serde_json::from_slice::<Value>(input).unwrap(),
                    json!({
                        "context":{"branch_started_at":"start","observed_at":"end"},
                        "workflow":{"staleness":{"max_age_hours":1.5}},
                    })
                );
                Ok((code, out.as_bytes().to_vec(), err.as_bytes().to_vec()))
            },
        );
        assert_eq!(result, expected);
    }
    let result = check_observation_age(
        &context,
        &workflow,
        "workflow",
        9,
        2048,
        &environment,
        |_, _| Err("timeout".into()),
    );
    assert_eq!(result, Err("timeout".into()));
    let err = check_observation_age(
        &context,
        &workflow,
        "workflow",
        9,
        2048,
        &environment,
        |_, _| Ok((1, vec![], b"E_BRANCH_STALE:\xff".to_vec())),
    )
    .unwrap_err();
    assert!(err.contains("utf-8"));
}
