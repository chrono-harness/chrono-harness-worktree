//! A pre-fetch identity does not assert that fetching completed or identify its result.
use vstd::prelude::*;

verus! {
fn fetch_fields() -> (keys:[&'static str;11])
    ensures keys@ == seq!["operation","source_root","source_commit","source_registry_digest",
        "config_path","config_sha256","fetch_ref","remote","target_ref","lock_reason","report_path"],
{
    ["operation","source_root","source_commit","source_registry_digest",
        "config_path","config_sha256","fetch_ref","remote","target_ref","lock_reason","report_path"]
}

/// A present base must be a string naming this commit; a malformed field is a mismatch.
pub(crate) fn unresolved_fetch_report(
    reference: &str, expected: &str, removed: Option<bool>,
    base: Option<Option<&str>>, head: &str,
) -> (accepted: bool)
    ensures accepted == (reference@ == expected@ && removed == Some(false)
        && match base {
            None => true,
            Some(Some(value)) => value@ == head@,
            Some(None) => false,
        }),
{
    reference == expected && removed == Some(false) && match base {
        None => true,
        Some(Some(value)) => value == head,
        Some(None) => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::document::decode;
#[cfg(not(verus_keep_ghost))]
use crate::recovery::{self, Evidence, ExpectedResult};
#[cfg(not(verus_keep_ghost))]
use crate::{facts, verified_lifecycle as policy};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Intent {
    schema: String,
    operation: String,
    source_root: String,
    source_commit: String,
    source_registry_digest: String,
    config_path: String,
    config_sha256: String,
    fetch_ref: String,
    remote: String,
    target_ref: String,
    lock_reason: String,
    report_path: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8ff1ee502cdf3e2bf0fcab69ba62f4a43c5d80e6df9ec7be79bb1dba79c4088a Pass the verified fetch_fields and native fetch schema, path suffix and report binding to publish_fields.
pub fn publish(root: &Path, report: &mut Value) -> Result<(), String> {
    recovery::publish_fields(
        root,
        report,
        "chrono-worktree-fetch-intent/v1",
        ".fetch-intent.json",
        "fetch_intent",
        &fetch_fields(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 01825cd474a70a35846169f36ff8de0862e8d592d7802b63b25900235ee81c94 Decode the intent and config, supply native path, digest and prefix observations to fetch_identity and fetch_addresses, then check the Git OID and observe the result.
pub(crate) fn inspect(
    root: &Path,
    config_path: &str,
    config_bytes: &[u8],
    path: &str,
    digest: &str,
    expected: &ExpectedResult,
    report: &mut Value,
) -> Result<Evidence, String> {
    let (bytes, descriptor) = recovery::read_intent(root, path, digest, report)?;
    let intent: Intent = decode(&bytes)?;
    let config: crate::Config = decode(config_bytes)?;
    policy::fetch_identity(
        &intent.schema,
        &intent.operation,
        &intent.source_root,
        root.to_str(),
        &intent.config_path,
        config_path,
        &intent.config_sha256,
        &crate::document::sha256(config_bytes),
        &intent.source_registry_digest,
        &intent.remote,
        &config.remote,
    )?;
    policy::fetch_addresses(
        &intent.operation,
        intent.target_ref.starts_with("refs/heads/"),
        &intent.lock_reason,
        |prefix| intent.lock_reason.starts_with(prefix),
        &intent.fetch_ref,
        &config.report_directory,
        &intent.report_path,
        path,
    )?;
    facts::full_oid(&intent.source_commit)?;
    recovery::observe_result(
        root,
        path,
        bytes,
        descriptor,
        &intent.report_path,
        expected,
        report,
    )
}
