//! Select a fixed host document by platform without inspecting an executable.
use vstd::prelude::*;

verus! {
pub(crate) fn direct_target(selector_field: bool, schema_version: Option<u64>, historical: bool) -> (valid: bool)
    ensures valid == (!selector_field && (schema_version == Some(5u64)
        || (historical && (schema_version == Some(3u64) || schema_version == Some(4u64))))),
{
    !selector_field && (schema_version == Some(5) || (historical && matches!(schema_version, Some(3) | Some(4))))
}
}

#[cfg(not(verus_keep_ghost))]
use crate::document::{json, relative_path};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Resolved {
    pub(crate) selected: String,
    pub(crate) values: BTreeMap<String, Value>,
}
#[cfg(not(verus_keep_ghost))]
impl Resolved {
    pub(crate) fn into_selected(mut self) -> Result<Value, String> {
        self.values
            .remove(&self.selected)
            .ok_or("missing selected configuration".into())
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Selector {
    #[serde(rename = "schema")]
    _schema: String,
    platforms: BTreeMap<String, String>,
}

#[cfg(not(verus_keep_ghost))]
fn host_path(path: &str, entry: Option<&str>) -> Result<(), String> {
    relative_path(path)?;
    if !path.starts_with(".chrono-harness/") || Some(path) == entry {
        return Err(format!("invalid host selector path: {path}"));
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
fn select(entry: &str, policy: &Value) -> Result<Option<String>, String> {
    let Some(schema) = policy.get("schema") else {
        return Ok(None);
    };
    if schema != "chrono-git-configs/v1" {
        return Err(format!(
            "{entry}: unsupported schema {schema}, use chrono-git-configs/v1 with platform paths"
        ));
    }
    host_path(entry, None)?;
    let selector: Selector =
        serde_json::from_value(policy.clone()).map_err(|e| format!("{entry}: {e}"))?;
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let mut result = None;
    for (name, path) in selector.platforms {
        if name.is_empty() || name.trim() != name {
            return Err("Git selector platform must be nonempty and literal".into());
        }
        host_path(&path, Some(entry))?;
        if platform == name {
            result = Some(path);
        }
    }
    result
        .map(Some)
        .ok_or_else(|| format!("no Git policy registered for {platform}"))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn read(
    entry: &str,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Resolved, String> {
    read_policy(entry, false, read)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn read_policy(
    entry: &str,
    historical: bool,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Resolved, String> {
    relative_path(entry)?;
    let mut document = |path: &str| json(&read(path)?).map_err(|e| format!("{path}: {e}"));
    let original = document(entry)?;
    let target = select(entry, &original)?;
    let mut values = BTreeMap::from([(entry.to_owned(), original)]);
    let selected = if let Some(path) = target {
        values.insert(path.clone(), document(&path)?);
        path
    } else {
        entry.to_owned()
    };
    let policy = &values[&selected];
    if !direct_target(
        policy.get("schema").is_some(),
        policy["schema_version"].as_u64(),
        historical,
    ) {
        return Err(format!(
            "{selected}: expected direct host schema_version 5 (3/4 only as historical data), got {}",
            policy["schema_version"]
        ));
    }
    Ok(Resolved { selected, values })
}
