//! Select a fixed host document by platform without inspecting an executable.
use vstd::prelude::*;

verus! {
fn selected_document<'a,V,F>(selected: &'a str, take: F) -> (out: Result<V,String>)
    where F: FnOnce(&'a str) -> Option<V>,
    requires take.requires((selected,)),
    ensures match out {
        Ok(value) => take.ensures((selected,),Some(value)),
        Err(error) => take.ensures((selected,),None) && error@ == "missing selected configuration"@,
    },
{
    match take(selected) {
        Some(value) => Ok(value),
        None => Err("missing selected configuration".to_string()),
    }
}

pub(crate) fn direct_target(selector_field: bool, schema_version: Option<u64>, historical: bool) -> (valid: bool)
    ensures valid == (!selector_field && (schema_version == Some(5u64)
        || (historical && (schema_version == Some(3u64) || schema_version == Some(4u64))))),
{
    !selector_field && (schema_version == Some(5) || (historical && matches!(schema_version, Some(3) | Some(4))))
}

pub(crate) fn selector_path(path: &str, entry: Option<&str>, relative: Result<(),String>,
    inside: bool) -> (out: Result<(),String>)
    ensures match relative {
        Err(e) => out == Err(e),
        Ok(()) => if inside && (entry.is_none() || entry.unwrap()@ != path@) { out == Ok(()) }
            else { out.is_err() && (out->Err_0)@ == "invalid host selector path: "@ + path@ },
    },
{
    relative?;
    let same = match entry { Some(p) => p == path, None => false };
    if !inside || same {
        let mut error = "invalid host selector path: ".to_string();
        error.push_str(path);
        return Err(error);
    }
    Ok(())
}

pub(crate) fn selector_schema<F>(schema: Option<Option<&str>>, unsupported: F)
    -> (out: Result<bool,String>)
    where F: FnOnce() -> String,
    requires unsupported.requires(()),
    ensures match schema {
        None => out == Ok(false),
        Some(value) => if value.is_some() && value.unwrap()@ == "chrono-git-configs/v1"@ {
            out == Ok(true)
        } else { out.is_err() && unsupported.ensures((),out->Err_0) },
    },
{
    match schema {
        None => Ok(false),
        Some(Some(s)) if s == "chrono-git-configs/v1" => Ok(true),
        _ => Err(unsupported()),
    }
}

fn select_document<T,C,D,P>(schema:Result<bool,String>,check:C,decode:D,pick:P)
    -> (out:Result<Option<String>,String>)
    where C:FnOnce()->Result<(),String>, D:FnOnce()->Result<T,String>,
        P:FnOnce(T)->Result<Option<String>,String>,
    requires check.requires(()), decode.requires(()), forall|t:T| pick.requires((t,)),
    ensures match schema {
        Err(e)=>out==Err::<Option<String>,String>(e),
        Ok(false)=>out==Ok::<Option<String>,String>(None),
        Ok(true)=>(out.is_err() && check.ensures((),Err(out->Err_0))) ||
            (check.ensures((),Ok(())) && ((out.is_err() && decode.ensures((),Err(out->Err_0))) ||
                exists|t:T| #[trigger] decode.ensures((),Ok(t)) && pick.ensures((t,),out))),
    },
{
    if !schema? {return Ok(None);}
    check()?;
    pick(decode()?)
}

pub(crate) fn platform_row<F>(name: &str, literal: &str, check: F) -> (out: Result<(),String>)
    where F: FnOnce() -> Result<(),String>,
    requires check.requires(()),
    ensures if name@ == ""@ || name@ != literal@ {
        out.is_err() && (out->Err_0)@ == "Git selector platform must be nonempty and literal"@
    } else { check.ensures((),out) },
{
    if name == "" || name != literal {
        return Err("Git selector platform must be nonempty and literal".to_string());
    }
    check()
}

pub(crate) trait Platforms {
    spec fn pending(&self) -> Seq<(String,String)>;
    fn next_platform(&mut self) -> (row: Option<(String,String)>)
        ensures match row {
            None => old(self).pending().len() == 0,
            Some(v) => old(self).pending().len() > 0 && old(self).pending()[0] == v
                && final(self).pending() == old(self).pending().drop_first(),
        };
}

pub(crate) open spec fn picked(rows: Seq<(String,String)>, platform: &str) -> Option<String>
    decreases rows.len(),
{
    if rows.len() == 0 { None }
    else if rows.last().0@ == platform@ { Some(rows.last().1) }
    else { picked(rows.drop_last(),platform) }
}

/// Validate every platform, even those after the one used on this host.
pub(crate) fn select_platform<I:Platforms,F>(input: I, platform: &str, check: F)
    -> (out: Result<Option<String>,String>)
    where F: Fn(&String,&String) -> Result<(),String>,
    requires forall|a:String,b:String| check.requires((&a,&b)),
    ensures
        (out.is_ok() ==> out.unwrap().is_some()),
        (exists|i:int| 0 <= i < input.pending().len() && out.is_err() &&
            #[trigger] check.ensures((&input.pending()[i].0,&input.pending()[i].1),Err(out->Err_0)) &&
            (forall|k:int| 0 <= k < i ==> #[trigger] check.ensures((&input.pending()[k].0,&input.pending()[k].1),Ok(())))) ||
        ((forall|k:int| 0 <= k < input.pending().len() ==>
            #[trigger] check.ensures((&input.pending()[k].0,&input.pending()[k].1),Ok(()))) &&
            match picked(input.pending(),platform) {
                None => out.is_err() && (out->Err_0)@ == "no Git policy registered for "@ + platform@,
                Some(path) => out == Ok(Some(path)),
            }),
{
    let mut rows = input;
    let mut result = None;
    let ghost all = input.pending();
    let ghost mut i: int = 0;
    assert(all.take(i) =~= Seq::<(String,String)>::empty());
    assert(all.skip(i) =~= all);
    loop
        invariant
            0 <= i <= all.len(), all == input.pending(), rows.pending() == all.skip(i),
            result == picked(all.take(i),platform),
            forall|a:String,b:String| check.requires((&a,&b)),
            forall|k:int| 0 <= k < i ==> #[trigger] check.ensures((&all[k].0,&all[k].1),Ok(())),
        decreases all.len() - i,
    {
        let (name,path) = match rows.next_platform() {
            None => {
                assert(all.take(i) =~= all);
                if result.is_some() { return Ok(result); }
                let mut error = "no Git policy registered for ".to_string();
                error.push_str(platform);
                return Err(error);
            },
            Some(pair) => pair,
        };
        assert((name,path) == all[i]);
        check(&name,&path)?;
        if platform == name.as_str() { result = Some(path); }
        proof {
            assert(all.take(i+1).drop_last() =~= all.take(i));
            assert(all.take(i+1).last() == all[i]);
            assert(rows.pending() =~= all.skip(i+1));
            i = i+1;
        }
    }
}

pub(crate) fn policy_target<T,F>(entry: &str, target: Option<String>, read: F)
    -> (out: Result<(String,Option<T>),String>)
    where F: FnOnce(&str) -> Result<T,String>,
    requires forall|s:&str| read.requires((s,)),
    ensures match target {
        None => out.is_ok() && out.unwrap().0@ == entry@ && out.unwrap().1.is_none(),
        Some(name) => exists|path:&str| #[trigger] path@ == name@ &&
            match out {
                Ok((chosen,Some(value))) => chosen == name && read.ensures((path,),Ok(value)),
                Ok((_,None)) => false,
                Err(e) => read.ensures((path,),Err(e)),
            },
    },
{
    match target {
        None => Ok((entry.to_string(),None)),
        Some(path) => {
            let value = read(path.as_str())?;
            Ok((path,Some(value)))
        },
    }
}

pub(crate) fn direct_policy<F>(selector: bool, version: Option<u64>, historical: bool, diagnostic: F)
    -> (out: Result<(),String>)
    where F: FnOnce(bool) -> String,
    requires forall|legacy: bool| diagnostic.requires((legacy,)),
    ensures out.is_ok() == (!selector && (version == Some(5) ||
            (historical && (version == Some(3) || version == Some(4))))),
        out.is_err() ==> diagnostic.ensures((!selector && !historical &&
            (version == Some(3) || version == Some(4)),),out->Err_0),
{
    if direct_target(selector,version,historical) { return Ok(()); }
    // Only a rejected document that is valid as historical data has a migration path.
    Err(diagnostic(direct_target(selector,version,true)))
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
pub struct Resolved {
    pub(crate) selected: String,
    pub(crate) values: BTreeMap<String, Value>,
}
#[cfg(not(verus_keep_ghost))]
impl Resolved {
    // verus-boundary f4ee40aa224efcfdefce8a519729b3ebafd7131dbfab74f3d686c688abdd14f3 Supply the fixed native map removal to selected_document.
    pub fn into_selected(mut self) -> Result<Value, String> {
        selected_document(&self.selected, |path| self.values.remove(path))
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
// verus-boundary 455add892e3538aa0b5a24929a3a1359de1def9fa9047b1efbb5c833bdead640 Supply relative_path and the native host prefix observation to selector_path.
fn host_path(path: &str, entry: Option<&str>) -> Result<(), String> {
    selector_path(
        path,
        entry,
        relative_path(path),
        path.starts_with(".chrono-harness/"),
    )
}

#[cfg(not(verus_keep_ghost))]
struct PlatformEntries(std::collections::btree_map::IntoIter<String, String>);

#[cfg(not(verus_keep_ghost))]
impl Platforms for PlatformEntries {
    // verus-boundary 5f19618bc15af56e52cf3776a000ac1cad98eeee74441a2bbf838a31790e11fc Consume one platform and path pair from the native ordered map iterator.
    fn next_platform(&mut self) -> Option<(String, String)> {
        self.0.next()
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e4f8e1596b5502a95e64e8c399634ef7bd1ba16f04909e2d63968e825ab722bc Bind selector_schema and select_document to the native decode before select_platform and platform_row inspect each entry.
fn select(entry: &str, policy: &Value) -> Result<Option<String>, String> {
    let schema = selector_schema(policy.get("schema").map(Value::as_str), || {
        format!(
            "{entry}: unsupported schema {}, use chrono-git-configs/v1 with platform paths",
            policy["schema"]
        )
    });
    select_document(
        schema,
        || host_path(entry, None),
        || serde_json::from_value::<Selector>(policy.clone()).map_err(|e| format!("{entry}: {e}")),
        |selector| {
            let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
            select_platform(
                PlatformEntries(selector.platforms.into_iter()),
                &platform,
                |name, path| platform_row(name, name.trim(), || host_path(path, Some(entry))),
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 687dbd8ebd75c06b86237b4eedba9333ca002e1760bc9e91b5316f1c0b0db160 Bind fixed document reads to policy_target and with_pending. Format the selected path, version and migration advice decided by direct_policy.
pub fn read_policy(
    entry: &str,
    historical: bool,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Resolved, String> {
    relative_path(entry)?;
    let mut document = |path: &str| json(&read(path)?).map_err(|e| format!("{path}: {e}"));
    let original = document(entry)?;
    let target = select(entry, &original)?;
    let mut values = BTreeMap::from([(entry.to_owned(), original)]);
    let (selected, extra) = policy_target(entry, target, document)?;
    crate::verified_lifecycle::with_pending(extra, (), |value| {
        values.insert(selected.clone(), value);
        Ok::<_, String>(())
    })?;
    let policy = &values[&selected];
    direct_policy(
        policy.get("schema").is_some(),
        policy["schema_version"].as_u64(),
        historical,
        |legacy| {
            let hint = if legacy {
                ". Use the chrono-worktree version pinned by this checkout or migrate to schema 5 following \
                 https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.3.6/README.md#migrate-git-configuration-for-020"
            } else {
                ""
            };
            format!(
                "{selected}: expected direct host schema_version 5 (3/4 only as historical data), got {}{hint}",
                policy["schema_version"]
            )
        },
    )?;
    Ok(Resolved { selected, values })
}
