//! Worktree passes fixed host data to the installed registration command.
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub enum ClientMode<R> {
    Standalone,
    Registered(R),
}

impl<R> ClientMode<R> {
    pub(crate) fn registered(&self) -> (out: Option<&R>)
        ensures match self {
            Self::Standalone => out == None,
            Self::Registered(client) => out == Some(client),
        },
    {
        match self {
            Self::Standalone => None,
            Self::Registered(client) => Some(client),
        }
    }
}

/// The entry can be a selector. Keep it separate from the selected configuration.
pub struct RegistryInputs<C,V> {
    pub(crate) client: C,
    entry: String,
    config: V,
    filemap: V,
    projects: V,
    workflow: V,
}

impl<C,V> RegistryInputs<C,V> {
    pub closed spec fn documents(&self) -> (String,V,V,V,V) {
        (self.entry, self.config, self.filemap, self.projects, self.workflow)
    }

    fn from_documents(client: C, entry: &str, filemap: V, documents: (V,V,V)) -> (out: Self)
        ensures out.client == client, out.documents().0@ == entry@, out.documents().2 == filemap,
            out.documents().1 == documents.0, out.documents().3 == documents.1, out.documents().4 == documents.2,
    {
        let (config, projects, workflow) = documents;
        Self { client, entry: entry.to_string(), config, filemap, projects, workflow }
    }

    pub fn entry_path(&self) -> (out: &str)
        ensures out@ == self.documents().0@,
    { self.entry.as_str() }

    pub fn config(&self) -> (out: &V)
        ensures *out == self.documents().1,
    { &self.config }

    pub fn filemap(&self) -> (out: &V)
        ensures *out == self.documents().2,
    { &self.filemap }

    pub fn projects(&self) -> (out: &V)
        ensures *out == self.documents().3,
    { &self.projects }

    pub fn workflow(&self) -> (out: &V)
        ensures *out == self.documents().4,
    { &self.workflow }
}

pub(crate) fn same_config(selected: &str, reply: &str) -> (same: bool)
    ensures same == (selected@ == reply@),
{
    selected == reply
}

/// Match each remaining reply path to its first unused occurrence in the request.
pub open spec fn remaining_paths(request: Seq<String>, reply: Seq<String>, from: int, next: int) -> bool
    decreases request.len() - from,
{
    if next >= reply.len() { true }
    else if from >= request.len() { false }
    else {
        remaining_paths(request, reply, from + 1,
            if request[from]@ == reply[next]@ { next + 1 } else { next })
    }
}

pub(crate) fn ordered_paths(request: &[String], reply: &[String]) -> (accepted: bool)
    ensures accepted == remaining_paths(request@, reply@, 0, 0),
{
    let mut from = 0;
    let mut next = 0;
    while from < request.len() && next < reply.len()
        invariant from <= request.len(), next <= reply.len(),
            remaining_paths(request@, reply@, 0, 0) == remaining_paths(request@, reply@, from as int, next as int),
        decreases request.len() - from,
    {
        if request[from].as_str() == reply[next].as_str() {
            next += 1;
        }
        from += 1;
    }
    next == reply.len()
}
}

#[cfg(not(verus_keep_ghost))]
use crate::document::{decode, file_identity};
#[cfg(not(verus_keep_ghost))]
use crate::process::{CommandSpec, resolve_program, run_bulk};
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle as policy;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::Arc,
};

#[cfg(not(verus_keep_ghost))]
pub type Client = ClientMode<Registered>;

#[cfg(not(verus_keep_ghost))]
#[derive(Clone)]
pub struct Registered {
    root: PathBuf,
    command: CommandSpec,
    digest: String,
}

#[cfg(not(verus_keep_ghost))]
impl crate::Config {
    /// Bind the registration query and its declared nested runner search path.
    // verus-boundary aaf3f0fa76a7ff69198a4f36cc06b6e0546baa325d1875351841fd496d06c3f7 Resolve registration_program with the declared native PATH and build the worktree-inputs-v1 command.
    pub fn registration_command(
        &self,
        root: &Path,
        host_environment: &BTreeMap<String, String>,
    ) -> Result<CommandSpec, String> {
        let path = host_environment.get("PATH");
        let executable = resolve_program(
            root,
            policy::registration_program(self.registration_program.as_deref()),
            path.map(String::as_str),
        )?;
        Ok(CommandSpec {
            program: crate::facts::required_field(
                executable.to_str(),
                "registration path is not UTF-8",
            )?
            .into(),
            args: vec!["worktree-inputs-v1".into()],
            env: policy::registration_environment(path).into_iter().collect(),
            timeout_seconds: self.timeout_seconds,
            output_limit_bytes: self.output_limit_bytes,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
impl Client {
    // verus-boundary 88d00949c414099301be349145b6a17022a1ce890d490a79fdca4138dab4fb76 Supply schema, program presence and the native executable identity lookup to bind_registration.
    pub fn bind(
        root: &Path,
        config: &crate::Config,
        host_environment: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        policy::bind_registration(
            &config.schema,
            config.registration_program.is_some(),
            Self::Standalone,
            || {
                let command = config.registration_command(root, host_environment)?;
                Ok(Self::Registered(Registered {
                    root: root.to_owned(),
                    digest: file_identity(Path::new(&command.program))?.0,
                    command,
                }))
            },
        )
    }

    // verus-boundary dada2f3971af82d63b3727cf2bccb2934eb975fa978d7c31e8e10574a6640739 Supply JSON rows, component splitting and relative path observations to recover_entries, artifact_directory and register_directory.
    fn standalone_artifacts(config: &Value) -> Result<Vec<&str>, String> {
        let rows = crate::facts::required_field(
            config["artifacts"].as_array(),
            "missing worktree artifact registrations",
        )?;
        let mut result = Vec::new();
        policy::recover_entries(&mut result, rows.len(), |result, i| {
            let row = &rows[i];
            let (prefix, physical) =
                policy::artifact_directory(row["path"].as_str(), |s| s.strip_suffix('/'))?;
            let parts = physical.split('/');
            let count = parts.clone().count();
            policy::register_directory(
                result,
                prefix,
                crate::document::relative_path(physical),
                row["tracked"].as_bool(),
                policy::recover_entries(parts, count, |mut parts, _| {
                    let part = parts.next().ok_or(())?;
                    policy::require_match(policy::artifact_component(part), ())?;
                    Ok::<_, ()>(parts)
                })
                .is_ok(),
            )?;
            Ok::<_, String>(result)
        })?;
        Ok(result)
    }

    // verus-boundary 398196b08cd82e21b0e91954fe407a4a3c391bd70341020a7a94c9f45074e819 Supply path observations, registration_route, fixed blob read and JSON decode to custody_document.
    pub fn custody(
        &self,
        config: &Value,
        read: impl FnOnce(&str) -> Result<Vec<u8>, String>,
    ) -> Result<Value, String> {
        policy::custody_document(
            config["registries"]["filemap"].as_str(),
            crate::document::relative_path,
            |expected| {
                policy::registration_route(
                    self.registered(),
                    || Self::standalone_artifacts(config).map(|_| ()),
                    |registered| {
                        let result: Value = registered
                            .query(&json!({"operation":"custody-config","config":config}))?;
                        policy::custody_path(expected, result["filemap_path"].as_str())
                    },
                )
            },
            read,
            |bytes| decode(&bytes),
            |document| self.custody_filemap(document),
        )
    }

    // verus-boundary 99a7136b78c171bbec977b712b2f13b8d90dd7259eea1bf6fec719908e93f434 Supply the FILEMAP document, native query and JSON validity field to registration_route and custody_reply.
    pub(crate) fn custody_filemap(&self, filemap: &Value) -> Result<(), String> {
        policy::registration_route(
            self.registered(),
            || Self::file_paths(filemap),
            |registered| {
                let result: Value =
                    registered.query(&json!({"operation":"custody-filemap","filemap":filemap}))?;
                policy::custody_reply(result["valid"].as_bool())
            },
        )
    }

    // verus-boundary ca62c1fdd6a48b48660c69e8952f0a77ef34994741737dceb6180b60f1a30163 Project each FILEMAP JSON path for relative_path in the recover_entries traversal.
    fn file_paths(filemap: &Value) -> Result<(), String> {
        let rows = crate::facts::required_field(
            filemap["files"].as_array(),
            "missing worktree file registrations",
        )?;
        policy::recover_entries((), rows.len(), |(), i| {
            crate::document::relative_path(crate::facts::required_field(
                rows[i]["path"].as_str(),
                "worktree registration path",
            )?)
        })
    }

    // verus-boundary 441508e29af99ad854b4f887d0e01121cd1f572e60404a6ee29962e985db5264 Supply the native registration query or local starts_with operation to registration_route and standalone_paths.
    pub fn nonartifact_paths(
        &self,
        config: &Value,
        paths: &[String],
    ) -> Result<Vec<String>, String> {
        #[derive(Deserialize)]
        struct Paths {
            paths: Vec<String>,
        }
        policy::registration_route(
            self.registered(),
            || {
                let artifacts = Self::standalone_artifacts(config)?;
                Ok(policy::standalone_paths(
                    paths,
                    &artifacts,
                    |path, prefix| path.starts_with(prefix),
                ))
            },
            |registered| {
                registered_nonartifact_paths(&config["artifacts"], paths, |request| {
                    let reply: Paths = registered.query(request)?;
                    Ok(reply.paths)
                })
            },
        )
    }
}

/// Send the registered path batch and preserve only occurrences from that batch, in order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8544aa49287760359e75beae6158919f0cc44d7bc66933edf4de41c906304fda Serialize the artifact and path batch for the native query and supply its reply to checked_batch.
pub fn registered_nonartifact_paths(
    artifacts: &Value,
    paths: &[String],
    query: impl FnOnce(&Value) -> Result<Vec<String>, String>,
) -> Result<Vec<String>, String> {
    let reply = query(&json!({
        "operation": "nonartifact-paths",
        "config": {"artifacts": artifacts},
        "paths": paths,
    }));
    policy::checked_batch(paths, reply)
}
/// Build the registration command's snapshot from the selected commit's documents and modes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c0d9225406af6c311209606b9d52093053d3c636be6c369281cd92329150ef76 Bind snapshot_reserved and snapshot_tree to the selected FILEMAP, then project_snapshot and replay_entries to the exact ordered mode map.
pub fn registered_snapshot_request(
    entry: &str,
    selected: &str,
    documents: &BTreeMap<String, Value>,
    read_tree: impl FnOnce() -> Result<Arc<crate::facts::Tree>, String>,
) -> Result<Value, String> {
    let request = json!({"operation": "snapshot", "entry": entry, "documents": documents});
    let reserved = policy::snapshot_reserved(
        selected,
        |name| documents.get(name),
        |config| config["registries"]["filemap"].as_str(),
        |map| map.get("reserved_files"),
    );
    policy::project_snapshot(
        request,
        policy::snapshot_tree(reserved, read_tree),
        |tree| {
            let (_, modes) = policy::replay_entries(
                (tree.iter(), serde_json::Map::new()),
                tree.len(),
                |(mut entries, mut modes), _| {
                    let (path, entry) = entries.next().ok_or("incomplete snapshot tree")?;
                    modes.insert(path.clone(), Value::String(entry.mode.clone()));
                    Ok::<_, String>((entries, modes))
                },
            )?;
            Ok(modes)
        },
        |mut request, modes| {
            request["tree"] = Value::Object(modes);
            request
        },
    )
}

#[cfg(not(verus_keep_ghost))]
impl Registered {
    // verus-boundary 6418682319c301fd6faa3e38f622cb47539b28cbd28b83af679dc4878ff66435 Serialize the native request, apply registration_bound and invoke exchange verification from command_response after a successful observed process.
    pub fn query<T: serde::de::DeserializeOwned>(&self, request: &Value) -> Result<T, String> {
        let bytes = serde_json::to_vec(request).map_err(|e| e.to_string())?;
        // A resolved reservation can repeat its declaration for many tracked files.
        // The host response budget covers expansion beyond the original request.
        let bound = policy::registration_bound(
            bytes.len(),
            request.get("tree").is_some(),
            self.command.output_limit_bytes,
        )?;
        let _custody = crate::retention::forward_scope()?;
        let (r, exchange) = run_bulk(
            &self.root,
            self.command.clone(),
            &bytes,
            &self.digest,
            bound,
        )?;
        policy::command_response(
            r.failure,
            r.exit_code,
            r.stdout_bytes,
            |code| {
                format!(
                    "worktree-inputs-v1 exited {}: {}",
                    code,
                    r.stderr.trim_end()
                )
            },
            |bytes| decode(&exchange.finish(bytes)?),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
pub type Registrations = RegistryInputs<Arc<Client>, Value>;

#[cfg(not(verus_keep_ghost))]
impl Registrations {
    // verus-boundary c3d851a2ad368c3c1630cd5bc2670c2d10c9a2a161a7686e89f22acd0daf2492 Bind registration_route to standalone_filemap or the snapshot query, then load_registries before from_documents preserves the effective FILEMAP.
    pub(crate) fn load(
        client: Arc<Client>,
        mut documents: BTreeMap<String, Value>,
        entry: &str,
        selected: &str,
        read_tree: impl FnOnce() -> Result<Arc<crate::facts::Tree>, String>,
    ) -> Result<Self, String> {
        #[derive(Deserialize)]
        struct Snapshot {
            effective_config: String,
            filemap: Value,
        }
        let view = policy::registration_route(
            client.registered(),
            || {
                let filemap = policy::standalone_filemap(
                    documents.get(selected),
                    |config| config["registries"]["filemap"].as_str(),
                    |path| documents.get(path),
                    Client::file_paths,
                    |config| Client::standalone_artifacts(config).map(|_| ()),
                )?;
                // This tool consumes file ownership; execution edges belong to the optional judge.
                // Preserve the exact immutable filemap as the worktree's binding.
                Ok(Snapshot {
                    effective_config: selected.into(),
                    filemap: filemap.clone(),
                })
            },
            |registered| {
                registered.query(&registered_snapshot_request(
                    entry, selected, &documents, read_tree,
                )?)
            },
        )?;
        let documents = policy::load_registries(
            &mut documents,
            selected,
            &view.effective_config,
            |documents, name| documents.remove(name).map(|config| (documents, config)),
            |documents, config, field| {
                let value = policy::registry_document(
                    field,
                    config["registries"][field].as_str(),
                    |path| documents.remove(path),
                )?;
                Ok((documents, value))
            },
        )?;
        Ok(Self::from_documents(client, entry, view.filemap, documents))
    }
}
