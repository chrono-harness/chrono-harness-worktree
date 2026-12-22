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
use crate::process::{CommandSpec, resolve_program, run_process_observed_data};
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
    // verus-boundary 59f5e70072125efb3834442cb844a1bf9d057291c5c02be984f950ff7cca89db Resolve registration_program with the declared native PATH and build the worktree-inputs-v1 command.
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
        let mut env = BTreeMap::new();
        if let Some(path) = path {
            env.insert("PATH".into(), path.clone());
        }
        Ok(CommandSpec {
            program: executable
                .to_str()
                .ok_or("registration path is not UTF-8")?
                .into(),
            args: vec!["worktree-inputs-v1".into()],
            env,
            timeout_seconds: self.timeout_seconds,
            output_limit_bytes: self.output_limit_bytes,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
impl Client {
    // verus-boundary b20ca9b8d4f0d9a051c1bafc1dfb54af003136500d081452bce55fb52d402ebb Supply schema, program presence and the native executable identity lookup to bind_registration.
    pub(crate) fn bind(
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

    // verus-boundary 288e94b8f2cbf8804e3a350f70f7b3226b690e289588e284bdabf83e9b33594e Supply JSON rows, component splitting and relative path observations to recover_entries, artifact_directory and register_directory.
    fn standalone_artifacts(config: &Value) -> Result<Vec<&str>, String> {
        let rows = config["artifacts"]
            .as_array()
            .ok_or("missing worktree artifact registrations")?;
        let mut result = Vec::new();
        policy::recover_entries(&mut result, rows.len(), |result, i| {
            let row = &rows[i];
            let (prefix, physical) =
                policy::artifact_directory(row["path"].as_str(), |s| s.strip_suffix('/'))?;
            policy::register_directory(
                result,
                prefix,
                crate::document::relative_path(physical),
                row["tracked"].as_bool(),
                physical.split('/').all(policy::artifact_component),
            )?;
            Ok::<_, String>(result)
        })?;
        Ok(result)
    }

    // verus-boundary 9f9f8f6f4214db02db5127817fef12e28473c08e997f1f043ee0f2ce6af2ded9 Supply the FILEMAP registration, local validation and native query to registration_route and custody_path.
    pub(crate) fn custody(&self, config: &Value) -> Result<String, String> {
        let expected = config["registries"]["filemap"]
            .as_str()
            .ok_or("worktree custody FILEMAP path missing")?;
        crate::document::relative_path(expected)?;
        policy::registration_route(
            self.registered(),
            || Self::standalone_artifacts(config).map(|_| ()),
            |registered| {
                let result: Value =
                    registered.query(&json!({"operation":"custody-config","config":config}))?;
                policy::custody_path(expected, result["filemap_path"].as_str())
            },
        )?;
        Ok(expected.to_owned())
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

    // verus-boundary 660d09a49d3466d31d5ceb3480dc37f7fc14598af77b66728881e943739d9e4f Project each FILEMAP JSON path for relative_path in the recover_entries traversal.
    fn file_paths(filemap: &Value) -> Result<(), String> {
        let rows = filemap["files"]
            .as_array()
            .ok_or("missing worktree file registrations")?;
        policy::recover_entries((), rows.len(), |(), i| {
            crate::document::relative_path(
                rows[i]["path"]
                    .as_str()
                    .ok_or("worktree registration path")?,
            )
        })
    }

    // verus-boundary d0f4cea4840c34a94b6f6000cecbed55ab9c14487ab075032449a054416f342b Supply the native registration query or local starts_with operation to registration_route and standalone_paths.
    pub(crate) fn nonartifact_paths(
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
    // verus-boundary b56a1603ec5f2e71a2e10ef5a5acd25ba627266bf447b43996448ee3efd96d3b Serialize the native request, enforce registration_bound and supply captured bytes and diagnostics to command_response.
    pub(crate) fn query<T: serde::de::DeserializeOwned>(
        &self,
        request: &Value,
    ) -> Result<T, String> {
        let bytes = serde_json::to_vec(request).map_err(|e| e.to_string())?;
        // A resolved reservation can repeat its declaration for many tracked files.
        // The host response budget covers expansion beyond the original request.
        let bound = policy::registration_bound(
            bytes.len(),
            request.get("tree").is_some(),
            self.command.output_limit_bytes,
        )?;
        let _custody = crate::retention::forward_scope()?;
        let r = run_process_observed_data(&self.root, &self.command, &bytes, &self.digest, bound)?;
        policy::command_response(
            r.failure,
            r.exit_code,
            &r.stdout_bytes,
            |code| {
                format!(
                    "worktree-inputs-v1 exited {}: {}",
                    code,
                    r.stderr.trim_end()
                )
            },
            decode,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
pub type Registrations = RegistryInputs<Arc<Client>, Value>;

#[cfg(not(verus_keep_ghost))]
impl Registrations {
    // verus-boundary 28d6859c7a01f20540d0c6bd68d55db74aa60c82c8549574f66a6f1c18912a26 Bind the native snapshot query and JSON lookups to registration_route and load_registries, retaining the returned FILEMAP in from_documents.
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
                let config = documents
                    .get(selected)
                    .ok_or("missing worktree host configuration")?;
                let files = config["registries"]["filemap"]
                    .as_str()
                    .ok_or("missing worktree filemap")?;
                let filemap = documents
                    .get(files)
                    .ok_or("missing worktree filemap document")?;
                Client::file_paths(filemap)?;
                Client::standalone_artifacts(config)?;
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
