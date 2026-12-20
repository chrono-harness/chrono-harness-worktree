//! Worktree passes fixed host data to the installed registration command.
use vstd::prelude::*;

verus! {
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
#[derive(Clone)]
pub(crate) enum Client {
    Standalone,
    Registered(Registered),
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone)]
pub(crate) struct Registered {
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

    // verus-boundary 64cbe607c5f40d4fc9e25465fac669ea084979606964d29fef8b6c27664edf29 Borrow the registered variant payload as an optional reference for registration_route.
    fn registered(&self) -> Option<&Registered> {
        match self {
            Self::Standalone => None,
            Self::Registered(client) => Some(client),
        }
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
// verus-boundary 9f41b039b97d99f07ebb162cb4b472b6c731f93201450f5205b55e5f9c440535 Supply the reserved_files key observation and the native Git mode map to snapshot_tree and JSON serialization.
pub fn registered_snapshot_request(
    entry: &str,
    selected: &str,
    documents: &BTreeMap<String, Value>,
    read_tree: impl FnOnce() -> Result<Arc<crate::facts::Tree>, String>,
) -> Result<Value, String> {
    let mut request = json!({"operation": "snapshot", "entry": entry, "documents": documents});
    let filemap = documents
        .get(selected)
        .and_then(|config| config["registries"]["filemap"].as_str())
        .and_then(|path| documents.get(path));
    let reserved = filemap
        .and_then(|document| document.get("reserved_files"))
        .is_some();
    if let Some(tree) = policy::snapshot_tree(reserved, read_tree)? {
        request["tree"] = tree
            .iter()
            .map(|(path, entry)| (path.clone(), Value::String(entry.mode.clone())))
            .collect::<serde_json::Map<_, _>>()
            .into();
    }
    Ok(request)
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
pub(crate) struct Registrations {
    pub(crate) client: Arc<Client>,
    entry: String,
    config: Value,
    filemap: Value,
    projects: Value,
    workflow: Value,
}

#[cfg(not(verus_keep_ghost))]
impl Registrations {
    // verus-boundary 0085e4fe47599d1e777c03561c7c5d44c45524cd1c58d55f05d56262fe9ce872 Supply native document lookups, snapshot query and JSON registry fields to registration_route, load_registries and registry_document.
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
        let (config, projects, workflow) = policy::load_registries(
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
        Ok(Self {
            client,
            entry: entry.into(),
            config,
            filemap: view.filemap,
            projects,
            workflow,
        })
    }
    // verus-boundary e7bbd7bbd84fe63772e719df9127c4a66879975750405d1035a7239db94f2dec Borrow the selected entry path from the native snapshot.
    pub(crate) fn entry_path(&self) -> &str {
        &self.entry
    }
    // verus-boundary babdffa4bca8da01589229099d48d152bed26c4092448f7ccbe9edee150f4791 Borrow the validated configuration JSON document.
    pub(crate) fn config(&self) -> &Value {
        &self.config
    }
    // verus-boundary 7922d11fb99a658060b902a7811150ab9d554c19e5935939a1487ec65271baef Borrow the fixed FILEMAP JSON document.
    pub(crate) fn filemap(&self) -> &Value {
        &self.filemap
    }
    // verus-boundary 2f2404fdefd8a9ec71bf7e51e901eeb166d9c079ab89b8f09c34719e732c3b25 Borrow the projects JSON document consumed by load_registries.
    pub(crate) fn projects(&self) -> &Value {
        &self.projects
    }
    // verus-boundary 255c63273aa381f1e645331f1ea40c64cdd0dcb6aca467eed1aa0a8ef20c8ced Borrow the workflow JSON document consumed by load_registries.
    pub(crate) fn workflow(&self) -> &Value {
        &self.workflow
    }
}
