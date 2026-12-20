#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Successful detached checkout evidence binds the sole Git registration to the requested commit.
pub fn detached_checkout_matches(requested: &str, head: &str, detached: bool,
    unique_registration: bool) -> (accepted: bool)
    ensures accepted == (requested@ == head@ && detached && unique_registration),
{
    requested == head && detached && unique_registration
}

/// A failed peel or Git deletion leaves the temporary reference unresolved in the report.
pub(crate) fn release_fetched_ref<D>(base: &str, peeled: &str, remove: D)
    -> (result: Result<(), String>)
    where D: FnOnce() -> Result<(), String>,
    requires remove.requires(()),
    ensures if base@ == peeled@ { remove.ensures((), result) }
        else { result.is_err() && result->Err_0@ == "fetched target is not a commit"@ },
{
    if base == peeled { remove() }
    else { Err("fetched target is not a commit".to_string()) }
}

#[verifier::prophetic]
pub open spec fn report_input_scope_result<S, T, R, E, O, P, C>(
    initial: S, operation: Seq<char>, publication: Option<T>,
    outputs: O, inputs: P, caller: C, out: (S, Result<Option<R>, E>),
) -> bool
    where O: FnOnce(S, T) -> (S, Result<R, E>),
        P: FnOnce(S, T) -> (S, Result<R, E>),
        C: FnOnce(S) -> (S, Result<R, E>),
{
    let selected = match out.1 {
        Ok(Some(scope)) => Some((out.0, Ok::<R, E>(scope))),
        Err(error) => Some((out.0, Err::<R, E>(error))),
        Ok(None) => None,
    };
    match selected {
        None => operation == "maintain"@ && publication.is_none() && out.0 == initial,
        Some(selected) => match publication {
            Some(publication) => if operation == "maintain"@ {
                outputs.ensures((initial, publication), selected)
            } else {
                inputs.ensures((initial, publication), selected)
            },
            None => operation != "maintain"@ && caller.ensures((initial,), selected),
        },
    }
}

/// 维护只保管子输出；普通活动保管实际发布方或调用方读取的输入。
pub fn select_report_input_scope<S, T, R, E, O, P, C>(
    state: S, operation: &str, publication: Option<T>, outputs: O, inputs: P, caller: C,
) -> (out: (S, Result<Option<R>, E>))
    where O: FnOnce(S, T) -> (S, Result<R, E>),
        P: FnOnce(S, T) -> (S, Result<R, E>),
        C: FnOnce(S) -> (S, Result<R, E>),
    requires forall|state: S, publication: T| outputs.requires((state, publication)),
        forall|state: S, publication: T| inputs.requires((state, publication)),
        forall|state: S| caller.requires((state,)),
    ensures report_input_scope_result(state, operation@, publication, outputs, inputs, caller, out),
{
    let ghost initial = state;
    let ghost original = publication;
    let maintenance = operation == "maintain";
    let selected = match publication {
        Some(publication) => if maintenance {
            outputs(state, publication)
        } else {
            inputs(state, publication)
        },
        None => if maintenance {
            return (state, Ok(None));
        } else {
            caller(state)
        },
    };
    let ghost completed = selected;
    let (state, result) = selected;
    let out = (state, match result {
        Ok(scope) => Ok(Some(scope)),
        Err(error) => Err(error),
    });
    proof {
        match original {
            Some(publication) => if maintenance {
                assert(outputs.ensures((initial, publication), completed));
            } else {
                assert(inputs.ensures((initial, publication), completed));
            },
            None => { assert(caller.ensures((initial,), completed)); },
        }
    }
    out
}

}

#[cfg(not(verus_keep_ghost))]
use crate::document::no_symlink_parents;
#[cfg(not(verus_keep_ghost))]
use crate::document::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::process::{self as observation, CommandSpec, ProcessResult, run_process_observed};
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::{Config, Start};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    path::{Path, PathBuf},
    sync::Arc,
};
#[cfg(not(verus_keep_ghost))]
use time::{OffsetDateTime, format_description::well_known::Rfc3339};

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Runner {
    pub(crate) report_guard: Option<crate::ownership::DirectoryLease>,
    registration_root: PathBuf,
    registration_client: Option<Arc<crate::registration::Client>>,
    pub(crate) config: Config,
    pub(crate) birth_lease: Option<crate::ownership::Lease>,
    pub(crate) coordinator_inputs: Option<crate::retention::ReadScope>,
    pub(crate) environment: BTreeMap<String, String>,
    tool: observation::Tool,
    processes: Vec<Value>,
    immutable_blobs: BTreeMap<(PathBuf, String, String), Vec<u8>>,
    immutable_trees: BTreeMap<(PathBuf, String), Arc<facts::Tree>>,
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct CheckoutIdentity {
    pub(crate) top: PathBuf,
    pub(crate) common: PathBuf,
    pub(crate) metadata: PathBuf,
    pub(crate) head: String,
    pub(crate) branch: String,
}
#[cfg(not(verus_keep_ghost))]
impl Runner {
    pub(crate) fn sync_default_branch(
        &mut self,
        root: &Path,
        fetched_branch: Option<&str>,
        base: &str,
    ) -> Value {
        if !self.config.sync_default_branch {
            return value!({"status":"disabled"});
        }
        let Some(branch) = fetched_branch else {
            return value!({"status":"skipped","reason":"base was not fetched from the configured remote"});
        };
        let remote = self.config.remote.clone();
        crate::default_branch::sync(self, root, &remote, branch, base)
    }

    pub(crate) fn registration(&mut self) -> Result<Arc<crate::registration::Client>, String> {
        if let Some(client) = &self.registration_client {
            return Ok(Arc::clone(client));
        }
        let client = Arc::new(crate::registration::Client::bind(
            &self.registration_root,
            &self.config,
            &self.environment,
        )?);
        self.registration_client = Some(Arc::clone(&client));
        Ok(client)
    }

    pub(crate) fn command(&mut self, root: &Path, args: &[&str]) -> Result<ProcessResult, String> {
        self.input(root, args, &[])
    }
    pub(crate) fn input(
        &mut self,
        root: &Path,
        args: &[&str],
        input: &[u8],
    ) -> Result<ProcessResult, String> {
        self.observe(root, args, input, false, None, self.config.timeout_seconds)
    }
    fn observe(
        &mut self,
        root: &Path,
        args: &[&str],
        input: &[u8],
        literal_inventory: bool,
        input_limit: Option<usize>,
        timeout_seconds: u64,
    ) -> Result<ProcessResult, String> {
        let mut environment = self.environment.clone();
        if literal_inventory {
            // Artifact ownership uses literal, case-sensitive registered prefixes.
            // Record these command-specific overrides in the actual process result.
            for key in facts::LITERAL_PATHSPEC_CONTROLS {
                environment.insert(key.into(), "0".into());
            }
        }
        let mut argv = vec!["--no-replace-objects".into()];
        argv.extend(args.iter().map(|s| (*s).into()));
        let spec = CommandSpec {
            program: self
                .tool
                .path
                .to_str()
                .ok_or("Git path is not UTF-8")?
                .into(),
            args: argv.clone(),
            env: environment,
            timeout_seconds,
            output_limit_bytes: self.config.output_limit_bytes,
        };
        let _custody = crate::retention::forward_scope()?;
        let result = match input_limit {
            Some(limit) => crate::process::run_process_observed_data(
                root,
                &spec,
                input,
                &self.tool.sha256,
                limit,
            ),
            None => run_process_observed(root, &spec, input, &self.tool.sha256),
        };
        match result {
            Ok(process) => {
                let mut record = value!({"root":root,"argv":argv});
                record["process"] = process.compact()?;
                if let Some(limit) = input_limit {
                    record["immutable_input_transport"] = value!({"stdout_limit_bytes":limit,
                        "stderr_limit_bytes":self.config.output_limit_bytes});
                }
                self.processes.push(record);
                if let Some(error) = &process.failure {
                    return Err(error.clone());
                }
                Ok(process)
            }
            Err(error) => {
                self.processes
                    .push(value!({"root":root,"argv":argv,"process":null,"error":error}));
                Err(error)
            }
        }
    }
    pub(crate) fn git(&mut self, root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
        let process = self.command(root, args)?;
        Self::output(process, args)
    }
    pub(crate) fn remove_host_checkout(
        &mut self,
        root: &Path,
        path: &str,
        seconds: u64,
    ) -> Result<(), String> {
        let args = ["worktree", "remove", "--", path];
        let result = self.observe(root, &args, &[], false, None, seconds)?;
        Self::output(result, &args).map(|_| ())
    }
    pub(crate) fn index_observation(
        &mut self,
        root: &Path,
        args: &[&str],
        limit: usize,
    ) -> Result<Vec<u8>, String> {
        let result = self.observe(
            root,
            args,
            &[],
            false,
            Some(limit),
            self.config.timeout_seconds,
        )?;
        if let Some(record) = self.processes.last_mut().and_then(Value::as_object_mut) {
            if let Some(transport) = record.remove("immutable_input_transport") {
                record.insert("index_observation_transport".into(), transport);
            }
        }
        Self::output(result, args)
    }
    pub(crate) fn literal_inventory(
        &mut self,
        root: &Path,
        args: &[&str],
    ) -> Result<Vec<u8>, String> {
        let process = self.observe(root, args, &[], true, None, self.config.timeout_seconds)?;
        Self::output(process, args)
    }
    fn output(process: ProcessResult, args: &[&str]) -> Result<Vec<u8>, String> {
        if process.exit_code != 0 {
            return Err(format!(
                "Git {} exited {}: {}",
                args[0], process.exit_code, process.stderr
            ));
        }
        Ok(process.stdout_bytes)
    }
    pub(crate) fn text(&mut self, root: &Path, args: &[&str]) -> Result<String, String> {
        String::from_utf8(self.git(root, args)?).map_err(|_| "Git output is not UTF-8".into())
    }
    pub(crate) fn oid(&mut self, root: &Path, revision: &str) -> Result<String, String> {
        let oid = self
            .text(
                root,
                &["rev-parse", "--verify", "--end-of-options", revision],
            )?
            .trim()
            .to_string();
        facts::full_oid(&oid)?;
        Ok(oid)
    }
    /// Read the current checkout identity in one Git invocation. This is a live
    /// observation, never an immutable-object cache or a cross-effect snapshot.
    pub(crate) fn checkout_identity(&mut self, root: &Path) -> Result<CheckoutIdentity, String> {
        checkout_identity(root, |args| self.text(root, args))
    }
    pub(crate) fn tree(&mut self, root: &Path, oid: &str) -> Result<Arc<facts::Tree>, String> {
        facts::full_oid(oid)?;
        let key = (root.to_path_buf(), oid.to_owned());
        if let Some(tree) = self.immutable_trees.get(&key) {
            return Ok(tree.clone());
        }
        let tree = Arc::new(facts::parse_tree(
            &self.git(root, &["ls-tree", "-rz", "--full-tree", oid])?,
        )?);
        self.immutable_trees.insert(key, tree.clone());
        Ok(tree)
    }
    pub(crate) fn blob(&mut self, root: &Path, oid: &str, path: &str) -> Result<Vec<u8>, String> {
        facts::full_oid(oid)?;
        let key = (root.to_path_buf(), oid.to_owned(), path.to_owned());
        if let Some(bytes) = self.immutable_blobs.get(&key) {
            return Ok(bytes.clone());
        }
        // Keep original successful reads within this operation. Mutable HEAD,
        // checkout bytes, attachment and policy comparisons still run each time.
        let bytes = if let Some(limit) = self.config.immutable_input_limits.get(path).copied() {
            facts::acquire_immutable_input(oid, path, limit, |args, input, transport| {
                let process = self.observe(
                    root,
                    args,
                    input,
                    false,
                    transport,
                    self.config.timeout_seconds,
                )?;
                Self::output(process, args)
            })?
        } else {
            self.git(root, &["show", &format!("{oid}:{path}")])?
        };
        self.immutable_blobs.insert(key, bytes.clone());
        Ok(bytes)
    }
    fn registry_blobs(
        &mut self,
        root: &Path,
        oid: &str,
        paths: &[String],
    ) -> Result<Vec<(String, Vec<u8>)>, String> {
        facts::full_oid(oid)?;
        let pending = paths
            .iter()
            .filter(|path| {
                !self.immutable_blobs.contains_key(&(
                    root.to_path_buf(),
                    oid.into(),
                    (*path).clone(),
                ))
            })
            .cloned()
            .collect::<Vec<_>>();
        // Explicit data contracts bypass diagnostic-sized registry batching.
        for path in &pending {
            if self.config.immutable_input_limits.contains_key(path) {
                self.blob(root, oid, path)?;
            }
        }
        let pending = pending
            .into_iter()
            .filter(|path| {
                !self
                    .immutable_blobs
                    .contains_key(&(root.to_path_buf(), oid.into(), path.clone()))
            })
            .collect::<Vec<_>>();
        let acquired = facts::acquire_registry_blobs(
            oid,
            &pending,
            self.config.output_limit_bytes,
            |args, input| {
                let process = self.input(root, args, input)?;
                Self::output(process, args)
            },
        )?;
        for (path, bytes) in acquired {
            self.immutable_blobs
                .insert((root.to_path_buf(), oid.into(), path), bytes);
        }
        Ok(paths
            .iter()
            .map(|path| {
                (
                    path.clone(),
                    self.immutable_blobs[&(root.to_path_buf(), oid.into(), path.clone())].clone(),
                )
            })
            .collect())
    }
    pub(crate) fn inventory(
        &mut self,
        root: &Path,
    ) -> Result<Vec<BTreeMap<String, String>>, String> {
        let text = self.text(root, &["worktree", "list", "--porcelain", "-z"])?;
        parse_inventory(&text)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn checkout_identity(
    root: &Path,
    git: impl FnOnce(&[&str]) -> Result<String, String>,
) -> Result<CheckoutIdentity, String> {
    let observed = git(&[
        "rev-parse",
        "--show-toplevel",
        "--git-common-dir",
        "--absolute-git-dir",
        "HEAD",
        "--symbolic-full-name",
        "HEAD",
    ])?;
    let fields: Vec<_> = observed.trim_end_matches('\n').split('\n').collect();
    if fields.len() != 5 || fields.iter().any(|field| field.is_empty()) {
        return Err("invalid Git checkout identity observation".into());
    }
    facts::full_oid(fields[3])?;
    Ok(CheckoutIdentity {
        top: root.join(fields[0]),
        common: root.join(fields[1]),
        metadata: root.join(fields[2]),
        head: fields[3].into(),
        branch: fields[4].into(),
    })
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn parse_inventory(text: &str) -> Result<Vec<BTreeMap<String, String>>, String> {
    let mut rows = vec![];
    for record in text.split("\0\0").filter(|r| !r.is_empty()) {
        let mut fields = BTreeMap::new();
        for field in record.split('\0').filter(|s| !s.is_empty()) {
            let (key, v) = field.split_once(' ').unwrap_or((field, ""));
            if fields.insert(key.into(), v.into()).is_some() {
                return Err("duplicate Git worktree inventory field".into());
            }
        }
        if !fields.contains_key("worktree") {
            return Err("missing Git worktree inventory path".into());
        }
        rows.push(fields);
    }
    Ok(rows)
}

#[cfg(not(verus_keep_ghost))]
fn destination(path: &Path) -> Result<PathBuf, String> {
    let parent = path.parent().ok_or("destination has no parent")?;
    let name = path.file_name().ok_or("destination has no name")?;
    let target = fs::canonicalize(parent)
        .map_err(|e| format!("destination parent: {e}"))?
        .join(name);
    match fs::symlink_metadata(&target) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(target),
        Ok(_) => Err("destination already exists; preserve it and choose a new path".into()),
        Err(e) => Err(e.to_string()),
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn detached(args: &[String]) -> Result<Value, String> {
    let [_, root_key, root, commit_key, commit, path_key, path] = args else {
        return Err("usage: chrono-worktree checkout-detached --host-root ROOT --commit OID --path DESTINATION".into());
    };
    if root_key != "--host-root" || commit_key != "--commit" || path_key != "--path" {
        return Err("expected --host-root ROOT --commit OID --path DESTINATION".into());
    }
    facts::full_oid(commit)?;
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let config_path = ".chrono-harness/worktree.json";
    let (config, bytes) = crate::configuration(&root, config_path)?;
    if config.automatic_cleanup.is_some() {
        return Err("detached checkout requires a host-managed worktree lifecycle".into());
    }
    with_report(
        &root,
        config_path,
        config,
        &bytes,
        "checkout-detached",
        "created",
        |r, _, report| {
            let source = r.checkout_identity(&root)?;
            if fs::canonicalize(source.top).map_err(|e| e.to_string())? != root {
                return Err("host root must be the actual Git checkout root".into());
            }
            if r.blob(&root, &source.head, config_path)? != bytes {
                return Err("worktree configuration differs from source commit".into());
            }
            let target = destination(&root.join(path))?;
            let inventory = r.inventory(&root)?;
            // A linked checkout may be older than the coordinator's committed lifecycle policy.
            // This standalone entry is owned by the actual coordinator.
            if inventory
                .first()
                .and_then(|row| row.get("worktree"))
                .map(Path::new)
                != Some(root.as_path())
            {
                return Err("run detached checkout from the main worktree".into());
            }
            if inventory
                .iter()
                .any(|row| target.starts_with(Path::new(&row["worktree"])))
            {
                return Err("destination overlaps a registered worktree".into());
            }
            if r.oid(&root, &format!("{commit}^{{commit}}"))? != *commit {
                return Err("requested object must itself be a commit".into());
            }
            let path = target.to_str().ok_or("destination is not UTF-8")?;
            report["base"] = value!(commit);
            report["destination"] = value!(target);
            // Reserve an absent path atomically. Git accepts the resulting empty directory.
            fs::create_dir(&target).map_err(|e| format!("reserve new destination: {e}"))?;
            r.git(&root, &["worktree", "add", "--detach", "--", path, commit])?;
            let rows = r.inventory(&root)?;
            let mut records = rows
                .iter()
                .filter(|row| row.get("worktree").is_some_and(|p| p == path));
            let row = records
                .next()
                .ok_or("missing detached worktree registration")?;
            if !detached_checkout_matches(
                commit,
                row.get("HEAD").map(String::as_str).unwrap_or(""),
                row.contains_key("detached") && !row.contains_key("branch"),
                records.next().is_none(),
            ) {
                return Err("detached worktree registration differs from requested commit".into());
            }
            let observed = r.checkout_identity(&target)?;
            if !detached_checkout_matches(
                commit,
                &observed.head,
                observed.branch == "HEAD",
                fs::canonicalize(observed.top).map_err(|e| e.to_string())? == target
                    && fs::canonicalize(observed.common).map_err(|e| e.to_string())?
                        == fs::canonicalize(source.common).map_err(|e| e.to_string())?,
            ) {
                return Err("detached checkout identity differs from registration".into());
            }
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn ensure_identity(
    r: &mut Runner,
    source: &Path,
    target: &Path,
    branch: &str,
    base: &str,
    token: &str,
) -> Result<(), String> {
    let inventory = r.inventory(source)?;
    let rows: Vec<_> = inventory
        .iter()
        .filter(|row| row.get("worktree").is_some_and(|s| Path::new(s) == target))
        .collect();
    if rows.len() != 1
        || rows[0].get("HEAD").map(String::as_str) != Some(base)
        || rows[0].get("branch") != Some(&format!("refs/heads/{branch}"))
        || rows[0].get("locked").map(String::as_str) != Some(token)
        || rows[0].contains_key("prunable")
    {
        return Err("created worktree identity or lock changed; preserve it for recovery".into());
    }
    if r.oid(target, "HEAD")? != base
        || r.text(target, &["symbolic-ref", "HEAD"])?.trim() != format!("refs/heads/{branch}")
        || fs::canonicalize(r.text(target, &["rev-parse", "--show-toplevel"])?.trim())
            .map_err(|e| e.to_string())?
            != target
    {
        return Err(
            "created checkout differs from requested clean snapshot; preserve it for recovery"
                .into(),
        );
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn paths(bytes: Vec<u8>) -> Result<BTreeSet<String>, String> {
    let text = String::from_utf8(bytes).map_err(|_| "Git path is not UTF-8")?;
    if !text.is_empty() && !text.ends_with('\0') {
        return Err("incomplete Git path inventory".into());
    }
    let mut paths = BTreeSet::new();
    for path in text.split('\0').filter(|p| !p.is_empty()) {
        crate::document::relative_path(path)?;
        if !paths.insert(path.to_string()) {
            return Err("duplicate Git path".into());
        }
    }
    Ok(paths)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn cleanliness(r: &mut Runner, target: &Path, config: &Value) -> Result<(), String> {
    let head = r.oid(target, "HEAD")?;
    cleanliness_at(r, target, &head, config)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn cleanliness_at(
    r: &mut Runner,
    target: &Path,
    candidate: &str,
    config: &Value,
) -> Result<(), String> {
    exact_checkout(r, target, candidate)?;
    untracked(r, target, config)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn exact_checkout(r: &mut Runner, target: &Path, tree: &str) -> Result<(), String> {
    observe_checkout(r, target, tree, false)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn check_input_cleanliness(
    r: &mut Runner,
    target: &Path,
    candidate: &str,
    config: &Value,
) -> Result<(), String> {
    observe_checkout(r, target, candidate, true)?;
    untracked(r, target, config)
}
#[cfg(not(verus_keep_ghost))]
fn observe_checkout(
    r: &mut Runner,
    target: &Path,
    tree: &str,
    observe_submodules: bool,
) -> Result<(), String> {
    let expected = r.tree(target, tree)?;
    let index = r.git(target, &["ls-files", "--stage", "-z"])?;
    let mut declarations = None;
    let changes = facts::checkout_changes_with_gitlinks(target, &expected, &index, |path, oid| {
        // Lifecycle operations do not yet preserve a submodule's own repository.
        if !observe_submodules {
            return Ok(false);
        }
        let result = (|| {
            if declarations.is_none() {
                let paths = if expected.get(".gitmodules").is_some_and(|entry| {
                    entry.kind == "blob" && matches!(entry.mode.as_str(), "100644" | "100755")
                }) {
                    let object = format!("{tree}:.gitmodules");
                    let args = [
                        "config",
                        "--no-includes",
                        "--null",
                        "--blob",
                        &object,
                        "--get-regexp",
                        r"^submodule\..*\.path$",
                    ];
                    let observed = r.command(target, &args)?;
                    if observed.exit_code == 1
                        && observed.stdout_bytes.is_empty()
                        && observed.stderr.is_empty()
                    {
                        BTreeSet::new()
                    } else {
                        facts::gitmodule_paths(&Runner::output(observed, &args)?)?
                            .into_iter()
                            .map(str::to_owned)
                            .collect()
                    }
                } else {
                    BTreeSet::new()
                };
                declarations = Some(paths);
            }
            if !declarations
                .as_ref()
                .is_some_and(|paths| paths.contains(path))
            {
                return Ok(false);
            }
            facts::gitlink_checkout_matches(target, path, oid, |directory, args| {
                r.git(directory, args)
            })
        })();
        result.map_err(|error: String| {
            format!("E_SNAPSHOT_DIRTY: cannot verify submodule {path:?}: {error}")
        })
    })?;
    if let Some(path) = changes.first() {
        return Err(format!(
            "E_SNAPSHOT_DIRTY: index or working tree differs from the requested snapshot at {path:?}; preserve it for recovery"
        ));
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn untracked(r: &mut Runner, target: &Path, config: &Value) -> Result<(), String> {
    let artifacts = facts::artifact_directories(config)?;
    let exclusions = facts::artifact_exclusions(&artifacts);
    // Read both ignored and nonignored files together. An ignore-rule change
    // between two complementary queries must not make a present file disappear.
    // Admission only needs to find unregistered work, not list every file in it.
    let mut args = vec![
        "ls-files",
        "--others",
        "--directory",
        "--no-empty-directory",
        "-z",
        "--",
        ".",
    ];
    args.extend(exclusions.iter().map(String::as_str));
    let observed: Vec<_> = paths(r.literal_inventory(target, &args)?)?
        .into_iter()
        .collect();
    if let Some(path) = r
        .registration()?
        .nonartifact_paths(config, &observed)?
        .first()
    {
        return Err(format!(
            "E_SNAPSHOT_DIRTY: untracked path {path:?} is outside the registered artifact directories; preserve it for recovery"
        ));
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn execute(
    r: &mut Runner,
    o: &Start,
    bytes: &[u8],
    token: &str,
    report: &mut Value,
    keep_locked: bool,
) -> Result<(), String> {
    let source = &o.root;
    let observed = r.checkout_identity(source)?;
    if fs::canonicalize(&observed.top).map_err(|e| e.to_string())? != *source {
        return Err("host root must be the actual Git checkout root".into());
    }
    let source_head = observed.head;
    report["source_commit"] = value!(source_head);
    report["creation_kind"] = value!(o.kind);
    if r.blob(source, &source_head, &o.config_path)? != bytes {
        return Err("worktree configuration differs from source commit".into());
    }
    let source_config_path = r.config.host_config.clone();
    let (source_registrations, source_digest) =
        registrations(r, source, &source_head, &source_config_path)?;
    let target_branch = source_registrations.workflow()["target_branch"]
        .as_str()
        .ok_or("missing registered target branch")?
        .to_string();
    let remote = r.config.remote.clone();
    // Inspect the commit object itself. A shallow clone can hide a real parent from rev-list.
    let initial = r.config.initial_remote_default
        && crate::facts::commit_parents(&r.git(source, &["cat-file", "commit", &source_head])?)?
            .is_empty();
    let target_ref = if initial {
        let (reference, advertised) = crate::default_branch::advertised_head(r, source, &remote)?
            .ok_or("initial worktree requires a symbolic remote HEAD")?;
        if !reference.starts_with("refs/heads/") || advertised != source_head {
            return Err(
                "initial worktree requires the remote default branch at the source commit".into(),
            );
        }
        reference
    } else {
        format!("refs/heads/{target_branch}")
    };
    r.git(source, &["check-ref-format", &target_ref])?;
    let target = destination(&o.destination)?;
    for row in r.inventory(source)? {
        let existing = Path::new(row.get("worktree").unwrap());
        if target.starts_with(existing) {
            return Err("destination overlaps an existing worktree".into());
        }
    }
    let fetch_ref = format!("refs/chrono-harness/fetch/{token}");
    let spec = format!("{target_ref}:{fetch_ref}");
    report["fetch_ref"] = value!(fetch_ref);
    report["remote"] = value!(remote);
    report["target_ref"] = value!(target_ref);
    registered_policy(
        &source_registrations,
        &o.config_path,
        &r.config.report_directory,
    )?;
    report["source_registry_digest"] = value!(source_digest);
    crate::fetch_recovery::publish(source, report)?;
    r.git(
        source,
        &[
            "fetch",
            "--no-tags",
            "--no-write-fetch-head",
            "--refmap=",
            "--",
            &remote,
            &spec,
        ],
    )?;
    let base = r.oid(source, &fetch_ref)?;
    let tree = r.oid(source, &format!("{base}^{{tree}}"))?;
    let peeled = r.oid(source, &format!("{base}^{{commit}}"))?;
    release_fetched_ref(&base, &peeled, || {
        report["base"] = value!(base);
        report["base_tree"] = value!(tree);
        r.git(
            source,
            &["update-ref", "--no-deref", "-d", &fetch_ref, &base],
        )?;
        Ok(())
    })?;
    report["fetch_ref_removed"] = value!(true);
    if initial {
        let (reference, oid) = crate::default_branch::advertised_head(r, source, &remote)?
            .ok_or("initial worktree lost the symbolic remote HEAD")?;
        if !crate::default_branch::initial_root_matches(
            &target_ref,
            &source_head,
            &base,
            &reference,
            &oid,
        ) {
            return Err("remote default branch changed during initial worktree creation".into());
        }
    }
    if r.blob(source, &base, &o.config_path)? != bytes {
        return Err(
            "fetched target changed worktree configuration; adopt it before starting".into(),
        );
    }
    let config_path = r.config.host_config.clone();
    let (registrations, registry_digest) = registrations(r, source, &base, &config_path)?;
    let workflow = registrations.workflow();
    if workflow["target_branch"] != target_branch {
        return Err("fetched target changed target branch; adopt its configuration".into());
    }
    registered_policy(&registrations, &o.config_path, &r.config.report_directory)?;
    let prefix_key = format!("{}_prefix", o.kind);
    let prefix = workflow[&prefix_key]
        .as_str()
        .ok_or("missing registered branch prefix")?;
    let branch = format!("{prefix}{}", o.name);
    let branch_ref = format!("refs/heads/{branch}");
    r.git(source, &["check-ref-format", &branch_ref])?;
    let old = r.command(source, &["show-ref", "--verify", "--quiet", &branch_ref])?;
    match old.exit_code {
        1 => (),
        0 => return Err("branch already exists; preserve it and choose a new name".into()),
        n => return Err(format!("branch lookup exited {n}")),
    }
    if destination(&target)? != target {
        return Err("destination changed during preparation".into());
    }
    let started = OffsetDateTime::now_utc()
        .format(&Rfc3339)
        .map_err(|e| e.to_string())?;
    report["branch_ref"] = value!(branch);
    report["destination"] = value!(target);
    report["branch_started_at"] = value!(started);
    report["registry_digest"] = value!(registry_digest);
    let path = target.to_str().ok_or("destination is not UTF-8")?;
    crate::recovery::publish(source, report)?;
    // No existing branch reset, no inherited tracking setup, no restore recipe.
    r.git(
        source,
        &[
            "worktree",
            "add",
            "--lock",
            "--reason",
            token,
            "--no-track",
            "-b",
            &branch,
            "--",
            path,
            &base,
        ],
    )?;
    ensure_identity(r, source, &target, &branch, &base, token)?;
    cleanliness(r, &target, registrations.config())?;
    report["context"] = value!({"base":base,"candidate":base,"dev_tip":base,"fork_point":base,"branch_ref":branch,"branch_started_at":started});
    if keep_locked {
        return Ok(());
    }
    unlock(r, source, path, &branch_ref, &base)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn registered_policy(
    registrations: &Registrations,
    policy: &str,
    report_directory: &str,
) -> Result<(), String> {
    registered_policy_inputs(
        registrations.config(),
        registrations.filemap(),
        policy,
        report_directory,
    )
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn registered_policy_inputs(
    config: &Value,
    filemap: &Value,
    policy: &str,
    report_directory: &str,
) -> Result<(), String> {
    if !filemap["files"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["path"] == policy)
    {
        return Err("worktree configuration is not explicitly registered in FILEMAP".into());
    }
    if !config["artifacts"].as_array().unwrap().iter().any(|a| {
        a["tracked"] == false
            && a["path"]
                .as_str()
                .is_some_and(|p| report_directory.starts_with(p))
    }) {
        return Err("worktree report directory lacks a registered untracked artifact owner".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn unlock(
    r: &mut Runner,
    source: &Path,
    path: &str,
    branch_ref: &str,
    base: &str,
) -> Result<(), String> {
    r.git(source, &["worktree", "unlock", path])?;
    let rows = r.inventory(source)?;
    if !rows.iter().any(|row| {
        row.get("worktree").is_some_and(|p| p == path)
            && row.get("HEAD").map(String::as_str) == Some(base)
            && crate::maintenance::matches_checkout_reference(row, branch_ref)
            && !row.contains_key("locked")
    }) {
        return Err("worktree changed during final observation".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub(super) fn create(
    o: Start,
    config: Config,
    bytes: Vec<u8>,
    plan: Option<crate::reconstruct::Input>,
) -> Result<Value, String> {
    let operation = if plan.is_some() {
        "reconstruct"
    } else {
        "start"
    };
    let success = if plan.is_some() {
        "reconstructed"
    } else {
        "created"
    };
    let origin = config.check_inputs.clone();
    let report =
        with_report(
            &o.root,
            &o.config_path,
            config,
            &bytes,
            operation,
            success,
            |runner, token, report| {
                crate::automatic::create(runner, &o, &bytes, token, report, |runner, report| {
                    match plan {
                        Some(plan) => {
                            crate::reconstruct::execute(runner, &o, &bytes, token, report, plan)
                        }
                        None => execute(runner, &o, &bytes, token, report, false),
                    }
                })
            },
        )?;
    if report["status"] == success {
        if let Some(crate::check_inputs::Policy::Full(p)) = origin {
            crate::check_inputs::publish_origin(&o.root, &report, &p)?;
        }
    }
    Ok(report)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn with_report(
    root: &Path,
    config_path: &str,
    config: Config,
    bytes: &[u8],
    operation: &str,
    success: &str,
    execute: impl FnOnce(&mut Runner, &str, &mut Value) -> Result<(), String>,
) -> Result<Value, String> {
    with_report_for_consumer(
        root,
        config_path,
        config,
        bytes,
        operation,
        success,
        None,
        |_, _| Ok((root.to_owned(), ())),
        |r, token, report, ()| execute(r, token, report),
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn with_report_for_consumer<T>(
    root: &Path,
    config_path: &str,
    config: Config,
    bytes: &[u8],
    operation: &str,
    success: &str,
    consumer: Option<&str>,
    prepare: impl FnOnce(&mut Runner, &mut Value) -> Result<(PathBuf, T), String>,
    execute: impl FnOnce(&mut Runner, &str, &mut Value, T) -> Result<(), String>,
) -> Result<Value, String> {
    if fs::canonicalize(root).map_err(|e| e.to_string())? != root {
        return Err("host root must be canonical".into());
    }
    let (inherited, mut environment) = environment(&config)?;
    if matches!(
        operation,
        "allocate"
            | "sync-default"
            | "remove-named"
            | "remove-exact"
            | "preview-expired"
            | "sweep-expired"
            | "host-maintenance"
            | "clean-lanes"
    ) {
        // Git children keep transaction leases while they work. A detached fsmonitor
        // outlives the checkout, including when Git runs inside a preparation command.
        // Append Git's command-scope setting so nested invocations inherit it too.
        let parameters = environment
            .entry("GIT_CONFIG_PARAMETERS".into())
            .or_default();
        if !parameters.is_empty() {
            parameters.push(' ');
        }
        parameters.push_str("'core.fsmonitor'='false'");
    }
    if [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
    ]
    .iter()
    .any(|k| environment.contains_key(*k))
    {
        return Err("Git repository redirection environment is unsupported".into());
    }
    if config.git.sha256.is_some() {
        if !config.git.program.contains('/') && !environment.contains_key("PATH") {
            return Err("Git resolution requires declared PATH".into());
        }
        let path = crate::process::resolve_program(
            &root,
            &config.git.program,
            Some(environment.get("PATH").map(String::as_str).unwrap_or("")),
        )?;
        let observed = crate::document::file_identity(&path)?.0;
        if config.git.sha256.as_deref() != Some(observed.as_str()) {
            return Err("Git executable digest mismatch before version probe".into());
        }
    }
    // Tool observation retains a failed version process instead of converting it into a success.
    let _custody = crate::retention::forward_scope()?;
    let tool = observation::tool(
        &root,
        &config.git.program,
        &["--version".into()],
        &environment,
        config.timeout_seconds,
        config.output_limit_bytes,
    )?;
    let mut tool_record = value!(&tool);
    tool_record["version"] = tool.version.compact()?;
    let mut report = value!({"schema":"chrono-worktree-report/v1","operation":operation,"status":"failed","governance":"not-evaluated","parity":"unestablished","source_root":root,"config_path":config_path,"config_sha256":sha256(&bytes),"environment":{"inherited":inherited,"effective":environment},"tool":tool_record,"fetch_ref_removed":false,"recovery":"Failed creation preserves worktrees and branches; inspect recorded identities before recovery."});
    report["agent"] = crate::AgentIdentity::context(&config);
    let version_error = tool.version.failure.clone().or_else(|| {
        if tool.version.exit_code != 0 {
            Some(format!(
                "Git version probe exited {}",
                tool.version.exit_code
            ))
        } else if config
            .git
            .sha256
            .as_ref()
            .is_some_and(|s| s != &tool.sha256)
        {
            Some("Git executable digest mismatch".into())
        } else if config
            .git
            .expected_version
            .as_ref()
            .is_some_and(|v| tool.version.stdout.trim() != v)
        {
            Some("Git version mismatch".into())
        } else {
            None
        }
    });
    let mut runner = Runner {
        report_guard: None,
        registration_root: root.to_path_buf(),
        registration_client: None,
        config,
        birth_lease: None,
        coordinator_inputs: None,
        environment,
        tool,
        processes: vec![],
        immutable_blobs: BTreeMap::new(),
        immutable_trees: BTreeMap::new(),
    };
    // Preparation reads and validates ownership before choosing the one report
    // producer. The durable reservation still precedes manager effects/dispatch.
    let prepared = match version_error {
        Some(error) => Err(error),
        None => prepare(&mut runner, &mut report),
    };
    let publication_root = prepared
        .as_ref()
        .map(|(root, _)| root.clone())
        .unwrap_or_else(|_| root.to_owned());
    let dir = no_symlink_parents(
        &publication_root,
        runner.config.report_directory.trim_end_matches('/'),
    )?;
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    // One shared business-directory lease covers this producer and its native descendants.
    // The singleton performing a maintenance round takes the exclusive lease only during expiry.
    runner.report_guard = if runner.config.schema == "chrono-worktree-config/v3"
        && !publication_root
            .join(crate::retention::POLICY_PATH)
            .try_exists()
            .map_err(|e| e.to_string())?
    {
        Some(crate::ownership::DirectoryLease::shared(&dir)?)
    } else {
        None
    };
    let output_path = crate::retention::unique_path(&dir, &format!("{operation}-"), ".json")?;
    let name = output_path
        .file_stem()
        .ok_or("report name")?
        .to_str()
        .ok_or("report name UTF8")?
        .to_string();
    let report_path = output_path
        .strip_prefix(&publication_root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("report path UTF8")?
        .to_string();
    let report_publication = crate::retention::create_adopted(
        &publication_root,
        "lifecycle-original",
        &output_path,
        false,
        value!({"operation":operation,"outcome":"not-established"}),
    )?;
    // The publication capability and durable recovery root protect this output.
    // This caller retains only its actual inputs and child-produced originals
    // through their handoff to the completed report.
    let (_, read_scope) = select_report_input_scope(
        (),
        operation,
        report_publication.as_ref(),
        |(), publication| ((), crate::retention::published_output_scope(publication)),
        |(), publication| ((), crate::retention::publication_read_scope(publication)),
        |()| ((), crate::retention::read_scope(root)),
    );
    let _read_scope = read_scope?;
    let mut output = fs::OpenOptions::new()
        .write(true)
        .open(&output_path)
        .map_err(|e| e.to_string())?;
    report["source_root"] = value!(publication_root);
    report["report_path"] = value!(report_path);
    report["lock_reason"] = value!(name);
    let result = prepared.and_then(|(_, inputs)| execute(&mut runner, &name, &mut report, inputs));
    match result {
        Ok(()) => {
            report["status"] = if operation == "checkpoint" {
                report["checkpoint"].clone()
            } else if operation == "allocate" {
                report["allocation"].clone()
            } else if matches!(
                operation,
                "maintain" | "host-maintenance" | "preview-expired" | "sweep-expired"
            ) && report["round_started"] == false
            {
                value!("maintenance-requested")
            } else {
                value!(success)
            }
        }
        Err(e) => report["error"] = value!(e),
    }
    if matches!(operation, "start" | "reconstruct") && report["status"] == success {
        // Birth sealing consumes a snapshot before its own Git observations.
        report["processes"] = value!(&runner.processes);
        if let Err(error) =
            crate::automatic::seal_birth(&mut runner, root, config_path, bytes, &report)
        {
            report["status"] = value!("failed");
            report["error"] = value!(error);
        } else {
            // Enrollment, reconstruction and sealing observe the original coordinator HEAD.
            let branch = report["target_ref"]
                .as_str()
                .and_then(|r| r.strip_prefix("refs/heads/"));
            let base = report["base"].as_str().ok_or("missing fetched base")?;
            report["default_branch_sync"] = runner.sync_default_branch(root, branch, base);
        }
    }
    report["processes"] = Value::Array(runner.processes);
    // Enrollment ownership spans the separate producer/sealing phases. A later
    // entrant may reconcile only after this owner and inherited consumers close.
    drop(runner.birth_lease.take());
    crate::recovery::protect_report_consumer(&mut report, report_publication.as_ref(), consumer)?;
    let mut data = serde_json::to_vec(&report).map_err(|e| e.to_string())?;
    data.push(b'\n');
    let published = (|| -> Result<(), String> {
        if let Some(publication) = &report_publication {
            publication.check_length(data.len() as u64)?;
        }
        output.write_all(&data).map_err(|e| e.to_string())?;
        output.sync_all().map_err(|e| e.to_string())?;
        if let Some(publication) = report_publication {
            publication.complete(crate::recovery::publication_outcome(&report, &data))?;
        }
        Ok(())
    })();
    if let Err(error) = published {
        if operation == "maintain" && report["complete_inventory"].is_object() {
            // stdout can still describe the producer's actual incomplete work when
            // the host cannot store its full report. Do not claim a sealed report.
            return Ok(value!({
                "schema":report["schema"],"operation":operation,"status":"failed",
                "report_path":report_path,"report_publication":"failed","error":error,
                "operation_error":report["error"],"complete_inventory":report["complete_inventory"]
            }));
        }
        return Err(error);
    }
    crate::recovery::settle_report(&publication_root, &report)?;
    if matches!(operation, "start" | "reconstruct" | "producer-finish") {
        crate::maintenance_signal::announce_adopted(&publication_root, "published-handoff");
    }
    Ok(report)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn registrations(
    r: &mut Runner,
    root: &Path,
    head: &str,
    config_path: &str,
) -> Result<(Registrations, String), String> {
    let resolved = crate::host_config::read(config_path, |path| r.blob(root, head, path))?;
    let mut values = resolved.values;
    let client = r.registration()?;
    let mut pending = Vec::new();
    for role in ["judges", "projects", "filemap", "workflow"] {
        let path = values[&resolved.selected]["registries"][role]
            .as_str()
            .ok_or_else(|| format!("missing {role} registry"))?;
        crate::document::relative_path(path)?;
        if !values.contains_key(path) && !pending.iter().any(|p| p == path) {
            pending.push(path.to_owned());
        }
    }
    if matches!(client.as_ref(), crate::registration::Client::Registered(_)) {
        let filemap = values[&resolved.selected]["registries"]["filemap"]
            .as_str()
            .ok_or("missing filemap registry")?;
        let tree = r.tree(root, head)?;
        let mut siblings = facts::filemap_siblings(filemap, &tree)?;
        siblings.retain(|path| !values.contains_key(path) && !pending.contains(path));
        pending.extend(siblings);
    }
    for (path, raw) in r.registry_blobs(root, head, &pending)? {
        let document = crate::document::json(&raw).map_err(|error| format!("{path}: {error}"))?;
        values.insert(path, document);
    }
    let digest = crate::document::digest(&values)?;
    let registrations =
        Registrations::load(client, values, config_path, &resolved.selected, || {
            r.tree(root, head)
        })?;
    Ok((registrations, digest))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn environment(
    config: &Config,
) -> Result<(serde_json::Map<String, Value>, BTreeMap<String, String>), String> {
    let mut inherited = serde_json::Map::new();
    let mut environment = BTreeMap::new();
    let mut names = BTreeSet::new();
    for key in &config.environment.inherit {
        if key.is_empty() || key.contains(['=', '\0']) || !names.insert(key) {
            return Err("invalid or duplicate inherited environment name".into());
        }
        match std::env::var(key) {
            Ok(v) => {
                inherited.insert(key.clone(), value!(v));
                environment.insert(key.clone(), v);
            }
            Err(std::env::VarError::NotPresent) => {
                inherited.insert(key.clone(), Value::Null);
            }
            Err(_) => return Err("non-UTF8 inherited environment value".into()),
        }
    }
    environment.extend(config.environment.values.clone());
    if environment
        .iter()
        .any(|(key, value)| key.is_empty() || key.contains(['=', '\0']) || value.contains('\0'))
    {
        return Err("invalid explicit environment entry".into());
    }
    Ok((inherited, environment))
}
