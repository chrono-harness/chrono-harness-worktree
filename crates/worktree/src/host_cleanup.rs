//! Clean removal of attached, registered contributor checkouts.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Each observation is required before dispatching native removal. The leases
/// are retained by the caller across the Git operation.
pub fn host_removal_allowed(eligible: bool, leased: bool, attached: bool, pending_source: bool) -> (allowed: bool)
    ensures allowed == (eligible && leased && attached && !pending_source),
{
    eligible && leased && attached && !pending_source
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{receipt, run};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::allocation::Policy;
    use crate::ownership::Lease;
    use crate::publication::committed_configuration;
    use crate::start::Runner;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        path::{Path, PathBuf},
        time::{SystemTime, UNIX_EPOCH},
    };
    type Row = BTreeMap<String, String>;
    const CONFIG: &str = ".chrono-harness/worktree.json";

    enum Outcome {
        Retained(String),
        Removed { ignored_ref: Option<String> },
    }

    pub(crate) fn run(args: &[String]) -> Result<Value, String> {
        let args: Vec<_> = args.iter().map(String::as_str).collect();
        let (operation, root, names, base) = match args.as_slice() {
            [cmd @ "remove-named", "--host-root", root, "--names", names] => {
                (*cmd, *root, Some(*names), None)
            }
            [cmd @ "sweep-expired", "--host-root", root, "--base", base] => {
                (*cmd, *root, None, Some(*base))
            }
            [cmd @ "host-maintenance", "--host-root", root] => (*cmd, *root, None, Some("HEAD")),
            _ => return Err("invalid host cleanup arguments".into()),
        };
        let root = Path::new(root).canonicalize().map_err(|e| e.to_string())?;
        let (config, bytes) = committed_configuration(&root)?;
        if config.automatic_cleanup.is_some() {
            return Err("cleanup is assigned to the enrolled worktree owner".into());
        }
        let policy = config
            .allocation
            .clone()
            .ok_or("host allocation policy is missing")?;
        crate::start::with_report(
            &root,
            CONFIG,
            config,
            &bytes,
            operation,
            "cleaned",
            |r, _, report| {
                let source = r.checkout_identity(&root)?;
                if source.top.canonicalize().map_err(|e| e.to_string())? != root
                    || r.blob(&root, &source.head, CONFIG)? != bytes
                {
                    return Err("cleanup checkout or committed policy changed".into());
                }
                let common = source.common.canonicalize().map_err(|e| e.to_string())?;
                let inventory = r.inventory(&root)?;
                let main = Path::new(
                    inventory
                        .first()
                        .and_then(|row| row.get("worktree"))
                        .ok_or("empty worktree inventory")?,
                );
                if let Some(base) = base {
                    r.oid(&root, &format!("{base}^{{commit}}"))?;
                }
                let selected = select(&inventory, &root, main, names, report)?;
                let worker = operation == "host-maintenance";
                if worker && root != main {
                    return Err("maintenance worker must run from the main checkout".into());
                }
                let Some(coordinator) = policy.coordinator_lease(&common)? else {
                    report["round_started"] = json!(false);
                    report["requests_consumed"] = json!(0);
                    if names.is_some() {
                        report["classified_exit"] = json!(73);
                        report["items"]=json!(selected.iter().map(|row|json!({"path":row.get("worktree"),"outcome":"retained","reason":"host maintenance is busy"})).collect::<Vec<_>>());
                        return Err("host maintenance is busy".into());
                    }
                    return Ok(());
                };
                report["round_started"] = json!(true);
                let queue = if worker {
                    Some(Requests::open(&policy.queue_directory(&common)?)?)
                } else {
                    None
                };
                let mut results = Vec::new();
                let mut classified_exit = 0u64;
                for row in selected {
                    let path = Path::new(&row["worktree"]);
                    match remove(
                        r,
                        &root,
                        &common,
                        path,
                        row,
                        &policy,
                        names.is_some(),
                        &coordinator,
                    ) {
                        Ok(Outcome::Removed { ignored_ref }) => {
                            results.push(json!({"path":path,"outcome":"removed","branch":row.get("branch"),"head":row.get("HEAD"),"retained_ignored_ref":ignored_ref}));
                        }
                        Ok(Outcome::Retained(reason)) => {
                            if names.is_some() {
                                classified_exit = classified_exit.max(73);
                            }
                            results.push(json!({"path":path,"outcome":"retained","reason":reason}));
                        }
                        Err(reason) => {
                            classified_exit = 74;
                            results.push(json!({"path":path,"outcome":"failed","reason":reason,"root_exists":path.try_exists().ok()}));
                        }
                    }
                }
                report["retained_ignored_repository"] =
                    json!(common.join("chrono-worktree-retained-files.git"));
                report["items"] = json!(results);
                report["classified_exit"] = json!(classified_exit);
                if let Some(queue) = queue {
                    coordinator.stable()?;
                    let consumed = queue.finish(report, classified_exit == 0)?;
                    report["requests_consumed"] = json!(consumed);
                    report["event"] = json!("worktree_maintenance");
                }
                if classified_exit != 0 {
                    return Err("one or more requested worktrees retained".into());
                }
                Ok(())
            },
        )
    }

    pub(crate) fn receipt(args: &[String]) -> crate::CliOutput {
        let named = args.first().is_some_and(|op| op == "remove-named");
        let result = run(args);
        let report = match result {
            Ok(report) => report,
            Err(error) => json!({"status":"failed","error":error,"classified_exit":69}),
        };
        let success = report["status"] == "cleaned";
        let code = report["classified_exit"]
            .as_u64()
            .unwrap_or(if success { 0 } else { 69 }) as u8;
        let mut lines = String::new();
        let mut counts = [0u64; 3];
        for item in report["items"].as_array().into_iter().flatten() {
            let outcome = item["outcome"].as_str().unwrap_or("failed");
            let mut entry = item.clone();
            if named {
                if entry["name"].is_null() {
                    entry["name"] = json!(
                        item["path"]
                            .as_str()
                            .and_then(|path| Path::new(path).file_name())
                            .and_then(|p| p.to_str())
                    );
                }
                entry["error"] = item["reason"].clone();
                if !entry["retained_ignored_ref"].is_null() {
                    entry["retained_ignored_repository"] =
                        report["retained_ignored_repository"].clone();
                }
            } else {
                entry["event"] = json!("clean_lanes_item");
                entry["kind"] = json!("stale_worktree");
                entry["action"] = json!(outcome);
            }
            counts[match outcome {
                "removed" => 0,
                "failed" => 1,
                _ => 2,
            }] += 1;
            lines.push_str(&format!("{entry}\n"));
        }
        if named {
            lines.push_str(&format!(
                "WORKTREE_REMOVE_RESULT exit={code} removed={} failed={} refused={}\n",
                counts[0], counts[1], counts[2]
            ));
        } else {
            let summary = json!({"event":"clean_lanes_summary","status":if success{"succeeded"}else{"failed"},"mode":"force","scope":"lanes_only","item_count":counts.iter().sum::<u64>(),"base_revision":args.last(),"report_path":report["report_path"]});
            lines.push_str(&format!("{summary}\n"));
        }
        crate::CliOutput {
            exit_code: code,
            stdout: lines,
            stderr: report["error"]
                .as_str()
                .map(|s| format!("{s}\n"))
                .unwrap_or_default(),
        }
    }

    struct Requests {
        root: PathBuf,
        markers: Vec<(PathBuf, u64, u64)>,
    }

    impl Requests {
        fn open(root: &Path) -> Result<Self, String> {
            use std::os::unix::fs::MetadataExt;
            let directory = crate::document::no_symlink_parents(root, "requests")?;
            std::fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
            let mut markers = Vec::new();
            for entry in std::fs::read_dir(directory).map_err(|e| e.to_string())? {
                let entry = entry.map_err(|e| e.to_string())?;
                let name = entry.file_name();
                let Some(name) = name.to_str() else {
                    continue;
                };
                if name.len() != 32 || !name.bytes().all(|b| b.is_ascii_hexdigit()) {
                    continue;
                }
                let meta = entry.path().symlink_metadata().map_err(|e| e.to_string())?;
                if meta.is_file() && meta.len() == 0 && meta.nlink() == 1 {
                    markers.push((entry.path(), meta.dev(), meta.ino()));
                }
            }
            Ok(Self {
                root: root.to_owned(),
                markers,
            })
        }
        fn finish(self, report: &Value, success: bool) -> Result<usize, String> {
            use std::os::unix::fs::MetadataExt;
            let publish = |consumed: usize| -> Result<(), String> {
                use std::io::Write;
                let state = json!({"event":"worktree_maintenance","status":if success{"succeeded"}else{"failed"},"items":report["items"],"report_path":report["report_path"],"requests_consumed":consumed});
                let mut file =
                    tempfile::NamedTempFile::new_in(&self.root).map_err(|e| e.to_string())?;
                serde_json::to_writer(file.as_file_mut(), &state).map_err(|e| e.to_string())?;
                file.write_all(b"\n").map_err(|e| e.to_string())?;
                file.as_file().sync_all().map_err(|e| e.to_string())?;
                file.persist(self.root.join("status.json"))
                    .map_err(|e| e.to_string())?;
                Ok(())
            };
            publish(0)?;
            if !success || self.markers.is_empty() {
                return Ok(0);
            }
            for (path, dev, ino) in &self.markers {
                let meta = path.symlink_metadata().map_err(|e| e.to_string())?;
                if meta.dev() != *dev || meta.ino() != *ino || !meta.is_file() || meta.len() != 0 {
                    return Err("queued event identity changed".into());
                }
            }
            for (path, _, _) in &self.markers {
                std::fs::remove_file(path).map_err(|e| e.to_string())?;
            }
            publish(self.markers.len())?;
            Ok(self.markers.len())
        }
    }

    fn select<'a>(
        rows: &'a [Row],
        root: &Path,
        main: &Path,
        names: Option<&str>,
        report: &mut Value,
    ) -> Result<Vec<&'a Row>, String> {
        let candidates = || {
            rows.iter().filter(|r| {
                r.get("worktree")
                    .is_some_and(|p| Path::new(p) != root && Path::new(p) != main)
            })
        };
        let Some(names) = names else {
            return Ok(candidates().collect());
        };
        let mut seen = BTreeSet::new();
        let mut targets = Vec::new();
        let mut outcomes = Vec::new();
        let mut first_exit = 0;
        for name in names.split_whitespace().filter(|name| seen.insert(*name)) {
            let matches: Vec<_> = rows
                .iter()
                .filter(|row| {
                    row.get("worktree")
                        .is_some_and(|p| Path::new(p).file_name().is_some_and(|v| v == name))
                })
                .collect();
            let (code, outcome, path) = match matches.as_slice() {
                [] => (65, "not_found", None),
                [row] => {
                    let path = Path::new(&row["worktree"]);
                    if path == root || path == main {
                        (67, "main_or_invoking_worktree", Some(path))
                    } else {
                        targets.push(*row);
                        (0, "batch_refused", Some(path))
                    }
                }
                _ => (66, "ambiguous", None),
            };
            if first_exit == 0 {
                first_exit = code;
            }
            outcomes.push(json!({"name":name,"path":path,"outcome":outcome}));
        }
        if seen.is_empty() {
            first_exit = 64;
        }
        if first_exit != 0 {
            report["classified_exit"] = json!(first_exit);
            report["items"] = json!(outcomes);
            return Err("requested checkout names could not all be resolved".into());
        }
        Ok(targets)
    }

    fn remove(
        r: &mut Runner,
        root: &Path,
        common: &Path,
        path: &Path,
        row: &Row,
        policy: &Policy,
        named: bool,
        coordinator: &Lease,
    ) -> Result<Outcome, String> {
        if path.canonicalize().map_err(|e| e.to_string())? != path {
            return Err("checkout path changed".into());
        }
        let Some(checkout) = policy.initialization_lease(common, path)? else {
            return Ok(Outcome::Retained("checkout initialization is busy".into()));
        };
        let inventory = r.inventory(root)?;
        if !inventory.contains(row)
            || inventory
                .iter()
                .filter_map(|row| row.get("worktree"))
                .any(|other| {
                    let other = Path::new(other);
                    other != path && other.starts_with(path)
                })
        {
            return Err("registration changed or contains a nested checkout".into());
        }
        if row.contains_key("locked") || row.contains_key("prunable") {
            return Ok(Outcome::Retained("locked or prunable registration".into()));
        }
        let id = r.checkout_identity(path)?;
        let pointer = path.join(".git");
        if !pointer
            .symlink_metadata()
            .map_err(|e| e.to_string())?
            .is_file()
        {
            return Err("linked checkout needs its physical registration pointer".into());
        }
        let backlink =
            std::fs::read_to_string(id.metadata.join("gitdir")).map_err(|e| e.to_string())?;
        if Path::new(backlink.trim_end_matches('\n')) != pointer {
            return Err("checkout registration backlink changed".into());
        }
        let detached =
            id.branch == "HEAD" && row.contains_key("detached") && !row.contains_key("branch");
        let branch = id.branch.strip_prefix("refs/heads/");
        if id.top.canonicalize().map_err(|e| e.to_string())? != path
            || id.common.canonicalize().map_err(|e| e.to_string())? != common
            || row.get("HEAD") != Some(&id.head)
            || (!detached && (branch.is_none() || row.get("branch") != Some(&id.branch)))
        {
            return Err("worktree identity differs from registration".into());
        }
        for marker in [
            "MERGE_HEAD",
            "CHERRY_PICK_HEAD",
            "REVERT_HEAD",
            "rebase-merge",
            "rebase-apply",
            "BISECT_START",
            "sequencer",
            "index.lock",
            "chrono-worktree-allocation-pending",
        ] {
            if id
                .metadata
                .join(marker)
                .try_exists()
                .map_err(|e| e.to_string())?
            {
                return Ok(Outcome::Retained(format!("unfinished operation: {marker}")));
            }
        }
        let eligible = if named {
            true
        } else {
            let now = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(|e| e.to_string())?
                .as_secs();
            let timestamp = r
                .text(path, &["show", "-s", "--format=%ct", &id.head])?
                .trim()
                .parse::<u64>()
                .map_err(|e| e.to_string())?;
            now.saturating_sub(timestamp) > policy.maximum_age_seconds
        };
        if !eligible {
            return Ok(Outcome::Retained("HEAD age below removal threshold".into()));
        }
        // Git can suppress modified files marked assume-unchanged or skip-worktree.
        let limit = policy
            .index_observation_limit_bytes
            .unwrap_or(r.config.output_limit_bytes);
        if limit == 0 || limit > 64 * 1024 * 1024 {
            return Err("invalid Git index observation limit".into());
        }
        let flags = r.index_flags(path, limit)?;
        if flags
            .split(|b| *b == 0)
            .any(|record| record.first().is_some_and(|c| *c != b'H'))
        {
            return Ok(Outcome::Retained(
                "index contains hidden, unmerged, or sparse paths".into(),
            ));
        }
        let other = r.git(
            path,
            &[
                "-c",
                "core.fsmonitor=false",
                "status",
                "--porcelain=v1",
                "-z",
                "--untracked-files=all",
                "--ignore-submodules=none",
            ],
        )?;
        if !other.is_empty() {
            return Ok(Outcome::Retained(
                "pending tracked or untracked source".into(),
            ));
        }
        let custody =
            crate::document::no_symlink_parents(common, "chrono-worktree-retained-files.git")?;
        let original = match ignored_tree(r, path, &custody, &policy.retained_ignored_directories) {
            Ok(observation) => observation,
            Err(reason)
                if reason.starts_with("ignored file requires preservation")
                    || reason.starts_with("ignored path needs its original checkout") =>
            {
                return Ok(Outcome::Retained(reason));
            }
            Err(error) => return Err(error),
        };
        if let Some(tree) = &original {
            let reference = format!("refs/chrono-worktree/retained-ignored/{tree}");
            retain_ref(r, &custody, &reference, tree)?;
        }
        let retained_head = if detached {
            let name = format!("refs/chrono-worktree/retained-head/{}", id.head);
            retain_ref(r, root, &name, &id.head)?;
            name
        } else {
            id.branch.clone()
        };
        // A checkout-private HEAD reflog vanishes with the registration. Keep
        // locally unique past tips when the current retained head cannot reach them.
        let reflog = r.text(path, &["reflog", "show", "--format=%H", "HEAD"])?;
        let unique: BTreeSet<_> = reflog.lines().collect();
        for oid in unique {
            crate::facts::full_oid(oid)?;
            if oid == id.head {
                continue;
            }
            let relation = r.command(root, &["merge-base", "--is-ancestor", oid, &id.head])?;
            match relation.exit_code {
                0 => (),
                1 => retain_ref(
                    r,
                    root,
                    &format!("refs/chrono-worktree/retained-head/{oid}"),
                    oid,
                )?,
                _ => return Err("could not verify reflog retention".into()),
            }
        }
        let stable = r.checkout_identity(path)?;
        let attached =
            id.head == stable.head && id.branch == stable.branch && id.metadata == stable.metadata;
        let pending =
            original != ignored_tree(r, path, &custody, &policy.retained_ignored_directories)?;
        let leased = coordinator.stable().is_ok() && checkout.stable().is_ok();
        if !super::host_removal_allowed(eligible, leased, attached, pending) {
            return Err("pending source, changed lease or changed attachment".into());
        }
        let relative = path.to_str().ok_or("non-UTF8 checkout")?;
        r.git(root, &["worktree", "remove", "--", relative])?;
        if path.try_exists().map_err(|e| e.to_string())?
            || r.inventory(root)?.iter().any(|row| {
                row.get("worktree")
                    .is_some_and(|p| PathBuf::from(p) == path)
            })
            || r.oid(root, &retained_head)? != id.head
        {
            return Err("removal or retained branch could not be confirmed".into());
        }
        Ok(Outcome::Removed {
            ignored_ref: original.map(|oid| format!("refs/chrono-worktree/retained-ignored/{oid}")),
        })
    }

    fn retain_ref(r: &mut Runner, root: &Path, reference: &str, oid: &str) -> Result<(), String> {
        let exists = r.command(root, &["show-ref", "--verify", "--quiet", reference])?;
        match exists.exit_code {
            0 => (),
            1 => {
                r.git(
                    root,
                    &[
                        "update-ref",
                        "--no-deref",
                        reference,
                        oid,
                        &"0".repeat(oid.len()),
                    ],
                )?;
            }
            _ => return Err("could not inspect retained ref".into()),
        }
        if r.command(root, &["symbolic-ref", "--quiet", reference])?
            .exit_code
            != 1
            || r.oid(root, reference)? != oid
        {
            return Err("retention ref identity changed".into());
        }
        Ok(())
    }

    #[derive(Default)]
    struct Directory {
        entries: BTreeMap<String, (String, String)>,
        directories: BTreeMap<String, Directory>,
    }

    impl Directory {
        fn insert(&mut self, path: &str, mode: &str, oid: &str) -> Result<(), String> {
            if let Some((first, rest)) = path.split_once('/') {
                return self
                    .directories
                    .entry(first.to_owned())
                    .or_default()
                    .insert(rest, mode, oid);
            }
            if self
                .entries
                .insert(path.to_owned(), (mode.to_owned(), oid.to_owned()))
                .is_some()
            {
                return Err("duplicate retained file".into());
            }
            Ok(())
        }

        fn store(self, r: &mut Runner, path: &Path) -> Result<String, String> {
            let mut input = Vec::new();
            for (name, (mode, oid)) in self.entries {
                input.extend_from_slice(format!("{mode} blob {oid}\t{name}\0").as_bytes());
            }
            for (name, dir) in self.directories {
                let oid = dir.store(r, path)?;
                input.extend_from_slice(format!("040000 tree {oid}\t{name}\0").as_bytes());
            }
            let result = r.input(path, &["mktree", "-z"], &input)?;
            if result.exit_code != 0 {
                return Err(format!(
                    "could not store ignored file tree: {}",
                    result.stderr
                ));
            }
            let oid = result.stdout.trim();
            crate::facts::full_oid(oid)?;
            Ok(oid.to_owned())
        }
    }

    fn ignored_tree(
        r: &mut Runner,
        path: &Path,
        custody: &Path,
        roots: &[String],
    ) -> Result<Option<String>, String> {
        use std::os::unix::fs::PermissionsExt;
        for root in roots {
            crate::document::relative_path(root)?;
        }
        let data = r.git(
            path,
            &[
                "ls-files",
                "--others",
                "--ignored",
                "--exclude-standard",
                "-z",
            ],
        )?;
        let text = std::str::from_utf8(&data)
            .map_err(|_| "ignored path is not UTF-8; checkout retained")?;
        let mut files = Vec::new();
        for name in text.split_terminator('\0') {
            if !roots
                .iter()
                .any(|prefix| Path::new(name).starts_with(prefix))
            {
                return Err(format!(
                    "ignored file requires preservation in the checkout: {name}"
                ));
            }
            let file = crate::document::no_symlink_parents(path, name)?;
            let metadata = file.symlink_metadata().map_err(|e| e.to_string())?;
            if !metadata.is_file() {
                return Err(format!("ignored path needs its original checkout: {name}"));
            }
            files.push((
                name,
                if metadata.permissions().mode() & 0o111 != 0 {
                    "100755"
                } else {
                    "100644"
                },
            ));
        }
        if files.is_empty() {
            return Ok(None);
        }
        // Ignored bytes belong to this clone. The host repository's refs and
        // transport never have access to this independent object database.
        if !custody.try_exists().map_err(|e| e.to_string())? {
            let format = r.text(path, &["rev-parse", "--show-object-format"])?;
            let custody_path = custody.to_str().ok_or("non-UTF8 local custody path")?;
            r.git(
                path,
                &[
                    "init",
                    "--bare",
                    "--template=",
                    &format!("--object-format={}", format.trim()),
                    "--",
                    custody_path,
                ],
            )?;
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(custody, std::fs::Permissions::from_mode(0o700))
                .map_err(|e| e.to_string())?;
        }
        let actual = r.text(custody, &["rev-parse", "--absolute-git-dir"])?;
        if Path::new(actual.trim_end()) != custody
            || r.text(custody, &["rev-parse", "--is-bare-repository"])?
                .trim()
                != "true"
        {
            return Err("ignored custody must be its own bare local repository".into());
        }
        let mut tree = Directory::default();
        for batch in files.chunks(64) {
            let mut argv = vec!["hash-object", "-w", "--no-filters", "--"];
            let paths = batch
                .iter()
                .map(|(name, _)| path.join(name))
                .collect::<Vec<_>>();
            for file in &paths {
                argv.push(file.to_str().ok_or("non-UTF8 ignored file")?);
            }
            let result = r.text(custody, &argv)?;
            let ids: Vec<_> = result.lines().collect();
            if ids.len() != batch.len() {
                return Err("ignored blob count mismatch".into());
            }
            for ((name, mode), oid) in batch.iter().zip(ids) {
                crate::facts::full_oid(oid)?;
                tree.insert(name, mode, oid)?;
            }
        }
        Ok(Some(tree.store(r, custody)?))
    }
}
