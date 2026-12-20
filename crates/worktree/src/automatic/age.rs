//! Creation and idle windows belong to the addressed lifecycle owner.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// ASCII slash delimiting a Git branch namespace.
pub const BRANCH_SEPARATOR: u8 = 47;

pub fn idle_due(now: u64, since: Option<u64>, last: u64, seconds: u64) -> (due: bool)
    ensures due <==> (seconds > 0 && since.is_some()
        && since.unwrap() as int + seconds as int * 1_000_000_000 <= now as int
        && last as int + seconds as int * 1_000_000_000 <= now as int),
{
    let window = u128::from(seconds) * 1_000_000_000;
    match since {
        Some(first) => seconds > 0 && u128::from(first) + window <= u128::from(now)
            && u128::from(last) + window <= u128::from(now),
        None => false,
    }
}

/// An age policy must establish an ordered, nonzero window and a namespace for saved branches.
pub fn admits_age_policy(kernel: bool, reuse_seconds: u64, delete_seconds: u64,
    prefix: &[u8]) -> (admitted: bool)
    ensures admitted <==> (kernel && 0 < reuse_seconds < delete_seconds
        && prefix@.len() > 0 && prefix@.last() == BRANCH_SEPARATOR),
{
    kernel && reuse_seconds > 0 && reuse_seconds < delete_seconds
        && !prefix.is_empty() && prefix[prefix.len() - 1] == BRANCH_SEPARATOR
}

/// Compare the physical checkout age with the configured whole-second window.
pub fn age_window_passed(elapsed_nanos: u128, reuse_seconds: u64, delete_seconds: u64,
    deleting: bool) -> (passed: bool)
    ensures passed <==> elapsed_nanos as int > 1_000_000_000 *
        (if deleting { delete_seconds as int } else { reuse_seconds as int }),
{
    let window = if deleting { delete_seconds } else { reuse_seconds };
    elapsed_nanos > u128::from(window) * 1_000_000_000
}

pub fn age_preservation_required(disposable_present: bool, retained_file_present: bool)
    -> (required: bool)
    ensures required == (disposable_present || !retained_file_present),
{
    disposable_present || !retained_file_present
}

pub fn reusable_release(terminal_handoff: bool, expired_source_preserved: bool, generation: u64,
    requested_generation: Option<u64>) -> (release: bool)
    ensures release <==> (terminal_handoff || expired_source_preserved || (requested_generation.is_some()
        && requested_generation.unwrap() == generation)),
{
    terminal_handoff || expired_source_preserved || match requested_generation {
        Some(requested) => requested == generation,
        None => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(not(verus_keep_ghost))]
fn nanos(time: SystemTime) -> Result<u64, String> {
    time.duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos()
        .try_into()
        .map_err(|_| "activity timestamp overflow".into())
}

#[cfg(not(verus_keep_ghost))]
pub fn last_write(root: &Path) -> Result<u64, String> {
    activity(root, &BTreeSet::new())
}

#[cfg(not(verus_keep_ghost))]
fn activity(root: &Path, disposal_parents: &BTreeSet<PathBuf>) -> Result<u64, String> {
    use std::os::unix::fs::MetadataExt;
    let mut stack = vec![root.to_owned()];
    let mut last = 0;
    while let Some(path) = stack.pop() {
        let m = fs::symlink_metadata(&path).map_err(|err| format!("{}: {err}", path.display()))?;
        let changed = u64::try_from(m.ctime() as i128 * 1_000_000_000 + m.ctime_nsec() as i128)
            .map_err(|_| "invalid checkout change time")?;
        if !m.is_dir() || !disposal_parents.contains(&path) {
            last = last
                .max(changed)
                .max(nanos(m.modified().map_err(|e| e.to_string())?)?);
        }
        if m.is_dir() {
            for item in fs::read_dir(&path).map_err(|e| e.to_string())? {
                stack.push(item.map_err(|e| e.to_string())?.path());
            }
        }
    }
    Ok(last)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Deserialize, Serialize)]
#[serde(untagged, deny_unknown_fields)]
pub(super) enum AgePolicy {
    Idle {
        idle_after_seconds: u64,
        preserved_branch_prefix: String,
    },
    Created {
        reuse_after_seconds: u64,
        delete_after_seconds: u64,
        preserved_branch_prefix: String,
    },
}
#[cfg(not(verus_keep_ghost))]
impl AgePolicy {
    pub(super) fn validate(&self, kernel: bool) -> Result<(), String> {
        let prefix = self.prefix();
        let valid = match self {
            Self::Idle {
                idle_after_seconds, ..
            } => kernel && *idle_after_seconds > 0 && prefix.ends_with('/'),
            Self::Created {
                reuse_after_seconds,
                delete_after_seconds,
                ..
            } => admits_age_policy(
                kernel,
                *reuse_after_seconds,
                *delete_after_seconds,
                prefix.as_bytes(),
            ),
        };
        if !valid {
            return Err(
                "age policy requires kernel ownership, positive idle or 0 < reuse < delete and a branch prefix"
                    .into(),
            );
        }
        relative_path(prefix.trim_end_matches('/'))
    }
    fn prefix(&self) -> &str {
        match self {
            Self::Idle {
                preserved_branch_prefix,
                ..
            }
            | Self::Created {
                preserved_branch_prefix,
                ..
            } => preserved_branch_prefix,
        }
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn read_index(raw: &[u8]) -> Result<facts::Tree, String> {
    let mut tree = facts::Tree::new();
    for row in facts::records(raw)? {
        let ([mode, oid, stage], name) = facts::fields(row, "index")?;
        facts::full_oid(oid)?;
        if stage != "0"
            || !matches!(mode, "100644" | "100755" | "120000")
            || tree
                .insert(
                    name.into(),
                    facts::Entry {
                        mode: mode.into(),
                        kind: "blob".into(),
                        oid: oid.into(),
                    },
                )
                .is_some()
        {
            return Err("unresolved or unsupported index; preserve original checkout".into());
        }
    }
    Ok(tree)
}

#[cfg(not(verus_keep_ghost))]
fn store_tree(
    r: &mut Runner,
    root: &Path,
    files: &facts::Tree,
    head: &str,
) -> Result<String, String> {
    if r.tree(root, head)?.as_ref() == files {
        return r.oid(root, &format!("{head}^{{tree}}"));
    }
    let mut tree = crate::host_cleanup::Directory::default();
    for (name, entry) in files {
        tree.insert(name, &entry.mode, &entry.oid)?;
    }
    tree.store(r, root)
}

#[cfg(not(verus_keep_ghost))]
fn working_tree(
    r: &mut Runner,
    root: &Path,
    config: &Value,
    staged: &facts::Tree,
    expected: Option<&facts::Tree>,
) -> Result<facts::Tree, String> {
    snapshot(root, config, staged, expected, |args, input| {
        if let Some(bytes) = input {
            let output = r.input(root, args, bytes)?;
            if output.exit_code != 0 {
                return Err(format!("working blob write failed: {}", output.stderr));
            }
            Ok(output.stdout_bytes)
        } else {
            r.literal_inventory(root, args)
        }
    })
}

#[cfg(not(verus_keep_ghost))]
pub fn snapshot(
    root: &Path,
    config: &Value,
    staged: &facts::Tree,
    expected: Option<&facts::Tree>,
    mut git: impl FnMut(&[&str], Option<&[u8]>) -> Result<Vec<u8>, String>,
) -> Result<facts::Tree, String> {
    use std::io::Read;
    use std::os::unix::{
        ffi::OsStrExt,
        fs::{MetadataExt, OpenOptionsExt},
    };
    let artifacts = facts::artifact_directories(config)?;
    let exclusions = facts::artifact_exclusions(&artifacts);
    let mut args = vec!["ls-files", "--others", "-z", "--", "."];
    args.extend(exclusions.iter().map(String::as_str));
    let mut paths = start::paths(git(&args, None)?)?;
    args.insert(2, "--exclude-standard");
    if paths != start::paths(git(&args, None)?)? {
        return Err("unregistered ignored files require their original checkout".into());
    }
    paths.extend(staged.keys().cloned());
    let mut tree = facts::Tree::new();
    for name in paths {
        if let Some((parent, _)) = name.rsplit_once('/') {
            no_symlink_parents(root, parent)?;
        }
        let path = root.join(&name);
        let metadata = match fs::symlink_metadata(&path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && staged.contains_key(&name) => {
                continue;
            }
            Err(e) => return Err(e.to_string()),
            Ok(meta) => meta,
        };
        let mode = if metadata.is_symlink() {
            "120000"
        } else if !metadata.is_file() {
            return Err("non-source object requires original checkout".into());
        } else if metadata.mode() & 0o100 != 0 {
            "100755"
        } else {
            "100644"
        };
        let existing = expected.unwrap_or(staged).get(&name);
        let matched = match existing {
            Some(entry) if facts::matches(root, &name, entry)? => Some(entry),
            _ => None,
        };
        let oid = if let Some(entry) = matched {
            entry.oid.clone()
        } else if expected.is_some() {
            return Err(format!(
                "working file changed after preservation at {name:?}"
            ));
        } else {
            let mut bytes = Vec::new();
            if metadata.is_symlink() {
                bytes = fs::read_link(&path)
                    .map_err(|e| e.to_string())?
                    .as_os_str()
                    .as_bytes()
                    .to_vec();
            } else {
                let mut file = fs::OpenOptions::new()
                    .read(true)
                    .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                    .open(&path)
                    .map_err(|e| e.to_string())?;
                let opened = file.metadata().map_err(|e| e.to_string())?;
                if !opened.is_file()
                    || (opened.dev(), opened.ino()) != (metadata.dev(), metadata.ino())
                {
                    return Err("working file replaced during preservation".into());
                }
                file.read_to_end(&mut bytes).map_err(|e| e.to_string())?;
            }
            let output = git(
                &["hash-object", "-w", "--no-filters", "--stdin"],
                Some(&bytes),
            )?;
            let oid = String::from_utf8(output)
                .map_err(|e| e.to_string())?
                .trim()
                .to_owned();
            facts::full_oid(&oid)?;
            if git(&["cat-file", "blob", &oid], None)? != bytes {
                return Err("working blob readback differs".into());
            }
            oid
        };
        tree.insert(
            name,
            facts::Entry {
                kind: "blob".into(),
                mode: mode.into(),
                oid,
            },
        );
    }
    Ok(tree)
}

#[cfg(not(verus_keep_ghost))]
fn verify_source(
    r: &mut Runner,
    target: &Path,
    config: &Value,
    saved: &Value,
) -> Result<(), String> {
    let index = read_index(&r.git(target, &["ls-files", "--stage", "-z"])?)?;
    let read = |r: &mut Runner, field: &str| {
        let id = saved[field].as_str().ok_or("missing recovery commit")?;
        facts::full_oid(id)?;
        facts::parse_tree(&r.git(target, &["ls-tree", "-r", "-z", id])?)
    };
    if index != read(r, "index_commit")? {
        return Err("original index changed after preservation".into());
    }
    let source = read(r, "head")?;
    if working_tree(r, target, config, &index, Some(&source))? != source {
        return Err("working source changed after preservation".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    fn verify_age_refs(&self, r: &mut Runner, saved: &Value) -> Result<(), String> {
        let root = &self.inputs.policy.coordinator_root;
        let mut refs = saved["reflog_refs"]
            .as_object()
            .ok_or("missing retained history")?
            .clone();
        for (reference, commit) in [
            ("original_ref", "original_head"),
            ("index_ref", "index_commit"),
            ("retained_ref", "head"),
        ] {
            let name = saved[reference].as_str().ok_or("missing recovery ref")?;
            refs.insert(name.into(), saved[commit].clone());
        }
        for (name, oid) in refs {
            if r.command(root, &["symbolic-ref", "--quiet", &name])?
                .exit_code
                != 1
                || r.oid(root, &name)? != oid.as_str().ok_or("missing recovery commit")?
            {
                return Err("retained branch changed before retirement".into());
            }
        }
        for (commit, tree) in [("index_commit", "index_tree"), ("head", "working_tree")] {
            let id = saved[commit].as_str().ok_or("missing recovery commit")?;
            if r.oid(root, &format!("{id}^{{tree}}"))?
                != saved[tree].as_str().ok_or("missing recovery tree")?
            {
                return Err("retained commit tree mismatch".into());
            }
        }
        Ok(())
    }

    pub(super) fn idle_mode(&self, e: &Entry) -> bool {
        crate::verified_lifecycle::observe_idle_mode(
            e.cache_only,
            e.path == self.inputs.policy.coordinator_root,
            matches!(self.inputs.policy.age_policy, Some(AgePolicy::Idle { .. })),
            &e.status,
        )
    }

    pub(super) fn reset_idle(&mut self, i: usize) -> Result<(), String> {
        if !self.ledger.entries[i].enrollment["idle_observation"].is_null() {
            self.ledger.entries[i].enrollment["idle_observation"] = Value::Null;
            self.save()?;
        }
        Ok(())
    }

    pub(super) fn observe_idle(
        &mut self,
        r: &mut Runner,
        i: usize,
        lease: &Lease,
    ) -> Result<bool, String> {
        let e = &self.ledger.entries[i];
        lease.stable()?;
        let head = r.oid(&e.path, "HEAD")?;
        let lock = e
            .attempts
            .last()
            .filter(|_| !e.enrollment["age_retirement"].is_null())
            .and_then(|a| {
                let raw = fs::read(e.attachment.metadata.join("locked")).ok()?;
                crate::verified_lifecycle::original_idle_lock(&raw, a.token.as_bytes())
                    .then_some(a.token.as_str())
            });
        self.check_entry(r, e, &head, lock)?;
        let observation = &e.enrollment["idle_observation"];
        let attached = observation["attachment"] == value!(e.attachment);
        let previous = observation["head"].as_str().map(str::to_owned);
        let since = observation["since_ns"].as_u64();
        crate::verified_lifecycle::idle_observation(
            self,
            attached,
            previous.as_deref(),
            &head,
            since,
            |manager| {
                let entry = &mut manager.ledger.entries[i];
                entry.enrollment["idle_observation"] = value!({
                    "attachment":entry.attachment, "head":head, "since_ns":nanos(SystemTime::now())?
                });
                manager.save()
            },
            |manager| manager.age_eligible(&manager.ledger.entries[i], false),
        )
    }

    // Sufficient evidence that this attempt has no physical effect. Probe only
    // declared roots and one immediate retained entry per root; other layouts
    // continue through the original preservation and retirement implementation.
    fn age_has_no_effect(&self, e: &Entry) -> Result<bool, String> {
        if e.cache_attempts.last().is_some_and(|a| a.receipt.is_none()) {
            return Ok(false);
        }
        let mut retained_file = false;
        for artifact in &self.inputs.policy.artifacts {
            let path = no_symlink_parents(&e.path, artifact.path.trim_end_matches('/'))?;
            let metadata = match fs::symlink_metadata(&path) {
                Ok(metadata) => metadata,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => continue,
                Err(error) => return Err(error.to_string()),
            };
            if select_artifact(&artifact.disposition, true, false) {
                return Ok(!age_preservation_required(true, retained_file));
            }
            if !metadata.is_dir() || metadata.file_type().is_symlink() {
                return Err(
                    "retained age artifact is not a physical directory; preserve it".into(),
                );
            }
            if let Some(entry) = fs::read_dir(&path)
                .map_err(|error| error.to_string())?
                .next()
                .transpose()
                .map_err(|error| error.to_string())?
            {
                retained_file |= entry
                    .file_type()
                    .map_err(|error| error.to_string())?
                    .is_file();
            }
        }
        Ok(!age_preservation_required(false, retained_file))
    }

    // A previous clean pass does not cover a later change to the checkout.
    // Recheck current roots and the same attachment under its enrollment lease.
    pub(super) fn observe_settled_age(
        &mut self,
        r: &mut Runner,
        i: usize,
        lease: &Lease,
    ) -> Result<bool, String> {
        let e = &self.ledger.entries[i];
        if !crate::verified_lifecycle::settled_age_candidate(
            &e.status,
            e.ownership.as_ref().map(|owner| owner.cache_pending),
            e.cleanup.as_ref().map(|progress| &progress.stage),
            e.attempts.iter().any(|attempt| attempt.receipt.is_none()),
        ) || !self.age_has_no_effect(e)?
        {
            return Ok(false);
        }
        self.reconcile_birth(r, i, lease)?;
        let e = &self.ledger.entries[i];
        let head = r.oid(&e.path, "HEAD")?;
        self.check_entry(r, e, &head, None)?;
        lease.stable()?;
        Ok(true)
    }

    pub(super) fn age_eligible(&self, e: &Entry, deleting: bool) -> Result<bool, String> {
        self.age_after_disposals(e, deleting, &[])
    }

    pub(super) fn age_after_disposals(
        &self,
        e: &Entry,
        deleting: bool,
        initial: &[PathBuf],
    ) -> Result<bool, String> {
        let Some(policy) = &self.inputs.policy.age_policy else {
            return Ok(false);
        };
        if !crate::verified_lifecycle::age_candidate(
            e.cache_only,
            e.path == self.inputs.policy.coordinator_root,
        ) {
            return Ok(false);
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
        ] {
            if !super::retirement::absent(&e.attachment.metadata.join(marker))? {
                return Err(format!("unfinished Git operation: {marker}"));
            }
        }
        let (reuse, delete) = match policy {
            AgePolicy::Idle {
                idle_after_seconds, ..
            } => {
                let since = e.enrollment["idle_observation"]["since_ns"].as_u64();
                let now = nanos(SystemTime::now())?;
                if !idle_due(now, since, 0, *idle_after_seconds) {
                    return Ok(false);
                }
                // Removing an artifact changes its immediate parent. Recheck
                // every child, including files added during this attempt.
                let mut parents = BTreeSet::new();
                for path in initial {
                    if super::retirement::absent(path)? {
                        parents.insert(path.parent().ok_or("missing output parent")?.to_owned());
                    }
                }
                let mut last = activity(&e.path, &parents)?;
                for name in ["HEAD", "index", "logs/HEAD"] {
                    let path = e.attachment.metadata.join(name);
                    match fs::symlink_metadata(&path) {
                        Ok(m) if m.is_file() => last = last.max(last_write(&path)?),
                        Err(err)
                            if err.kind() == std::io::ErrorKind::NotFound && name != "HEAD" =>
                        {
                            ()
                        }
                        _ => return Err(format!("unknown Git activity at {name}")),
                    }
                }
                return Ok(idle_due(now, since, last, *idle_after_seconds));
            }
            AgePolicy::Created {
                reuse_after_seconds,
                delete_after_seconds,
                ..
            } => (*reuse_after_seconds, *delete_after_seconds),
        };
        let created = fs::symlink_metadata(&e.path)
            .map_err(|e| e.to_string())?
            .created()
            .map_err(|e| format!("checkout creation age unknown: {e}"))?;
        let age = SystemTime::now()
            .duration_since(created)
            .map_err(|_| "checkout creation time is in the future; preserve it")?;
        Ok(age_window_passed(age.as_nanos(), reuse, delete, deleting))
    }

    fn retained_branch(&self, r: &mut Runner, reference: &str, commit: &str) -> Result<(), String> {
        let root = &self.inputs.policy.coordinator_root;
        r.git(root, &["check-ref-format", reference])?;
        // Never overwrite another owner's branch or follow a symbolic ref.
        if r.command(root, &["symbolic-ref", "--quiet", reference])?
            .exit_code
            != 1
        {
            return Err("source custody requires a direct retained branch".into());
        }
        let found = r.command(root, &["show-ref", "--verify", "--quiet", reference])?;
        match found.exit_code {
            1 => {
                r.git(
                    root,
                    &[
                        "update-ref",
                        "--no-deref",
                        reference,
                        commit,
                        &"0".repeat(commit.len()),
                    ],
                )?;
            }
            0 => (),
            n => return Err(format!("source branch lookup exited {n}")),
        }
        if r.oid(root, reference)? != commit {
            return Err("retained source branch changed".into());
        }
        Ok(())
    }

    /// Preserve HEAD, the original index tree and current source bytes as actual
    /// branch commits. Generated directories never enter the source commit.
    fn preserve_age_source(
        &self,
        r: &mut Runner,
        e: &Entry,
        report: &mut Value,
    ) -> Result<(String, String), String> {
        let head = r.oid(&e.path, "HEAD")?;
        self.check_entry(r, e, &head, None)?;
        let policy = self
            .inputs
            .policy
            .age_policy
            .as_ref()
            .ok_or("age policy missing")?;
        let prefix = format!(
            "refs/heads/{}{}/",
            policy.prefix(),
            sha256(
                e.ownership
                    .as_ref()
                    .ok_or("age cleanup requires kernel ownership")?
                    .id
                    .as_bytes()
            )
        );
        let original_ref = format!("{prefix}head-{head}");
        self.retained_branch(r, &original_ref, &head)?;
        let reflog = r.text(&e.path, &["reflog", "show", "--format=%H", "HEAD"])?;
        let commits: Vec<_> = reflog
            .lines()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .filter(|commit| *commit != head)
            .collect();
        for commit in &commits {
            facts::full_oid(commit)?;
        }
        let mut reflog_refs = BTreeMap::new();
        // The retained HEAD already covers its ancestors. Keep argv below 9 KiB
        // even for SHA-256 OIDs instead of passing an unbounded reflog to Git.
        for batch in commits.chunks(128) {
            let mut args = vec!["merge-base", "--independent", &head];
            args.extend_from_slice(batch);
            for commit in r.text(&e.path, &args)?.lines() {
                facts::full_oid(commit)?;
                if commit != head {
                    let reference = format!("{prefix}reflog-{commit}");
                    reflog_refs.insert(reference, commit.to_owned());
                }
            }
        }
        if !reflog_refs.is_empty() {
            let retained = r.text(
                &self.inputs.policy.coordinator_root,
                &[
                    "for-each-ref",
                    "--format=%(refname) %(objectname) %(symref)",
                    &prefix,
                ],
            )?;
            let mut observed = BTreeSet::new();
            for line in retained.lines() {
                let (reference, identity) = line
                    .split_once(' ')
                    .ok_or("invalid retained branch inventory")?;
                let Some(commit) = reflog_refs.get(reference) else {
                    continue;
                };
                let (oid, symbolic) = identity
                    .split_once(' ')
                    .ok_or("invalid retained branch identity")?;
                if !symbolic.is_empty() {
                    return Err("source custody requires a direct retained branch".into());
                }
                if oid != commit {
                    return Err("retained source branch changed".into());
                }
                observed.insert(reference);
            }
            // Git omits dangling symbolic refs from this inventory. New refs
            // still need the original direct-ref check and compare-and-create.
            for (reference, commit) in &reflog_refs {
                if !observed.contains(reference.as_str()) {
                    self.retained_branch(r, reference, commit)?;
                }
            }
        }
        let host_config = r.config.host_config.clone();
        let (regs, _) = start::registrations(r, &e.path, &head, &host_config)?;
        let staged = read_index(&r.git(&e.path, &["ls-files", "--stage", "-z"])?)?;
        let index = store_tree(r, &e.path, &staged, &head)?;
        let commit_tree =
            |r: &mut Runner, tree: &str, parent: &str, message: &[u8]| -> Result<String, String> {
                let result = r.input(&e.path, &["commit-tree", tree, "-p", parent], message)?;
                if result.exit_code != 0 {
                    return Err(format!(
                        "source preservation commit failed: {}",
                        result.stderr
                    ));
                }
                let commit = result.stdout.trim().to_owned();
                facts::full_oid(&commit)?;
                Ok(commit)
            };
        let head_tree = r.oid(&e.path, &format!("{head}^{{tree}}"))?;
        let (index_commit, index_ref) = if head_tree == index {
            (head.clone(), original_ref.clone())
        } else {
            let commit = commit_tree(
                r,
                &index,
                &head,
                b"Preserve lifecycle index before age reuse\n",
            )?;
            let reference = format!("{prefix}index-{commit}");
            self.retained_branch(r, &reference, &commit)?;
            (commit, reference)
        };
        let working = working_tree(r, &e.path, regs.config(), &staged, None)?;
        let tree = if working == staged {
            index.clone()
        } else {
            store_tree(r, &e.path, &working, &head)?
        };
        let (saved, reference) = if head_tree == tree {
            (head.clone(), original_ref.clone())
        } else if index == tree {
            (index_commit.clone(), index_ref.clone())
        } else {
            let commit = commit_tree(
                r,
                &tree,
                &head,
                b"Preserve source before automatic worktree age reuse\n",
            )?;
            let reference = format!("{prefix}source-{commit}");
            self.retained_branch(r, &reference, &commit)?;
            (commit, reference)
        };
        self.check_entry(r, e, &head, None)?;
        report["source_preservation"] = value!({"original_head":head,"original_ref":original_ref,"reflog_refs":reflog_refs,
            "index_tree":index,"index_ref":index_ref,"index_commit":index_commit,
            "head":saved,"retained_ref":reference,"working_tree":tree,"working_source":"committed","original_index":"retained-as-commit"});
        self.verify_age_refs(r, &report["source_preservation"])?;
        verify_source(r, &e.path, regs.config(), &report["source_preservation"])?;
        Ok((head, original_ref))
    }

    pub(super) fn execute_age(
        &mut self,
        r: &mut Runner,
        i: usize,
        token: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        let e = self.ledger.entries[i].clone();
        if !self.age_eligible(&e, false)? {
            return Err("checkout has not passed its reuse age".into());
        }
        self.birth_ready(&e)?;
        report["age_policy"] = value!(self.inputs.policy.age_policy);
        report["age_policy"]["clock"] = value!(if self.idle_mode(&e) {
            "continuous-idle"
        } else {
            "physical-checkout-creation"
        });
        report["age_policy"]["task_completion"] = value!("not-claimed");
        if self.age_has_no_effect(&e)? {
            let head = r.oid(&e.path, "HEAD")?;
            self.check_entry(r, &e, &head, None)?;
            report["source_preservation"] = value!({"status":"not-needed",
                "reason":"all disposable roots absent; retained file prevents checkout retirement"});
            report["age_outcome"] = value!("no-disposable-output-retained-checkout");
            if let Some(owner) = &mut self.ledger.entries[i].ownership {
                owner.cache_pending = false;
            }
            return self.save();
        }
        let (head, reference) = self.preserve_age_source(r, &e, report)?;
        let expired_source_preserved = self.age_eligible(&e, true)?;
        if expired_source_preserved {
            let names: Vec<_> = self
                .inputs
                .policy
                .artifacts
                .iter()
                .filter(|a| select_artifact(&a.disposition, true, false))
                .map(|a| a.path.clone())
                .collect();
            let host_config = r.config.host_config.clone();
            let (regs, _) = start::registrations(r, &e.path, &head, &host_config)?;
            let mut disposal = regs.config().clone();
            disposal["artifacts"]
                .as_array_mut()
                .unwrap()
                .retain(|a| names.iter().any(|n| a["path"] == *n));
            if let Err(error) = verify_source(r, &e.path, &disposal, &report["source_preservation"])
            {
                report["age_deletion_deferred"] = value!(error);
            } else {
                let mut record = value!({
                    "schema":"chrono-worktree-age-retirement/v1","binding":Self::birth_binding(&e),
                    "path":e.path,"attachment":e.attachment,
                    "head":head,"retained_ref":reference,"source_preservation":report["source_preservation"],
                    "task_completion":"not-claimed","age_policy":report["age_policy"],"prior_terminal":e.terminal
                });
                if let Some(t) = &e.terminal {
                    if let Some(handoff) = e.terminal_handoff()? {
                        record["prior_terminal_handoff"] = handoff;
                    } else {
                        record["prior_terminal_input"] = self.retained_input(
                            &t.receipt.path,
                            &self.receipt(&t.receipt)?,
                            "receipt",
                        );
                    }
                }
                let intent = self.immutable(&format!("age-retirement-{token}.json"), &record)?;
                self.ledger.entries[i].enrollment["age_retirement"] = value!(intent);
                self.ledger.entries[i].terminal = Some(Terminal {
                    head: head.clone(),
                    retained_commit: head,
                    dispose_evidence: false,
                    artifacts_only: false,
                    artifact_generations: None,
                    receipt: intent,
                    established: None,
                });
                self.ledger.entries[i].status = "terminal".into();
                self.save()?;
                return self.execute_age_retirement(r, i, token, report);
            }
        }
        let owner = self.ledger.entries[i]
            .ownership
            .as_mut()
            .ok_or("age reuse ownership missing")?;
        owner.generation = owner
            .generation
            .checked_add(1)
            .ok_or("age cache generation overflow")?;
        owner.cache_pending = true;
        self.save()?;
        self.execute_cache(r, i, token, report, expired_source_preserved)?;
        report["age_outcome"] = value!("reusable-source-preserved");
        Ok(())
    }

    pub(super) fn execute_age_retirement(
        &mut self,
        r: &mut Runner,
        i: usize,
        token: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        let e = self.ledger.entries[i].clone();
        let receipt: Receipt = serde_json::from_value(e.enrollment["age_retirement"].clone())
            .map_err(|e| e.to_string())?;
        let bytes = self.receipt(&receipt)?;
        let intent = json(&bytes)?;
        let head = intent["head"].as_str().ok_or("age head missing")?;
        let reference = intent["retained_ref"]
            .as_str()
            .ok_or("age retained branch missing")?;
        if intent["schema"] != "chrono-worktree-age-retirement/v1"
            || intent["binding"] != Self::birth_binding(&e)
            || e.terminal
                .as_ref()
                .is_none_or(|t| t.head != head || t.receipt.path != receipt.path)
        {
            return Err("age retirement identity changed".into());
        }
        self.verify_age_refs(r, &intent["source_preservation"])?;
        report["terminal_receipt"] = value!(receipt);
        report["age_retirement_input"] = self.retained_input(&receipt.path, &bytes, "receipt");
        report["source_preservation"] = intent["source_preservation"].clone();
        report["age_policy"] = intent["age_policy"].clone();
        if let Some(prior) = e.attempts.last() {
            report["prior_age_result"] = self.result_input(&prior.path, prior.receipt.as_ref())?;
            if e.path.exists() {
                let lock = r
                    .inventory(&self.inputs.policy.coordinator_root)?
                    .into_iter()
                    .find(|row| row.get("worktree").is_some_and(|p| Path::new(p) == e.path))
                    .and_then(|row| row.get("locked").cloned());
                if lock.as_deref() == Some(&prior.token) {
                    let raw = crate::recovery::retained_bytes(
                        &self.inputs.policy.coordinator_root,
                        report["prior_age_result"]
                            .get("input")
                            .ok_or("interrupted age lock needs its original report")?,
                    )?;
                    let tree = r.oid(&e.path, &format!("{head}^{{tree}}"))?;
                    maintenance::release_reconciled(
                        r,
                        &self.inputs.policy.coordinator_root,
                        report,
                        &json(&raw)?,
                        head,
                        &tree,
                        || self.receipt(&receipt).map(|_| ()),
                    )?;
                }
            }
        }
        self.ledger.entries[i].attempts.push(Attempt {
            path: report["report_path"]
                .as_str()
                .ok_or("age report path")?
                .into(),
            token: token.into(),
            receipt: None,
        });
        self.save()?;
        let names: Vec<String> = self
            .inputs
            .policy
            .artifacts
            .iter()
            .filter(|a| select_artifact(&a.disposition, true, false))
            .map(|a| a.path.clone())
            .collect();
        let initial = if self.idle_mode(&e) && e.path.try_exists().map_err(|err| err.to_string())? {
            existing_outputs(&e.path, &names)?
        } else {
            Vec::new()
        };
        Cleanup {
            path: e.path.clone(),
            branch: e.current_branch().into(),
            head: head.into(),
            retained_ref: reference.into(),
            retained_commit: head.into(),
            retention: Retention::Ancestor,
            allow_retained_ref_advance: false,
            discard_artifacts: names,
            remove_branch: false,
            allow_absent_worktree: !e.attempts.is_empty(),
        }
        .execute_with_source(
            r,
            &self.inputs.policy.coordinator_root,
            &self.inputs.registrations,
            token,
            report,
            e.enrollment["kind"].as_str().unwrap_or(""),
            |r| {
                self.stable(r)?;
                self.git_locks(&e, None)?;
                if self.receipt(&receipt)? != bytes {
                    return Err("age intent changed".into());
                }
                self.verify_age_refs(r, &intent["source_preservation"])?;
                maintenance::saved_commit(
                    r,
                    &self.inputs.policy.coordinator_root,
                    head,
                    reference,
                    head,
                    &Retention::Ancestor,
                )?;
                if e.path.try_exists().map_err(|err| err.to_string())? {
                    if !self.age_after_disposals(&e, true, &initial)? {
                        return Err("checkout no longer has verified deletion age".into());
                    }
                    let lock = r
                        .inventory(&self.inputs.policy.coordinator_root)?
                        .into_iter()
                        .find(|row| row.get("worktree").is_some_and(|p| Path::new(p) == e.path))
                        .and_then(|row| row.get("locked").cloned());
                    if lock.as_deref().is_some_and(|owner| owner != token) {
                        return Err("unrecognized worktree lock during retirement".into());
                    }
                    self.check_entry(r, &e, head, lock.as_deref())?;
                    verify_source(
                        r,
                        &e.path,
                        self.inputs.registrations.config(),
                        &intent["source_preservation"],
                    )?;
                }
                Ok(())
            },
            |r, target, disposal| {
                verify_source(r, target, disposal, &intent["source_preservation"])
            },
        )?;
        report["age_outcome"] = value!("expired-checkout-verified-absent-source-branches-retained");
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn existing_outputs(root: &Path, names: &[String]) -> Result<Vec<PathBuf>, String> {
    let mut outputs = Vec::new();
    for name in names {
        let path = no_symlink_parents(root, name.trim_end_matches('/'))?;
        if !super::retirement::absent(&path)? {
            outputs.push(path);
        }
    }
    Ok(outputs)
}
