//! One machine lease, explicit physical roots, and independent single-owner rounds.
use vstd::prelude::*;

verus! {
pub fn authorized_owner(in_scope: bool, entry: bool, identity: bool, inputs: bool, fresh: bool) -> (accepted: bool)
    ensures accepted == ((in_scope || entry) && identity && inputs && fresh),
{
    (in_scope || entry) && identity && inputs && fresh
}

pub fn owner_completed(started: bool, joined: bool, maintained: bool, inventory: bool) -> (complete: bool)
    ensures complete == (started && joined && maintained && inventory),
{
    started && joined && maintained && inventory
}
}

#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use native::exercise_scope;
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{authorized_owner, owner_completed};
    use crate::automatic::{inventory, service};
    use crate::document::{decode, relative_path, sha256};
    use rustix::fs::{AtFlags, CWD, Dir, FileType, Mode, OFlags, openat, statat};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsStr,
        fs::File,
        io::Read,
        os::unix::{ffi::OsStrExt, fs::MetadataExt},
        path::{Component, Path, PathBuf},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Scope {
        schema: String,
        roots: Vec<PathBuf>,
        owners: Vec<Owner>,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Owner {
        root: PathBuf,
        root_id: String,
        common_id: String,
        config_sha256: String,
        cleanup_sha256: String,
        #[serde(default)]
        expire_local_check_slots: Vec<String>,
        #[serde(default)]
        expire_collection_baselines: bool,
    }

    fn literal(path: &Path) -> bool {
        path.is_absolute()
            && path.parent().is_some()
            && path
                .components()
                .all(|c| matches!(c, Component::RootDir | Component::Normal(_)))
    }
    fn directory(path: &Path) -> Result<File, String> {
        if !literal(path) {
            return Err(format!(
                "expected absolute physical directory {}",
                path.display()
            ));
        }
        let mut dir = File::from(
            openat(CWD, "/", OFlags::RDONLY | OFlags::DIRECTORY, Mode::empty())
                .map_err(|e| e.to_string())?,
        );
        for part in path.components().skip(1) {
            dir = child_dir(&dir, part.as_os_str())?;
        }
        Ok(dir)
    }
    fn child_dir(dir: &File, name: &OsStr) -> Result<File, String> {
        openat(
            dir,
            name,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW,
            Mode::empty(),
        )
        .map(File::from)
        .map_err(|e| e.to_string())
    }
    fn bytes(dir: &File, name: &OsStr, limit: u64) -> Result<Vec<u8>, String> {
        let file = File::from(
            openat(
                dir,
                name,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK,
                Mode::empty(),
            )
            .map_err(|e| e.to_string())?,
        );
        if !file.metadata().map_err(|e| e.to_string())?.is_file() {
            return Err("expected physical file".into());
        }
        let mut data = Vec::new();
        file.take(limit + 1)
            .read_to_end(&mut data)
            .map_err(|e| e.to_string())?;
        if data.len() as u64 > limit {
            return Err("scope input exceeds limit".into());
        }
        Ok(data)
    }
    pub(crate) fn read(path: &Path, pin: Option<&str>) -> Result<(Scope, String), String> {
        let dir = directory(path.parent().ok_or("missing scope parent")?)?;
        let data = bytes(
            &dir,
            path.file_name().ok_or("missing scope filename")?,
            1024 * 1024,
        )?;
        let digest = sha256(&data);
        if pin.is_some_and(|s| s != digest) {
            return Err("maintenance scope digest changed; reinstall the service".into());
        }
        let scope: Scope = decode(&data)?;
        if scope.schema != "chrono-worktree-scope/v1"
            || scope.roots.is_empty()
            || !scope.roots.iter().all(|r| literal(r))
        {
            return Err("invalid maintenance scope or root".into());
        }
        let mut names = BTreeSet::new();
        for owner in &scope.owners {
            if !literal(&owner.root) || !names.insert(&owner.root) {
                return Err("invalid or repeated owner".into());
            }
            let mut slots = BTreeSet::new();
            for path in &owner.expire_local_check_slots {
                relative_path(path)?;
                if !path.starts_with(".chrono-harness/state/")
                    || !path.ends_with("/check.json")
                    || !slots.insert(path)
                {
                    return Err("invalid or repeated local check slot".into());
                }
            }
        }
        Ok((scope, digest))
    }

    impl Owner {
        pub(crate) fn request(&self) -> Value {
            let mut request = json!({"operation":"observe-maintenance"});
            if !self.expire_local_check_slots.is_empty() {
                request["expire_local_check_slots"] = json!(self.expire_local_check_slots);
            }
            if self.expire_collection_baselines {
                request["expire_collection_baselines"] = json!(true);
            }
            request
        }
        pub(crate) fn validate(&self, result: &Value) -> Result<(), String> {
            for slot in &self.expire_local_check_slots {
                match result["local_check_slots"][slot]["status"].as_str() {
                    None | Some("" | "not-established" | "failed") => {
                        return Err(format!("local check slot incomplete: {slot}"));
                    }
                    _ => (),
                }
            }
            if self.expire_collection_baselines {
                let summary = &result["collection_baselines"];
                if summary["failed"].as_u64() != Some(0)
                    || summary["removed"].as_u64().is_none()
                    || summary["retained"].as_u64().is_none()
                {
                    return Err("collection baselines incomplete".into());
                }
            }
            Ok(())
        }
    }

    #[derive(Default)]
    pub(crate) struct Scan {
        seen: BTreeSet<(u64, u64)>,
        requested: BTreeSet<PathBuf>,
        roots: BTreeSet<PathBuf>,
        rows: BTreeMap<PathBuf, Value>,
        // Git pointers are data. Join them only to names actually seen by this walk.
        links: BTreeMap<PathBuf, PathBuf>,
        registrations: BTreeMap<PathBuf, (PathBuf, PathBuf)>,
        errors: Vec<Value>,
        entries: u64,
    }

    fn names(dir: &File) -> Result<Vec<std::ffi::OsString>, String> {
        let mut names = Vec::new();
        for item in Dir::read_from(dir).map_err(|e| e.to_string())? {
            let item = item.map_err(|e| e.to_string())?;
            let name = OsStr::from_bytes(item.file_name().to_bytes());
            if name != "." && name != ".." {
                names.push(name.to_owned());
            }
        }
        Ok(names)
    }
    fn pointer(dir: &File, file: &str, base: &Path, prefix: &str) -> Result<PathBuf, String> {
        let data = bytes(dir, OsStr::new(file), 65536)?;
        let text = std::str::from_utf8(&data)
            .map_err(|e| e.to_string())?
            .trim_end_matches('\n')
            .strip_prefix(prefix)
            .filter(|s| !s.is_empty())
            .ok_or("invalid Git pointer")?;
        let mut path = PathBuf::new();
        for part in base.join(text).components() {
            match part {
                Component::ParentDir => {
                    if !path.pop() {
                        return Err("invalid Git pointer parent".into());
                    }
                }
                Component::CurDir => (),
                _ => path.push(part),
            }
        }
        Ok(path)
    }
    fn identity(dir: &File) -> Result<(u64, u64), String> {
        let m = dir.metadata().map_err(|e| e.to_string())?;
        Ok((m.dev(), m.ino()))
    }
    impl Scan {
        pub(crate) fn admit(&self, root: &Path, path: &Path) -> Result<(), String> {
            if !self.contains(path) {
                return Err(format!(
                    "address outside maintenance scope: {}",
                    path.display()
                ));
            }
            if path == root {
                return Ok(());
            }
            if let Some(row) = self.rows.get(path) {
                if row["coordinator"] != json!(root)
                    || row["id"] != crate::automatic::directory_id(path)?
                {
                    return Err(format!("unverified attachment: {}", path.display()));
                }
            } else {
                crate::automatic::absolute(path, true)?;
                if path.try_exists().map_err(|e| e.to_string())? {
                    return Err(format!("unobserved path: {}", path.display()));
                }
            }
            Ok(())
        }
        fn error(&mut self, path: &Path, error: impl ToString) {
            self.errors.push(json!({"path":path.to_string_lossy(),"error":error.to_string(),"action":"preserved"}));
        }
        fn walk(&mut self, path: &Path, dir: File, dev: u64, depth: usize) -> Result<u64, String> {
            let id = identity(&dir)?;
            if id.0 != dev {
                return Err("cross-volume boundary".into());
            }
            if depth > 256 {
                return Err("directory depth exceeded".into());
            }
            if !self.seen.insert(id) {
                return Ok(0);
            }
            let mut size = dir.metadata().map_err(|e| e.to_string())?.blocks() * 512;
            let requested = self.requested.contains(path);
            let mut kind = if requested {
                Some("root")
            } else if depth == 1 {
                Some("loose")
            } else {
                None
            };
            let mut common_id = None;
            for name in names(&dir)? {
                self.entries += 1;
                let child = path.join(&name);
                let entry = (|| -> Result<u64, String> {
                    if name.to_str().is_none() {
                        return Err("non-UTF8 path".into());
                    }
                    let stat = statat(&dir, &name, AtFlags::SYMLINK_NOFOLLOW)
                        .map_err(|e| e.to_string())?;
                    if stat.st_dev as u64 != dev {
                        return Err("cross-volume boundary".into());
                    }
                    let file_type = FileType::from_raw_mode(stat.st_mode);
                    service::observe_boundary("scope-entry", &child);
                    let stable = || -> Result<(), String> {
                        let now = statat(&dir, &name, AtFlags::SYMLINK_NOFOLLOW)
                            .map_err(|e| e.to_string())?;
                        if stat.st_dev != now.st_dev
                            || stat.st_ino != now.st_ino
                            || file_type != FileType::from_raw_mode(now.st_mode)
                        {
                            return Err("entry identity changed during measurement".into());
                        }
                        Ok(())
                    };
                    if name == ".git" {
                        kind = Some("unknown-checkout");
                        match file_type {
                            FileType::Directory => {
                                let git = child_dir(&dir, &name)?;
                                let (d, i) = identity(&git)?;
                                common_id = Some(format!("{d}:{i}"));
                                kind = Some("primary");
                            }
                            FileType::RegularFile => {
                                let metadata = pointer(&dir, ".git", path, "gitdir: ")?;
                                self.links.insert(path.to_owned(), metadata);
                                kind = Some("linked");
                            }
                            _ => return Err("nonphysical Git marker".into()),
                        }
                    }
                    if file_type == FileType::Directory {
                        let sub = child_dir(&dir, &name)?;
                        if identity(&sub)? != (dev, stat.st_ino as u64) {
                            return Err("directory identity changed".into());
                        }
                        if path.ends_with(".git/worktrees") {
                            let gitfile = pointer(&sub, "gitdir", &child, "")?;
                            if !gitfile.ends_with(".git")
                                || pointer(&sub, "commondir", &child, "")? != path.parent().unwrap()
                            {
                                return Err("invalid worktree registration".into());
                            }
                            let primary = path.parent().unwrap().parent().unwrap();
                            self.registrations.insert(
                                child.clone(),
                                (primary.to_owned(), gitfile.parent().unwrap().to_owned()),
                            );
                        }
                        let count = self.walk(&child, sub, dev, depth + 1)?;
                        stable()?;
                        return Ok(count);
                    }
                    stable()?;
                    let bytes = stat.st_blocks as u64 * 512;
                    if depth == 0 && name != ".git" {
                        self.rows.insert(child.clone(),json!({"path":child,"kind":if file_type==FileType::Symlink{"link"}else{"loose"},"allocated_bytes":bytes,"action":"preserved","reason":"no owner authority"}));
                        return Ok(0);
                    }
                    Ok(bytes)
                })();
                match entry {
                    Ok(count) => size = size.checked_add(count).ok_or("byte count overflow")?,
                    Err(e) => self.error(&child, e),
                }
            }
            if requested {
                if identity(&directory(path)?)? != id {
                    return Err("scope root identity changed".into());
                }
                self.roots.insert(path.to_owned());
            }
            if let Some(kind) = kind {
                self.rows.insert(path.to_owned(),json!({"path":path,"kind":kind,"id":format!("{}:{}",id.0,id.1),"common_id":common_id,"allocated_bytes":size,"action":"preserved","reason":"discovery only"}));
                Ok(0)
            } else {
                Ok(size)
            }
        }
        fn collect(scope: &Scope) -> Self {
            let mut scan = Self {
                requested: scope.roots.iter().cloned().collect(),
                ..Self::default()
            };
            for path in scan.requested.clone() {
                if scan.roots.contains(&path) {
                    continue;
                }
                let result = directory(&path).and_then(|dir| {
                    let dev = identity(&dir)?.0;
                    scan.walk(&path, dir, dev, 0)?;
                    if !scan.roots.contains(&path) {
                        return Err("root aliases an already measured directory".into());
                    }
                    Ok::<_, String>(())
                });
                if let Err(error) = result {
                    scan.error(&path, error);
                }
            }
            for (metadata, (primary, path)) in &scan.registrations {
                if scan.links.get(path) == Some(metadata) {
                    if let Some(row) = scan.rows.get_mut(path) {
                        row["coordinator"] = json!(primary);
                        row["reason"] = json!("Git attachment alone grants no disposal authority");
                    }
                } else {
                    let inside = scan.contains(path);
                    let kind = if !inside {
                        "outside"
                    } else if scan.rows.contains_key(path) {
                        "drift"
                    } else {
                        "missing"
                    };
                    scan.rows.insert(metadata.clone(),json!({"path":path,"metadata":metadata,"coordinator":primary,"kind":kind,"action":"preserved","reason":"registration has no matching physical checkout"}));
                }
            }
            for (path, metadata) in &scan.links {
                if !scan
                    .registrations
                    .get(metadata)
                    .is_some_and(|(_, p)| p == path)
                {
                    if let Some(row) = scan.rows.get_mut(path) {
                        row["reason"] = json!("unverified Git attachment");
                        row["kind"] = json!("unknown-checkout");
                    }
                }
            }
            scan
        }
        pub(crate) fn contains(&self, path: &Path) -> bool {
            literal(path) && self.roots.iter().any(|r| path.starts_with(r))
        }
    }

    const CONFIG: &str = ".chrono-harness/worktree.json";
    impl Owner {
        pub(crate) fn check(
            &self,
            scan: &Scan,
            entry: &Path,
            fresh: bool,
        ) -> Result<Vec<u8>, String> {
            let inside = scan.contains(&self.root);
            if !inside && self.root != entry {
                return Err("owner outside scope".into());
            }
            let row = scan.rows.get(&self.root).ok_or("owner was not observed")?;
            if row["kind"] != "primary"
                || row["id"] != self.root_id
                || row["common_id"] != self.common_id
            {
                return Err("owner identity differs from registration".into());
            }
            let root = directory(&self.root)?;
            let git = child_dir(&root, OsStr::new(".git"))?;
            let id = |dir: &File| identity(dir).map(|(d, i)| format!("{d}:{i}"));
            let same = id(&root)? == self.root_id && id(&git)? == self.common_id;
            if !same {
                return Err("owner replaced".into());
            }
            let harness = child_dir(&root, OsStr::new(".chrono-harness"))?;
            let config = bytes(&harness, OsStr::new("worktree.json"), 1024 * 1024)?;
            let policy = bytes(&harness, OsStr::new("cleanup.json"), 1024 * 1024)?;
            let bound =
                sha256(&config) == self.config_sha256 && sha256(&policy) == self.cleanup_sha256;
            if !authorized_owner(inside, self.root == entry, same, bound, fresh) {
                return Err("owner already visited or policy changed".into());
            }
            let cfg: crate::Config = decode(&config)?;
            let p: Value = decode(&policy)?;
            if cfg.automatic_cleanup.as_deref() != Some(".chrono-harness/cleanup.json")
                || p["schema"] != "chrono-worktree-automatic-cleanup/v2"
                || p["coordinator_root"] != "git-main-worktree"
            {
                return Err("owner requires a managed Git primary".into());
            }
            for (metadata, (anchor, target)) in &scan.registrations {
                if anchor == &self.root
                    && (!scan.contains(target)
                        || scan.links.get(target).is_some_and(|m| m != metadata)
                        || scan.rows.contains_key(metadata)
                            && scan.rows[metadata]["kind"] != "missing")
                {
                    return Err(format!(
                        "unverified or out-of-scope Git attachment {}",
                        target.display()
                    ));
                }
            }
            if scan
                .errors
                .iter()
                .filter_map(|e| e["path"].as_str())
                .any(|p| Path::new(p).starts_with(&self.root))
            {
                return Err("incomplete owner discovery".into());
            }
            Ok(config)
        }
    }

    fn execute(
        entry: &Path,
        scope: &Scope,
        mut run: impl FnMut(&Owner, Vec<u8>, &Scan) -> Result<Value, String>,
    ) -> Result<Value, String> {
        let begin = inventory::timestamp()?;
        let mut scan = Scan::collect(scope);
        let mut visited = BTreeSet::new();
        let mut actions = Vec::new();
        let mut complete = scan.errors.is_empty();
        for owner in &scope.owners {
            let root = &owner.root;
            let result = owner
                .check(&scan, entry, !visited.contains(&owner.common_id))
                .and_then(|bytes| {
                    visited.insert(owner.common_id.clone());
                    run(owner, bytes, &scan)
                });
            let action = match result {
                Err(error) => {
                    complete = false;
                    json!({"root":root,"status":"failed","error":error,"action":"not-established"})
                }
                Ok(report) => {
                    let ok = owner_completed(
                        report["round_started"] == true,
                        report["owned_work_joined"] == true,
                        report["status"] == "maintained",
                        report["complete_inventory"]["publication_complete"] == true
                            && report["complete_inventory"]["status"] == "observed",
                    );
                    complete &= ok;
                    json!({"root":root,"status":report["status"],"complete":ok,"error":report["error"],"receipt":report["receipt"],"inventory":report["complete_inventory"],"round_started":report["round_started"],"owned_work_joined":report["owned_work_joined"],"cleanup_failures":report["cleanup_failures"]})
                }
            };
            if let Some(row) = scan.rows.get_mut(root) {
                row["action"] = json!("see owner result");
                row["reason"] = action["error"].clone();
            }
            actions.push(action);
        }
        let after = if visited.is_empty() {
            None
        } else {
            Some(Scan::collect(scope))
        };
        if let Some(last) = &after {
            complete &= last.errors.is_empty();
        }
        Ok(
            json!({"schema":"chrono-worktree-scope-report/v1","complete":complete,
        "window_started_unix_millis":begin,"window_finished_unix_millis":inventory::timestamp()?,
        "roots":scope.roots,"members":scan.rows.into_values().collect::<Vec<_>>(),"errors":scan.errors,
        "owners":actions,"entries_examined":scan.entries,"method":"lstat-blocks-times-512-disjoint-paths-hard-links-per-path","physical_release_bytes":null,
        "remaining":after.map(|s|json!({"members":s.rows.into_values().collect::<Vec<_>>(),"errors":s.errors,"entries_examined":s.entries}))}),
        )
    }

    pub(crate) fn dispatch(
        entry: &Path,
        config_path: &str,
        path: &Path,
        pin: Option<&str>,
        consumer: Option<&str>,
    ) -> Result<Value, String> {
        let (mut scope, digest) = read(path, pin)?;
        if scope.owners.iter().any(|o| o.root == entry)
            && !scope.roots.iter().any(|p| entry.starts_with(p))
        {
            scope.roots.push(entry.to_owned());
        }
        let (config, bytes) = crate::configuration(entry, config_path)?;
        let result = execute(entry, &scope, |owner, config, scan| {
            let mut report = service::scoped_round(&owner.root, CONFIG, config, owner, scan)?;
            let path = report["report_path"]
                .as_str()
                .ok_or("missing owner report path")?;
            let original = crate::recovery::state_bytes(&owner.root, path)?;
            if decode::<Value>(&original)? != report {
                return Err("owner report changed".into());
            }
            report["receipt"] = json!({"path":path,"sha256":sha256(&original)});
            Ok(report)
        })?;
        crate::start::with_report_for_consumer(
            entry,
            config_path,
            config,
            &bytes,
            "maintain",
            "maintained",
            consumer,
            |_, _| Ok((entry.to_owned(), ())),
            |_, _, report, ()| {
                report["round_started"] = json!(true);
                report["maintenance_scope"] = result;
                report["maintenance_scope"]["sha256"] = json!(digest);
                report["maintenance_scope"]["path"] = json!(path);
                report["owned_work_joined"] = json!(true);
                if report["maintenance_scope"]["complete"] != true {
                    return Err("scoped maintenance incomplete".into());
                }
                Ok(())
            },
        )
    }

    #[cfg(feature = "producer-birth-test")]
    pub fn exercise_scope(
        path: &Path,
        pin: Option<&str>,
        entry: &Path,
        mut run: impl FnMut(&Path, Value) -> Result<Value, String>,
    ) -> Result<Value, String> {
        let (scope, _) = read(path, pin)?;
        execute(entry, &scope, |owner, _, _| {
            let result = run(&owner.root, owner.request())?;
            owner.validate(&result["output_retention"])?;
            Ok(result)
        })
    }
}
