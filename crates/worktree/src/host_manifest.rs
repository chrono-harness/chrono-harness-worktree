#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A manifest selects a registered checkout independently of its filesystem age.
/// Unregistered entries qualify only when their own mtime passes the threshold.
pub fn manifest_eligible(protected: bool, registered: bool, old_enough: bool) -> (eligible: bool)
    ensures eligible == (!protected && (registered || old_enough)),
{
    !protected && (registered || old_enough)
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::clean_manifest;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::super::*;
    use std::{fs, io, os::unix::ffi::OsStrExt};

    #[derive(serde::Deserialize)]
    struct Manifest {
        #[serde(default)]
        paths: Vec<String>,
    }

    struct Request<'a> {
        root: PathBuf,
        source: &'a Path,
        manifest: &'a Path,
        min_age: f64,
        apply: bool,
    }

    impl<'a> Request<'a> {
        fn parse(args: &'a [String]) -> Result<Self, String> {
            let mut args = args.iter().map(String::as_str);
            let mut root = Path::new("/tmp/ie0904");
            let mut source = Path::new(".");
            let mut min_age = 15.0f64;
            let mut manifest = None;
            let mut apply = false;
            while let Some(option) = args.next() {
                if option == "--delete" {
                    apply = true;
                    continue;
                }
                let value = args
                    .next()
                    .ok_or_else(|| format!("missing value for {option}"))?;
                match option {
                    "--manifest" => manifest = Some(Path::new(value)),
                    "--root" => root = Path::new(value),
                    "--host-root" | "--source" => source = Path::new(value),
                    "--min-age-min" => {
                        min_age = value.parse::<f64>().map_err(|e| e.to_string())?;
                        if !min_age.is_finite() {
                            return Err("invalid minimum age".into());
                        }
                    }
                    "--base" => {} // Registered selection uses path identity in this operation.
                    _ => return Err(format!("unknown option {option}")),
                }
            }
            let tmp = Path::new("/tmp");
            let private = Path::new("/private/tmp");
            if !root.starts_with(tmp) && !root.starts_with(private) {
                return Err("root must be /tmp or under it".into());
            }
            let root = physical_path(root).map_err(|e| e.to_string())?;
            let temporary = tmp.canonicalize().map_err(|e| e.to_string())?;
            if !root.starts_with(&temporary)
                && !private.canonicalize().is_ok_and(|p| root.starts_with(p))
            {
                return Err("resolved root must be /tmp or under it".into());
            }
            let manifest = manifest
                .filter(|p| p.is_file())
                .ok_or("--manifest FILE required")?;
            Ok(Self {
                root,
                source,
                manifest,
                min_age,
                apply,
            })
        }
    }

    // realpath semantics also apply to an absent leaf after a previous removal.
    fn physical_path(path: &Path) -> io::Result<PathBuf> {
        if let Ok(physical) = path.canonicalize() {
            return Ok(physical);
        }
        let mut current = std::env::current_dir()?;
        for item in path.components() {
            use std::path::Component::*;
            match item {
                RootDir => current = PathBuf::from("/"),
                CurDir => (),
                ParentDir => {
                    current.pop();
                }
                Normal(part) => {
                    current.push(part);
                    match current.canonicalize() {
                        Ok(physical) => current = physical,
                        Err(e)
                            if matches!(
                                e.kind(),
                                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                            ) =>
                        {
                            ()
                        }
                        Err(e) => return Err(e),
                    }
                }
                Prefix(_) => return Err(io::Error::other("unsupported path prefix")),
            }
        }
        Ok(current)
    }

    enum Decision {
        Keep(String),
        Selected,
    }

    fn keep(reason: &str) -> Result<Decision, String> {
        Ok(Decision::Keep(reason.to_owned()))
    }

    struct Repository {
        main: PathBuf,
        common: PathBuf,
    }

    impl Repository {
        fn open(source: &Path) -> Result<Self, String> {
            let main = PathBuf::from(primary_checkout(source)?);
            let common = crate::publication::git_common_dir(&main, None)?;
            Ok(Self { main, common })
        }

        fn registered(&self, row: &Row, apply: bool) -> Result<Decision, String> {
            let path = Path::new(&row["worktree"]);
            let result = if apply {
                // Use the same maintenance and initialization leases as the host's
                // allocator when removing an explicitly listed checkout.
                let coordinator = Lease::exclusive_blocking(&crate::allocation::lock_path(
                    &self.common,
                    "worktree-maintenance/lock",
                )?)?;
                let name = format!(
                    "worktree-initialization/{}.lock",
                    crate::document::sha256(path.as_os_str().as_bytes())
                );
                let lock = crate::allocation::lock_path(&self.common, &name)?;
                let Some(checkout) = Lease::acquire(&lock, None, true, true, None)? else {
                    return keep("initialization_in_progress");
                };
                dispose_registered(
                    &self.main,
                    &self.common,
                    &coordinator,
                    &checkout,
                    row,
                    LegacySelection::Named { force: false },
                )
                .map(|_| ())
            } else {
                preview_head(&self.common, path, row).map(|_| ())
            };
            match result {
                Ok(()) => Ok(Decision::Selected),
                Err(reason)
                    if matches!(
                        reason.as_str(),
                        "repository_identity"
                            | "nested_worktree"
                            | "foreign_repository"
                            | "git_backlink"
                            | "registration_changed"
                    ) =>
                {
                    keep(&reason)
                }
                Err(reason) => Err(reason),
            }
        }
    }

    fn decide(
        request: &Request,
        repository: &Result<Repository, String>,
        name: &Path,
        resolved: &Result<PathBuf, String>,
        linked: bool,
        now: SystemTime,
    ) -> Result<Decision, String> {
        if linked || name.is_symlink() {
            return keep("symlink");
        }
        let path = resolved.as_deref().map_err(Clone::clone)?;
        if path == request.root.as_path() {
            return keep("is_root");
        }
        if !path.starts_with(&request.root) {
            return keep("outside_root");
        }
        let meta = match path.symlink_metadata() {
            Ok(meta) if meta.is_symlink() => return keep("symlink"),
            Ok(meta) => meta,
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                ) =>
            {
                return keep("missing");
            }
            Err(e) => return Err(e.to_string()),
        };
        let repo = repository.as_ref().map_err(Clone::clone)?;
        let rows = read_inventory(&repo.main)?;
        let nested = nested_checkout(&rows, path);
        let primary = path == repo.main;
        let registered = rows.iter().find(|row| Path::new(&row["worktree"]) == path);
        let mtime = meta.modified().map_err(|e| e.to_string())?;
        let age = now
            .duration_since(mtime)
            .map(|t| t.as_secs_f64())
            .unwrap_or_else(|e| -e.duration().as_secs_f64());
        if !crate::host_cleanup::manifest_eligible(
            nested || primary,
            registered.is_some(),
            age >= request.min_age * 60.0,
        ) {
            return keep(if nested {
                "nested_worktree"
            } else if primary {
                "main_worktree"
            } else {
                "too_recent"
            });
        }
        if let Some(row) = registered {
            return repo.registered(row, request.apply);
        }
        if request.apply {
            let observed = path.symlink_metadata().map_err(|e| e.to_string())?;
            if physical_path(name).map_err(|e| e.to_string())? != path
                || name.is_symlink()
                || (meta.dev(), meta.ino(), meta.mtime(), meta.mtime_nsec())
                    != (
                        observed.dev(),
                        observed.ino(),
                        observed.mtime(),
                        observed.mtime_nsec(),
                    )
            {
                return Err("temporary entry changed before removal".into());
            }
            if meta.is_dir() {
                fs::remove_dir_all(path)
            } else {
                fs::remove_file(path)
            }
            .map_err(|e| e.to_string())?;
        }
        Ok(Decision::Selected)
    }

    pub(crate) fn clean_manifest(args: &[String]) -> crate::CliOutput {
        let failure = |exit_code, detail: String| crate::CliOutput {
            exit_code,
            stdout: String::new(),
            stderr: format!("clean-manifest: {detail}\n"),
        };
        let request = match Request::parse(args) {
            Ok(s) => s,
            Err(e) => return failure(64, e),
        };
        let manifest: Manifest = match fs::read(request.manifest)
            .map_err(|e| e.to_string())
            .and_then(|b| serde_json::from_slice(&b).map_err(|e| e.to_string()))
        {
            Ok(m) => m,
            Err(e) => return failure(64, e),
        };
        let repository = Repository::open(request.source);
        let now = SystemTime::now();
        let mut entries = Vec::with_capacity(manifest.paths.len());
        let mut removed = Vec::new();
        let mut would_remove = Vec::new();
        let mut exit_code = 0;
        // Bind invocation-relative paths and leaf symlinks before the first deletion.
        let inputs: Vec<_> = manifest
            .paths
            .iter()
            .map(|name| {
                let path = Path::new(name);
                (
                    name,
                    physical_path(path).map_err(|e| e.to_string()),
                    path.is_symlink(),
                )
            })
            .collect();
        for (name, resolved, linked) in inputs {
            let (eligible, reason, state) = match decide(
                &request,
                &repository,
                Path::new(name),
                &resolved,
                linked,
                now,
            ) {
                Ok(Decision::Keep(reason)) => (false, Some(reason), "kept"),
                Ok(Decision::Selected) if request.apply => {
                    removed.push(name);
                    (true, None, "removed")
                }
                Ok(Decision::Selected) => {
                    would_remove.push(name);
                    (true, None, "kept")
                }
                Err(reason) => {
                    exit_code = 74;
                    (false, Some(reason), "error")
                }
            };
            entries.push(json!({"path":name,"eligible":eligible,"reason":reason,"state":state}));
        }
        let receipt = json!({"root":request.root,"delete":request.apply,"min_age_min":request.min_age,"entries":entries,"would_remove":would_remove,"removed":removed});
        crate::CliOutput {
            exit_code,
            stdout: format!("{receipt}\n"),
            stderr: String::new(),
        }
    }
}
