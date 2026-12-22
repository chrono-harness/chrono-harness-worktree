#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn repository_pair<T,C,F:FnOnce(&T)->Result<C,String>>(primary:Result<T,String>, common:F)
    -> (out:Result<(T,C),String>)
    requires forall|root:&T| common.requires((root,)),
    ensures match primary {
        Err(e)=>out==Err::<(T,C),String>(e),
        Ok(root)=>match out {
            Err(e)=>common.ensures((&root,),Err(e)),
            Ok((main,dir))=>main==root && common.ensures((&root,),Ok(dir)),
        },
    },
{
    let main = primary?;
    let dir = common(&main)?;
    Ok((main,dir))
}

pub fn manifest_input<L,M,A,R>(apply:bool,acquire:A,read:R) -> (out:Result<(Option<L>,M),(u8,String)>)
    where A:FnOnce()->Result<L,String>,R:FnOnce()->Result<M,String>,
    requires apply ==> acquire.requires(()),read.requires(()),
    ensures match out {
        Ok((lock,m))=>read.ensures((),Ok(m)) && if apply {
            lock.is_some() && acquire.ensures((),Ok(lock.unwrap()))
        } else { lock.is_none() },
        Err((code,e))=> (code==74 && apply && acquire.ensures((),Err(e))) ||
            (code==64 && read.ensures((),Err(e)) &&
                (!apply || exists|l:L| #[trigger] acquire.ensures((),Ok(l)))),
    },
{
    let lock=if apply {
        match acquire() { Ok(l)=>Some(l),Err(e)=>return Err((74,e)) }
    } else { None };
    match read() { Ok(m)=>Ok((lock,m)),Err(e)=>Err((64,e)) }
}

pub fn registered_entry<C,H,P,L,D>(apply:bool,preview:P,lease:L,dispose:D)
    -> (out:Result<Decision,String>)
    where P:FnOnce()->Result<(),String>,L:FnOnce()->Result<Option<(C,H)>,String>,
        D:FnOnce(C,H)->Result<(),String>,
    requires !apply ==> preview.requires(()),apply ==> lease.requires(()),
        forall|c:C,h:H| dispose.requires((c,h)),
    ensures if !apply {
        exists|result:Result<(),String>| #[trigger] preview.ensures((),result) && registration_result(result,out)
    } else {
        (out.is_err() && lease.ensures((),Err(out->Err_0))) ||
        (lease.ensures((),Ok(None)) && match out { Ok(Decision::Keep(e))=>e@=="initialization_in_progress"@,_=>false }) ||
        exists|c:C,h:H,result:Result<(),String>| #[trigger] lease.ensures((),Ok(Some((c,h)))) &&
            #[trigger] dispose.ensures((c,h),result) && registration_result(result,out)
    },
{
    let result=if apply {
        let (coordinator,checkout)=match lease()? {
            Some(pair)=>pair, None=>return keep("initialization_in_progress"),
        };
        dispose(coordinator,checkout)
    } else { preview() };
    manifest_registration(result)
}

pub open spec fn registration_result(result:Result<(),String>,out:Result<Decision,String>) -> bool {
    out==match result {
        Ok(())=>Ok(Decision::Selected),
        Err(e)=>if super::identity_refusal(e@) {Ok(Decision::Keep(e))} else {Err(e)},
    }
}

pub fn manifest_record<T:Copy>(name:T,result:Result<Decision,String>,apply:bool,previous:u8,
    mut removed:Vec<T>,mut preview:Vec<T>)
    -> (out:(bool,Option<String>,&'static str,u8,Vec<T>,Vec<T>))
    ensures match result {
        Ok(Decision::Keep(e))=> !out.0 && out.1==Some(e) && out.2@=="kept"@ && out.3==previous &&
            out.4@==removed@ && out.5@==preview@,
        Ok(Decision::Selected)=>out.0 && out.1.is_none() && out.3==previous &&
            if apply { out.2@=="removed"@ && out.4@==removed@.push(name) && out.5@==preview@ }
            else { out.2@=="kept"@ && out.4@==removed@ && out.5@==preview@.push(name) },
        Err(e)=>!out.0 && out.1==Some(e) && out.2@=="error"@ && out.3==74 &&
            out.4@==removed@ && out.5@==preview@,
    },
{
    match result {
        Ok(Decision::Keep(e))=>(false,Some(e),"kept",previous,removed,preview),
        Ok(Decision::Selected)=>{
            if apply { removed.push(name); } else { preview.push(name); }
            (true,None,if apply {"removed"} else {"kept"},previous,removed,preview)
        },
        Err(e)=>(false,Some(e),"error",74,removed,preview),
    }
}

pub enum Decision { Keep(String), Selected }

pub fn keep(reason:&str) -> (out:Result<Decision,String>)
    ensures match out { Ok(Decision::Keep(r))=>r@==reason@, _=>false },
{ Ok(Decision::Keep(reason.to_string())) }

pub fn manifest_registration(result:Result<(),String>) -> (out:Result<Decision,String>)
    ensures out==match result {
        Ok(())=>Ok(Decision::Selected),
        Err(e)=>if super::identity_refusal(e@) {Ok(Decision::Keep(e))} else {Err(e)},
    },
{
    match result {
        Ok(())=>Ok(Decision::Selected),
        Err(e) if super::refused_identity(e.as_str())=>Ok(Decision::Keep(e)),
        Err(e)=>Err(e),
    }
}

pub fn manifest_path<T>(linked:bool,resolved:Result<T,String>) -> (out:Result<Option<T>,String>)
    ensures if linked { out==Ok(None) }
        else { out==match resolved { Ok(t)=>Ok(Some(t)),Err(e)=>Err(e) } },
{
    if linked { return Ok(None); }
    Ok(Some(resolved?))
}

pub fn manifest_metadata<T,F>(root:bool,inside:bool,observe:F) -> (out:Result<Result<T,&'static str>,String>)
    where F:FnOnce()->Result<(T,bool),(bool,String)>,
    requires !root && inside ==> observe.requires(()),
    ensures if root { out==Ok(Err("is_root")) } else if !inside { out==Ok(Err("outside_root")) }
        else { match out {
            Err(e)=>observe.ensures((),Err((false,e))),
            Ok(Ok(t))=>observe.ensures((),Ok((t,false))),
            Ok(Err(reason))=>(reason@=="missing"@ && exists|e:String| #[trigger] observe.ensures((),Err((true,e)))) ||
                (reason@=="symlink"@ && exists|t:T| #[trigger] observe.ensures((),Ok((t,true)))),
        }},
{
    if root { return Ok(Err("is_root")); }
    if !inside { return Ok(Err("outside_root")); }
    match observe() {
        Ok((_,true))=>Ok(Err("symlink")),
        Ok((t,false))=>Ok(Ok(t)),
        Err((true,_))=>Ok(Err("missing")),
        Err((false,e))=>Err(e),
    }
}

pub fn manifest_dispatch<T,R,L>(nested:bool,primary:bool,registered:Option<T>,old:bool,apply:bool,git:R,local:L)
    -> (out:Result<Decision,String>)
    where R:FnOnce(T,bool)->Result<Decision,String>,L:FnOnce()->Result<(),String>,
    requires registered.is_some() ==> git.requires((registered.unwrap(),apply)),local.requires(()),
    ensures if nested || primary || (registered.is_none() && !old) {
        match out {
            Ok(Decision::Keep(r))=>r@==if nested {"nested_worktree"@} else if primary {"main_worktree"@} else {"too_recent"@},
            _=>false,
        }
    } else { match registered {
        Some(row)=>git.ensures((row,apply),out),
        None=>if !apply { out==Ok(Decision::Selected) } else {
            match out { Err(e)=>local.ensures((),Err(e)), Ok(d)=>d==Decision::Selected && local.ensures((),Ok(())) }
        },
    }},
{
    if !manifest_eligible(nested || primary,registered.is_some(),old) {
        if nested { return keep("nested_worktree"); }
        if primary { return keep("main_worktree"); }
        return keep("too_recent");
    }
    if let Some(row)=registered { return git(row,apply); }
    if apply { local()?; }
    Ok(Decision::Selected)
}

pub fn remove_entry<D,F>(same_path:bool,symlink:bool,before:(u64,u64,i64,i64),after:(u64,u64,i64,i64),
    directory:bool,tree:D,file:F) -> (out:Result<(),String>)
    where D:FnOnce()->Result<(),String>,F:FnOnce()->Result<(),String>,
    requires tree.requires(()),file.requires(()),
    ensures if !same_path || symlink || before!=after {
        out.is_err() && out->Err_0@=="temporary entry changed before removal"@
    } else if directory { tree.ensures((),out) } else { file.ensures((),out) },
{
    if !same_path || symlink || before.0!=after.0 || before.1!=after.1 || before.2!=after.2 || before.3!=after.3 {
        return Err("temporary entry changed before removal".to_string());
    }
    if directory { tree() } else { file() }
}

pub struct ManifestOptions<'a,T> {
    pub root:&'a str,
    pub source:&'a str,
    pub file:Option<&'a str>,
    pub age:T,
    pub apply:bool,
    pub pending:Option<&'a str>,
}

pub fn manifest_token<'a,T,F>(state:ManifestOptions<'a,T>,word:&'a str,parse:F)
    -> (out:Result<ManifestOptions<'a,T>,String>)
    where F:FnOnce(&str)->Result<(T,bool),String>,
    requires parse.requires((word,)),
    ensures match state.pending {
        None=>out==Ok(ManifestOptions {
            apply:state.apply || word@=="--delete"@,
            pending:if word@=="--delete"@ {None} else {Some(word)},..state
        }),
        Some(key)=>if key@=="--min-age-min"@ {
            (out.is_err() && parse.ensures((word,),Err(out->Err_0))) ||
            exists|age:T,finite:bool| #[trigger] parse.ensures((word,),Ok((age,finite))) &&
                if finite { out==Ok(ManifestOptions{pending:None,age,..state}) }
                else { out.is_err() && out->Err_0@=="invalid minimum age"@ }
        } else if key@=="--manifest"@ { out==Ok(ManifestOptions{pending:None,file:Some(word),..state}) }
        else if key@=="--root"@ { out==Ok(ManifestOptions{pending:None,root:word,..state}) }
        else if key@=="--host-root"@ || key@=="--source"@ { out==Ok(ManifestOptions{pending:None,source:word,..state}) }
        else if key@=="--base"@ { out==Ok(ManifestOptions{pending:None,..state}) }
        else { out.is_err() && out->Err_0@=="unknown option "@+key@ },
    },
{
    let key=match state.pending {
        Some(key)=>key,
        None=>{
            if word=="--delete" { return Ok(ManifestOptions{apply:true,..state}); }
            return Ok(ManifestOptions{pending:Some(word),..state});
        },
    };
    if key=="--manifest" { return Ok(ManifestOptions{pending:None,file:Some(word),..state}); }
    if key=="--root" { return Ok(ManifestOptions{pending:None,root:word,..state}); }
    if key=="--source" || key=="--host-root" { return Ok(ManifestOptions{pending:None,source:word,..state}); }
    if key=="--min-age-min" {
        let (age,finite)=parse(word)?;
        if !finite { return Err("invalid minimum age".to_string()); }
        return Ok(ManifestOptions{pending:None,age,..state});
    }
    if key=="--base" { return Ok(ManifestOptions{pending:None,..state}); }
    let mut error="unknown option ".to_string();
    error.push_str(key);
    Err(error)
}

pub fn manifest_root<T,F>(pending:Option<&str>,temporary:bool,private:bool,resolve:F)
    -> (out:Result<T,String>)
    where F:FnOnce()->Result<(T,bool),String>,
    requires pending.is_none() && (temporary || private) ==> resolve.requires(()),
    ensures match pending {
        Some(key)=>out.is_err() && out->Err_0@=="missing value for "@+key@,
        None=>if !temporary && !private { out.is_err() && out->Err_0@=="root must be /tmp or under it"@ }
            else { match out {
                Ok(path)=>resolve.ensures((),Ok((path,true))),
                Err(e)=>resolve.ensures((),Err(e)) ||
                    (e@=="resolved root must be /tmp or under it"@ && exists|t:T| #[trigger] resolve.ensures((),Ok((t,false)))),
            }},
    },
{
    if let Some(key)=pending {
        let mut error="missing value for ".to_string();
        error.push_str(key);
        return Err(error);
    }
    if !temporary && !private { return Err("root must be /tmp or under it".to_string()); }
    let (root,inside)=resolve()?;
    if !inside { return Err("resolved root must be /tmp or under it".to_string()); }
    Ok(root)
}

pub fn manifest_file(file:Option<&str>,regular:bool) -> (out:Result<&str,String>)
    ensures if file.is_some() && regular { out==Ok(file.unwrap()) }
        else { out.is_err() && out->Err_0@=="--manifest FILE required"@ },
{
    match file { Some(s) if regular=>Ok(s),_=>Err("--manifest FILE required".to_string()) }
}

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
    use crate::document::physical_path;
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
        // verus-boundary 5f90917c9e30b83d5389206bf700b3ba3bc631690a2c6d8c658f4c7a6916abd9 Fold native arguments with replay_entries and manifest_token, then bind physical roots and file type to manifest_root and manifest_file.
        fn parse(args: &'a [String]) -> Result<Self, String> {
            let initial = super::ManifestOptions {
                root: "/tmp/ie0904",
                source: ".",
                file: None,
                age: 15.0f64,
                apply: false,
                pending: None,
            };
            let options =
                crate::verified_lifecycle::replay_entries(initial, args.len(), |state, i| {
                    super::manifest_token(state, args[i].as_str(), |value| {
                        let age = value.parse::<f64>().map_err(|e| e.to_string())?;
                        Ok((age, age.is_finite()))
                    })
                })?;
            let proposed = Path::new(options.root);
            let tmp = Path::new("/tmp");
            let private = Path::new("/private/tmp");
            let root = super::manifest_root(
                options.pending,
                proposed.starts_with(tmp),
                proposed.starts_with(private),
                || {
                    let root = physical_path(proposed).map_err(|e| e.to_string())?;
                    let temporary = tmp.canonicalize().map_err(|e| e.to_string())?;
                    let inside = root.starts_with(&temporary)
                        || private.canonicalize().is_ok_and(|p| root.starts_with(p));
                    Ok((root, inside))
                },
            )?;
            let manifest = super::manifest_file(
                options.file,
                options.file.is_some_and(|p| Path::new(p).is_file()),
            )?;
            Ok(Self {
                root,
                source: Path::new(options.source),
                manifest: Path::new(manifest),
                min_age: options.age,
                apply: options.apply,
            })
        }
    }

    use super::{Decision, keep};

    struct Repository {
        main: PathBuf,
        common: PathBuf,
    }

    impl Repository {
        // verus-boundary c777dabacf3e74c8f60ba6ff8f602cf458e58bf865d525713550c3287753e2a1 Bind native inventory and git_common_dir to repository_pair.
        fn open(source: &Path) -> Result<Self, String> {
            let (main, common) =
                super::repository_pair(primary_checkout(source).map(PathBuf::from), |main| {
                    crate::publication::git_common_dir(main, None)
                })?;
            Ok(Self { main, common })
        }

        // verus-boundary be064fda8834d824eea807d0c78282bb1da04c76c93b58a35e997f1b7b3bebb7 Bind preview, coordinator and checkout leases and Git disposal to registered_entry.
        fn registered(&self, row: &Row, apply: bool) -> Result<Decision, String> {
            let path = Path::new(&row["worktree"]);
            super::registered_entry(
                apply,
                || preview_head(&self.common, path, row).map(|_| ()),
                || {
                    let coordinator = Lease::exclusive_blocking(&crate::allocation::lock_path(
                        &self.common,
                        "worktree-maintenance/lock",
                    )?)?;
                    Ok(crate::allocation::initialization_lock(
                        &self.common,
                        "worktree-initialization",
                        path,
                    )?
                    .map(|checkout| (coordinator, checkout)))
                },
                |coordinator, checkout| {
                    dispose_registered(
                        &self.main,
                        &self.common,
                        &coordinator,
                        &checkout,
                        row,
                        LegacySelection::Named { force: false },
                    )
                    .map(|_| ())
                },
            )
        }
    }

    // verus-boundary 9fea2f23b9bc5d901059122ad8ad0326355ec9e52d103db154ddec957b8c6c22 Supply path, Unix metadata and elapsed age observations to manifest_path, manifest_metadata, manifest_dispatch and remove_entry.
    fn decide(
        request: &Request,
        repository: &Result<Repository, String>,
        name: &Path,
        resolved: &Result<PathBuf, String>,
        linked: bool,
        now: SystemTime,
    ) -> Result<Decision, String> {
        let Some(path) = super::manifest_path(
            linked || name.is_symlink(),
            resolved.as_deref().map_err(Clone::clone),
        )?
        else {
            return keep("symlink");
        };
        let meta = match super::manifest_metadata(
            path == request.root.as_path(),
            path.starts_with(&request.root),
            || {
                path.symlink_metadata()
                    .map(|m| {
                        let link = m.is_symlink();
                        (m, link)
                    })
                    .map_err(|e| {
                        (
                            matches!(
                                e.kind(),
                                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                            ),
                            e.to_string(),
                        )
                    })
            },
        )? {
            Ok(m) => m,
            Err(reason) => return keep(reason),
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
        super::manifest_dispatch(
            nested,
            primary,
            registered,
            age >= request.min_age * 60.0,
            request.apply,
            |row, apply| repo.registered(row, apply),
            || {
                let observed = path.symlink_metadata().map_err(|e| e.to_string())?;
                let same = physical_path(name).map_err(|e| e.to_string())? == path;
                super::remove_entry(
                    same,
                    same && name.is_symlink(),
                    (meta.dev(), meta.ino(), meta.mtime(), meta.mtime_nsec()),
                    (
                        observed.dev(),
                        observed.ino(),
                        observed.mtime(),
                        observed.mtime_nsec(),
                    ),
                    meta.is_dir(),
                    || fs::remove_dir_all(path).map_err(|e| e.to_string()),
                    || fs::remove_file(path).map_err(|e| e.to_string()),
                )
            },
        )
    }

    // verus-boundary dce78a9623c7fe1a8af1581fd759b1e62ba604f9fa26a12d7979734ac30ef625 Bind the machine lease and native JSON input to manifest_input, snapshot physical paths, then feed replay_entries and manifest_record into the JSON receipt.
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
        let (_machine, manifest) = match super::manifest_input(
            request.apply,
            crate::ownership::DirectoryLease::machine_cleanup,
            || {
                fs::read(request.manifest)
                    .map_err(|e| e.to_string())
                    .and_then(|b| serde_json::from_slice::<Manifest>(&b).map_err(|e| e.to_string()))
            },
        ) {
            Ok(inputs) => inputs,
            Err((code, error)) => return failure(code, error),
        };
        let repository = Repository::open(request.source);
        let now = SystemTime::now();
        let initial = (
            Vec::with_capacity(manifest.paths.len()),
            Vec::new(),
            Vec::new(),
            0u8,
        );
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
        let (entries, removed, would_remove, exit_code) =
            crate::verified_lifecycle::replay_entries(
                initial,
                inputs.len(),
                |(mut entries, removed, preview, previous), i| {
                    let (name, resolved, linked) = &inputs[i];
                    let result = decide(
                        &request,
                        &repository,
                        Path::new(name),
                        resolved,
                        *linked,
                        now,
                    );
                    let (eligible, reason, state, code, removed, preview) = super::manifest_record(
                        *name,
                        result,
                        request.apply,
                        previous,
                        removed,
                        preview,
                    );
                    entries.push(
                        json!({"path":name,"eligible":eligible,"reason":reason,"state":state}),
                    );
                    Ok::<_, std::convert::Infallible>((entries, removed, preview, code))
                },
            )
            .unwrap_or_else(|never| match never {});
        let receipt = json!({"root":request.root,"delete":request.apply,"min_age_min":request.min_age,"entries":entries,"would_remove":would_remove,"removed":removed});
        crate::CliOutput {
            exit_code,
            stdout: format!("{receipt}\n"),
            stderr: String::new(),
        }
    }
}
