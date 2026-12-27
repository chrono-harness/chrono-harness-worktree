//! Bound processes launched by this worktree. Owned work is joined through native
//! descriptors before an operation is allowed to publish terminal evidence.
use vstd::prelude::*;

verus! {

fn process_outcome(failure:Option<&str>) -> (out:Result<(),String>)
    ensures match failure {None=>out.is_ok(),Some(e)=>out.is_err() && out->Err_0@==e@},
{ match failure {None=>Ok(()),Some(e)=>Err(e.to_string())} }


fn command_bounds(empty:bool,nul:bool,bad_arg:bool,bad_env:bool,seconds:u64,limit:usize) -> (valid:bool)
    ensures valid==(!empty && !nul && !bad_arg && !bad_env && seconds>0 && 1<=limit<=67108864),
{ !empty && !nul && !bad_arg && !bad_env && seconds>0 && transport_limit(limit) }

fn environment_entry(empty:bool,invalid:bool,nul:bool) -> (valid:bool)
    ensures valid==(!empty && !invalid && !nul),
{ !empty && !invalid && !nul }

pub(crate) fn program_source<T,D,P>(direct:bool,local:D,search:P) -> (out:Result<Option<T>,String>)
    where D:FnOnce()->Option<T>, P:FnOnce()->Result<Option<T>,String>,
    requires direct ==> local.requires(()), !direct ==> search.requires(()),
    ensures if direct {out.is_ok() && local.ensures((),out->Ok_0)} else {search.ensures((),out)},
{ if direct {Ok(local())} else {search()} }

/// None asks first_reply to keep searching. Exhaustion is a terminal miss.
pub(crate) fn program_candidate<T,F:FnOnce(&T)->bool>(next:Option<T>,regular:F)
    -> (out:Option<Option<T>>)
    requires next.is_some() ==> regular.requires((&next.unwrap(),)),
    ensures match next {
        None=>out==Some(None),
        Some(path)=>(out==Some(Some(path)) && regular.ensures((&path,),true))
            || (out.is_none() && regular.ensures((&path,),false)),
    },
{
    match next {
        None=>Some(None),
        Some(path)=>if regular(&path) {Some(Some(path))} else {None},
    }
}

fn reserve_original<T,R,F>(path:T,publication:Option<R>,limit:u64,reserve:F) -> (out:Result<T,String>)
    where F:FnOnce(R,T,u64)->Result<T,String>,
    requires publication.is_some() ==> reserve.requires((publication->Some_0,path,limit)),
    ensures match publication {None=>out==Ok::<T,String>(path),Some(r)=>reserve.ensures((r,path,limit),out)},
{ match publication {None=>Ok(path),Some(r)=>reserve(r,path,limit)} }

fn isolated_environment(git:bool,pinned:bool) -> (clear:bool)
    ensures clear==(git || pinned),
{ git || pinned }

/// Reserve both stream files in order before creating the launch record.
pub(crate) fn evidence_files<T,C,L>(out_limit:u64,err_limit:u64,create:C,launch:L)
    -> (out:Result<(T,T,T),String>)
    where C:Fn(&'static str,u64)->Result<T,String>, L:FnOnce()->Result<T,String>,
    requires create.requires(("stdout",out_limit)),create.requires(("stderr",err_limit)),launch.requires(()),
    ensures match out {
        Ok((a,b,c))=>create.ensures(("stdout",out_limit),Ok(a)) &&
            create.ensures(("stderr",err_limit),Ok(b)) && launch.ensures((),Ok(c)),
        Err(e)=>create.ensures(("stdout",out_limit),Err(e)) ||
            exists|a:T| #[trigger] create.ensures(("stdout",out_limit),Ok(a)) &&
                (create.ensures(("stderr",err_limit),Err(e)) ||
                    exists|b:T| #[trigger] create.ensures(("stderr",err_limit),Ok(b)) && launch.ensures((),Err(e))),
    },
{
    let stdout=create("stdout",out_limit)?;
    let stderr=create("stderr",err_limit)?;
    Ok((stdout,stderr,launch()?))
}

pub(crate) fn launch_written<T,E,C,W>(child:T,written:Result<(),E>,cancel:C,reap:W) -> (out:Result<T,E>)
    where C:FnOnce(T)->T,W:FnOnce(T),
    requires written.is_err() ==> cancel.requires((child,)),forall|c:T| reap.requires((c,)),
    ensures match written {
        Ok(())=>out==Ok::<T,E>(child),
        Err(e)=>out==Err::<T,E>(e) && exists|c:T| #[trigger] cancel.ensures((child,),c) && reap.ensures((c,),()),
    },
{
    match written {
        Ok(())=>Ok(child),
        Err(e)=>{reap(cancel(child));Err(e)},
    }
}

fn declared_program<T,F:FnOnce()->Result<T,String>>(path:bool,environment:bool,probe:F)
    -> (out:Result<T,String>)
    requires path || environment ==> probe.requires(()),
    ensures if path || environment {probe.ensures((),out)} else {
        out.is_err() && out->Err_0@=="tool resolution requires declared PATH"@
    },
{
    if !path && !environment {return Err("tool resolution requires declared PATH".to_string());}
    probe()
}

fn git_recheck<F:FnOnce()->Result<String,String>>(git:bool,before:&str,read:F)
    -> (error:Option<String>)
    requires git ==> read.requires(()),
    ensures if !git {error.is_none()} else {
        exists|r:Result<String,String>| #[trigger] read.ensures((),r) && match r {
            Ok(after)=>if before@==after@ {error.is_none()} else {
                error.is_some() && error.unwrap()@=="Git executable changed during execution"@
            },
            Err(e)=>error.is_some() &&
                error.unwrap()@=="cannot verify Git executable after execution: "@+e@,
        }
    },
{
    if !git {return None;}
    let r=read();
    assert(read.ensures((),r));
    match r {
        Ok(after)=>if executable_matches(Some(before),after.as_str()) {None}
            else {Some("Git executable changed during execution".to_string())},
        Err(e)=>{
            let mut message="cannot verify Git executable after execution: ".to_string();
            message.push_str(e.as_str());
            Some(message)
        },
    }
}

fn only_stdout_bound(bound:bool, joined:bool, stderr_complete:bool, success:bool,
    cancelled:bool, killed:bool, unchanged:bool) -> (retry:bool)
    ensures retry == (bound && joined && stderr_complete && (success || (cancelled && killed)) && unchanged),
{ bound && joined && stderr_complete && (success || (cancelled && killed)) && unchanged }

fn process_failure(transfer:Option<String>,identity:Option<String>) -> (out:Option<String>)
    ensures match (transfer,identity) {
        (Some(first),Some(second))=>out.is_some() && out.unwrap()@==first@+"; "@+second@,
        (None,_)=>out==identity,
        (_,None)=>out==transfer,
    },
{
    match (transfer,identity) {
        (Some(mut first),Some(second))=>{
            first.push_str("; ");
            first.push_str(second.as_str());
            Some(first)
        },
        (None,b)=>b,
        (a,None)=>a,
    }
}

pub(crate) fn checked_stream<T,H,C>(size:usize,text:T,hash:H,compress:C) -> (out:Result<Vec<u8>,String>)
    where T:FnOnce()->bool,H:FnOnce()->bool,C:FnOnce()->Vec<u8>,
    requires text.requires(()),hash.requires(()),compress.requires(()),
    ensures match out {
        Ok(v)=>size<=67108864 && text.ensures((),true) && hash.ensures((),true) && compress.ensures((),v),
        Err(e)=>e@=="inconsistent original process stream"@ &&
            (size>67108864 || text.ensures((),false) || (text.ensures((),true) && hash.ensures((),false))),
    },
{
    if size>67108864 || !text() || !hash() {return Err("inconsistent original process stream".to_string());}
    Ok(compress())
}

pub(crate) fn packed_streams(out:usize,err:usize) -> (zipped:bool)
    ensures zipped==(out<=67108864 && err<=67108864),
{ out<=67108864 && err<=67108864 }

/// More compression effort can increase the result for some Git inventories.
fn pack_stream<F:Fn(u8)->Vec<u8>>(reconstruction:bool, length:usize, encode:F) -> (out:Vec<u8>)
    requires encode.requires((1u8,)), encode.requires((4u8,)),
    ensures if reconstruction && length>=1048576 {
        exists|a:Vec<u8>,b:Vec<u8>| #[trigger] encode.ensures((1u8,),a) &&
            #[trigger] encode.ensures((4u8,),b) && out==if b.len()<a.len() {b} else {a}
    } else {encode.ensures((1u8,),out)},
{
    let a=encode(1);
    if !reconstruction || length<1048576 {return a;}
    let b=encode(4);
    assert(encode.ensures((1u8,),a) && encode.ensures((4u8,),b));
    if b.len()<a.len() {b} else {a}
}

fn compress_pair<T:Copy,F:Fn(T)->Result<Vec<u8>,String>>(stdout:T,stderr:T,pack:F)
    -> (out:Result<(Vec<u8>,Vec<u8>),String>)
    requires pack.requires((stdout,)),pack.requires((stderr,)),
    ensures match out {
        Ok((a,b))=>pack.ensures((stdout,),Ok(a)) && pack.ensures((stderr,),Ok(b)),
        Err(e)=>pack.ensures((stdout,),Err(e)) ||
            ((exists|a:Vec<u8>| #[trigger] pack.ensures((stdout,),Ok(a))) && pack.ensures((stderr,),Err(e))),
    },
{
    let a=pack(stdout)?;
    let b=pack(stderr)?;
    Ok((a,b))
}

type StreamField<'a> = (&'static str, &'static str, &'a [u8], Option<usize>);

/// A single version covers both streams. A mixed representation is not decodable.
fn stream_fields<'a>(stdout:&'a [u8],stderr:&'a [u8],a:&'a [u8],b:&'a [u8])
    -> (out:(&'static str,StreamField<'a>,StreamField<'a>))
    ensures if a.len()<=67108864 && b.len()<=67108864 {
        out==("chrono-retained-process/v2",("stdout","stdout_zlib_hex",a,Some(stdout.len())),
            ("stderr","stderr_zlib_hex",b,Some(stderr.len())))
    } else {
        out==("chrono-retained-process/v1",("stdout","stdout_hex",stdout,None::<usize>),
            ("stderr","stderr_hex",stderr,None::<usize>))
    },
{
    if packed_streams(a.len(),b.len()) {
        ("chrono-retained-process/v2",("stdout","stdout_zlib_hex",a,Some(stdout.len())),
            ("stderr","stderr_zlib_hex",b,Some(stderr.len())))
    } else {
        ("chrono-retained-process/v1",("stdout","stdout_hex",stdout,None),
            ("stderr","stderr_hex",stderr,None))
    }
}

fn launch_matches(same:bool) -> (out:Result<(),String>)
    ensures if same {out.is_ok()} else {out.is_err() && out->Err_0@=="launch original differs from joined native process"@},
{ if same {Ok(())} else {Err("launch original differs from joined native process".to_string())} }

spec fn compiler_shape(args:&[String]) -> bool {
    args@.len()==12 &&
        args@[0]@=="--crate-type=lib"@ && args@[1]@=="--no-cheating"@ &&
        args@[2]@=="--no-external-by-default"@ && args@[3]@=="--num-threads"@ &&
        args@[4]@=="2"@ && args@[5]@=="--output-json"@ && args@[6]@=="--compile"@ &&
        args@[8]@.len()>0 && args@[9]@=="-o"@ && args@[11]@=="-Zchecksum-hash-algorithm=sha256"@
}

fn compiler_request(args:&[String]) -> (matched:bool)
    ensures matched==compiler_shape(args),
{
    args.len()==12 && args[0].as_str()=="--crate-type=lib" && args[1].as_str()=="--no-cheating" &&
        args[2].as_str()=="--no-external-by-default" && args[3].as_str()=="--num-threads" &&
        args[4].as_str()=="2" && args[5].as_str()=="--output-json" && args[6].as_str()=="--compile" &&
        !args[8].is_empty() && args[9].as_str()=="-o" && args[11].as_str()=="-Zchecksum-hash-algorithm=sha256"
}

fn compiler_pair(library:bool,nested:bool,emit:&str,expected:&str) -> (accept:bool)
    ensures accept==(library && !nested && emit@==expected@),
{ library && !nested && emit==expected }

spec fn emit_arg(output:Seq<char>) -> Seq<char> {
    "--emit=link="@ + output + ",dep-info="@ + output + ".d"@
}

fn compiler_emit(output:&str) -> (emit:String)
    ensures emit@==emit_arg(output@),
{
    let mut emit="--emit=link=".to_string();
    emit.push_str(output);
    emit.push_str(",dep-info=");
    emit.push_str(output);
    emit.push_str(".d");
    emit
}

/// Both paths refer to the same output. Leave every unrelated argument intact.
fn bind_outputs(args:&mut [String], directory:&str, leaf:Option<(String,bool,bool)>)
    ensures ({
        let original=old(args)@;
        let result=final(args)@;
        match leaf {
            Some((name,lib,nested))=>if compiler_shape(old(args)) && lib && !nested &&
                original[7]@==emit_arg(original[10]@) {
                let target=directory@ + "/"@ + name@;
                result.len()==12 && result[10]@==target && result[7]@==emit_arg(target) &&
                    forall|i:int| 0<=i<12 && i!=7 && i!=10 ==> result[i]==original[i]
            } else { result==original },
            None=>result==original,
        }
    }),
{
    if !compiler_request(args) {return;}
    let Some((name,lib,nested))=leaf else {return;};
    let expected=compiler_emit(args[10].as_str());
    if !compiler_pair(lib,nested,args[7].as_str(),expected.as_str()) {return;}
    let mut target=directory.to_string();
    target.push_str("/");
    target.push_str(name.as_str());
    args[7]=compiler_emit(target.as_str());
    args[10]=target;
}

pub(crate) fn transport_limit(bytes: usize) -> (valid: bool)
    ensures valid == (1 <= bytes <= 67108864),
{
    bytes > 0 && bytes <= 64 * 1024 * 1024
}

/// The child can always return a smaller inline result. The protocol's
/// logical bound and the host's capture budget both constrain stdout.
fn reply_pipe(host: usize, logical: usize) -> (bytes: usize)
    ensures bytes <= host, bytes <= logical, bytes == host || bytes == logical,
{
    if host < logical { host } else { logical }
}

pub(crate) fn executable_matches(expected: Option<&str>, actual: &str) -> (accepted: bool)
    ensures accepted == match expected { None => true, Some(digest) => digest@ == actual@ },
{
    match expected { None => true, Some(digest) => digest == actual }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::document::{digest, file_identity, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    ffi::OsString,
    fs,
    os::{
        fd::AsFd,
        unix::{
            net::UnixStream,
            process::{CommandExt, ExitStatusExt},
        },
    },
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CommandSpec {
    pub program: String,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub env: BTreeMap<String, String>,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a1dc3e86bbbb07f7537840522c09541f3dc345dc95918c907d15f99c40bc82a7 Bind native string and environment observations to environment_entry, command_bounds and transport_limit.
pub(crate) fn validate_command(s: &CommandSpec) -> Result<(), String> {
    if !command_bounds(
        s.program.is_empty(),
        s.program.contains('\0'),
        s.args.iter().any(|a| a.contains('\0')),
        s.env.iter().any(|(key, value)| {
            !environment_entry(
                key.is_empty(),
                key.contains(['=', '\0']),
                value.contains('\0'),
            )
        }),
        s.timeout_seconds,
        s.output_limit_bytes,
    ) {
        return Err("invalid command or resource bounds".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5c7836c85826a82107c25888cb954ec1bb3aab2c461e83f98813ac8692c44239 Use program_source for a direct path or first regular file in native PATH order.
pub(crate) fn resolve_program(
    root: &Path,
    name: &str,
    environment: Option<&str>,
) -> Result<PathBuf, String> {
    let root = std::path::absolute(root).map_err(|e| e.to_string())?;
    program_source(
        name.contains('/'),
        || {
            let path = root.join(name);
            path.is_file().then_some(path)
        },
        || {
            let path = environment
                .map(OsString::from)
                .or_else(|| std::env::var_os("PATH"))
                .ok_or("PATH missing")?;
            let mut paths = std::env::split_paths(&path).map(|dir| root.join(dir).join(name));
            Ok(crate::verified_lifecycle::first_reply(
                &mut crate::NativeAttempts(|()| program_candidate(paths.next(), |p| p.is_file())),
            ))
        },
    )?
    .ok_or_else(|| format!("executable not found: {name}"))
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize)]
pub struct ProcessResult {
    pub(crate) argv: Vec<String>,
    pub(crate) cwd: PathBuf,
    pub(crate) environment: BTreeMap<String, String>,
    pub(crate) environment_digest: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) ownership_fds: Option<String>,
    pub(crate) stdin_sha256: String,
    pub(crate) stdout_bytes: Vec<u8>,
    pub(crate) stderr_bytes: Vec<u8>,
    pub(crate) stdout_complete: bool,
    pub(crate) stderr_complete: bool,
    #[serde(skip)]
    pub(crate) stdout_bound_only: bool,
    pub(crate) stdout_sha256: String,
    pub(crate) stderr_sha256: String,
    pub(crate) failure: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) failure_record: Option<Value>,
    pub(crate) exit_code: i32,
    pub(crate) owned_work_joined: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) exit_signal: Option<i32>,
    pub(crate) stdout: String,
    pub(crate) stderr: String,
    pub(crate) executable: PathBuf,
    pub(crate) sha256: String,
    pub(crate) launcher_pid: u32,
    pub(crate) child_pid: u32,
    pub(crate) timeout_seconds: u64,
    pub(crate) output_limit_bytes: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) launch_original: Option<Value>,
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct Evidence<'a> {
    pub(crate) root: &'a Path,
    pub(crate) directory: &'a Path,
    pub(crate) publication: Option<&'a crate::retention::Publication>,
}
#[cfg(not(verus_keep_ghost))]
impl Evidence<'_> {
    // verus-boundary 8c81e17e07ba7fbbf32bb38dcc95baadb94213922c1d7b2120e9df1e4c775bb7 Apply reserve_original to the publication capability before exclusive native file creation.
    fn create(&self, name: &str, limit: u64) -> Result<fs::File, String> {
        let path = self.directory.join(name);
        let path = reserve_original(path, self.publication, limit, |publication, path, limit| {
            publication.reserve_file(&path, limit)
        })?;
        fs::File::create_new(path).map_err(|e| e.to_string())
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 25589a038eefa0358c30fbc252ba1bd6ec7a077f09a358e9fbfe6c9f7a9ad5fd Forward the supplied evidence, executable digest and independent output limit to execute without Git mode.
pub(crate) fn observed(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    expected: Option<&str>,
    stdout_limit: usize,
    evidence: Option<&Evidence<'_>>,
) -> Result<ProcessResult, String> {
    execute(root, s, input, expected, stdout_limit, evidence, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 494afc51a9035cc182b20553440e1b8e56403fd32164dfe56a3d120fc63d1237 Pass Git mode, optional pinned digest and raw input to execute without separate publication files.
pub(crate) fn git_process(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    binding: Option<&str>,
    stdout_limit: usize,
) -> Result<ProcessResult, String> {
    execute(root, s, input, binding, stdout_limit, None, true)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4556ca4ec1aff1a14043c2ec8969146d6690d0384cdbbaa0285b075bab996b45 Use isolated_environment, executable_matches and evidence_files before spawn. Apply launch_written on native record persistence and capture the joined process with child_io.
fn execute(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    expected: Option<&str>,
    stdout_limit: usize,
    evidence: Option<&Evidence<'_>>,
    git: bool,
) -> Result<ProcessResult, String> {
    validate_command(s)?;
    if !transport_limit(stdout_limit) {
        return Err("invalid output transport limit".into());
    }
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let executable = resolve_program(&root, &s.program, s.env.get("PATH").map(String::as_str))?;
    let hash = file_identity(&executable)?.0;
    if !executable_matches(expected, &hash) {
        return Err("prelaunch executable digest mismatch".into());
    }
    let mut command = Command::new(&executable);
    let isolated = isolated_environment(git, expected.is_some());
    if isolated {
        command.env_clear();
    }
    command
        .current_dir(&root)
        .args(&s.args)
        .envs(&s.env)
        .process_group(0)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut environment = if isolated {
        BTreeMap::new()
    } else {
        std::env::vars_os()
            .map(|(key, v)| {
                Ok((
                    key.into_string().map_err(|_| "non-UTF8 environment key")?,
                    v.into_string().map_err(|_| "non-UTF8 environment value")?,
                ))
            })
            .collect::<Result<_, String>>()?
    };
    environment.extend(s.env.clone());
    environment.remove("CHRONO_PROCESS_FDS");
    let environment_digest = digest(&environment)?;
    let stdin_sha256 = sha256(input);
    let (lineage, carrier) = UnixStream::pair().map_err(|e| e.to_string())?;
    let ownership_fds = crate::process_fds::forward_command(&mut command, &[carrier.as_fd()])?;
    let argv = std::iter::once(
        executable
            .to_str()
            .ok_or("non-UTF8 executable path")?
            .to_owned(),
    )
    .chain(s.args.clone())
    .collect::<Vec<_>>();
    let launcher_pid = std::process::id();
    let launch_record = |id: u32| {
        json!({"schema":"chrono-process-launch/v2","launcher_pid":launcher_pid,"child_pid":id,
        "argv":argv,"cwd":root,"executable":executable,"sha256":hash,"environment_digest":environment_digest,
        "ownership_fds":ownership_fds,"stdin_sha256":stdin_sha256,"timeout_seconds":s.timeout_seconds,
        "output_limit_bytes":s.output_limit_bytes})
    };
    let mut streams = [None, None];
    let mut launch = None;
    if let Some(original) = evidence {
        let (stdout, stderr, record) = evidence_files(
            stdout_limit as u64,
            s.output_limit_bytes as u64,
            |name, limit| original.create(name, limit),
            || {
                original.create(
                    "launch.json",
                    serde_json::to_vec(&launch_record(u32::MAX))
                        .map_err(|e| e.to_string())?
                        .len() as u64,
                )
            },
        )?;
        streams = [Some(stdout), Some(stderr)];
        launch = Some(record);
    }
    let mut child = command
        .spawn()
        .map_err(|e| format!("{}: {e}", executable.display()))?;
    let child_pid = child.id();
    drop(command);
    drop(carrier);
    if let Some(mut launch) = launch.take() {
        let stored = serde_json::to_writer(&mut launch, &launch_record(child_pid))
            .map_err(std::io::Error::other)
            .and_then(|()| launch.sync_all());
        child = launch_written(
            child,
            stored,
            |child| {
                unsafe { libc::kill(-(child_pid as i32), libc::SIGKILL) };
                child
            },
            |mut child| {
                let _ = child.wait();
            },
        )
        .map_err(|e| e.to_string())?;
    }
    let captured = crate::child_io::capture(
        child,
        lineage,
        input,
        std::time::Duration::from_secs(s.timeout_seconds),
        [stdout_limit, s.output_limit_bytes],
        streams,
    )
    .map_err(|e| e.to_string())?;
    let out = captured.stdout.bytes;
    let err = captured.stderr.bytes;
    let transfer = captured
        .failure
        .map(|cause| format!("{cause}; child {child_pid}, argv {}", json!(&argv)));
    let changed = git_recheck(git, &hash, || {
        file_identity(&executable).map(|(after, _)| after)
    });
    let stdout_bound_only = only_stdout_bound(
        captured.stdout_bound,
        captured.joined,
        captured.stderr.complete,
        captured.status.success(),
        captured.cancellation_sent,
        captured.status.signal() == Some(libc::SIGKILL),
        changed.is_none(),
    );
    let failure = process_failure(transfer, changed);
    let failure_record=failure.as_ref().map(|message| json!({"schema":"chrono-error/v1","error":{"type":"chrono_worktree::process","code":"E_PROCESS_BOUND","message":message,"context":{"child_pid":child_pid},"source":null}}));
    let launch_original = if let Some(original) = evidence {
        let path = original.directory.join("launch.json");
        let (digest, _) = file_identity(&path)?;
        let relative = path
            .strip_prefix(original.root)
            .map_err(|e| e.to_string())?;
        Some(json!({"path":relative,"sha256":digest}))
    } else {
        None
    };
    Ok(ProcessResult {
        argv,
        cwd: root,
        environment,
        environment_digest,
        ownership_fds,
        stdin_sha256,
        stdout_complete: captured.stdout.complete,
        stderr_complete: captured.stderr.complete,
        stdout_bound_only,
        stdout_sha256: sha256(&out),
        stderr_sha256: sha256(&err),
        stdout: String::from_utf8_lossy(&out).into(),
        stderr: String::from_utf8_lossy(&err).into(),
        stdout_bytes: out,
        stderr_bytes: err,
        exit_code: captured.status.code().unwrap_or(-1),
        exit_signal: captured.status.signal(),
        owned_work_joined: captured.joined,
        failure,
        failure_record,
        executable,
        sha256: hash,
        launcher_pid,
        child_pid,
        timeout_seconds: s.timeout_seconds,
        output_limit_bytes: s.output_limit_bytes,
        launch_original,
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f21b1000eb07e9bdf5494157341a96f356249dc5747f65cfa9f6beadf06d1a4e Apply process_outcome to the captured failure before returning the recorded result.
pub(crate) fn run_process(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
) -> Result<ProcessResult, String> {
    let process = observed(root, s, input, None, s.output_limit_bytes, None)?;
    process_outcome(process.failure.as_deref())?;
    Ok(process)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ee6535b76fa7370d5aa144eea33686e0f088ebd4c95a4bf40eb182606dfc8a8f Forward the pinned digest and command limit to observed.
pub(crate) fn run_process_observed(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    digest: &str,
) -> Result<ProcessResult, String> {
    observed(root, s, input, Some(digest), s.output_limit_bytes, None)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7730151cdcd91a4543d566c4e70d9d5517889f06cdadd8a775cc8ef9f171f117 Forward the pinned digest and caller data bound to observed.
pub fn run_process_observed_data(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    digest: &str,
    limit: usize,
) -> Result<ProcessResult, String> {
    observed(root, s, input, Some(digest), limit, None)
}

/// Keep the observed process bytes intact. The caller checks completion before
/// resolving the response, and keeps its original publication lease throughout.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d786a8bf7e60760957c3b16691a546f07b4f2a0e63fa98a5671d5878131242ad Bind the first command argument, serialized input and reply_pipe to one private exchange and pass its exact bytes to run_process_observed_data.
pub(crate) fn run_bulk(
    root: &Path,
    mut command: CommandSpec,
    input: &[u8],
    digest: &str,
    logical: usize,
) -> Result<(ProcessResult, chrono_bulk::Exchange), String> {
    let operation = command.args.first().ok_or("missing bulk operation")?;
    let limit = reply_pipe(command.output_limit_bytes, logical);
    let exchange = chrono_bulk::Exchange::new(
        operation,
        input,
        command.output_limit_bytes as u64,
        limit as u64,
        chrono_bulk::MAX_BYTES,
        logical as u64,
    )?;
    exchange.configure(&mut command.env);
    let process = run_process_observed_data(root, &command, exchange.input(input), digest, limit)?;
    Ok((process, exchange))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
pub(crate) struct Tool {
    pub(crate) program: String,
    pub(crate) path: PathBuf,
    pub(crate) basename: String,
    pub(crate) sha256: String,
    pub(crate) version: ProcessResult,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary cc212729c1e80d96235d0f1a48d1419dcca888441ae718d077cf9c5d542e6453 Apply declared_program before binding the native version process and executable identity.
pub(crate) fn tool(
    root: &Path,
    program: &str,
    version: &[String],
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
) -> Result<Tool, String> {
    let version = declared_program(program.contains('/'), env.contains_key("PATH"), || {
        let s = CommandSpec {
            program: program.into(),
            args: version.to_vec(),
            env: env.clone(),
            timeout_seconds: timeout,
            output_limit_bytes: limit,
        };
        git_process(root, &s, &[], None, limit)
    })?;
    let path = version.executable.clone();
    Ok(Tool {
        program: program.into(),
        basename: path
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or("tool basename")?
            .into(),
        path,
        sha256: version.sha256.clone(),
        version,
    })
}

#[cfg(not(verus_keep_ghost))]
impl ProcessResult {
    /// Both original streams have already been observed. Encode their checked
    /// bytes once using the public retained-process representation.
    // verus-boundary 7870e5695584ea03aca2f8544e4a5eef5ac9c30813a4bb7bacf9703ff3b1c498 Use the ordinary report profile for standalone process receipts.
    pub fn compact(&self) -> Result<Value, String> {
        self.compact_for_report(false)
    }
    // verus-boundary 1f868f61b95d9f837bcc91790a4b93e634fb782fa2897b20714957e2ec4efd08 Bind compress_pair, checked_stream and pack_stream to native hashes and zlib, then serialize both stream_fields.
    pub(crate) fn compact_for_report(&self, reconstruction: bool) -> Result<Value, String> {
        let (stdout, stderr) = compress_pair(
            (&self.stdout_bytes, &self.stdout, &self.stdout_sha256),
            (&self.stderr_bytes, &self.stderr, &self.stderr_sha256),
            |(bytes, text, hash)| {
                checked_stream(
                    bytes.len(),
                    || String::from_utf8_lossy(bytes) == text.as_str(),
                    || sha256(bytes) == hash.as_str(),
                    || {
                        pack_stream(reconstruction, bytes.len(), |level| {
                            miniz_oxide::deflate::compress_to_vec_zlib(bytes, level)
                        })
                    },
                )
            },
        )?;
        let (encoding, out, err) =
            stream_fields(&self.stdout_bytes, &self.stderr_bytes, &stdout, &stderr);
        let mut value = serde_json::to_value(self).map_err(|e| e.to_string())?;
        let record = value.as_object_mut().unwrap();
        let mut write = |(name, label, data, length): StreamField<'_>| {
            record.remove(name);
            record.remove(&format!("{name}_bytes"));
            if let Some(size) = length {
                record.insert(format!("{name}_length"), json!(size));
            }
            record.insert(label.into(), Value::String(hex::encode(data)));
        };
        write(out);
        write(err);
        record.insert("encoding".into(), json!(encoding));
        Ok(value)
    }
    // verus-boundary a4d5d98daa9e07d91f1790a9b417196ff581fe2449b6e85cf05c9f8f97c037cf Deliver equality of decoded launch JSON and the native joined process record to launch_matches.
    pub(crate) fn validate_launch(&self, path: &Path) -> Result<(), String> {
        let value = crate::document::json(&fs::read(path).map_err(|e| e.to_string())?)?;
        let expected = json!({"schema":"chrono-process-launch/v2","launcher_pid":self.launcher_pid,"child_pid":self.child_pid,"argv":self.argv,"cwd":self.cwd,"executable":self.executable,"sha256":self.sha256,
            "environment_digest":self.environment_digest,"ownership_fds":self.ownership_fds,"stdin_sha256":self.stdin_sha256,"timeout_seconds":self.timeout_seconds,"output_limit_bytes":self.output_limit_bytes});
        launch_matches(expected == value)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 962cf2bed61578456ebc676ab465a936b24647931bb9d2b9b5a7ded72ca7c2e8 Supply the operation-state prefix, library suffix and path separator observations to bind_outputs.
pub(crate) fn bind_compiler_directory(args: &mut [String], directory: &str) {
    let leaf = args
        .get(10)
        .and_then(|original| original.strip_prefix("{operation_state}/"))
        .map(|name| (name.to_owned(), name.ends_with(".rlib"), name.contains('/')));
    bind_outputs(args, directory, leaf);
}
