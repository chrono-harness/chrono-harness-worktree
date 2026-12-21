#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {

pub(crate) fn diagnostic_exit<E,F: FnOnce() -> E>(code: u8, observed: Option<i32>, error: F)
    -> (out: Result<u8,E>)
    requires error.requires(()),
    ensures if observed == Some(code as i32) { out == Ok::<u8,E>(code) }
        else if observed == Some(2i32) { out == Ok::<u8,E>(2u8) }
        else { out.is_err() && error.ensures((),out->Err_0) },
{
    match observed {
        Some(actual) if actual == code as i32 => Ok(code),
        Some(2) => Ok(2),
        _ => Err(error()),
    }
}

fn logging_enabled<E>(metadata: Result<(),E>, missing: bool) -> (out: Result<bool,E>)
    ensures out == match metadata {
        Ok(()) => Ok(true), Err(e) => if missing { Ok(false) } else { Err(e) },
    },
{
    match metadata { Ok(()) => Ok(true), Err(_) if missing => Ok(false), Err(e) => Err(e) }
}

fn next_event<E,W: FnOnce() -> Result<(),E>>(previous: Result<(),E>, write: W)
    -> (out: Result<(),E>)
    requires previous.is_ok() ==> write.requires(()),
    ensures if previous.is_ok() { write.ensures((),out) } else { out == previous },
{
    if previous.is_err() { return previous; }
    write()
}

pub(crate) fn session_result<E>(events: Result<(),E>, command: Result<u8,E>) -> (out: Result<u8,E>)
    ensures out == match events { Ok(()) => command, Err(e) => Err(e) },
{ events?; command }

pub(crate) fn write_progress<E>(remaining: usize, result: Result<usize,E>, interrupted: bool, stalled: E)
    -> (out: Result<usize,E>)
    ensures out == match result {
        Err(e) => if interrupted { Ok(0usize) } else { Err(e) },
        Ok(n) => if n == 0 || n > remaining { Err(stalled) } else { Ok(n) },
    },
{
    match result {
        Err(_) if interrupted => Ok(0),
        Err(e) => Err(e),
        Ok(n) if n == 0 || n > remaining => Err(stalled),
        Ok(n) => Ok(n),
    }
}

fn host_argument<F: Fn(usize) -> bool>(len: usize, key: F) -> (pos: Option<usize>)
    requires forall|i:usize| 1 <= i && i+1 < len ==> key.requires((i,)),
    ensures match pos {
        None => forall|i:usize| 1 <= i && i+1 < len ==> key.ensures((i,),false),
        Some(j) => 2 <= j < len && key.ensures((((j-1) as usize),),true)
            && forall|i:usize| 1 <= i && i+1 < j ==> key.ensures((i,),false),
    },
{
    if len < 3 { return None; }
    let mut i = 1usize;
    while i < len - 1
        invariant len >= 3, 1 <= i < len,
            forall|j:usize| 1 <= j && j+1 < len ==> key.requires((j,)),
            forall|j:usize| 1 <= j < i ==> key.ensures((j,),false),
        decreases len - i,
    {
        if key(i) { return Some(i+1); }
        i += 1;
    }
    None
}

#[verifier::prophetic]
spec fn readable<'a,F: Fn(usize) -> Option<&'a str>>(text:F, i:usize) -> bool {
    exists|s:&'a str| #[trigger] text.ensures((i,),Some(s))
}

#[verifier::prophetic]
spec fn decoded_at<'a,F: Fn(usize) -> Option<&'a str>>(text:F, i:usize, args:Seq<String>) -> bool {
    exists|s:&'a str| #[trigger] text.ensures((i,),Some(s)) && (i > 0 ==> args[i-1]@ == s@)
}

fn decode_cli<'a,F: Fn(usize) -> Option<&'a str>>(len: usize, text: F)
    -> (out: Result<Vec<String>,usize>)
    requires forall|i:usize| i < len ==> text.requires((i,)),
    ensures match out {
        Err(i) => i < len && text.ensures((i,),None) &&
            forall|j:usize| j < i ==> #[trigger] readable(text,j),
        Ok(args) => args.len() == (if len == 0 {0int} else {len - 1}) &&
            forall|j:usize| j < len ==> #[trigger] decoded_at(text,j,args@),
    },
{
    let mut i = 0usize;
    let mut args: Vec<String> = Vec::new();
    while i < len
        invariant i <= len, args.len() == (if i == 0 {0int} else {i - 1}),
            forall|j:usize| j < len ==> text.requires((j,)),
            forall|j:usize| j < i ==> #[trigger] readable(text,j),
            forall|j:usize| j < i ==> #[trigger] decoded_at(text,j,args@),
        decreases len - i,
    {
        let Some(value) = text(i) else { return Err(i); };
        assert(text.ensures((i,),Some(value)));
        assert(readable(text,i));
        let ghost prior = args@;
        if i != 0 { args.push(value.to_owned()); }
        assert forall|j:usize| j <= i implies #[trigger] decoded_at(text,j,args@) by {
            if j < i {
                assert(decoded_at(text,j,prior));
                let v = choose|s:&'a str| #[trigger] text.ensures((j,),Some(s)) && (j > 0 ==> prior[j-1]@ == s@);
                assert(j > 0 ==> args@[j-1]@ == v@);
            }
        }
        i += 1;
    }
    Ok(args)
}

fn use_diagnostics(operation: &str) -> (open: bool)
    ensures open == (operation@ != "require-common-dir"@),
{ operation != "require-common-dir" }

fn cli_exit<E,F: FnOnce(E)>(result: Result<u8,E>, report: F) -> (code: u8)
    requires forall|e:E| report.requires((e,)),
    ensures match result { Ok(c) => code == c, Err(e) => code == 2 && report.ensures((e,),()) },
{
    match result { Ok(c) => c, Err(e) => { report(e); 2 } }
}

pub(crate) fn published_exit<E>(code: u8, stdout: Result<(), E>, stderr: Result<(), E>)
    -> (result: Result<u8, E>)
    ensures result == match stdout {
        Err(error) => Err(error),
        Ok(()) => match stderr { Err(error) => Err(error), Ok(()) => Ok(code) },
    },
{
    stdout?;
    stderr?;
    Ok(code)
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_worktree::CliOutput;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::OsString,
    io::{self, BufRead, BufReader, Write},
    os::fd::AsFd,
    path::{Path, PathBuf},
    process::{Child, ChildStdin, Command, ExitCode, Stdio},
    sync::{Arc, Mutex},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3304346a99ddbaecec0de4f5747f13fd1c5425c01100f6e8086be48f0ed3adca Encode one native JSON value, append its newline and flush the diagnostic pipe, propagating each writer failure.
fn line(writer: &mut impl Write, value: &Value) -> io::Result<()> {
    serde_json::to_writer(&mut *writer, value)?;
    writer.write_all(b"\n")?;
    writer.flush()
}
#[cfg(not(verus_keep_ghost))]
struct Diagnostics {
    child: Child,
    writer: Option<ChildStdin>,
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Diagnostics {
    // verus-boundary 40e04099881ea36972d2157c015e42f8235cb814d17d3498a4c9bf2523ea84d1 Release the native child stdin handle before waiting for the diagnostic child on every drop path.
    fn drop(&mut self) {
        self.writer.take();
        let _ = self.child.wait();
    }
}
#[cfg(not(verus_keep_ghost))]
impl Diagnostics {
    // verus-boundary 8dc17c5bf2251e2a0293181ec09d60792854d8efc95db9782121c0212527daa5 Use logging_enabled on native metadata, spawn the configured diagnostics child and check its exact JSON readiness reply.
    fn open(root: &Path, operation: &str) -> io::Result<Option<Self>> {
        let metadata = std::fs::symlink_metadata(root.join(".chrono-harness/logging.json"));
        let missing = matches!(&metadata,Err(e) if e.kind()==io::ErrorKind::NotFound);
        if !logging_enabled(metadata.map(|_| ()), missing)? {
            return Ok(None);
        }
        let mut child = Command::new(chrono_worktree::installed_tool("chrono-diagnostics"))
            .args(["cli-events-v1"])
            .arg(root)
            .args(["chrono-worktree", operation])
            .arg(std::process::id().to_string())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let input = child.stdin.take();
        let output = child.stdout.take().unwrap();
        let session = Self {
            child,
            writer: input,
        };
        let mut reply = String::new();
        BufReader::new(output).read_line(&mut reply)?;
        if serde_json::from_str::<Value>(&reply)? != json!({"ready":true}) {
            return Err(io::Error::other("unexpected cli-events-v1 ready reply"));
        }
        Ok(Some(session))
    }
    // verus-boundary 9ffa389ec2a546101b487c537bea331151090cd5f20404b9459f914e59fea8cc Forward native tracing events through next_event and apply session_result after joining the shared writer.
    fn execute(&mut self, args: &[String]) -> io::Result<u8> {
        let state = Arc::new(Mutex::new((
            self.writer.take().unwrap(),
            Ok::<(), io::Error>(()),
        )));
        let sink = Arc::clone(&state);
        let sender = tracing_tunnel::TracingEventSender::new(move |event| {
            let mut state = sink.lock().unwrap();
            let (writer, result) = &mut *state;
            let previous = std::mem::replace(result, Ok(()));
            *result = next_event(previous, || line(writer, &json!({"event":event})));
        });
        let code = tracing::subscriber::with_default(sender, || execute(args));
        let (writer, written) = Arc::try_unwrap(state)
            .map_err(|_| io::Error::other("live worktree diagnostic writer"))?
            .into_inner()
            .unwrap();
        self.writer = Some(writer);
        session_result(written, code)
    }
    // verus-boundary 63c19ad946583e49ceaec4e024abac024f166577007cf87612031d991f18c82f Send the native exit message, close stdin and wait before reconciling the observed child status with diagnostic_exit.
    fn finish(mut self, code: u8) -> io::Result<u8> {
        line(self.writer.as_mut().unwrap(), &json!({"exit_code":code}))?;
        self.writer.take();
        let status = self.child.wait()?;
        diagnostic_exit(code, status.code(), || {
            io::Error::other(format!(
                "cli-events-v1 returned {status} after worktree exit {code}"
            ))
        })
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fa7acb84191cf5f93abb8f46ec206aaf97385ad18b8296806170774bd9ae87cb Use write_progress on each native descriptor write, advancing only by accepted bytes and retrying interrupted writes.
fn write_bytes(destination: impl AsFd, mut bytes: &[u8]) -> io::Result<()> {
    while !bytes.is_empty() {
        let result = rustix::io::write(&destination, bytes);
        let interrupted = matches!(result, Err(rustix::io::Errno::INTR));
        let n = write_progress(
            bytes.len(),
            result.map_err(io::Error::from),
            interrupted,
            io::ErrorKind::WriteZero.into(),
        )?;
        bytes = &bytes[n..];
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b8f05f500cc02b0e6d2339d09e97c0b9990852e3741de5a664bf6d008ee23ea Emit the diagnostic event for nonempty stderr and provide both native stream outcomes to published_exit in order.
fn execute(args: &[String]) -> io::Result<u8> {
    let CliOutput {
        exit_code,
        stdout,
        stderr,
    } = chrono_worktree::run(args);
    if !stderr.is_empty() {
        tracing::error!(event_id="cli.diagnostic",message=%stderr);
    }
    let first = write_bytes(io::stdout().lock(), stdout.as_bytes());
    let second = write_bytes(io::stderr().lock(), stderr.as_bytes());
    published_exit(exit_code, first, second)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b0914b5ec71607a0e80498f430c66366e4008dab94c8737a4c6488b7e320829 Use host_argument, use_diagnostics and decode_cli with native OS arguments before routing the first malformed argument or executing the command.
fn run(args: Vec<OsString>) -> io::Result<u8> {
    let root = host_argument(args.len(), |i| args[i] == "--host-root")
        .map(|i| Ok(PathBuf::from(&args[i])))
        .unwrap_or_else(std::env::current_dir)?;
    let operation = args.get(1).and_then(|arg| arg.to_str()).unwrap_or("");
    // Identity checks run before a caller can trust a checkout or start its logger.
    let mut session = if !use_diagnostics(operation) {
        None
    } else {
        Diagnostics::open(&root, operation)?
    };
    let decoded = match decode_cli(args.len(), |i| args[i].to_str()) {
        Ok(decoded) => decoded,
        Err(index) => {
            let raw = args[index].as_encoded_bytes();
            if let Some(mut sink) = session {
                line(
                    sink.writer.as_mut().unwrap(),
                    &json!({"invalid_argument":{"argv_index":index,"bytes":raw}}),
                )?;
                return sink.finish(2);
            }
            let error = json!({"schema":"chrono-error/v1","error":{"type":"chrono_worktree::cli","code":"E_USAGE","message":"arguments must be valid UTF-8.","context":{"argv_index":index,"argument_index":index.checked_sub(1),"argument_bytes":raw},"source":null}});
            write_bytes(io::stderr(), format!("{error}\n").as_bytes())?;
            return Ok(2);
        }
    };
    let Some(mut sink) = session.take() else {
        return execute(&decoded);
    };
    let code = sink.execute(&decoded)?;
    sink.finish(code)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0202cc7c3d0d3e59d922e52a6d8821bdde1128ac374dcec159112566f639e90a Apply cli_exit to native execution and report IO failures to the process stderr.
fn main() -> ExitCode {
    let code = cli_exit(run(std::env::args_os().collect()), |error| {
        let _ = write_bytes(
            io::stderr(),
            format!("chrono-worktree: {error}\n").as_bytes(),
        );
    });
    ExitCode::from(code)
}
