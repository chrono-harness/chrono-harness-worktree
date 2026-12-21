//! Wait on original stdio, child exit and the inherited open-description sentinel.
//! waitid(WNOWAIT) pins the child PID until group cancellation and final reap finish.
use vstd::prelude::*;

verus! {

fn release_reaped<T,E,F>(result:Result<T,E>,release:F) -> (out:Result<T,E>)
    where F:FnOnce(),
    requires result.is_ok() ==> release.requires(()),
    ensures out==result, result.is_ok() ==> release.ensures((),()),
{
    let status=result?;
    release();
    Ok(status)
}


fn configure_flags<F>(current:i32,set:F) -> (ok:bool)
    where F:FnOnce(i32)->i32,
    requires current>=0 ==> set.requires((current,)),
    ensures if current<0 {!ok} else {exists|r:i32| #[trigger] set.ensures((current,),r) && ok==(r>=0)},
{
    if current<0 {return false;}
    let r=set(current);
    assert(set.ensures((current,),r));
    r>=0
}

fn retry_read(interrupted:bool,blocked:bool) -> (retry:bool)
    ensures retry==(interrupted || blocked),
{ interrupted || blocked }

fn enabled_fd(fd:Option<i32>) -> (raw:i32)
    ensures raw==match fd {Some(n)=>n,None=>-1i32},
{ match fd {Some(n)=>n,None=>-1} }

/// Bound each write by the remaining space. Once truncated, later EOF cannot
/// restore completeness even when there were no more bytes to read.
pub(crate) fn stream_chunk(limit:usize,stored:usize,received:usize,truncated:bool)
    -> (out:(usize,bool))
    ensures out.0<=received,
        stored<=limit ==> stored+out.0<=limit,
        stored+received<=limit ==> out.0==received,
        stored<=limit && stored+received>limit ==> stored+out.0==limit,
        out.1==(truncated || stored+received>limit),
{
    let room=if limit>=stored {limit-stored} else {0};
    let count=if received<=room {received} else {room};
    (count,truncated || stored>limit || count<received)
}

fn open_streams(input:bool,output:bool,error:bool,lineage:bool,terminal:bool) -> (wait:bool)
    ensures wait==(input || output || error || lineage || terminal),
{ input || output || error || lineage || terminal }

fn start_cancellation(failed:bool,cancelled:bool) -> (cancel:bool)
    ensures cancel==(failed && !cancelled),
{ failed && !cancelled }

pub(crate) enum Deadline { Ready, Timeout, Stop }

pub(crate) fn after_wait(ready:bool,cancelled:bool) -> (next:Deadline)
    ensures (next is Ready)==ready,
        (next is Timeout)==(!ready && !cancelled),
        (next is Stop)==(!ready && cancelled),
{
    if ready {Deadline::Ready} else if cancelled {Deadline::Stop} else {Deadline::Timeout}
}

pub(crate) enum WriteAction { Again, Close, Fail }

pub(crate) fn write_failure(interrupted:bool,blocked:bool,broken:bool) -> (action:WriteAction)
    ensures (action is Again)==(interrupted || blocked),
        (action is Close)==(!interrupted && !blocked && broken),
        (action is Fail)==(!interrupted && !blocked && !broken),
{
    if retry_read(interrupted,blocked) {WriteAction::Again}
    else if broken {WriteAction::Close} else {WriteAction::Fail}
}

fn ready_stream<E,F>(ready:bool,receive:F) -> (close:Result<bool,E>)
    where F:FnOnce()->Result<bool,E>,
    requires ready ==> receive.requires(()),
    ensures if ready {receive.ensures((),close)} else {close==Ok::<bool,E>(false)},
{ if ready {receive()} else {Ok(false)} }

pub(crate) fn first_bound(failed:bool,output:bool,error:bool) -> (name:Option<&'static str>)
    ensures name==if failed {None} else if output {Some("stdout")} else if error {Some("stderr")} else {None},
{
    if failed {None} else if output {Some("stdout")} else if error {Some("stderr")} else {None}
}

/// The OS may fail to reap. Once reaped, prefer the transfer error to an
/// observer error, and do not turn an unclosed lineage into joined work.
pub(crate) fn finish_capture<T,E>(reaped:Result<T,E>,transfer:Result<(),E>,
    observed:Result<(),E>,lineage_open:bool) -> (out:Result<(T,bool),E>)
    ensures out==match reaped {
        Err(e)=>Err(e),
        Ok(status)=>match transfer {
            Err(e)=>Err(e),
            Ok(())=>match observed {Err(e)=>Err(e),Ok(())=>Ok((status,!lineage_open))},
        },
    },
{
    let status=reaped?;
    transfer?;
    observed?;
    Ok((status,!lineage_open))
}

fn exit_pending(status:i32,interrupted:bool) -> (again:bool)
    ensures again==(status!=0 && interrupted),
{ status!=0 && interrupted }

fn cancel_owned<T,F>(child:Option<T>,kill:F)
    where F:FnOnce(T),
    requires child.is_some() ==> kill.requires((child->Some_0,)),
    ensures child.is_some() ==> kill.ensures((child->Some_0,),()),
{ if let Some(c)=child {kill(c);} }

/// poll accepts whole signed milliseconds. Round up so a positive remainder always blocks.
pub(crate) fn poll_millis(nanos: u128) -> (timeout: i32)
    ensures
        timeout == (if nanos == 0 { 0 }
            else if nanos > 2147483647000000 { i32::MAX as int }
            else { (nanos as int - 1) / 1000000 + 1 }),
{
    if nanos == 0 { 0 }
    else if nanos > (i32::MAX as u128) * 1_000_000 { i32::MAX }
    else { ((nanos - 1) / 1_000_000 + 1) as i32 }
}

pub(crate) enum PollReply { Ready, Again, Failed }

pub(crate) fn poll_reply(count: i32, interrupted: bool) -> (reply: PollReply)
    ensures (reply is Ready) == (count > 0),
        (reply is Again) == (count == 0 || (count < 0 && interrupted)),
        (reply is Failed) == (count < 0 && !interrupted),
{
    if count > 0 { PollReply::Ready }
    else if count == 0 || interrupted { PollReply::Again }
    else { PollReply::Failed }
}
}

#[cfg(not(verus_keep_ghost))]
use std::{
    io::{self, Read, Write},
    os::{
        fd::{AsRawFd, RawFd},
        unix::net::UnixStream,
    },
    process::{Child, ExitStatus},
    thread,
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5c14f0f96ef5edc7dffb7d6b883edaade4e28da8bfb8bb64a78a423ae74406d9 Use configure_flags on fcntl GETFL and SETFL results and preserve errno on either failure.
fn nonblocking(fd: RawFd) -> io::Result<()> {
    let options = unsafe { libc::fcntl(fd, libc::F_GETFL) };
    if !configure_flags(options, |flags| unsafe {
        libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK)
    }) {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 36866e894ddf328fda3096686f697dda23f830eafabf26031de2c307322d9d72 Use exit_pending on waitid WNOWAIT and the native interrupted error. Kernel delivery determines when waiting ends.
fn observe_exit(pid: u32) -> io::Result<()> {
    loop {
        let mut info = std::mem::MaybeUninit::<libc::siginfo_t>::zeroed();
        let status = unsafe {
            libc::waitid(
                libc::P_PID,
                pid as libc::id_t,
                info.as_mut_ptr(),
                libc::WEXITED | libc::WNOWAIT,
            )
        };
        if status == 0 {
            return Ok(());
        }
        let error = io::Error::last_os_error();
        if !exit_pending(status, error.kind() == io::ErrorKind::Interrupted) {
            return Err(error);
        }
    }
}
#[cfg(not(verus_keep_ghost))]
struct OwnedChild(Option<Child>);
#[cfg(not(verus_keep_ghost))]
impl OwnedChild {
    // verus-boundary 16291de39aa0a48e0127d3326238e9dd4c9349a4d1745a50ea8cb724818ba70a Apply cancel_owned to the held child handle and signal its native process group.
    fn cancel(&self) {
        cancel_owned(self.0.as_ref(), |child| {
            unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) };
        });
    }
    // verus-boundary 464300970817aeea486f6f54974129d298a86fb145325ef56d2a3cd3feb9033f Use release_reaped to retain the native child handle when wait fails.
    fn reap(mut self) -> io::Result<ExitStatus> {
        release_reaped(self.0.as_mut().unwrap().wait(), || {
            self.0.take();
        })
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for OwnedChild {
    // verus-boundary 0e9fb629d705a12b7e28264880f01087edb6caed38ef46fcbe0e6cf991f5a5a7 Cancel the held group through cancel_owned and wait on any remaining native child during destruction.
    fn drop(&mut self) {
        self.cancel();
        if let Some(child) = &mut self.0 {
            let _ = child.wait();
        }
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct Stream {
    pub(crate) bytes: Vec<u8>,
    pub(crate) complete: bool,
    limit: usize,
    exceeded: bool,
}
#[cfg(not(verus_keep_ghost))]
impl Stream {
    // verus-boundary 40325cf4dacb6b23f10389bd1c4f2a7e7a7acc7607324cfe4fe1093345c5a63e Initialize an empty native buffer with its own transfer limit and no prior truncation or EOF.
    fn new(limit: usize) -> Self {
        Self {
            bytes: vec![],
            complete: false,
            limit,
            exceeded: false,
        }
    }
    // verus-boundary 137cdd2fa51c2399ba7c1fa432872541881f72768d45269f3bfd3e2879d76f02 Use stream_chunk on native byte counts and retry_read on read errors. Mirror only the allowed bytes to the reserved file.
    fn receive(
        &mut self,
        input: &mut impl Read,
        original: &mut Option<std::fs::File>,
    ) -> io::Result<bool> {
        let mut buffer = [0; 65536];
        match input.read(&mut buffer) {
            Ok(0) => {
                self.complete = !self.exceeded;
                Ok(true)
            }
            Ok(n) => {
                let (count, exceeded) =
                    stream_chunk(self.limit, self.bytes.len(), n, self.exceeded);
                if let Some(file) = original {
                    file.write_all(&buffer[..count])?;
                }
                self.bytes.extend_from_slice(&buffer[..count]);
                self.exceeded = exceeded;
                Ok(false)
            }
            Err(e)
                if retry_read(
                    e.kind() == io::ErrorKind::Interrupted,
                    e.kind() == io::ErrorKind::WouldBlock,
                ) =>
            {
                Ok(false)
            }
            Err(e) => Err(e),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Captured {
    pub(crate) status: ExitStatus,
    pub(crate) stdout: Stream,
    pub(crate) stderr: Stream,
    pub(crate) joined: bool,
    pub(crate) failure: Option<String>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 725a62bb63768382c774d116e9c5e278cffad6a1684d8972840e671a9c9669a9 Use enabled_fd on native raw descriptors and initialize an empty poll result.
fn descriptor(fd: Option<RawFd>, events: libc::c_short) -> libc::pollfd {
    libc::pollfd {
        fd: enabled_fd(fd),
        events,
        revents: 0,
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 519bb39e0d0982cd96cac4eefad5a2ac4131e4e9f99f31df202611967f78c184 Feed the monotonic deadline and poll observations to poll_millis and poll_reply before retrying or returning.
fn wait(descriptors: &mut [libc::pollfd], deadline: Instant) -> io::Result<bool> {
    loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let timeout = poll_millis(remaining.as_nanos());
        if timeout == 0 {
            return Ok(false);
        }
        let result =
            unsafe { libc::poll(descriptors.as_mut_ptr(), descriptors.len() as _, timeout) };
        let error = (result < 0).then(io::Error::last_os_error);
        let interrupted = error
            .as_ref()
            .is_some_and(|e| e.kind() == io::ErrorKind::Interrupted);
        match poll_reply(result, interrupted) {
            PollReply::Ready => return Ok(true),
            PollReply::Again => continue,
            PollReply::Failed => return Err(error.expect("negative poll result")),
        }
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 224090aee1f4d30b69a380ad083ac5cbd653dce2265e605583c4c2511efe385b Apply open_streams, start_cancellation, after_wait, write_failure, ready_stream and first_bound to kernel events. Use finish_capture after joining the observer and reaping the child.
pub(crate) fn capture(
    child: Child,
    lineage: UnixStream,
    mut input: &[u8],
    timeout: Duration,
    limits: [usize; 2],
    mut originals: [Option<std::fs::File>; 2],
) -> io::Result<Captured> {
    let mut child = OwnedChild(Some(child));
    let direct = child.0.as_mut().unwrap();
    let mut stdin = direct.stdin.take();
    let mut stdout = direct.stdout.take();
    let mut stderr = direct.stderr.take();
    if input.is_empty() {
        stdin.take();
    }
    let mut lineage = Some(lineage);
    let (reader, notify) = UnixStream::pair()?;
    let mut terminal = Some(reader);
    let mut deadline = Instant::now()
        .checked_add(timeout)
        .ok_or_else(|| io::Error::other("timeout cannot be represented"))?;
    let mut captured_out = Stream::new(limits[0]);
    let mut captured_err = Stream::new(limits[1]);
    let mut failure = None;
    for fd in [
        stdin.as_ref().map(AsRawFd::as_raw_fd),
        stdout.as_ref().map(AsRawFd::as_raw_fd),
        stderr.as_ref().map(AsRawFd::as_raw_fd),
        lineage.as_ref().map(AsRawFd::as_raw_fd),
    ]
    .into_iter()
    .flatten()
    {
        nonblocking(fd)?;
    }
    let pid = direct.id();
    let notified = thread::Builder::new()
        .name("worktree-child-exit".into())
        .spawn(move || {
            let result = observe_exit(pid);
            drop(notify);
            result
        })?;
    let mut cancelled = false;
    let result = (|| -> io::Result<()> {
        while open_streams(
            stdin.is_some(),
            stdout.is_some(),
            stderr.is_some(),
            lineage.is_some(),
            terminal.is_some(),
        ) {
            if start_cancellation(failure.is_some(), cancelled) {
                child.cancel();
                cancelled = true;
                // Reap the direct child even if a detached descendant retains an original.
                deadline = Instant::now() + Duration::from_secs(2);
                stdin.take();
            }
            let mut fds = [
                descriptor(stdin.as_ref().map(AsRawFd::as_raw_fd), libc::POLLOUT),
                descriptor(stdout.as_ref().map(AsRawFd::as_raw_fd), libc::POLLIN),
                descriptor(stderr.as_ref().map(AsRawFd::as_raw_fd), libc::POLLIN),
                descriptor(lineage.as_ref().map(AsRawFd::as_raw_fd), libc::POLLIN),
                descriptor(terminal.as_ref().map(AsRawFd::as_raw_fd), libc::POLLIN),
            ];
            match after_wait(wait(&mut fds, deadline)?, cancelled) {
                Deadline::Ready => (),
                Deadline::Stop => break,
                Deadline::Timeout => {
                    failure.get_or_insert_with(|| {
                        format!("worktree command exceeded its timeout ({timeout:?})")
                    });
                    continue;
                }
            }
            if fds[0].revents != 0 {
                let writer = stdin.as_mut().unwrap();
                match writer.write(input) {
                    Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
                    Ok(n) => input = &input[n..],
                    Err(e) => match write_failure(
                        e.kind() == io::ErrorKind::Interrupted,
                        e.kind() == io::ErrorKind::WouldBlock,
                        e.kind() == io::ErrorKind::BrokenPipe,
                    ) {
                        WriteAction::Again => (),
                        WriteAction::Close => {
                            stdin.take();
                        }
                        WriteAction::Fail => return Err(e),
                    },
                }
                if input.is_empty() {
                    stdin.take();
                }
            }
            if ready_stream(fds[1].revents != 0, || {
                captured_out.receive(stdout.as_mut().unwrap(), &mut originals[0])
            })? {
                stdout.take();
            }
            if ready_stream(fds[2].revents != 0, || {
                captured_err.receive(stderr.as_mut().unwrap(), &mut originals[1])
            })? {
                stderr.take();
            }
            if fds[3].revents != 0 {
                let mut buffer = [0; 256];
                match lineage.as_mut().unwrap().read(&mut buffer) {
                    Ok(0) => {
                        lineage.take();
                    }
                    Ok(_) => {
                        failure.get_or_insert_with(|| {
                            "unexpected bytes on ownership descriptor".into()
                        });
                    }
                    Err(e)
                        if matches!(
                            e.kind(),
                            io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                        ) => {}
                    Err(e) => return Err(e),
                }
            }
            if fds[4].revents != 0 {
                terminal.take();
            }
            if let Some(name) = first_bound(
                failure.is_some(),
                captured_out.exceeded,
                captured_err.exceeded,
            ) {
                let limit = if name == "stdout" {
                    captured_out.limit
                } else {
                    captured_err.limit
                };
                failure = Some(format!(
                    "worktree command exceeded its {name} bound ({limit} B)"
                ));
            }
        }
        for original in originals.into_iter().flatten() {
            original.sync_all()?;
        }
        Ok(())
    })();
    if result.is_err() {
        child.cancel();
    }
    let observed = notified
        .join()
        .map_err(|_| io::Error::other("child exit observation thread panicked"))?;
    let (status, joined) = finish_capture(child.reap(), result, observed, lineage.is_some())?;
    Ok(Captured {
        status,
        stdout: captured_out,
        stderr: captured_err,
        joined,
        failure,
    })
}
