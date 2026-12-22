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
        stored>limit ==> out.0==0,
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

pub fn exit_observation<E,F:FnOnce()->(bool,E)>(status:i32, error:F)
    -> (reply:Option<Result<(),E>>)
    requires status!=0 ==> error.requires(()),
    ensures if status==0 { reply==Some(Ok(())) } else {
        exists|intr:bool,e:E| #[trigger] error.ensures((),(intr,e)) &&
            reply==if intr { None } else { Some(Err(e)) }
    },
{
    if status==0 { return Some(Ok(())); }
    let (intr,e)=error();
    if intr { None } else { Some(Err(e)) }
}

fn cancel_owned<T,F>(child:Option<T>,kill:F)
    where F:FnOnce(T),
    requires child.is_some() ==> kill.requires((child->Some_0,)),
    ensures child.is_some() ==> kill.ensures((child->Some_0,),()),
{ if let Some(c)=child {kill(c);} }

/// A successful reap has already taken the handle. A remaining handle
/// still owns both group cancellation and the final wait.
pub fn release_on_drop<T,C:FnOnce(&T),W:FnOnce(T)>(held:Option<T>, cancel:C, wait:W)
    requires forall|t:T| cancel.requires((&t,)) && wait.requires((t,)),
    ensures held.is_some() ==> cancel.ensures((&held->Some_0,),()) &&
        wait.ensures((held->Some_0,),()),
{
    if let Some(child)=held {
        cancel(&child);
        wait(child);
    }
}

pub(crate) struct Stream {
    pub(crate) bytes: Vec<u8>,
    pub(crate) complete: bool,
    limit: usize,
    exceeded: bool,
}

impl Stream {
    fn new(limit:usize) -> (s:Self)
        ensures s.bytes@.len()==0, !s.complete, s.limit==limit, !s.exceeded,
    {
        Self {bytes:Vec::new(), complete:false, limit, exceeded:false}
    }

    fn store<E,W:FnOnce(&[u8])->Result<(),E>>(&mut self, data:&[u8], write:W)
        -> (out:Result<(),E>)
        requires forall|b:&[u8]| write.requires((b,)),
        ensures ({
            let before=old(self).bytes@;
            let room=if before.len()<=old(self).limit {old(self).limit-before.len()} else {0int};
            let n=if data.len()<=room {data.len() as int} else {room};
            (exists|b:&[u8]| #[trigger] write.ensures((b,),out) && b@==data@.take(n)) &&
            if out.is_err() { *final(self)==*old(self) } else {
                final(self).bytes@==before+data@.take(n) &&
                final(self).limit==old(self).limit && final(self).complete==old(self).complete &&
                final(self).exceeded==(old(self).exceeded || before.len()+data.len()>old(self).limit)
            }
        }),
    {
        let (count,exceeded)=stream_chunk(self.limit,self.bytes.len(),data.len(),self.exceeded);
        let ghost room=if self.bytes.len()<=self.limit {self.limit-self.bytes.len()} else {0int};
        assert(count==if data.len()<=room {data.len() as int} else {room});
        let chunk=data.split_at(count).0;
        assert(chunk@ =~= data@.take(count as int));
        let result=write(chunk);
        assert(write.ensures((chunk,),result));
        result?;
        self.bytes.extend_from_slice(chunk);
        self.exceeded=exceeded;
        Ok(())
    }
}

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

/// A zero poll result may be a clamped timeout. Recheck the absolute
/// deadline on the next attempt instead of reporting a premature expiry.
pub fn poll_observation<E,F:FnOnce(i32)->(i32,bool,E)>(nanos:u128, poll:F)
    -> (out:Option<Result<bool,E>>)
    requires forall|ms:i32| ms>0 ==> poll.requires((ms,)),
    ensures if nanos==0 { out==Some(Ok(false)) } else {
        exists|ms:i32,count:i32,intr:bool,e:E|
            #[trigger] poll.ensures((ms,),(count,intr,e)) &&
            ms==if nanos>2147483647000000 { i32::MAX as int } else { (nanos as int-1)/1000000+1 } &&
            out==if count>0 { Some(Ok(true)) } else if count==0 || intr { None } else { Some(Err(e)) }
    },
{
    let ms=poll_millis(nanos);
    if ms==0 {return Some(Ok(false));}
    let (count,intr,e)=poll(ms);
    match poll_reply(count,intr) {
        PollReply::Ready=>Some(Ok(true)),
        PollReply::Again=>None,
        PollReply::Failed=>Some(Err(e)),
    }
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
// verus-boundary 5d8312b2f9a4ce61e22cffda0ebf890da835a399f1de8af0950b35a296a4786f Bind waitid WNOWAIT and native errno to exit_observation and first_reply.
fn observe_exit(pid: u32) -> io::Result<()> {
    crate::verified_lifecycle::first_reply(&mut crate::NativeAttempts(|()| {
        let mut info = std::mem::MaybeUninit::<libc::siginfo_t>::zeroed();
        let status = unsafe {
            libc::waitid(
                libc::P_PID,
                pid as libc::id_t,
                info.as_mut_ptr(),
                libc::WEXITED | libc::WNOWAIT,
            )
        };
        exit_observation(status, || {
            let error = io::Error::last_os_error();
            (error.kind() == io::ErrorKind::Interrupted, error)
        })
    }))
}
#[cfg(not(verus_keep_ghost))]
struct OwnedChild(Option<Child>);
#[cfg(not(verus_keep_ghost))]
impl OwnedChild {
    // verus-boundary 42727c1437b8612a86450305e8ab4a48ddab2ed60e108238c03f1095dca93ec2 Signal the native group of the child selected by cancel_owned or release_on_drop.
    fn cancel(child: &Child) {
        unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) };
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
    // verus-boundary 3bf60bdae124d011ae347e42e81965a8544e26f51864c46f17fba961d72f6112 Give release_on_drop the remaining child handle for native group cancellation and best-effort wait.
    fn drop(&mut self) {
        release_on_drop(self.0.take(), Self::cancel, |mut child| {
            let _ = child.wait();
        });
    }
}
#[cfg(not(verus_keep_ghost))]
impl Stream {
    // verus-boundary c1a1e907b18c1b5ecab7837bbc3ed854562ff8515962e12f3a107b126d696bd3 Feed native reads and optional original writes to store and classify read errors with retry_read.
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
                self.store(&buffer[..n], |chunk| match original {
                    Some(file) => file.write_all(chunk),
                    None => Ok(()),
                })?;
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
pub struct Captured {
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
// verus-boundary 5d6599ca1d9fa77a5d79816748e7309db5b543f81e42464854ce68cc9c5e4135 Sample the monotonic deadline and bind one poll and errno to poll_observation under first_reply.
fn wait(descriptors: &mut [libc::pollfd], deadline: Instant) -> io::Result<bool> {
    crate::verified_lifecycle::first_reply(&mut crate::NativeAttempts(|()| {
        let remaining = deadline.saturating_duration_since(Instant::now());
        poll_observation(remaining.as_nanos(), |timeout| {
            let result =
                unsafe { libc::poll(descriptors.as_mut_ptr(), descriptors.len() as _, timeout) };
            let error = (result < 0).then(io::Error::last_os_error);
            let interrupted = error
                .as_ref()
                .is_some_and(|e| e.kind() == io::ErrorKind::Interrupted);
            (result, interrupted, error)
        })
    }))
    .map_err(|error| error.expect("negative poll result"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 94a08818b2ad9ddeb5207d4461b6383519ad8ff4431bb41cce44eb74f278d25d Apply open_streams, start_cancellation, after_wait, write_failure, ready_stream and first_bound to kernel events. Use finish_capture after joining the observer and reaping the child.
pub fn capture(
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
                cancel_owned(child.0.as_ref(), OwnedChild::cancel);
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
        cancel_owned(child.0.as_ref(), OwnedChild::cancel);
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
