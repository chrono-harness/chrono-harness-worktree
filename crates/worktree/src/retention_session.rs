//! Versioned final-original protocol over a Unix socket. JSON travels on stdout and kernel capabilities on the socket.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::MaintenanceEvent;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::MaintenanceEvent;
use vstd::prelude::*;

verus! {
pub(crate) const DESCRIPTOR_BATCH: usize = 32;

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(untagged))]
pub enum Frame<T> {
    Observation { observation: T },
    Complete(Result<T,String>),
}

fn maintenance_event<T>(frame:Result<Frame<T>,String>)
    -> (event:MaintenanceEvent<T>)
    ensures event == match frame {
        Ok(Frame::Observation { observation }) => MaintenanceEvent::Observation(observation),
        Ok(Frame::Complete(result)) => MaintenanceEvent::Complete(result),
        Err(error) => MaintenanceEvent::Complete(Err(error)),
    },
{
    match frame {
        Ok(Frame::Observation { observation }) => MaintenanceEvent::Observation(observation),
        Ok(Frame::Complete(result)) => MaintenanceEvent::Complete(result),
        Err(error) => MaintenanceEvent::Complete(Err(error)),
    }
}

fn finish_request<S,F>(encoded:Result<S,String>, write:F) -> (out:Result<(),String>)
    where F: FnOnce(S,u8) -> Result<(),String>,
    requires encoded.is_ok() ==> write.requires((encoded.unwrap(),10u8)),
    ensures match encoded {
        Err(e) => out == Err(e),
        Ok(s) => write.ensures((s,10u8),out),
    },
{
    write(encoded?,10u8)
}

pub(crate) fn read_descriptor_batch(count: usize) -> (read: Result<bool, &'static str>)
    ensures
        count == 0 ==> read == Ok::<bool, &str>(false),
        0 < count <= DESCRIPTOR_BATCH ==> read == Ok::<bool, &str>(true),
        count > DESCRIPTOR_BATCH ==> read == Err::<bool, &str>("invalid removal descriptor count"),
{
    if count > DESCRIPTOR_BATCH { Err("invalid removal descriptor count") }
    else { Ok(count > 0) }
}

pub(crate) fn check_descriptor_marker(bytes: usize, marker: u8, truncated: bool)
    -> (result: Result<(), &'static str>)
    ensures
        result.is_ok() == (bytes == 1 && marker == 1 && !truncated),
        result.is_err() ==> result == Err::<(), &str>("invalid removal descriptor transfer"),
{
    if bytes == 1 && marker == 1 && !truncated { Ok(()) }
    else { Err("invalid removal descriptor transfer") }
}

pub(crate) fn batch_finished(declared: usize, received: usize) -> (done: Result<bool, &'static str>)
    ensures
        received != declared ==> done == Err::<bool, &str>("incomplete removal descriptor transfer"),
        received == declared ==> done == Ok::<bool, &str>(declared < DESCRIPTOR_BATCH),
{
    if received != declared { Err("incomplete removal descriptor transfer") }
    else { Ok(declared < DESCRIPTOR_BATCH) }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle as policy;
#[cfg(not(verus_keep_ghost))]
use rustix::net::{RecvAncillaryBuffer, RecvAncillaryMessage, RecvFlags, ReturnFlags, recvmsg};
#[cfg(not(verus_keep_ghost))]
use serde::de::DeserializeOwned;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{BufRead, BufReader, IoSliceMut, Write},
    mem::MaybeUninit,
    net::Shutdown,
    os::{
        fd::{AsFd, OwnedFd},
        unix::net::UnixStream,
    },
    path::Path,
    process::{Child, ChildStdout, Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
pub struct Session {
    child: Child,
    socket: UnixStream,
    output: Option<BufReader<ChildStdout>>,
}

#[cfg(not(verus_keep_ghost))]
struct MaintenanceFeed<'a, F> {
    session: &'a mut Session,
    observe: F,
}

#[cfg(not(verus_keep_ghost))]
impl<F: FnMut(Value)> policy::WaitSource<policy::MaintenanceEvent<Value>, Value>
    for MaintenanceFeed<'_, F>
{
    // verus-boundary a414973527db29267eb2c75506878585e3a206fbb13effb372c6472ff9c2a84e Decode a native JSON line, then forward its observation, terminal result or error to maintenance_event.
    fn receive_event(&mut self) -> policy::MaintenanceEvent<Value> {
        maintenance_event(
            self.session
                .receive()
                .and_then(|line| serde_json::from_str(&line).map_err(|e| e.to_string())),
        )
    }

    // verus-boundary c1dac8c8a2203ca121c1d86e09a65c98b2cba0ddda3f6fb52ced8020345c5127 Invoke the inventory observer with the supplied JSON row.
    fn apply_event(&mut self, row: Value) {
        (self.observe)(row);
    }
}

#[cfg(not(verus_keep_ghost))]
struct WireRights<I>(I);

#[cfg(not(verus_keep_ghost))]
impl<I: Iterator<Item = OwnedFd>> policy::Rights<OwnedFd> for WireRights<I> {
    // verus-boundary bca9ba4611793fc6cf5914653cc9a6086c9292c6eae9e34b9664fb040b99f9e1 Advance the native SCM_RIGHTS iterator once.
    fn next_right(&mut self) -> Option<OwnedFd> {
        self.0.next()
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Session {
    // verus-boundary cac9fbe5d1f66f0ce242b5b828b83f0c899f75a03115877323245d29bceacf18 Shut down the native socket, drop the output pipe and join the child during best-effort destruction.
    fn drop(&mut self) {
        let _ = self.socket.shutdown(Shutdown::Write);
        drop(self.output.take());
        let _ = self.child.wait();
    }
}

#[cfg(not(verus_keep_ghost))]
impl Session {
    // verus-boundary f96b10788ee0aee17583983290a7ec4597fac37343e4d30f51333369a3dfbfd2 Provide the native socket pair, round policy, context, command arguments and process launch to the maintenance_carrier decision.
    pub fn open(root: &Path) -> Result<Self, String> {
        let (socket, input) = UnixStream::pair().map_err(|e| e.to_string())?;
        let program = crate::installed_tool("chrono-harness");
        let mut command = Command::new(program);
        command.arg("retained-artifacts-v1");
        let carrier = policy::maintenance_carrier(
            crate::maintenance_signal::RoundGuard::active(),
            || {
                root.join(crate::maintenance_signal::POLICY_PATH)
                    .try_exists()
                    .map_err(|e| e.to_string())
            },
            || std::env::var_os(crate::maintenance_signal::CONTEXT_ENV).is_some(),
        )?;
        policy::with_pending(carrier, (), |mark| {
            if mark {
                command.arg("--maintenance-round");
            }
            crate::process_fds::forward_command(&mut command, &[])?;
            Ok::<_, String>(())
        })?;
        let mut child = command
            .current_dir(root)
            .stdin(Stdio::from(OwnedFd::from(input)))
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("retained-artifacts-v1: {e}"))?;
        let output = BufReader::new(child.stdout.take().expect("piped runner output"));
        Ok(Self {
            child,
            socket,
            output: Some(output),
        })
    }

    // verus-boundary 2071ba3a22aeecf1137775386f0d4fe73b784a2b8588b136e661f398f9f14623 Supply the JSON writer result and socket write to finish_request.
    fn send(&mut self, request: Value) -> Result<(), String> {
        let encoded = serde_json::to_writer(&mut self.socket, &request)
            .map(|()| &mut self.socket)
            .map_err(|e| e.to_string());
        finish_request(encoded, |socket, newline| {
            socket.write_all(&[newline]).map_err(|e| e.to_string())
        })
    }

    // verus-boundary bcc1375985c9d8a7fb2d0bbdc814dab4b745e5a797794ff49a9e759af9501039 Supply native stdout read and EOF child status to session_line.
    fn receive(&mut self) -> Result<String, String> {
        let mut line = String::new();
        let read = self
            .output
            .as_mut()
            .expect("session output")
            .read_line(&mut line)
            .map_err(|e| e.to_string());
        policy::session_line(read, line, || {
            let status = self.child.wait().map_err(|e| e.to_string())?;
            Ok(format!(
                "retained-artifacts-v1 ended without a response: {status}"
            ))
        })
    }

    // verus-boundary 23a0dc00bfa1a231605d8974512527d0c1d45e057bf3b7e71c5a10866f314085 Supply JSON length acknowledgement, socket write and decoded final reply to session_request, stream_ready and stream_original.
    pub(crate) fn publish_bytes(&mut self, request: Value, bytes: &[u8]) -> Result<bool, String> {
        policy::session_request(
            self,
            |s| {
                s.send(request)?;
                Ok(s)
            },
            |s| {
                let ready: Value =
                    serde_json::from_str(&s.receive()?).map_err(|e| e.to_string())?;
                let admitted = policy::stream_ready(
                    s,
                    bytes.len(),
                    |len| ready == json!({"receive": len}),
                    || format!("original owner did not accept the content stream: {ready}"),
                );
                policy::stream_original(
                    admitted,
                    bytes,
                    |s, original| {
                        s.socket.write_all(original).map_err(|e| e.to_string())?;
                        Ok(s)
                    },
                    |s| {
                        serde_json::from_str::<Result<bool, String>>(&s.receive()?)
                            .map_err(|e| e.to_string())?
                    },
                )
            },
        )
    }

    // verus-boundary 88e1f5d40844c201321d157ac61517b3e5fd0c24590584de21bd197dd8a91b6b Supply native request encoding and typed reply decoding to session_request.
    pub(crate) fn call<T: DeserializeOwned>(&mut self, request: Value) -> Result<T, String> {
        policy::session_request(
            self,
            |s| {
                s.send(request)?;
                Ok(s)
            },
            |s| {
                serde_json::from_str::<Result<T, String>>(&s.receive()?)
                    .map_err(|e| e.to_string())?
            },
        )
    }

    /// The owner emits observations as they occur. The inventory writer consumes each row immediately.
    // verus-boundary 99591f7621304a07de8ee88dec0b6786b9dc43e4465d06d88e1e1a15fb628899 Supply the native request writer and frame and inventory adapters to session_request and observe_rows.
    pub fn observe_maintenance(
        &mut self,
        request: Value,
        observe: impl FnMut(Value),
    ) -> Result<Value, String> {
        policy::session_request(
            self,
            |s| {
                s.send(request)?;
                Ok(s)
            },
            |session| policy::observe_rows(&mut MaintenanceFeed { session, observe }),
        )
    }

    // verus-boundary 0cd2ab2809575b4073d25bafbf7e571b1a5852cd33f139ac44e6509aaeb76d20 Supply the JSON request at the offset required by collect_rights and the native receive_batch adapter.
    pub fn descriptors(&mut self) -> Result<Vec<OwnedFd>, String> {
        policy::collect_rights(
            self,
            |s, offset| {
                let count: usize =
                    s.call(json!({"operation":"scoped-descriptors","offset":offset}))?;
                Ok((s, count))
            },
            |s, received| s.receive_batch(received),
        )
    }

    // verus-boundary 07bfdfadf101e2e8ce6c9a902d2e52e8022830b1f4232a0f84da8c5b7a313343 Supply recvmsg metadata, lazy SCM_RIGHTS iterator and per-descriptor CLOEXEC syscall to receive_rights.
    fn receive_batch(&self, received: Vec<OwnedFd>) -> Result<Vec<OwnedFd>, String> {
        let mut marker = [0u8];
        let mut buffer = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(DESCRIPTOR_BATCH))];
        let mut controls = RecvAncillaryBuffer::new(&mut buffer);
        #[cfg(target_os = "linux")]
        let flags = RecvFlags::CMSG_CLOEXEC;
        #[cfg(not(target_os = "linux"))]
        let flags = RecvFlags::empty();
        let message = recvmsg(
            &self.socket,
            &mut [IoSliceMut::new(&mut marker)],
            &mut controls,
            flags,
        )
        .map_err(|e| e.to_string())?;
        let rights = controls
            .drain()
            .filter_map(|message| match message {
                RecvAncillaryMessage::ScmRights(fds) => Some(fds),
                _ => None,
            })
            .flatten();
        policy::receive_rights(
            message.bytes,
            marker[0],
            message.flags.contains(ReturnFlags::CTRUNC),
            received,
            WireRights(rights),
            |fd| {
                rustix::io::fcntl_setfd(fd.as_fd(), rustix::io::FdFlags::CLOEXEC)
                    .map_err(|e| e.to_string())
            },
        )
    }
}
