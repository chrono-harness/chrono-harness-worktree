//! Versioned final-original protocol over a Unix socket. JSON travels on stdout and kernel capabilities on the socket.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
pub(crate) const DESCRIPTOR_BATCH: usize = 32;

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
pub(crate) struct Session {
    child: Child,
    socket: UnixStream,
    output: Option<BufReader<ChildStdout>>,
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Session {
    fn drop(&mut self) {
        let _ = self.socket.shutdown(Shutdown::Write);
        drop(self.output.take());
        let _ = self.child.wait();
    }
}

#[cfg(not(verus_keep_ghost))]
impl Session {
    pub(crate) fn open(root: &Path) -> Result<Self, String> {
        let (socket, input) = UnixStream::pair().map_err(|e| e.to_string())?;
        let program = crate::installed_tool("chrono-harness");
        let mut command = Command::new(program);
        command.arg("retained-artifacts-v1");
        if crate::maintenance_signal::RoundGuard::active() {
            if root
                .join(crate::maintenance_signal::POLICY_PATH)
                .try_exists()
                .map_err(|e| e.to_string())?
                || std::env::var_os(crate::maintenance_signal::CONTEXT_ENV).is_some()
            {
                command.arg("--maintenance-round");
            }
            crate::process_fds::forward_command(&mut command, &[])?;
        }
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

    fn send(&mut self, request: Value) -> Result<(), String> {
        serde_json::to_writer(&mut self.socket, &request).map_err(|e| e.to_string())?;
        self.socket.write_all(b"\n").map_err(|e| e.to_string())
    }

    fn receive(&mut self) -> Result<String, String> {
        let mut line = String::new();
        if self
            .output
            .as_mut()
            .expect("session output")
            .read_line(&mut line)
            .map_err(|e| e.to_string())?
            == 0
        {
            let status = self.child.wait().map_err(|e| e.to_string())?;
            return Err(format!(
                "retained-artifacts-v1 ended without a response: {status}"
            ));
        }
        Ok(line)
    }

    pub(crate) fn publish_bytes(&mut self, request: Value, bytes: &[u8]) -> Result<bool, String> {
        self.send(request)?;
        let ready: Value =
            serde_json::from_str(&self.receive()?).map_err(|error| error.to_string())?;
        if ready != json!({"receive": bytes.len()}) {
            return Err(format!(
                "original owner did not accept the content stream: {ready}"
            ));
        }
        self.socket
            .write_all(bytes)
            .map_err(|error| error.to_string())?;
        serde_json::from_str::<Result<bool, String>>(&self.receive()?)
            .map_err(|error| error.to_string())?
    }

    pub(crate) fn call<T: DeserializeOwned>(&mut self, request: Value) -> Result<T, String> {
        self.send(request)?;
        serde_json::from_str::<Result<T, String>>(&self.receive()?).map_err(|e| e.to_string())?
    }

    /// The owner emits observations as they occur. The inventory writer consumes each row immediately.
    pub(crate) fn observe_maintenance(
        &mut self,
        mut observe: impl FnMut(Value),
    ) -> Result<Value, String> {
        #[derive(serde::Deserialize)]
        #[serde(untagged)]
        enum Frame {
            Observation { observation: Value },
            Complete(Result<Value, String>),
        }
        self.send(json!({"operation":"observe-maintenance"}))?;
        loop {
            let frame =
                serde_json::from_str::<Frame>(&self.receive()?).map_err(|e| e.to_string())?;
            match frame {
                Frame::Observation { observation } => observe(observation),
                Frame::Complete(outcome) => return outcome,
            }
        }
    }

    pub(crate) fn descriptors(&mut self) -> Result<Vec<OwnedFd>, String> {
        let mut received = Vec::new();
        loop {
            let count: usize =
                self.call(json!({"operation":"scoped-descriptors","offset":received.len()}))?;
            if !read_descriptor_batch(count)? {
                return Ok(received);
            }
            let mut marker = [0u8];
            let mut buffer =
                [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(DESCRIPTOR_BATCH))];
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
            check_descriptor_marker(
                message.bytes,
                marker[0],
                message.flags.contains(ReturnFlags::CTRUNC),
            )?;
            let before = received.len();
            for message in controls.drain() {
                if let RecvAncillaryMessage::ScmRights(fds) = message {
                    for fd in fds {
                        rustix::io::fcntl_setfd(fd.as_fd(), rustix::io::FdFlags::CLOEXEC)
                            .map_err(|e| e.to_string())?;
                        received.push(fd);
                    }
                }
            }
            if batch_finished(count, received.len() - before)? {
                return Ok(received);
            }
        }
    }
}
