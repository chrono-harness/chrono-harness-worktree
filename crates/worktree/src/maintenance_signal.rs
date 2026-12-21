//! The owner of the worktree maintenance socket accepts bounded, nonblocking wake-up hints.
use vstd::prelude::*;

verus! {
pub(crate) fn valid_hint_length(length: usize) -> (valid: bool)
    ensures valid == (0 < length && length <= 64),
{
    length > 0 && length <= 64
}

/// Only adopted or failed wake requests have a receipt. Keep the original failure.
pub(crate) fn wake_receipt<E>(wake: Result<bool, E>) -> (receipt: Option<(&'static str, Option<E>)>)
    ensures match wake {
        Ok(false) => receipt.is_none(),
        Ok(true) => receipt matches Some((status, None)) && status@ == "requested"@,
        Err(error) => receipt matches Some((status, Some(original))) &&
            status@ == "wake-failed"@ && original == error,
    },
{
    match wake {
        Ok(false) => None,
        Ok(true) => Some(("requested", None)),
        Err(error) => Some(("wake-failed", Some(error))),
    }
}

pub fn in_round(depth: usize) -> (active: bool)
    ensures active == (depth != 0),
{
    depth > 0
}

pub fn round_depth(depth: usize, entering: bool) -> (next: Option<usize>)
    ensures next == if entering {
        if depth < usize::MAX { Some((depth + 1) as usize) } else { None }
    } else if depth > 0 { Some((depth - 1) as usize) } else { None },
{
    if entering { depth.checked_add(1) } else { depth.checked_sub(1) }
}

/// Reject malformed roots even for a different source. Only a matching source
/// authorizes physical lookups, in source then owner order.
pub fn context_owner<T, F, G>(local: T, owner: T, matches_source: bool,
    source_shape: (bool,bool), owner_shape: (bool,bool), source: F, target: G,
) -> (out: Result<T,String>)
    where F: FnOnce() -> Result<bool,String>, G: FnOnce() -> Result<bool,String>,
    requires source.requires(()), target.requires(()),
    ensures
        if source_shape != (true,false) || owner_shape != (true,false) {
            out.is_err() && out->Err_0@ == "maintenance context requires physical absolute roots"@
        } else if !matches_source { out == Ok(local) } else {
            match out {
                Ok(p) => p == owner && source.ensures((),Ok(true)) && target.ensures((),Ok(true)),
                Err(e) => source.ensures((),Err(e)) ||
                    (source.ensures((),Ok(true)) && target.ensures((),Err(e))) ||
                    (e@ == "maintenance context requires physical absolute roots"@ &&
                        (source.ensures((),Ok(false)) ||
                            (source.ensures((),Ok(true)) && target.ensures((),Ok(false))))),
            }
        },
{
    if !source_shape.0 || source_shape.1 || !owner_shape.0 || owner_shape.1 {
        return Err("maintenance context requires physical absolute roots".to_string());
    }
    if !matches_source { return Ok(local); }
    if !source()? || !target()? {
        return Err("maintenance context requires physical absolute roots".to_string());
    }
    Ok(owner)
}

fn request_root<R,C,F>(local: R, context: Option<C>, resolve: F) -> (out: Result<R,String>)
    where F: FnOnce(C,R) -> Result<R,String>,
    requires context.is_some() ==> resolve.requires((context.unwrap(),local)),
    ensures match context {
        None => out == Ok(local),
        Some(c) => resolve.ensures((c,local),out),
    },
{
    match context {
        None => Ok(local),
        Some(c) => resolve(c,local),
    }
}

pub fn signal_policy<F>(directory: Result<(),String>, socket: F, schema: &str,
    state_prefix: bool, state_slash: bool, socket_prefix: bool, socket_slash: bool,
) -> (out: Result<(),String>)
    where F: FnOnce() -> Result<(),String>,
    requires directory.is_ok() ==> socket.requires(()),
    ensures match directory {
        Err(e) => out == Err(e),
        Ok(()) => (out.is_err() && socket.ensures((),out)) ||
            (socket.ensures((),Ok(())) &&
                if schema@ == "chrono-unified-maintenance/v2"@ && state_prefix && state_slash
                    && socket_prefix && !socket_slash { out == Ok(()) }
                else { out.is_err() && out->Err_0@ == "invalid unified maintenance policy"@ }),
    },
{
    directory?;
    socket()?;
    if schema != "chrono-unified-maintenance/v2" || !state_prefix || !state_slash
        || !socket_prefix || socket_slash {
        return Err("invalid unified maintenance policy".to_string());
    }
    Ok(())
}

fn after_validation<T,F>(validation: Result<(),String>, access: F) -> (out: Result<T,String>)
    where F: FnOnce() -> Result<T,String>,
    requires validation.is_ok() ==> access.requires(()),
    ensures match validation {
        Err(e) => out == Err(e),
        Ok(()) => access.ensures((),out),
    },
{
    validation?;
    access()
}

/// Only NotFound from the policy read permits silent non-adoption.
pub fn adoption<P,D,V>(read: Result<Vec<u8>,(bool,String)>, decode: D, validate: V,
) -> (out: Result<Option<(P,Vec<u8>)>,String>)
    where D: FnOnce(&Vec<u8>) -> Result<P,String>, V: FnOnce(&P) -> Result<(),String>,
    requires read.is_ok() ==> decode.requires((&read->Ok_0,)),
        forall|p:P| validate.requires((&p,)),
    ensures match read {
        Err((absent,e)) => out == if absent { Ok(None) } else { Err(e) },
        Ok(bytes) => match out {
            Ok(None) => false,
            Ok(Some((p,b))) => b == bytes && decode.ensures((&bytes,),Ok(p))
                && validate.ensures((&p,),Ok(())),
            Err(e) => decode.ensures((&bytes,),Err(e)) ||
                (exists|p:P| #[trigger] decode.ensures((&bytes,),Ok(p)) && validate.ensures((&p,),Err(e))),
        },
    },
{
    let bytes = match read {
        Err((true,_)) => return Ok(None),
        Err((false,e)) => return Err(e),
        Ok(bytes) => bytes,
    };
    let policy = decode(&bytes)?;
    validate(&policy)?;
    Ok(Some((policy,bytes)))
}

pub fn deliver_hint<S,O,N,W>(length: usize, open: O, nonblocking: N, write: W)
    -> (out: Result<(),String>)
    where O: FnOnce() -> Result<S,String>, N: FnOnce(&S,bool) -> Result<(),String>,
        W: FnOnce(&S) -> Result<usize,String>,
    requires open.requires(()),
        forall|s:S| nonblocking.requires((&s,true)),
        forall|s:S| write.requires((&s,)),
    ensures if 0 < length && length <= 64 {
        (out.is_err() && open.ensures((),Err(out->Err_0))) ||
            (exists|s:S| #[trigger] open.ensures((),Ok(s)) && (
                (out.is_err() && nonblocking.ensures((&s,true),out)) ||
                (nonblocking.ensures((&s,true),Ok(())) && (
                    (out.is_err() && write.ensures((&s,),Err(out->Err_0))) ||
                    (exists|n:usize| #[trigger] write.ensures((&s,),Ok(n)) &&
                        if n == length { out == Ok(()) }
                        else { out.is_err() && out->Err_0@ == "incomplete maintenance activation hint"@ })
                ))
            ))
    } else { out.is_err() && out->Err_0@ == "invalid maintenance activation hint length"@ },
{
    if !valid_hint_length(length) {
        return Err("invalid maintenance activation hint length".to_string());
    }
    let socket = open()?;
    nonblocking(&socket,true)?;
    let written = write(&socket)?;
    if written != length {
        return Err("incomplete maintenance activation hint".to_string());
    }
    Ok(())
}

/// Resolution and delivery consume exactly the adopted policy and its socket.
pub fn wake_socket<P,S,L,D>(policy: Result<Option<P>,String>, resolve: L, deliver: D)
    -> (out: Result<bool,String>)
    where L: FnOnce(P) -> Result<S,String>, D: FnOnce(S) -> Result<(),String>,
    requires forall|p:P| resolve.requires((p,)),
        forall|s:S| deliver.requires((s,)),
    ensures match policy {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(false),
        Ok(Some(p)) => (out.is_err() && resolve.ensures((p,),Err(out->Err_0))) ||
            (exists|s:S| #[trigger] resolve.ensures((p,),Ok(s)) &&
                match out {
                    Ok(ok) => ok && deliver.ensures((s,),Ok(())),
                    Err(e) => deliver.ensures((s,),Err(e)),
                }),
    },
{
    let policy = match policy? {
        None => return Ok(false),
        Some(p) => p,
    };
    let socket = resolve(policy)?;
    deliver(socket)?;
    Ok(true)
}

pub fn wake_notice<F>(active: bool, request: F)
    -> (out: Option<(&'static str,bool,Option<String>)>)
    where F: FnOnce() -> Result<bool,String>,
    requires !active ==> request.requires(()),
    ensures if active { out.is_none() } else {
        match out {
            None => request.ensures((),Ok(false)),
            Some((status,accepted,None)) => accepted && status@ == "requested"@ &&
                request.ensures((),Ok(true)),
            Some((status,accepted,Some(e))) => !accepted && status@ == "wake-failed"@ &&
                request.ensures((),Err(e)),
        }
    },
{
    if active { return None; }
    match wake_receipt(request()) {
        None => None,
        Some((status,error)) => Some((status,error.is_none(),error)),
    }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::document::{decode, no_symlink_parents, relative_path, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::Cell,
    fs,
    io::{self, ErrorKind, Write},
    os::unix::net::UnixDatagram,
    path::{Component, Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) const POLICY_PATH: &str = ".chrono-harness/maintenance.json";
#[cfg(not(verus_keep_ghost))]
pub(crate) const CONTEXT_ENV: &str = "CHRONO_MAINTENANCE_CONTEXT";

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct RequestContext {
    source_root: PathBuf,
    owner_root: PathBuf,
}
#[cfg(not(verus_keep_ghost))]
impl RequestContext {
    // verus-boundary a657ee8a616bf30a25a73982bb7bb73c8398fdb6a9338017046319afef62702e Supply Path components, equality and ordered canonicalization observations to context_owner.
    fn destination<'a>(&'a self, root: &'a Path) -> Result<&'a Path, String> {
        let shape = |p: &Path| {
            (
                p.is_absolute(),
                p.components()
                    .any(|part| matches!(part, Component::CurDir | Component::ParentDir)),
            )
        };
        let physical = |p: &Path| {
            fs::canonicalize(p)
                .map(|v| v == p)
                .map_err(|e| e.to_string())
        };
        context_owner(
            root,
            self.owner_root.as_path(),
            self.source_root == root,
            shape(&self.source_root),
            shape(&self.owner_root),
            || physical(&self.source_root),
            || physical(&self.owner_root),
        )
    }

    // verus-boundary 2cd0e820ed386c68b92341ec652302dafe504497cd86d9ff49154e153b29b1ce Own both native PathBuf values and validate the source through destination before serialization.
    pub(crate) fn new(source_root: &Path, owner_root: &Path) -> Result<Self, String> {
        let context = Self {
            source_root: source_root.into(),
            owner_root: owner_root.into(),
        };
        context.destination(source_root)?;
        Ok(context)
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    pub schema: String,
    pub state_directory: String,
    pub socket: String,
}
#[cfg(not(verus_keep_ghost))]
impl Policy {
    // verus-boundary 2c6b224d1367c29f1b036618abf4d53b1af6dff441a99125c25935500e594eea Pass native relative_path results and string prefix and suffix observations to signal_policy.
    pub(crate) fn validate(&self) -> Result<(), String> {
        signal_policy(
            relative_path(self.state_directory.trim_end_matches('/')),
            || relative_path(&self.socket),
            &self.schema,
            self.state_directory.starts_with(".chrono-harness/state/"),
            self.state_directory.ends_with('/'),
            self.socket.starts_with(".chrono-harness/state/"),
            self.socket.ends_with('/'),
        )
    }
    // verus-boundary e8a7709eb0ae65dcbbf4fe02ecc9c3cf603821a2acff71edca3093dcee50384c Bind after_validation to the native no_symlink_parents lookup on the configured socket.
    pub(crate) fn socket_path(&self, root: &Path) -> Result<PathBuf, String> {
        after_validation(self.validate(), || no_symlink_parents(root, &self.socket))
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3e9bec9312cdb20e36c7eff54d3ad106afc6124e7eff82c8c610b9295a05a29e Supply filesystem read errors, original bytes, JSON decoding and Policy validation to adoption.
pub(crate) fn adopted(root: &Path) -> Result<Option<(Policy, Vec<u8>)>, String> {
    let path = no_symlink_parents(root, POLICY_PATH)?;
    adoption(
        fs::read(path).map_err(|e| (e.kind() == ErrorKind::NotFound, e.to_string())),
        |bytes| decode(bytes),
        Policy::validate,
    )
}

#[cfg(not(verus_keep_ghost))]
::std::thread_local! {static DEPTH:Cell<usize>=const{Cell::new(0)};}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct RoundGuard;
#[cfg(not(verus_keep_ghost))]
impl RoundGuard {
    // verus-boundary 205673ec5fad68ec56948ae3d54d33bc8777c29e3555f0d290f27d7ca259dd32 Observe the thread-local depth through in_round.
    pub(crate) fn active() -> bool {
        DEPTH.with(|depth| in_round(depth.get()))
    }
    // verus-boundary f3da2e90e05437d4e6f436d19a027ba5c81d9e886cb4ba52a3621fe8d20cd2de Store round_depth on the current thread and return its native RAII guard.
    pub(crate) fn enter() -> Self {
        DEPTH.with(|depth| {
            depth.set(round_depth(depth.get(), true).expect("maintenance depth overflow"))
        });
        Self
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for RoundGuard {
    // verus-boundary ebd5d34e78bcd6f659349ee76d99e2d5ab222fd43941ba05c3c5bdd140ab349a Release the current thread's guard through round_depth.
    fn drop(&mut self) {
        DEPTH.with(|depth| {
            depth.set(round_depth(depth.get(), false).expect("unbalanced maintenance guard"))
        });
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b8eef004d888fafb09f4c7378e8994413118e733d9abc030a66fd8fd8edbb7bd Bind deliver_hint to UnixDatagram creation, mode setting and the original payload and address.
pub(crate) fn send(path: &Path, hint: &[u8]) -> Result<(), String> {
    deliver_hint(
        hint.len(),
        || UnixDatagram::unbound().map_err(|e| e.to_string()),
        |socket, enabled| socket.set_nonblocking(enabled).map_err(|e| e.to_string()),
        |socket| socket.send_to(hint, path).map_err(|e| e.to_string()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b2e96b74fc1df785f48bfd764228dafa7aacf28039d6d531189f6446141b8acf Bind environment JSON, native paths and stderr fields to wake_notice, request_root, destination and wake_socket.
pub fn announce_adopted(root: &Path, reason: &str) {
    let mut receipt = Value::Null;
    let notice = wake_notice(RoundGuard::active(), || {
        receipt = json!({"schema":"chrono-maintenance-request/v1","reason":reason,"accepted":false,
            "round_completion":"not-established","disposal":"not-attempted","responsibility":"existing-owner-state"});
        let context: Option<RequestContext> = std::env::var(CONTEXT_ENV)
            .ok()
            .map(|raw| decode(raw.as_bytes()))
            .transpose()?;
        let root = request_root(root, context.as_ref(), |r, local| r.destination(local))?;
        receipt["activation_root"] = json!(root.to_str());
        wake_socket(
            adopted(root),
            |(policy, bytes)| {
                receipt["policy_sha256"] = json!(sha256(&bytes));
                let path = policy.socket_path(root)?;
                receipt["socket"] = json!(path.to_str());
                Ok(path)
            },
            |socket| send(&socket, reason.as_bytes()),
        )
    });
    let Some((status, accepted, error)) = notice else {
        return;
    };
    receipt["status"] = json!(status);
    receipt["accepted"] = Value::Bool(accepted);
    if let Some(error) = error {
        receipt["error"] = json!(error);
    }
    // The owner has already handed off the work, even if the notice has no reader.
    let _ = writeln!(io::stderr().lock(), "W_MAINTENANCE_ACTIVATION: {receipt}");
}
