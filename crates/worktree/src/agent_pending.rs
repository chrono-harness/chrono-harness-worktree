//! Advisory view over Git registrations carrying version-one attribution records.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub enum AgentInput<'a> { Unconfigured, InvalidName, Read(&'a str) }
pub fn agent_input(name: Option<&str>) -> (action: AgentInput<'_>)
    ensures match name {
        None => action is Unconfigured,
        Some(s) => if s.spec_bytes().len() <= 128 && valid_field(IdentityField::Environment, s.spec_bytes()) {
            action == AgentInput::Read(s)
        } else { action is InvalidName },
    },
{
    match name {
        None => AgentInput::Unconfigured,
        Some(s) if agent_environment(s.as_bytes()) => AgentInput::Read(s),
        Some(_) => AgentInput::InvalidName,
    }
}

/// Only a known report may introduce a recorded agent, and malformed known
/// identities must fail rather than being silently demoted to unknown.
pub fn reported_agent<T, E, F: FnOnce() -> Result<(T, bool), E>>(
    status: Option<&str>, decode: F, invalid: E) -> (out: Result<Option<T>, E>)
    requires (match status { Some(s) => s@ == "known"@, None => false }) ==> decode.requires(()),
    ensures
        match status {
            Some(s) if s@ == "known"@ => match out {
                Ok(Some(agent)) => decode.ensures((), Ok((agent, true))),
                Ok(None) => false,
                Err(e) => decode.ensures((), Err(e)) || (e == invalid &&
                    exists|agent:T| #[trigger] decode.ensures((), Ok((agent, false)))),
            },
            _ => out == Ok(None),
        },
{
    match status {
        Some(s) if s == "known" => match decode() {
            Err(e) => Err(e),
            Ok((agent, true)) => Ok(Some(agent)),
            Ok((agent, false)) => {
                assert(decode.ensures((), Ok((agent, false))));
                Err(invalid)
            },
        },
        _ => Ok(None),
    }
}

pub fn agent_environment(name: &[u8]) -> (ok: bool)
    ensures ok == (name.len() <= 128 && valid_field(IdentityField::Environment, name@)),
{
    name.len() <= 128 && identity_field(IdentityField::Environment, name)
}

/// On UTF-8 strings the control code points are C0, DEL and C1 (C2 80..9F).
pub open spec fn control_at(id: Seq<u8>, i: int) -> bool {
    id[i] <= 31 || id[i] == 127 || (i > 0 && id[i-1] == 194 && 128 <= id[i] <= 159)
}

pub fn agent_identifier(id: &[u8]) -> (ok: bool)
    ensures ok == (1 <= id.len() <= 256 && forall|i:int| 0 <= i < id.len() ==> !control_at(id@,i)),
{
    if id.len() == 0 || id.len() > 256 { return false; }
    let mut i = 0;
    while i < id.len()
        invariant i <= id.len(), 1 <= id.len() <= 256,
            forall|j:int| 0 <= j < i ==> !control_at(id@,j),
        decreases id.len() - i,
    {
        let b = id[i];
        if b < 32 || b == 127 || (i != 0 && id[i-1] == 194 && b >= 128 && b < 160) {
            assert(control_at(id@, i as int));
            return false;
        }
        i += 1;
    }
    true
}

pub fn agent_record(id: &[u8], name: &[u8]) -> (ok: bool)
    ensures ok == (1 <= id.len() <= 256 && (forall|i:int| 0 <= i < id.len() ==> !control_at(id@,i))
        && name.len() <= 128 && valid_field(IdentityField::Environment, name@)),
{
    agent_identifier(id) && agent_environment(name)
}

pub enum IdentityField { Environment, Scope, Token }

pub open spec fn allowed_byte(kind: IdentityField, first: bool, b: u8) -> bool {
    let lower = 97 <= b <= 122;
    let alphanumeric = lower || 65 <= b <= 90 || 48 <= b <= 57;
    match kind {
        IdentityField::Environment => alphanumeric || b == 95,
        IdentityField::Scope => lower || (!first && (48 <= b <= 57 || b == 45)),
        IdentityField::Token => alphanumeric || (!first && (b == 45 || b == 46 || b == 95)),
    }
}

fn accepts_byte(kind: &IdentityField, first: bool, b: u8) -> (accepted: bool)
    ensures accepted == allowed_byte(*kind, first, b),
{
    let lower = b'a' <= b && b <= b'z';
    let digit = b'0' <= b && b <= b'9';
    let alphanumeric = lower || (b'A' <= b && b <= b'Z') || digit;
    match kind {
        IdentityField::Environment => alphanumeric || b == b'_',
        IdentityField::Scope => lower || (!first && (digit || b == b'-')),
        IdentityField::Token => alphanumeric || (!first && (b == b'_' || b == b'.' || b == b'-')),
    }
}

pub open spec fn valid_field(kind: IdentityField, bytes: Seq<u8>) -> bool {
    bytes.len() > 0
        && (kind is Scope ==> bytes.len() <= 32)
        && (kind is Token ==> bytes.len() <= 160)
        && forall|i: int| 0 <= i < bytes.len() ==> allowed_byte(kind, i == 0, bytes[i])
}

pub fn identity_field(kind: IdentityField, bytes: &[u8]) -> (valid: bool)
    ensures valid == valid_field(kind, bytes@),
{
    if bytes.is_empty() || (matches!(kind, IdentityField::Scope) && bytes.len() > 32)
        || (matches!(kind, IdentityField::Token) && bytes.len() > 160) {
        return false;
    }
    let mut i = 0;
    while i < bytes.len()
        invariant
            0 <= i <= bytes.len(), bytes.len() > 0,
            kind is Scope ==> bytes.len() <= 32,
            kind is Token ==> bytes.len() <= 160,
            forall|j: int| 0 <= j < i ==> allowed_byte(kind, j == 0, bytes@[j]),
        decreases bytes.len() - i,
    {
        if !accepts_byte(&kind, i == 0, bytes[i]) { return false; }
        i += 1;
    }
    true
}

pub open spec fn separated_fields(input: Seq<u8>, at: int, separator: u8,
    first: IdentityField, second: IdentityField) -> bool {
    0 <= at < input.len() && input[at] == separator
        && (forall|j: int| 0 <= j < at ==> input[j] != separator)
        && valid_field(first, input.subrange(0, at))
        && valid_field(second, input.subrange(at + 1, input.len() as int))
}

fn parse_fields(bytes: &[u8], separator: u8, first: IdentityField,
    second: IdentityField, optional: bool) -> (valid: bool)
    ensures valid == ((optional && valid_field(first, bytes@)
        && forall|i: int| 0 <= i < bytes.len() ==> bytes@[i] != separator)
        || exists|i: int| separated_fields(bytes@, i, separator, first, second)),
{
    let mut i = 0;
    while i < bytes.len()
        invariant
            0 <= i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> bytes@[j] != separator,
        decreases bytes.len() - i,
    {
        if bytes[i] == separator {
            proof {
                assert forall|j: int| separated_fields(bytes@, j, separator, first, second)
                    implies j == i by {
                    if j > i { assert(bytes@[i as int] != separator); }
                }
            }
            let (left, tail) = bytes.split_at(i);
            let (_, right) = tail.split_at(1);
            assert(right@ =~= bytes@.subrange(i as int + 1, bytes.len() as int));
            let ok = identity_field(first, left) && identity_field(second, right);
            assert(ok == separated_fields(bytes@, i as int, separator, first, second));
            return ok;
        }
        i += 1;
    }
    optional && identity_field(first, bytes)
}

pub fn valid_id(bytes: &[u8]) -> (valid: bool)
    ensures valid == (exists|i: int|
        separated_fields(bytes@, i, 58, IdentityField::Scope, IdentityField::Token)),
{
    parse_fields(bytes, b':', IdentityField::Scope, IdentityField::Token, false)
}

pub fn valid_selector(bytes: &[u8]) -> (valid: bool)
    ensures valid == ((valid_field(IdentityField::Environment, bytes@)
        && forall|i: int| 0 <= i < bytes.len() ==> bytes@[i] != 61)
        || exists|i: int| separated_fields(bytes@, i, 61, IdentityField::Environment, IdentityField::Scope)),
{
    parse_fields(bytes, b'=', IdentityField::Environment, IdentityField::Scope, true)
}

/// Only a stable, attached HEAD can be released by its own marker.
pub fn host_released(stable: bool, branch: &str, head: &str, marker: &str) -> (released: bool)
    ensures released <==> stable && branch@ != ""@ && head@ != ""@ && head@ == marker@,
{
    stable && branch != "" && head != "" && head == marker
}

pub fn current_allocation(current: &str, claimant: &str, branch: &str, recorded: &str) -> (matches: bool)
    ensures matches <==> current@ != ""@ && current@ == claimant@
        && branch@ != ""@ && branch@ == recorded@,
{
    current != "" && current == claimant && branch != "" && branch == recorded
}

pub fn complete_pending_view(identified: bool, unknown: usize) -> (complete: bool)
    ensures complete <==> identified && unknown == 0,
{
    identified && unknown == 0
}

/// Detached HEAD has an empty branch and cannot retain a named allocation.
pub fn clear_changed_allocation(present: bool, branch: &str, recorded: &str) -> (clear: bool)
    ensures clear == (present && (branch@ == ""@ || branch@ != recorded@)),
{
    present && (branch == "" || branch != recorded)
}

/// A failed observation cannot establish release of a matching registration.
pub fn include_pending(matches: usize, observed: bool, released: bool) -> (include: bool)
    ensures
        include == (matches > 0 && !(observed && released)),
        matches > 0 && !observed ==> include,
        observed && released ==> !include,
{
    matches > 0 && !(observed && released)
}

/// Summary hints follow the completeness of the same filtered observation.
pub fn summary_hints(complete: bool, pending: usize) -> (flags: (bool, bool))
    ensures flags.0 == (!complete || pending > 0), flags.1 == !complete,
{
    (!complete || pending > 0, !complete)
}

/// Explicit selectors may supply attribution only when no policy selectors are active.
pub fn accept_identity_options(policy_present: bool) -> (accept: bool)
    ensures accept <==> !policy_present,
{
    !policy_present
}
/// Only the birth of an unrecorded registration can supply a historical creator.
pub fn assign_creator(created: bool, existing: bool, identified: bool) -> (assign: bool)
    ensures assign == (created && !existing && identified),
{
    created && !existing && identified
}

pub fn replace_allocation(identified: bool, matching_branch: bool) -> (replace: bool)
    ensures replace == (identified || !matching_branch),
{
    identified || !matching_branch
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{record_allocation, run};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{CliOutput, verified_attention as policy};
    use rustix::fs::{AtFlags, Mode, OFlags, openat, renameat, unlinkat};
    use serde_json::{Value, json};
    use std::{
        collections::BTreeMap,
        fmt::Write as _,
        fs::{self, File},
        io::{Read, Write},
        os::unix::{fs::MetadataExt, net::UnixStream, process::CommandExt},
        path::{Path, PathBuf},
        process::{Command, Stdio},
        sync::atomic::{AtomicUsize, Ordering},
        time::{Duration, Instant},
    };

    type Row = BTreeMap<String, String>;
    type Error = Box<dyn std::error::Error>;
    const RECORD: &str = "agent-state.json";
    const LIMIT: u64 = 16384;

    struct Request<'a> {
        root: &'a Path,
        key: &'a str,
        identity: Result<String, String>,
        hint: Option<&'a str>,
        tree_hint: Option<&'a str>,
        incomplete_hint: Option<&'a str>,
    }

    fn caller<'a>(
        variables: impl IntoIterator<Item = &'a str>,
    ) -> Result<Result<String, String>, Error> {
        let mut selected = None;
        for choice in variables {
            let (name, scope) = choice
                .split_once('=')
                .map_or((choice, None), |(n, s)| (n, Some(s)));
            if !super::identity_field(super::IdentityField::Environment, name.as_bytes()) {
                return Err("invalid identity environment name".into());
            }
            if let Some(raw) = std::env::var_os(name).filter(|_| selected.is_none()) {
                let id = raw.into_string().ok().map(|value| match scope {
                    Some(n) => format!("{n}:{value}"),
                    None => value,
                });
                selected = Some(
                    id.filter(|id| super::valid_id(id.as_bytes()))
                        .ok_or_else(|| format!("malformed:{name}")),
                );
            }
        }
        Ok(selected.unwrap_or_else(|| Err("identity_absent".into())))
    }

    impl<'a> Request<'a> {
        fn parse(args: &'a [String]) -> Result<Self, Error> {
            let mut root = None;
            let mut key = None;
            let mut identity_vars = Vec::new();
            let mut hint = None;
            let mut tree_hint = None;
            let mut incomplete_hint = None;
            for pair in args.chunks(2) {
                let [flag, value] = pair else {
                    return Err("missing agent-pending option value".into());
                };
                match flag.as_str() {
                    "--host-root" if root.is_none() => root = Some(Path::new(value)),
                    "--stale-key"
                        if key.is_none()
                            && !value.is_empty()
                            && value
                                .bytes()
                                .all(|c| c.is_ascii_alphanumeric() || c == b'-') =>
                    {
                        key = Some(value.as_str())
                    }
                    "--tree-hint" if tree_hint.is_none() => tree_hint = Some(value.as_str()),
                    "--incomplete-hint" if incomplete_hint.is_none() => {
                        incomplete_hint = Some(value.as_str())
                    }
                    "--hint" if hint.is_none() => hint = Some(value.as_str()),
                    "--identity-env" => identity_vars.push(value.as_str()),
                    _ => return Err(format!("invalid agent-pending option {flag}").into()),
                }
            }
            Ok(Self {
                root: root.ok_or("missing --host-root")?,
                key: key.ok_or("missing --stale-key")?,
                identity: caller(identity_vars)?,
                hint,
                tree_hint,
                incomplete_hint,
            })
        }
    }

    struct Scan {
        deadline: Instant,
    }

    impl Scan {
        fn remaining(&self) -> Result<Duration, Error> {
            self.deadline
                .checked_duration_since(Instant::now())
                .ok_or_else(|| "agent_state_budget_exhausted".into())
        }

        fn git(&self, root: &Path, args: &[&str], allow_missing: bool) -> Result<String, Error> {
            let remaining = self.remaining()?;
            let (lineage, carrier) = UnixStream::pair()?;
            let mut cmd = Command::new("git");
            cmd.arg("--no-replace-objects")
                .args(args)
                .current_dir(root)
                .env_clear()
                .env("PATH", std::env::var_os("PATH").ok_or("missing PATH")?)
                .env("GIT_OPTIONAL_LOCKS", "0")
                .env("LC_ALL", "C")
                .process_group(0)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            use std::os::fd::AsFd;
            crate::process_fds::forward_command(&mut cmd, &[carrier.as_fd()])?;
            let child = cmd.spawn()?;
            drop(cmd);
            drop(carrier);
            let out = crate::child_io::capture(
                child,
                lineage,
                &[],
                remaining,
                [8 << 20, 65536],
                [None, None],
            )?;
            self.remaining()?;
            if let Some(message) = out.failure {
                return Err(message.into());
            }
            if allow_missing && out.status.code() == Some(1) {
                return Ok(String::new());
            }
            if !out.status.success() {
                return Err(String::from_utf8_lossy(&out.stderr.bytes)
                    .trim()
                    .to_owned()
                    .into());
            }
            if !out.joined || !out.stdout.complete || !out.stderr.complete {
                return Err("incomplete_git_observation".into());
            }
            Ok(String::from_utf8(out.stdout.bytes)?)
        }

        fn inventory(&self, root: &Path) -> Result<Vec<Row>, Error> {
            Ok(crate::start::parse_inventory(&self.git(
                root,
                &["worktree", "list", "--porcelain", "-z"],
                false,
            )?)?)
        }
    }

    fn regular(file: File) -> Result<String, Error> {
        if !file.metadata()?.is_file() {
            return Err("expected_regular_file".into());
        }
        let mut buf = String::new();
        file.take(LIMIT + 1).read_to_string(&mut buf)?;
        if buf.len() as u64 > LIMIT {
            return Err("agent_state_too_large".into());
        }
        Ok(buf)
    }

    fn read_at(dir: &File, name: &str) -> Result<Option<String>, Error> {
        let flags = OFlags::RDONLY | OFlags::NONBLOCK | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        match openat(dir, name, flags, Mode::empty()) {
            Ok(fd) => Ok(Some(regular(File::from(fd))?)),
            Err(rustix::io::Errno::NOENT) => Ok(None),
            Err(e) => Err(e.into()),
        }
    }

    struct Registration {
        dir: File,
        admin: PathBuf,
        pointer: PathBuf,
        stamp: [u64; 2],
    }

    fn stamp(meta: &fs::Metadata) -> [u64; 2] {
        [meta.dev(), meta.ino()]
    }

    impl Registration {
        fn open(path: &Path, common: &Path) -> Result<Self, Error> {
            if !fs::symlink_metadata(path)?.is_dir() {
                return Err("missing_or_linked_tree".into());
            }
            let pointer = path.join(".git");
            let admin = Self::target(&pointer)?;
            if admin.parent() != Some(common.join("worktrees").as_path()) {
                return Err("repository_identity".into());
            }
            let dir = File::open(&admin)?;
            dir.try_lock()?;
            let stamp = stamp(&dir.metadata()?);
            let r = Self {
                dir,
                admin,
                pointer,
                stamp,
            };
            r.verify()?;
            Ok(r)
        }

        fn target(pointer: &Path) -> Result<PathBuf, Error> {
            use std::os::unix::fs::OpenOptionsExt;
            let file = File::options()
                .read(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .open(pointer)?;
            let text = regular(file)?;
            let target = text
                .trim_end_matches('\n')
                .strip_prefix("gitdir: ")
                .ok_or("git_pointer_identity")?;
            Ok(pointer
                .parent()
                .ok_or("invalid git pointer")?
                .join(target)
                .canonicalize()?)
        }

        fn verify(&self) -> Result<(), Error> {
            let backlink = read_at(&self.dir, "gitdir")?.ok_or("git_backlink")?;
            if stamp(&fs::metadata(&self.admin)?) != self.stamp
                || Self::target(&self.pointer)? != self.admin
                || self
                    .admin
                    .join(backlink.trim_end_matches('\n'))
                    .canonicalize()?
                    != self.pointer
            {
                return Err("registration_changed".into());
            }
            Ok(())
        }

        fn publish(
            &self,
            state: &Value,
            verify_branch: impl FnOnce() -> Result<(), Error>,
        ) -> Result<(), Error> {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let name = format!(
                ".agent-state-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            );
            let mut file = File::from(openat(
                &self.dir,
                name.as_str(),
                OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC,
                Mode::RUSR | Mode::WUSR,
            )?);
            let result = (|| -> Result<(), Error> {
                serde_json::to_writer(&mut file, state)?;
                file.write_all(b"\n")?;
                file.sync_all()?;
                self.verify()?;
                verify_branch()?;
                renameat(&self.dir, name.as_str(), &self.dir, RECORD)?;
                Ok(())
            })();
            if result.is_err() {
                let _ = unlinkat(&self.dir, name.as_str(), AtFlags::empty());
            }
            result
        }
    }

    fn valid_nullable_id(value: &Value) -> bool {
        value.is_null()
            || value
                .as_str()
                .is_some_and(|id| super::valid_id(id.as_bytes()))
    }

    fn record(raw: &str, stamp: [u64; 2]) -> Result<Value, Error> {
        let state: Value = serde_json::from_str(raw)?;
        let fields = state.as_object().ok_or("malformed_agent_state")?;
        if fields.len() != 4
            || fields.get("creator").is_none_or(|v| !valid_nullable_id(v))
            || state["version"].as_u64() != Some(1)
            || state["registration"] != json!(stamp)
        {
            return Err("malformed_agent_state".into());
        }
        let allocation = fields.get("allocation").ok_or("malformed_agent_state")?;
        if !allocation.is_null()
            && (allocation.as_object().is_none_or(|o| {
                o.len() != 2 || o.get("agent").is_none_or(|v| !valid_nullable_id(v))
            }) || !allocation["branch"]
                .as_str()
                .is_some_and(|b| b.starts_with("refs/heads/")))
        {
            return Err("malformed_agent_allocation".into());
        }
        Ok(state)
    }

    pub(crate) fn record_allocation(
        path: &Path,
        common: &Path,
        branch: &str,
        created: bool,
        identity_vars: &[String],
    ) -> Result<Value, Error> {
        let scan = Scan {
            deadline: Instant::now() + Duration::from_secs(4),
        };
        let registration = Registration::open(path, common)?;
        let check = || -> Result<(), Error> {
            if scan
                .git(path, &["symbolic-ref", "--quiet", "HEAD"], true)?
                .trim_end()
                != branch
            {
                return Err("allocation_branch_changed".into());
            }
            Ok(())
        };
        check()?;
        let identity = caller(identity_vars.iter().map(String::as_str))?;
        let id = identity.as_ref().ok();
        let prior = read_at(&registration.dir, RECORD)?;
        let mut state = match prior.as_deref() {
            Some(raw) => record(raw, registration.stamp)?,
            None => {
                json!({"version":1,"registration":registration.stamp,"creator":null,"allocation":null})
            }
        };
        if super::assign_creator(created, prior.is_some(), id.is_some()) {
            state["creator"] = json!(id);
        }
        let matches = state["allocation"]["branch"].as_str() == Some(branch);
        if super::replace_allocation(id.is_some(), matches) {
            state["allocation"] = json!({"agent":id,"branch":branch});
        }
        registration.publish(&state, check)?;
        Ok(json!({"recorded":true,"identity_reason":identity.err()}))
    }

    fn scan(
        req: &Request<'_>,
        agent: &str,
        pending: &mut Vec<Value>,
        unknown: &mut Vec<Value>,
    ) -> Result<(), Error> {
        let scan = Scan {
            deadline: Instant::now() + Duration::from_secs(4),
        };
        let root = req.root.canonicalize()?;
        let rows = scan.inventory(&root)?;
        if rows.is_empty() {
            return Err("empty_worktree_inventory".into());
        }
        let common = PathBuf::from(
            scan.git(
                &root,
                &["rev-parse", "--path-format=absolute", "--git-common-dir"],
                false,
            )?
            .trim_end_matches('\n'),
        )
        .canonicalize()?;
        let mut markers = BTreeMap::new();
        let key = req.key.to_ascii_lowercase();
        for entry in scan
            .git(
                &root,
                &[
                    "config",
                    "--local",
                    "--null",
                    "--get-regexp",
                    &format!("^branch\\..*\\.{key}$"),
                ],
                true,
            )?
            .split_terminator('\0')
        {
            let (name, value) = entry.split_once('\n').ok_or("invalid_stale_marker")?;
            let branch = name
                .strip_prefix("branch.")
                .and_then(|v| v.strip_suffix(&format!(".{key}")))
                .ok_or("invalid_stale_marker")?;
            markers.insert(format!("refs/heads/{branch}"), value.trim().to_owned());
        }
        for row in rows.iter().skip(1) {
            scan.remaining()?;
            let path = Path::new(&row["worktree"]);
            let branch = row.get("branch").map(String::as_str);
            let result = (|| -> Result<(), Error> {
                let registration = Registration::open(path, &common)?;
                let raw = read_at(&registration.dir, RECORD)?.ok_or("creator_unknown")?;
                let mut state = record(&raw, registration.stamp)?;
                let verify_branch = || -> Result<(), Error> {
                    let actual = scan.git(path, &["symbolic-ref", "--quiet", "HEAD"], true)?;
                    if actual.trim_end() != branch.unwrap_or("") {
                        return Err("native_state_changed".into());
                    }
                    Ok(())
                };
                verify_branch()?;
                let allocation = &state["allocation"];
                if super::clear_changed_allocation(
                    !allocation.is_null(),
                    branch.unwrap_or(""),
                    allocation["branch"].as_str().unwrap_or(""),
                ) {
                    state["allocation"] = Value::Null;
                    registration.publish(&state, verify_branch)?;
                }
                let allocation = &state["allocation"];
                let creator = state["creator"].as_str().unwrap_or("");
                let mut matched = Vec::new();
                if policy::pending_for_agent(creator, agent, true) {
                    matched.push("creator");
                }
                if super::current_allocation(
                    agent,
                    allocation["agent"].as_str().unwrap_or(""),
                    branch.unwrap_or(""),
                    allocation["branch"].as_str().unwrap_or(""),
                ) {
                    matched.push("allocation");
                }
                let mut view = json!({"path":path,"branch":branch,"creator":state["creator"],"allocation":allocation,"metadata":"known","matched_by":matched});
                let observed = (|| -> Result<bool, Error> {
                    let head =
                        scan.git(path, &["rev-parse", "--verify", "HEAD^{commit}"], false)?;
                    let head = head.trim_end();
                    if Some(head) != row.get("HEAD").map(String::as_str)
                        || scan
                            .git(path, &["symbolic-ref", "--quiet", "HEAD"], true)?
                            .trim_end()
                            != branch.unwrap_or("")
                    {
                        return Err("native_state_changed".into());
                    }
                    registration.verify()?;
                    let marker = branch
                        .and_then(|b| markers.get(b))
                        .map(String::as_str)
                        .unwrap_or("");
                    let released = super::host_released(true, branch.unwrap_or(""), head, marker);
                    view["head"] = json!(head);
                    view["status"] = json!(if released { "released" } else { "pending" });
                    view["reason"] = json!(if released {
                        "matching_stale_head"
                    } else if branch.is_none() {
                        "detached_head"
                    } else if marker.is_empty() {
                        "no_stale_marker"
                    } else {
                        "stale_head_mismatch"
                    });
                    Ok(released)
                })();
                let unavailable = observed.as_ref().err().map(ToString::to_string);
                if let Some(reason) = &unavailable {
                    view["status"] = json!("unavailable");
                    view["reason"] = json!(reason);
                }
                if super::include_pending(
                    matched.len(),
                    observed.is_ok(),
                    observed.unwrap_or(false),
                ) {
                    pending.push(view);
                }
                if creator.is_empty() {
                    return Err("creator_unknown".into());
                }
                if let Some(reason) = unavailable {
                    return Err(reason.into());
                }
                Ok(())
            })();
            if let Err(e) = result {
                unknown.push(json!({"path":path,"branch":branch,"reason":e.to_string()}));
            }
        }
        Ok(())
    }

    fn shell_word(value: &str) -> String {
        if !value.is_empty()
            && value
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"_@%+=:,./-".contains(&b))
        {
            return value.to_owned();
        }
        format!("'{}'", value.replace('\'', "'\"'\"'"))
    }

    fn tree_hint(template: &str, path: &str) -> String {
        let name = Path::new(path)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        let mut text = template;
        let mut output = String::new();
        while let Some((prefix, token)) = text.split_once('{') {
            output.push_str(prefix);
            if let Some(rest) = token.strip_prefix("path}") {
                output.push_str(&shell_word(path));
                text = rest;
            } else if let Some(rest) = token.strip_prefix("name}") {
                output.push_str(&shell_word(name));
                text = rest;
            } else {
                output.push('{');
                text = token;
            }
        }
        output.push_str(text);
        output
    }

    pub(crate) fn run(args: &[String]) -> CliOutput {
        let req = match Request::parse(args) {
            Ok(req) => req,
            Err(e) => {
                return CliOutput {
                    exit_code: 2,
                    stdout: String::new(),
                    stderr: format!("E_WORKTREE: {e}\n"),
                };
            }
        };
        let mut pending = Vec::new();
        let mut unknown = Vec::new();
        if let Ok(id) = &req.identity {
            if let Err(e) = scan(&req, id, &mut pending, &mut unknown) {
                unknown.push(json!({"reason":e.to_string()}));
            }
        }
        let complete = super::complete_pending_view(req.identity.is_ok(), unknown.len());
        let (show_hint, show_incomplete) = super::summary_hints(complete, pending.len());
        let mut result = json!({"event":"worktree_agent_pending","agent":req.identity.as_ref().ok(),"identity_reason":req.identity.as_ref().err(),"complete":complete,"pending":pending.len(),"unknown":unknown});
        let mut stderr = format!("WORKTREE_AGENT_PENDING {result}\n");
        for row in &pending {
            writeln!(stderr, "WORKTREE_AGENT_TREE {row}").unwrap();
            if let (Some(template), Some(path)) = (req.tree_hint, row["path"].as_str()) {
                writeln!(stderr, "  {}", tree_hint(template, path)).unwrap();
            }
        }
        if let Some(hint) = req.incomplete_hint.filter(|_| show_incomplete) {
            writeln!(stderr, "  {hint}").unwrap();
        }
        if let Some(hint) = req.hint.filter(|_| show_hint) {
            writeln!(stderr, "  {hint}").unwrap();
        }
        result["pending"] = json!(pending);
        CliOutput {
            exit_code: 0,
            stdout: format!("{result}\n"),
            stderr,
        }
    }
}
