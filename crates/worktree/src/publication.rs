//! Git checkpoint and fast-forward publication for host-managed worktrees.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

fn finalize_branch<S,T,E,C,P>(state: S, joined: bool, matching: bool, snapshot: bool,
    not_ready: E, mismatch: E, checkpoint: C, publish: P) -> (out: Result<(),E>)
    where C: FnOnce(S) -> Result<(S,T),E>, P: FnOnce(S,T) -> Result<(),E>,
    requires checkpoint.requires((state,)), forall|s:S,t:T| publish.requires((s,t)),
    ensures if !joined || (!matching && !snapshot) { out == Err::<(),E>(not_ready) } else {
        (out.is_err() && checkpoint.ensures((state,),Err(out->Err_0))) ||
        (exists|s:S,t:T| #[trigger] checkpoint.ensures((state,),Ok((s,t))) &&
            if matching { publish.ensures((s,t),out) } else { out == Err::<(),E>(mismatch) })
    },
{
    if !finalize_checkpoint_allowed(joined,matching,snapshot) { return Err(not_ready); }
    let (saved,commit) = checkpoint(state)?;
    assert(checkpoint.ensures((state,),Ok((saved,commit))));
    if !finalization_allowed(joined,matching) { return Err(mismatch); }
    publish(saved,commit)
}

fn publish_revision<S,T,E,R,P>(state: S, branch: &str, selected: &str, mismatch: E,
    resolve: R, publish: P) -> (out: Result<(),E>)
    where R: FnOnce(S) -> Result<(S,T),E>, P: FnOnce(S,T) -> Result<(),E>,
    requires resolve.requires((state,)), forall|s:S,t:T| publish.requires((s,t)),
    ensures if branch@ != selected@ { out == Err::<(),E>(mismatch) } else {
        (out.is_err() && resolve.ensures((state,),Err(out->Err_0))) ||
        (exists|s:S,t:T| #[trigger] resolve.ensures((state,),Ok((s,t))) && publish.ensures((s,t),out))
    },
{
    if branch != selected { return Err(mismatch); }
    let (resolved,commit) = resolve(state)?;
    assert(resolve.ensures((state,),Ok((resolved,commit))));
    publish(resolved,commit)
}


spec fn digit(b: u8) -> Option<u8> {
    if 48 <= b <= 57 { Some((b-48) as u8) }
    else if 65 <= b <= 70 { Some((b-55) as u8) }
    else if 97 <= b <= 102 { Some((b-87) as u8) }
    else { None }
}

fn url_digit(b: u8) -> (out: Option<u8>)
    ensures out == digit(b), out.is_some() ==> out->Some_0 <= 15,
{
    if b >= 48 && b <= 57 { Some(b-48) }
    else if b >= 65 && b <= 70 { Some(b-55) }
    else if b >= 97 && b <= 102 { Some(b-87) }
    else { None }
}

spec fn escaped(input: Seq<u8>, i: int) -> bool {
    i+2 < input.len() && digit(input[i+1]).is_some() && digit(input[i+2]).is_some()
}

spec fn decoded(input: Seq<u8>, end: int, bytes: Seq<u8>) -> bool
    decreases bytes.len(),
{
    if bytes.len() == 0 { end == 0 } else {
        (end >= 1 && input[end-1] != 37 && bytes.last() == input[end-1] &&
            decoded(input,end-1,bytes.drop_last())) ||
        (end >= 3 && input[end-3] == 37 && escaped(input,end-3) &&
            bytes.last() == 16 * digit(input[end-2])->Some_0 + digit(input[end-1])->Some_0 &&
            decoded(input,end-3,bytes.drop_last()))
    }
}

/// Return the offset of the first malformed escape without skipping a partial byte.
fn decode_path(input: &[u8]) -> (out: Result<Vec<u8>,usize>)
    ensures match out {
        Ok(bytes) => decoded(input@,input.len() as int,bytes@),
        Err(i) => i < input.len() && input@[i as int] == 37 && !escaped(input@,i as int)
            && exists|prefix:Seq<u8>| #[trigger] decoded(input@,i as int,prefix),
    },
{
    let mut bytes = Vec::new();
    let mut i = 0usize;
    while i < input.len()
        invariant i <= input.len(), decoded(input@,i as int,bytes@),
        decreases input.len() - i,
    {
        let ghost prefix = bytes@;
        let byte = input[i];
        if byte == 37 {
            if input.len() - i < 3 { return Err(i); }
            let Some(hi) = url_digit(input[i+1]) else { return Err(i); };
            let Some(lo) = url_digit(input[i+2]) else { return Err(i); };
            bytes.push(hi * 16 + lo);
            i += 3;
        } else {
            bytes.push(byte);
            i += 1;
        }
        assert(bytes@.drop_last() =~= prefix);
    }
    Ok(bytes)
}

fn endpoint_form(file: bool, colon: bool, absolute: bool, here: bool, parent: bool)
    -> (local: Option<bool>)
    ensures local == if file { Some(true) } else if !colon || absolute || here || parent {
        Some(false)
    } else { None },
{
    if file { Some(true) } else if !colon || absolute || here || parent { Some(false) } else { None }
}

fn unique_endpoint<'a>(first: Option<&'a str>, extra: bool) -> (out: Result<&'a str,&'static str>)
    ensures match first {
        None => out == Err::<&str,&str>("push endpoint is empty"),
        Some(url) => out == if url@ == ""@ { Err("push endpoint is empty") }
            else if extra { Err("publication requires one push endpoint") } else { Ok(url) },
    },
{
    let Some(url) = first else { return Err("push endpoint is empty"); };
    if url == "" { return Err("push endpoint is empty"); }
    if extra { return Err("publication requires one push endpoint"); }
    Ok(url)
}

fn distinct_repository<T,E,F>(same: bool, error: E, convert: F) -> (out: Result<T,E>)
    where F: FnOnce() -> Result<T,E>,
    requires !same ==> convert.requires(()),
    ensures if same { out == Err::<T,E>(error) } else { convert.ensures((),out) },
{
    if same { return Err(error); }
    convert()
}


fn git_bytes<T,E>(code: i32, stdout: T, stderr: E) -> (out: Result<T,E>)
    ensures out == if code == 0 { Ok(stdout) } else { Err(stderr) },
{ if code == 0 { Ok(stdout) } else { Err(stderr) } }

pub open spec fn bootstrap_seconds(timeout:Option<u64>) -> u64 {
    match timeout { Some(n)=>n, None=>30u64 }
}

pub fn bootstrap_capture<T,E,F>(timeout:Option<u64>, run:F) -> (out:Result<T,E>)
    where F:FnOnce(u64)->Result<(i32,T,E),E>,
    requires run.requires((bootstrap_seconds(timeout),)),
    ensures exists|observed:Result<(i32,T,E),E>|
        #[trigger] run.ensures((bootstrap_seconds(timeout),),observed) &&
        out==match observed {
            Err(error)=>Err(error),
            Ok((code,stdout,stderr))=>if code==0 { Ok(stdout) } else { Err(stderr) },
        },
{
    let seconds=match timeout { Some(n)=>n, None=>30 };
    let observed=run(seconds);
    assert(run.ensures((bootstrap_seconds(timeout),),observed));
    let (code,stdout,stderr)=observed?;
    git_bytes(code,stdout,stderr)
}

fn common_args<'a>(target: Option<&'a str>) -> (args: Vec<&'a str>)
    ensures args@ == seq!["--no-replace-objects"] + (match target {
        Some(path) => seq!["-C",path], None => seq![]
    }) + seq!["rev-parse","--path-format=absolute","--git-common-dir"],
{
    let mut args = Vec::new();
    args.push("--no-replace-objects");
    if let Some(path) = target { args.push("-C"); args.push(path); }
    args.push("rev-parse");
    args.push("--path-format=absolute");
    args.push("--git-common-dir");
    args
}

fn anchor_mode(source: &str, path: &str) -> (mode: Option<bool>)
    ensures mode == if path@ != "--path"@ { None }
        else if source@ == "--anchor"@ { Some(true) }
        else if source@ == "--common-dir"@ { Some(false) } else { None },
{
    if path != "--path" { None }
    else if source == "--anchor" { Some(true) }
    else if source == "--common-dir" { Some(false) } else { None }
}

fn summary_success(status: Option<&str>) -> (ok: bool)
    ensures ok == (status.is_some() && (status->Some_0@ == "committed"@ ||
        status->Some_0@ == "unchanged"@ || status->Some_0@ == "confirmed"@)),
{
    match status { Some(s) => s == "committed" || s == "unchanged" || s == "confirmed", None => false }
}

fn checkout_policy<E,F: FnOnce() -> Result<bool,E>>(top: bool, policy: F) -> (out: Result<bool,E>)
    requires top ==> policy.requires(()),
    ensures if top { policy.ensures((),out) } else { out == Ok::<bool,E>(false) },
{ Ok(top && policy()?) }

fn registered_checkout<E,C,T>(branch: bool, head: bool, common: C, top: T) -> (out: Result<bool,E>)
    where C: FnOnce() -> Result<bool,E>, T: FnOnce() -> Result<bool,E>,
    requires common.requires(()), top.requires(()),
    ensures if !branch || !head { out == Ok::<bool,E>(false) } else {
        (out != Ok::<bool,E>(true) && common.ensures((),out)) ||
        (common.ensures((),Ok(true)) && top.ensures((),out))
    },
{ Ok(branch && head && common()? && top()?) }

fn checkpoint_branch(checkpoint: bool, detached: bool, branch: &str) -> (allowed: bool)
    ensures allowed == !(checkpoint && detached && branch@ == "HEAD"@),
{ !(checkpoint && detached && branch == "HEAD") }

fn save_index<S,E,H,A,D,C,F>(state: S, unmerged: bool, conflict: E, add: A, diff: D, commit: C, failed: F)
    -> (out: Result<&'static str,E>)
    where A: FnOnce(S) -> Result<S,E>, D: FnOnce(S) -> Result<(S,i32,H),E>,
        C: FnOnce(S) -> Result<(),E>, F: FnOnce(H) -> E,
    requires add.requires((state,)), forall|s:S| diff.requires((s,)),
        forall|s:S| commit.requires((s,)), forall|detail:H| failed.requires((detail,)),
    ensures if unmerged { out == Err::<&str,E>(conflict) } else {
        (out.is_err() && add.ensures((state,),Err(out->Err_0))) ||
        (exists|s:S| #[trigger] add.ensures((state,),Ok(s)) && (
            (out.is_err() && diff.ensures((s,),Err(out->Err_0))) ||
            (exists|t:S,code:i32,detail:H| #[trigger] diff.ensures((s,),Ok((t,code,detail))) &&
                if code == 0 { out == Ok::<&str,E>("unchanged") }
                else if code != 1 { out.is_err() && failed.ensures((detail,),out->Err_0) }
                else { (out.is_err() && commit.ensures((t,),Err(out->Err_0))) ||
                    (out == Ok::<&str,E>("committed") &&
                        exists|r:Result<(),E>| #[trigger] commit.ensures((t,),r) && r.is_ok()) })
        ))
    },
{
    if unmerged { return Err(conflict); }
    let staged = add(state)?;
    assert(add.ensures((state,),Ok(staged)));
    let (ready,code,detail) = diff(staged)?;
    assert(diff.ensures((staged,),Ok((ready,code,detail))));
    match checkpoint_change(code) {
        Some(false) => Ok("unchanged"),
        Some(true) => {
            let saved = commit(ready);
            assert(commit.ensures((ready,),saved));
            saved?;
            Ok("committed")
        }
        None => Err(failed(detail)),
    }
}

fn observation<E,F: FnOnce() -> E>(code: i32, empty: bool, error: F) -> (out: Result<bool,E>)
    requires error.requires(()),
    ensures if code == 0 { out == Ok::<bool,E>(true) }
        else if code == 2 && empty { out == Ok::<bool,E>(false) }
        else { out.is_err() && error.ensures((),out->Err_0) },
{
    if code == 2 && empty { return Ok(false); }
    if code != 0 { return Err(error()); }
    Ok(true)
}

spec fn line_end(bytes: Seq<u8>) -> int {
    if bytes.len() > 0 && bytes.last() == 10 { bytes.len() - 1 } else { bytes.len() as int }
}

spec fn no_tab(bytes: Seq<u8>, end: int) -> bool {
    forall|i:int| 0 <= i < end ==> #[trigger] bytes[i] != 9
}

/// Git may omit the final LF. A second line is part of the name and must not be ignored.
fn advertised_oid<'a>(bytes: &'a [u8], reference: &[u8]) -> (out: Result<&'a [u8], &'static str>)
    ensures ({
        let end = line_end(bytes@);
        if no_tab(bytes@,end) { out == Err::<&[u8],&str>("invalid remote advertisement") }
        else {
            exists|i:int| 0 <= i < end && #[trigger] bytes@[i] == 9 && no_tab(bytes@,i) &&
                if bytes@.subrange(i+1,end) != reference@ {
                    out == Err::<&[u8],&str>("unexpected remote branch advertisement")
                } else if !super::facts::git_oid(bytes@.take(i)) {
                    out == Err::<&[u8],&str>("expected full nonzero lowercase commit OID")
                } else { out.is_ok() && out->Ok_0@ == bytes@.take(i) }
        }
    }),
{
    let mut end = bytes.len();
    if end > 0 && bytes[end - 1] == 10 { end -= 1; }
    let mut i = 0;
    while i < end && bytes[i] != 9
        invariant i <= end <= bytes.len(), end == line_end(bytes@), no_tab(bytes@,i as int),
        decreases end - i,
    {
        i += 1;
    }
    if i == end { return Err("invalid remote advertisement"); }
    assert(!no_tab(bytes@,end as int));
    let (oid, _) = bytes.split_at(i);
    let (line, _) = bytes.split_at(end);
    let (_, name) = line.split_at(i+1);
    assert(name@ =~= bytes@.subrange(i+1,end as int));
    if !super::facts::equal_bytes(name,reference) {
        return Err("unexpected remote branch advertisement");
    }
    if !super::facts::valid_git_oid(oid) {
        return Err("expected full nonzero lowercase commit OID");
    }
    Ok(oid)
}

fn ancestry<E,F: FnOnce() -> E>(code: i32, error: F) -> (out: Result<bool,E>)
    requires error.requires(()),
    ensures if code == 0 { out == Ok::<bool,E>(true) }
        else if code == 1 { out == Ok::<bool,E>(false) }
        else { out.is_err() && error.ensures((),out->Err_0) },
{
    match code { 0 => Ok(true), 1 => Ok(false), _ => Err(error()) }
}

fn retains_commit<S,E,F,A>(state: S, equal: bool, fetch: F, ancestor: A) -> (out: Result<bool,E>)
    where F: FnOnce(S) -> Result<S,E>, A: FnOnce(S) -> Result<bool,E>,
    requires fetch.requires((state,)), forall|s:S| ancestor.requires((s,)),
    ensures if equal { out == Ok::<bool,E>(true) } else {
        (out.is_err() && fetch.ensures((state,),Err(out->Err_0))) ||
        (exists|s:S| #[trigger] fetch.ensures((state,),Ok(s)) && ancestor.ensures((s,),out))
    },
{
    if equal { return Ok(true); }
    let fetched = fetch(state)?;
    assert(fetch.ensures((state,),Ok(fetched)));
    ancestor(fetched)
}

/// An accepted push alone cannot establish retention.
fn confirm_tip<S,T,E,P,R>(state: S, prior: Result<Option<T>,E>, push: P, reread: R, lost: E)
    -> (out: Result<T,E>)
    where P: FnOnce(S) -> Result<S,E>, R: FnOnce(S) -> Result<Option<T>,E>,
    requires push.requires((state,)), forall|s:S| reread.requires((s,)),
    ensures match prior {
        Err(e) => out == Err::<T,E>(e),
        Ok(Some(tip)) => out == Ok::<T,E>(tip),
        Ok(None) => (out.is_err() && push.ensures((state,),Err(out->Err_0))) ||
            (exists|s:S| #[trigger] push.ensures((state,),Ok(s)) && match out {
                Ok(tip) => reread.ensures((s,),Ok(Some(tip))),
                Err(e) => reread.ensures((s,),Err(e)) || (lost == e && reread.ensures((s,),Ok(None))),
            }),
    },
{
    if let Some(tip) = prior? { return Ok(tip); }
    let pushed = push(state)?;
    assert(push.ensures((state,),Ok(pushed)));
    match reread(pushed)? { Some(tip) => Ok(tip), None => Err(lost) }
}

/// Git diff reports an unchanged index with 0 and staged changes with 1.
pub fn checkpoint_change(diff_exit: i32) -> (changed: Option<bool>)
    ensures changed == (if diff_exit == 0 { Some(false) }
                        else if diff_exit == 1 { Some(true) } else { None }),
{
    match diff_exit { 0 => Some(false), 1 => Some(true), _ => None }
}

/// Classify a tip after Git confirms it retains the requested commit.
pub fn retained_relation(equal: bool) -> (relation: &'static str)
    ensures equal ==> relation@ == "equal"@,
            !equal ==> relation@ == "ancestor"@,
{
    if equal { "equal" } else { "ancestor" }
}

/// The compatibility caller explicitly snapshots the current branch before checking
/// the publication branch. Every local snapshot requires joined writers.
pub fn finalize_checkpoint_allowed(joined: bool, matching_branch: bool, snapshot_before_refusal: bool) -> (allowed: bool)
    ensures allowed == (joined && (matching_branch || snapshot_before_refusal)),
{
    joined && (matching_branch || snapshot_before_refusal)
}

/// A finalization can publish only after its writers join and its branch matches.
pub fn finalization_allowed(joined: bool, matching_branch: bool) -> (allowed: bool)
    ensures allowed == (joined && matching_branch),
{
    joined && matching_branch
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    bootstrap_git, bootstrap_git_with_timeout, committed_configuration, git_common_dir,
    require_common_dir, run, summary,
};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::process::{CommandSpec, run_process};
    use crate::start::{CheckoutIdentity, Runner};
    use serde_json::{Value, json};
    use std::collections::BTreeMap;
    use std::ffi::OsString;
    use std::fs;
    use std::os::unix::ffi::OsStringExt;
    use std::path::{Path, PathBuf};

    const CONFIG: &str = ".chrono-harness/worktree.json";

    enum Operation<'a> {
        Checkpoint { file: &'a str, wait: bool },
        Publish { branch: &'a str, revision: &'a str },
        Finalize { branch: &'a str, joined: bool },
        Stale(&'a str),
    }

    // verus-boundary 322dbdb97f4619b1e3e05d746b1d1163e59eefe7c10c283be5ed371027456516 Use bootstrap_capture's default deadline for ordinary native Git reads.
    pub(crate) fn bootstrap_git(root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
        bootstrap_git_with_timeout(root, args, None)
    }

    // verus-boundary 5bc03becc50b6235cd6728a680b76c0277c56ea266772d01e0c84a7ccf78ccd5 Bind the Git command, process capture and PATH to bootstrap_capture with the selected timeout.
    pub(crate) fn bootstrap_git_with_timeout(
        root: &Path,
        args: &[&str],
        timeout: Option<u64>,
    ) -> Result<Vec<u8>, String> {
        super::bootstrap_capture(timeout, |timeout_seconds| {
            let bootstrap = CommandSpec {
                program: "git".into(),
                args: args.iter().map(|arg| (*arg).to_owned()).collect(),
                env: BTreeMap::from([(
                    "PATH".into(),
                    std::env::var("PATH").map_err(|e| e.to_string())?,
                )]),
                timeout_seconds,
                output_limit_bytes: 1024 * 1024,
            };
            let result = run_process(root, &bootstrap, &[])?;
            Ok((result.exit_code, result.stdout_bytes, result.stderr))
        })
    }

    // verus-boundary c0dcaa48519a96633daa80aa67563de05f719be80234699ddf7b8893e6dd72c9 Use common_args for Git invocation, strip one record newline and canonicalize the native OS path.
    pub(crate) fn git_common_dir(root: &Path, target: Option<&str>) -> Result<PathBuf, String> {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        let args = super::common_args(target);
        let common = bootstrap_git(root, &args)?;
        let path = common
            .strip_suffix(b"\n")
            .ok_or("invalid Git common directory")?;
        Path::new(OsStr::from_bytes(path))
            .canonicalize()
            .map_err(|e| e.to_string())
    }

    // verus-boundary bfa33d560000cb4ffe59f99ad42560851b7c5e2cd3a1c4a393168762243267e2 Use anchor_mode on native options and common_dir_exit on the two independently canonicalized paths after excluding Git environment overrides.
    pub(crate) fn require_common_dir(args: &[String]) -> crate::CliOutput {
        let invalid = |reason: &str, detail: &str| crate::CliOutput {
            exit_code: 2,
            stdout: String::new(),
            stderr: format!("{}\n", json!({"reason":reason, "detail":detail})),
        };
        let [source, anchor, path, target] = args else {
            return invalid(
                "usage",
                "expected --anchor CHECKOUT or --common-dir DIR followed by --path TARGET",
            );
        };
        let Some(checkout) = super::anchor_mode(source, path) else {
            return invalid(
                "usage",
                "expected --anchor CHECKOUT or --common-dir DIR followed by --path TARGET",
            );
        };
        // Both Git observations must describe the supplied directories.
        for name in [
            "GIT_DIR",
            "GIT_COMMON_DIR",
            "GIT_WORK_TREE",
            "GIT_INDEX_FILE",
        ] {
            if std::env::var_os(name).is_some() {
                return invalid("environment", name);
            }
        }
        let anchor = Path::new(anchor);
        let expected = if checkout {
            git_common_dir(anchor, None)
        } else if anchor.is_dir() {
            anchor.canonicalize().map_err(|e| e.to_string())
        } else {
            Err("expected a directory".into())
        };
        let expected = match expected {
            Ok(expected) => expected,
            Err(e) => return invalid("anchor", &e),
        };
        let target = Path::new(target);
        if !target.is_dir() {
            return invalid("path", "target directory is unavailable");
        }
        let target = match std::path::absolute(target) {
            Ok(target) => target,
            Err(e) => return invalid("path", &e.to_string()),
        };
        let Some(target) = target.to_str() else {
            return invalid("encoding", "target path must be UTF-8");
        };
        // Resolve Git in the independent anchor for both invocations. A relative PATH
        // entry in an unchecked target must never select the observation program.
        let actual = match git_common_dir(anchor, Some(target)) {
            Ok(actual) => actual,
            Err(e) => return invalid("repository", &e),
        };
        let code = crate::facts::common_dir_exit(
            actual.as_os_str().as_encoded_bytes(),
            expected.as_os_str().as_encoded_bytes(),
        );
        let (Some(actual), Some(expected)) = (actual.to_str(), expected.to_str()) else {
            return invalid("encoding", "common directory paths must be UTF-8");
        };
        crate::CliOutput {
            exit_code: code,
            stdout: format!(
                "{}\n",
                json!({"common_dir":actual, "expected_common_dir":expected})
            ),
            stderr: String::new(),
        }
    }

    // verus-boundary 2c441706d5b286bc17f3c4b41ddbdcda6f6af969e402a328c7fa1e75750af08c Read the committed HEAD policy blob through bootstrap_git and pass its bytes to the native configuration parser.
    pub(crate) fn committed_configuration(root: &Path) -> Result<(crate::Config, Vec<u8>), String> {
        // A checkpoint may include edits to its own configuration.
        let bytes = bootstrap_git(
            root,
            &[
                "--no-replace-objects",
                "cat-file",
                "blob",
                &format!("HEAD:{CONFIG}"),
            ],
        )
        .map_err(|error| format!("could not read committed worktree policy: {error}"))?;
        crate::parse_configuration(bytes)
    }

    // verus-boundary 96d3e485a7c3df74e04803379542b7efbcc32475ab5823a1a543a2cf747bd348 Use summary_success on the reported status before projecting checkpoint or publication JSON and rendering native refusal diagnostics.
    pub(crate) fn summary(args: &[String]) -> crate::CliOutput {
        let failure = match run_with_options(args, true) {
            Ok(report) if super::summary_success(report["status"].as_str()) => {
                let fields: &[&str] = if report["event"] == "worktree_checkpoint" {
                    &["event", "status", "branch", "parent", "commit"]
                } else {
                    &[
                        "event",
                        "status",
                        "remote",
                        "endpoint",
                        "branch",
                        "required_commit",
                        "observed_tip",
                        "relation",
                    ]
                };
                let receipt: serde_json::Map<String, Value> = fields
                    .iter()
                    .map(|&name| (name.to_owned(), report[name].clone()))
                    .collect();
                return crate::CliOutput {
                    exit_code: 0,
                    stdout: format!("{}\n", Value::Object(receipt)),
                    stderr: String::new(),
                };
            }
            Ok(report) => report["error"]
                .as_str()
                .unwrap_or("worktree operation failed")
                .to_owned(),
            Err(error) => error,
        };
        let reason = match failure.as_str() {
            "checkpoint requires an attached branch" => "checkpoint_current_branch_required",
            "unmerged index" => "unmerged_index",
            "publication branch differs from current checkout" => "publication_branch_mismatch",
            "publication commit is outside the current branch" => {
                "publication_commit_outside_branch"
            }
            other => other,
        };
        crate::CliOutput {
            exit_code: 73,
            stdout: String::new(),
            stderr: format!("WORKTREE_RETAINED {reason}\n"),
        }
    }

    // verus-boundary e238204909211e3e0e0b34a690b3e49899fdf58694ce46ee8c883fbd77d9f387 Invoke the native publication dispatcher with the ordinary branch check before any snapshot.
    pub(crate) fn run(args: &[String]) -> Result<Value, String> {
        run_with_options(args, false)
    }

    // verus-boundary b38eb02bb4855c98b90cbde451ad883e6ca10952d962b2eff3630d98d393aef4 Bind native argument, inventory and lease observations to checkout_policy, checkpoint_branch, registered_checkout, publish_revision and finalize_branch under the held checkout leases.
    fn run_with_options(args: &[String], snapshot_before_refusal: bool) -> Result<Value, String> {
        let args: Vec<_> = args.iter().map(String::as_str).collect();
        let (root, operation, status) = match args.as_slice() {
            [
                "checkpoint",
                "--host-root",
                root,
                "--message-file",
                file,
                options @ ..,
            ] if options.is_empty() || options == ["--wait-for-maintenance"] => (
                root,
                Operation::Checkpoint {
                    file,
                    wait: !options.is_empty(),
                },
                "committed",
            ),
            [
                "publish",
                "--host-root",
                root,
                "--branch",
                branch,
                "--commit",
                revision,
            ] => (root, Operation::Publish { branch, revision }, "confirmed"),
            [
                "finalize",
                "--host-root",
                root,
                "--branch",
                branch,
                "--writers-joined",
                joined @ ("0" | "1"),
            ] => (
                root,
                Operation::Finalize {
                    branch,
                    joined: *joined == "1",
                },
                "confirmed",
            ),
            ["mark-stale", "--host-root", root, "--path", target] => {
                (root, Operation::Stale(target), "stale")
            }
            _ => return Err("invalid host publication arguments".into()),
        };
        let root = Path::new(root).canonicalize().map_err(|e| e.to_string())?;
        let (config, bytes) = committed_configuration(&root)?;
        let policy = config
            .allocation
            .clone()
            .ok_or("host allocation locks are not declared")?;
        let remote = config.remote.clone();
        let target = match &operation {
            Operation::Stale(input) if !input.is_empty() => root.join(input),
            _ => root.clone(),
        }
        .canonicalize()
        .map_err(|e| e.to_string())?;
        crate::start::with_report(
            &root,
            CONFIG,
            config,
            &bytes,
            args[0],
            status,
            |r, _, report| {
                let invoking = r.checkout_identity(&root)?;
                if !super::checkout_policy(
                    invoking.top.canonicalize().map_err(|e| e.to_string())? == root,
                    || {
                        r.blob(&root, &invoking.head, CONFIG)
                            .map(|blob| blob == bytes)
                    },
                )? {
                    return Err("invoking checkout or committed policy changed".into());
                }
                let common = invoking.common.canonicalize().map_err(|e| e.to_string())?;
                let wait = matches!(operation, Operation::Checkpoint { wait: true, .. });
                let _leases = policy.checkout_leases(&common, &target, wait)?;
                let rows = r.inventory(&root)?;
                let id = r.checkout_identity(&target)?;
                let matching = rows
                    .iter()
                    .filter(|row| row.get("worktree").is_some_and(|p| Path::new(p) == target));
                let mut matching = matching.collect::<Vec<_>>();
                if matching.len() != 1 {
                    return Err("target must be registered in the invoking repository".into());
                }
                let row = matching.pop().unwrap();
                if !super::checkpoint_branch(
                    matches!(operation, Operation::Checkpoint { .. }),
                    row.contains_key("detached"),
                    &id.branch,
                ) {
                    return Err("checkpoint requires an attached branch".into());
                }
                if !super::registered_checkout(
                    row.get("branch") == Some(&id.branch),
                    row.get("HEAD") == Some(&id.head),
                    || {
                        id.common
                            .canonicalize()
                            .map(|p| p == common)
                            .map_err(|e| e.to_string())
                    },
                    || {
                        id.top
                            .canonicalize()
                            .map(|p| p == target)
                            .map_err(|e| e.to_string())
                    },
                )? {
                    return Err("worktree registration or attachment changed".into());
                }
                let branch = id
                    .branch
                    .strip_prefix("refs/heads/")
                    .ok_or("attached branch required")?;
                match operation {
                    Operation::Checkpoint { file, .. } => {
                        if id.head != invoking.head && r.blob(&target, &id.head, CONFIG)? != bytes {
                            return Err(
                                "committed checkpoint policy changed during acquisition".into()
                            );
                        }
                        checkpoint(r, &target, &id, file, report)?;
                    }
                    Operation::Publish {
                        branch: selected,
                        revision,
                    } => {
                        super::publish_revision(
                            r,
                            branch,
                            selected,
                            "publication branch differs from current checkout".to_string(),
                            |r| {
                                let commit = r.oid(&target, &format!("{revision}^{{commit}}"))?;
                                Ok((r, commit))
                            },
                            |r, commit| {
                                publish(r, &target, &common, &remote, branch, &commit, report)
                            },
                        )?;
                    }
                    Operation::Finalize {
                        branch: selected,
                        joined,
                    } => {
                        super::finalize_branch(
                            (r, report),
                            joined,
                            branch == selected,
                            snapshot_before_refusal,
                            "finalization requires joined writers and a matching branch"
                                .to_string(),
                            "publication branch differs from current checkout".to_string(),
                            |(r, report)| {
                                let commit = checkpoint(r, &target, &id, "", report)?;
                                Ok(((r, report), commit))
                            },
                            |(r, report), commit| {
                                publish(r, &target, &common, &remote, branch, &commit, report)
                            },
                        )?;
                    }
                    Operation::Stale(_) => {
                        if rows
                            .first()
                            .and_then(|row| row.get("worktree"))
                            .is_some_and(|p| Path::new(p) == target)
                        {
                            return Err("main worktree cannot be returned".into());
                        }
                        let key = policy.stale_key(branch)?;
                        r.git(
                            &root,
                            &["config", "--local", "--replace-all", &key, &id.head],
                        )?;
                        report["event"] = json!("worktree_stale");
                        report["path"] = json!(target);
                        report["branch"] = json!(branch);
                        report["head"] = json!(id.head);
                    }
                }
                Ok(())
            },
        )
    }

    // verus-boundary ecd57df3158035160d42262a582162a62e7d6ce844c7bd7cc19c20c661fc8407 Apply save_index to observed conflicts, staging, diff and commit with the native file bytes. Observe attachment again before reporting the new HEAD.
    fn checkpoint(
        r: &mut Runner,
        path: &Path,
        id: &CheckoutIdentity,
        file: &str,
        report: &mut Value,
    ) -> Result<String, String> {
        let message = if file.is_empty() {
            b"Checkpoint working tree before publication\n".to_vec()
        } else {
            let message_path = path.join(file);
            fs::read(&message_path)
                .map_err(|error| format!("{}: {error}", message_path.display()))?
        };
        let unmerged = !r.git(path, &["ls-files", "--unmerged", "-z"])?.is_empty();
        let status = super::save_index(
            &mut *r,
            unmerged,
            "unmerged index".to_owned(),
            |r| {
                r.git(path, &["add", "-A", "--", "."])?;
                Ok(r)
            },
            |r| {
                let diff = r.command(path, &["diff", "--cached", "--quiet", "--exit-code"])?;
                Ok((r, diff.exit_code, diff.stderr))
            },
            |r| {
                let result = r.input(path, &["commit", "-F", "-"], &message)?;
                super::git_bytes(result.exit_code, (), result.stderr)
                    .map_err(|e| format!("Git commit failed: {e}"))
            },
            |detail| format!("Git index comparison failed: {detail}"),
        )?;
        let after = r.checkout_identity(path)?;
        if after.branch != id.branch {
            return Err("checkout branch changed during checkpoint".into());
        }
        report["event"] = json!("worktree_checkpoint");
        report["checkpoint"] = json!(status);
        report["commit"] = json!(after.head);
        report["parent"] = json!(id.head);
        report["branch"] = json!(id.branch);
        Ok(after.head)
    }

    // verus-boundary dcb7d2ec9db2ad6f6813b5f79dd19b204ede6cf59c1a5bfdae39aaee6f8fae29 Normalize the local file URL authority and use decode_path on its absolute path bytes before native OsString conversion.
    fn file_url_path(url: &str) -> Result<PathBuf, String> {
        let path = url.strip_prefix("file://").ok_or("expected file URL")?;
        let path = path
            .strip_prefix("localhost/")
            .map(|p| format!("/{p}"))
            .unwrap_or_else(|| path.to_string());
        if !path.starts_with('/') {
            return Err("file remote must be local".into());
        }
        let decoded =
            super::decode_path(path.as_bytes()).map_err(|_| "invalid file remote encoding")?;
        Ok(OsString::from_vec(decoded).into())
    }

    // verus-boundary 9e15fafee8a08e2b2fb7541ee4bf99496a2012d6269ee5472cbcd9b42971a1a1 Use unique_endpoint, endpoint_form and distinct_repository to select one native push URL and reject a local repository alias after canonicalization.
    fn endpoint(
        r: &mut Runner,
        path: &Path,
        common: &Path,
        remote: &str,
    ) -> Result<String, String> {
        let urls = r.text(
            path,
            &["remote", "get-url", "--push", "--all", "--", remote],
        )?;
        let mut lines = urls.lines();
        let url = super::unique_endpoint(lines.next(), lines.next().is_some())?;
        let local = match super::endpoint_form(
            url.starts_with("file://"),
            url.contains(':'),
            url.starts_with('/'),
            url.starts_with("./"),
            url.starts_with("../"),
        ) {
            Some(true) => Some(file_url_path(url)?),
            Some(false) => Some(path.join(url)),
            None => None,
        };
        if let Some(local) = local {
            let local = local.canonicalize().map_err(|e| e.to_string())?;
            let git_common = r.text(
                &local,
                &["rev-parse", "--path-format=absolute", "--git-common-dir"],
            )?;
            let same = Path::new(git_common.trim_end())
                .canonicalize()
                .map_err(|e| e.to_string())?
                == common;
            return super::distinct_repository(
                same,
                "publication remote is the local repository".into(),
                || {
                    local
                        .into_os_string()
                        .into_string()
                        .map_err(|_| "non-UTF8 remote".into())
                },
            );
        }
        Ok(url.to_owned())
    }

    // verus-boundary de5eb7396151a61e3fd14667a89a596727942b57394e78e566e60ba1067ee9c8 Bind ls-remote status to observation and decoded UTF-8 to advertised_oid before copying the accepted prefix.
    fn remote_tip(
        r: &mut Runner,
        path: &Path,
        url: &str,
        reference: &str,
    ) -> Result<Option<String>, String> {
        let observed = r.command(
            path,
            &["ls-remote", "--exit-code", "--heads", "--", url, reference],
        )?;
        if !super::observation(observed.exit_code, observed.stdout_bytes.is_empty(), || {
            format!("remote observation failed: {}", observed.stderr)
        })? {
            return Ok(None);
        }
        let output = String::from_utf8(observed.stdout_bytes).map_err(|e| e.to_string())?;
        let oid = super::advertised_oid(output.as_bytes(), reference.as_bytes())?;
        Ok(Some(output[..oid.len()].to_owned()))
    }

    // verus-boundary 13f2af795e0336e059639a5092623701ff2355e36adf89eae014bbe0d3eddb16 Interpret the native merge-base exit and original stderr via ancestry.
    fn ancestor(r: &mut Runner, path: &Path, commit: &str, tip: &str) -> Result<bool, String> {
        let result = r.command(path, &["merge-base", "--is-ancestor", commit, tip])?;
        super::ancestry(result.exit_code, || {
            format!("Git ancestry observation failed: {}", result.stderr)
        })
    }

    // verus-boundary 317ae5257d616ccb2ddf7479b476b1aac537d36961c660a7494a3ab57a3225fe Use retains_commit for equal tips or an ordered fetch and ancestry check of the observed remote commit.
    fn retained(
        r: &mut Runner,
        path: &Path,
        url: &str,
        reference: &str,
        commit: &str,
    ) -> Result<Option<String>, String> {
        let Some(tip) = remote_tip(r, path, url, reference)? else {
            return Ok(None);
        };
        let retained = super::retains_commit(
            &mut *r,
            tip == commit,
            |r| {
                r.git(
                    path,
                    &[
                        "fetch",
                        "--no-write-fetch-head",
                        "--no-tags",
                        "--",
                        url,
                        &tip,
                    ],
                )?;

                Ok(r)
            },
            |r| ancestor(r, path, commit, &tip),
        )?;
        Ok(retained.then_some(tip))
    }

    // verus-boundary 514ee33607bca837696ffd66175c7e4f7246d0337c4d2d4c70bb27a36ea64f76 Bind the native reference and endpoint to confirm_tip after ancestry validation. Report retained_relation only on a confirmed observation.
    fn publish(
        r: &mut Runner,
        path: &Path,
        common: &Path,
        remote: &str,
        branch: &str,
        commit: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        let reference = format!("refs/heads/{branch}");
        r.git(path, &["check-ref-format", &reference])?;
        if !ancestor(r, path, commit, "HEAD")? {
            return Err("publication commit is outside the current branch".into());
        }
        let url = endpoint(r, path, common, remote)?;
        let prior = retained(r, path, &url, &reference, commit);
        let tip = super::confirm_tip(
            &mut *r,
            prior,
            |r| {
                r.git(
                    path,
                    &["push", "--", &url, &format!("{commit}:{reference}")],
                )?;
                Ok(r)
            },
            |r| retained(r, path, &url, &reference, commit),
            "remote does not retain the published commit".to_string(),
        )?;
        report["event"] = json!("worktree_publication");
        report["remote"] = json!(remote);
        report["endpoint"] = json!(url);
        report["branch"] = json!(branch);
        report["required_commit"] = json!(commit);
        report["observed_tip"] = json!(tip);
        report["relation"] = json!(super::retained_relation(tip == commit));
        Ok(())
    }
}
