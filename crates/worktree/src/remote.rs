//! Explicit remote branch disposal with saved-work checks and an exact push lease.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub open spec fn same_text(value: Option<&str>, expected: &str) -> bool {
    match value { Some(observed) => observed@ == expected@, None => false }
}

pub fn single_endpoint(first: Option<&str>, second: Option<&str>, expected: &str) -> (ok: bool)
    ensures ok == (same_text(first, expected) && second.is_none()),
{
    match first { Some(url) => url == expected && second.is_none(), None => false }
}

pub struct Advertised<'a> {
    pub branch: Option<&'a str>,
    pub target: Option<&'a str>,
}

/// The Git observation is UTF-8 and its object ID has already passed full_oid.
pub fn record_ref<'a>(seen: Advertised<'a>, oid: &'a str, name: &str, branch: &str, target: &str)
    -> (out: Result<Advertised<'a>, &'static str>)
    requires branch@ != target@,
    ensures match out {
        Ok(next) => (name@ == branch@ && seen.branch.is_none() && next.branch == Some(oid) && next.target == seen.target)
            || (name@ == target@ && seen.target.is_none() && next.target == Some(oid) && next.branch == seen.branch),
        Err(reason) => reason == "unexpected or duplicate remote ref observation" &&
            ((name@ != branch@ && name@ != target@) || (name@ == branch@ && seen.branch.is_some())
             || (name@ == target@ && seen.target.is_some())),
    },
{
    if name == branch && seen.branch.is_none() {
        Ok(Advertised { branch: Some(oid), target: seen.target })
    } else if name == target && seen.target.is_none() {
        Ok(Advertised { branch: seen.branch, target: Some(oid) })
    } else {
        Err("unexpected or duplicate remote ref observation")
    }
}

pub fn retained_branch<'a>(seen: Advertised<'a>, expected: &str)
    -> (out: Result<Option<&'a str>, &'static str>)
    ensures if same_text(seen.target, expected) {
        out == Ok::<Option<&str>, &'static str>(seen.branch)
    } else {
        out == Err::<Option<&str>, &'static str>("remote target does not match retained commit")
    },
{
    match seen.target {
        Some(oid) if oid == expected => Ok(seen.branch),
        _ => Err("remote target does not match retained commit"),
    }
}

pub fn already_absent(observed: Option<&str>, head: &str, retry: bool) -> (out: Result<bool, &'static str>)
    ensures if same_text(observed, head) { out == Ok::<bool, &'static str>(false) }
        else if observed.is_none() && retry { out == Ok::<bool, &'static str>(true) }
        else { out == Err::<bool, &'static str>("remote branch changed or absent without an explicit retry plan") },
{
    match observed {
        None if retry => Ok(true),
        Some(oid) if oid == head => Ok(false),
        _ => Err("remote branch changed or absent without an explicit retry plan"),
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c22eb9a05594d086c843ec9d26fc836b8379d0e6ca1186c3a80d1c31c406e61d Supply native Git lines to advertised_refs and own the resulting borrowed branch OID.
pub fn read_advertisement(
    text: &str,
    branch: &str,
    target: &str,
    retained: &str,
) -> Result<Option<String>, String> {
    let seen = Advertised {
        branch: None,
        target: None,
    };
    Ok(
        policy::advertised_refs(&mut GitLines(text.lines()), seen, branch, target, retained)?
            .map(str::to_owned),
    )
}

#[cfg(not(verus_keep_ghost))]
struct GitLines<'a>(std::str::Lines<'a>);

#[cfg(not(verus_keep_ghost))]
impl<'a> policy::RefLines<'a> for GitLines<'a> {
    // verus-boundary a57508357b3b21f195db3a4d96d87d504bd60b2a732f90441aeef5ac41917b7f Read one native line and split on the first tab, supplying the byte-level valid_git_oid result.
    fn next_ref(&mut self) -> Option<Option<(&'a str, &'a str, bool)>> {
        self.0.next().map(|line| {
            line.split_once('\t')
                .map(|(oid, name)| (oid, name, facts::valid_git_oid(oid.as_bytes())))
        })
    }
}

#[cfg(not(verus_keep_ghost))]
use crate::registration::Registrations;
#[cfg(not(verus_keep_ghost))]
use crate::{facts, verified_lifecycle as policy};
#[cfg(not(verus_keep_ghost))]
use crate::{
    maintenance::{Retention, saved_commit},
    start::Runner,
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Cleanup {
    pub(crate) head: String,
    pub(crate) retained_commit: String,
    pub(crate) branch: String,
    pub(crate) expected_url: String,
    pub(crate) retained_ref: String,
    pub(crate) retention: Retention,
    pub(crate) allow_absent_ref: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Cleanup {
    // verus-boundary b06e0d275b5f767b787404522616d221b0308a27a60fb988832ac138388a5c44 Forward the pinned commit expression, saved head and retention mode to the Git saved-work check.
    fn saved(&self, r: &mut Runner, root: &Path) -> Result<(), String> {
        // The remote target is bound by observed(); only the pinned commit is local.
        saved_commit(
            r,
            root,
            &self.head,
            &format!("{}^{{commit}}", self.retained_commit),
            &self.retained_commit,
            &self.retention,
        )
    }

    // verus-boundary 1ab3cf8790d2fec9dae5bd479162ac7128008d2748dc5a5bdaf1ecfdd02befdd Supply Git ref format results, workflow JSON, prefix and URL observations to remote_target and remote_admission and bind the native dispatcher and report.
    pub(crate) fn execute(
        &self,
        r: &mut Runner,
        root: &Path,
        registrations: &Registrations,
        report: &mut Value,
        stable: impl Fn() -> Result<(), String>,
    ) -> Result<(), String> {
        report["remote_branch_removed"] = json!(false);
        report["remote_branch_removal"] = json!("not-attempted");
        let branch_ref = policy::remote_target(Some(&self.branch))?;
        r.git(root, &["check-ref-format", &branch_ref])?;
        r.git(root, &["check-ref-format", &self.retained_ref])?;
        let workflow = registrations.workflow();
        let target = policy::remote_target(workflow["target_branch"].as_str())?;
        let matches_prefix = |key: &str| {
            workflow[key]
                .as_str()
                .is_some_and(|p| self.branch.starts_with(p))
        };
        policy::remote_admission(
            &branch_ref,
            &self.retained_ref,
            &target,
            matches_prefix("feature_prefix"),
            matches_prefix("integration_prefix"),
            &self.expected_url,
            self.expected_url.starts_with('-'),
            self.expected_url.contains(['\0', '\n', '\r']),
        )?;
        report["remote"] = json!(r.config.remote);
        report["remote_url"] = json!(self.expected_url);
        report["branch_ref"] = json!(self.branch);
        report["head"] = json!(self.head);
        report["retained_ref"] = json!(self.retained_ref);
        report["retained_commit"] = json!(self.retained_commit);
        let remote = r.config.remote.clone();
        let selection = RemoteSelection {
            remote: &remote,
            endpoint: &self.expected_url,
            branch_ref: &branch_ref,
            retained_ref: &self.retained_ref,
            retained: &self.retained_commit,
            head: &self.head,
            retry_absent: self.allow_absent_ref,
        };
        selection.run(report, |check| match check {
            RemoteCheck::Git(argv) => r.git(root, argv),
            RemoteCheck::Saved => self.saved(r, root).map(|()| Vec::new()),
            RemoteCheck::Stable => stable().map(|()| Vec::new()),
        })?;

        Ok(())
    }
}

/// Git dispatch and the caller's existing saved-work and plan checks.
#[cfg(not(verus_keep_ghost))]
pub enum RemoteCheck<'a> {
    Git(&'a [&'a str]),
    Saved,
    Stable,
}

#[cfg(not(verus_keep_ghost))]
pub struct RemoteSelection<'a> {
    pub remote: &'a str,
    pub endpoint: &'a str,
    pub branch_ref: &'a str,
    pub retained_ref: &'a str,
    pub retained: &'a str,
    pub head: &'a str,
    pub retry_absent: bool,
}

#[cfg(not(verus_keep_ghost))]
impl RemoteSelection<'_> {
    // verus-boundary df77424f85d058ab8254d8c01f71e762212bdff37db94e2198e8a6af07515180 Decode Git get-url output and pass its first two lines to remote_endpoint.
    fn endpoint(
        &self,
        run: &mut impl FnMut(RemoteCheck) -> Result<Vec<u8>, String>,
    ) -> Result<(), String> {
        let bytes = run(RemoteCheck::Git(&[
            "remote",
            "get-url",
            "--push",
            "--all",
            self.remote,
        ]))?;
        let text = std::str::from_utf8(&bytes).map_err(|_| "Git output is not UTF-8")?;
        let mut lines = text.lines();
        policy::remote_endpoint(lines.next(), lines.next(), self.endpoint)
    }

    // verus-boundary 6d2e319d650971bddba93bcf94557f5d8c9b08de6e2e10132fe339f4a2c96740 Request the two named refs at the pinned endpoint and decode Git output for read_advertisement.
    fn observed(
        &self,
        run: &mut impl FnMut(RemoteCheck) -> Result<Vec<u8>, String>,
    ) -> Result<Option<String>, String> {
        let bytes = run(RemoteCheck::Git(&[
            "ls-remote",
            "--symref",
            "--",
            self.endpoint,
            self.branch_ref,
            self.retained_ref,
        ]))?;
        let text = std::str::from_utf8(&bytes).map_err(|_| "Git output is not UTF-8")?;
        read_advertisement(text, self.branch_ref, self.retained_ref, self.retained)
    }

    // verus-boundary 69a5fabc02ca5bc51d261ed3cad03fdc074d3b5712f071c01d1b479b70808ea5 Bind remote_cleanup steps to native Git and saved-work checks, deletion_args and JSON report writes.
    pub fn run(
        &self,
        report: &mut Value,
        mut run: impl FnMut(RemoteCheck) -> Result<Vec<u8>, String>,
    ) -> Result<(), String> {
        use policy::RemoteStep;
        let (removed, status) = policy::remote_cleanup(
            (&mut run, &mut *report),
            self.head,
            self.retry_absent,
            |(run, report), step| {
                match step {
                    RemoteStep::Endpoint => self.endpoint(run)?,
                    RemoteStep::Saved => {
                        run(RemoteCheck::Saved)?;
                    }
                    RemoteStep::Stable => {
                        run(RemoteCheck::Stable)?;
                    }
                    RemoteStep::Push(attempt) => {
                        let (lease, deletion) = policy::deletion_args(self.branch_ref, self.head);
                        report["remote_branch_removal"] = json!(attempt);
                        run(RemoteCheck::Git(&[
                            "push",
                            "--porcelain",
                            "--no-follow-tags",
                            "--recurse-submodules=no",
                            &lease,
                            "--",
                            self.endpoint,
                            &deletion,
                        ]))?;
                    }
                }
                Ok((run, report))
            },
            |(run, report)| {
                let observed = self.observed(run)?;
                Ok(((run, report), observed))
            },
        )?;
        report["remote_branch_removed"] = json!(removed);
        report["remote_branch_removal"] = json!(status);
        Ok(())
    }
}
