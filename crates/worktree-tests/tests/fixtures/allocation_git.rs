//! Process-boundary fixture for allocation and default-branch synchronization.

#[cfg(not(verus_keep_ghost))]
use std::{
    env, fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

#[cfg(not(verus_keep_ghost))]
const DEV: &str = "refs/heads/dev";
#[cfg(not(verus_keep_ghost))]
const UPSTREAM: &str = "refs/remotes/upstream/dev";

use vstd::prelude::*;

verus! {
fn lane(branch: &str) -> (accepted: bool)
    ensures accepted == (branch@ == "lane/math/first"@
        || branch@ == "lane/math/second"@
        || branch@ == "lane/math/next"@
        || branch@ == "lane/math/broken"@
        || branch@ == "lane/math/independent"@
        || branch@ == "lane/math/plain"@),
{
    branch == "lane/math/first"
        || branch == "lane/math/second"
        || branch == "lane/math/next"
        || branch == "lane/math/broken"
        || branch == "lane/math/independent"
        || branch == "lane/math/plain"
}
}

#[cfg(not(verus_keep_ghost))]
fn head(admin: &Path) -> String {
    let pointer = fs::read_to_string(admin.join("HEAD")).unwrap();
    pointer
        .trim_end()
        .strip_prefix("ref: ")
        .unwrap_or("HEAD")
        .to_owned()
}

#[cfg(not(verus_keep_ghost))]
fn oid(common: &Path, reference: &str) -> String {
    fs::read_to_string(common.join(reference))
        .unwrap()
        .trim_end()
        .to_owned()
}

#[cfg(not(verus_keep_ghost))]
fn new_ref(common: &Path, reference: &str, value: &str) {
    let path = common.join(reference);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    let mut file = fs::File::create_new(path).unwrap();
    writeln!(file, "{value}").unwrap();
}

#[cfg(not(verus_keep_ghost))]
fn checkout(common: &Path, worktree: &Path, revision: &str) {
    let pin = common.join("fixture-commits").join(revision).join("pin");
    fs::copy(pin, worktree.join("pin")).unwrap();
}

#[cfg(not(verus_keep_ghost))]
fn run_hook(common: &Path, admin: &Path, old: &str, new: &str) -> ExitCode {
    let hook = common.join("hooks/post-checkout");
    if !hook.exists() {
        return ExitCode::SUCCESS;
    }
    fs::write(
        admin.join("fixture-post-checkout"),
        format!("{old}\n{new}\n1\n"),
    )
    .unwrap();
    match fs::read_to_string(hook).unwrap().as_str() {
        "require-attribution" if admin.join("agent-state.json").is_file() => ExitCode::SUCCESS,
        "require-attribution" => {
            eprintln!("post-checkout: missing agent-state.json");
            ExitCode::from(79)
        }
        "fail" => {
            eprintln!("post-checkout: fixture failure");
            ExitCode::from(78)
        }
        other => panic!("unexpected fixture hook: {other:?}"),
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let bin = PathBuf::from(env::var_os("PATH").unwrap());
    let base = bin.parent().unwrap().to_owned();
    let failure = base.join("fixture-error");
    let report_panic = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let _ = fs::write(&failure, info.to_string());
        report_panic(info);
    }));

    let cwd = env::current_dir().unwrap();
    let source = base.join("source");
    let common = source.join(".git");
    let primary = cwd == source;
    let admin = if primary {
        common.clone()
    } else {
        assert_eq!(cwd.parent(), Some(base.as_path()));
        let admin = common.join("worktrees").join(cwd.file_name().unwrap());
        assert_eq!(
            fs::read_to_string(admin.join("gitdir")).unwrap().trim_end(),
            cwd.join(".git").to_str().unwrap()
        );
        admin
    };
    let mut stdin = Vec::new();
    io::stdin().read_to_end(&mut stdin).unwrap();
    let args: Vec<_> = env::args().skip(1).collect();
    let args: Vec<_> = args.iter().map(String::as_str).collect();
    assert!(stdin.is_empty(), "unexpected stdin for {args:?}: {stdin:?}");
    if args == ["--version"] && primary {
        println!("git version 2.47.0");
        return ExitCode::SUCCESS;
    }
    let ["--no-replace-objects", args @ ..] = args.as_slice() else {
        panic!("unexpected Git command in {cwd:?}: {args:?}");
    };
    let dev = oid(&common, DEV);
    let scenario = fs::read_to_string(common.join("fixture-sync-case")).unwrap_or_default();
    match args {
        ["rev-parse", "--path-format=absolute", "--git-common-dir"] if primary => {
            println!("{}", common.display());
        }
        ["cat-file", "blob", "HEAD:.chrono-harness/worktree.json"] if primary => {
            io::stdout()
                .write_all(
                    &fs::read(
                        common
                            .join("fixture-commits")
                            .join(oid(&common, &head(&admin)))
                            .join("worktree.json"),
                    )
                    .unwrap(),
                )
                .unwrap();
        }
        [
            "rev-parse",
            "--show-toplevel",
            "--git-common-dir",
            "--absolute-git-dir",
            "HEAD",
            "--symbolic-full-name",
            "HEAD",
        ] => {
            let reference = head(&admin);
            let shared = if primary { Path::new(".git") } else { &common };
            println!(
                "{}\n{}\n{}\n{}\n{reference}",
                cwd.display(),
                shared.display(),
                admin.display(),
                oid(&common, &reference)
            );
        }
        ["show", revision] if primary => {
            let (rev, object) = match revision.split_once(':') {
                Some((rev, "pin")) => (rev, "pin"),
                Some((rev, ".chrono-harness/worktree.json")) if rev == dev => {
                    (rev, "worktree.json")
                }
                _ => panic!("unexpected immutable input: {revision}"),
            };
            io::stdout()
                .write_all(
                    &fs::read(common.join("fixture-commits").join(rev).join(object)).unwrap(),
                )
                .unwrap();
        }
        ["worktree", "list", "--porcelain", "-z"] if primary => {
            print_row(&source, &common, &common);
            let mut attachments: Vec<_> = fs::read_dir(common.join("worktrees"))
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .collect();
            attachments.sort();
            for attachment in attachments {
                let pointer = fs::read_to_string(attachment.join("gitdir")).unwrap();
                let path = Path::new(pointer.trim_end()).parent().unwrap();
                print_row(path, &common, &attachment);
            }
        }
        ["remote"] if primary && common.join("fixture-upstream").is_file() => println!("upstream"),
        [
            "fetch",
            "--no-tags",
            "--no-write-fetch-head",
            "--",
            "upstream",
            "+refs/heads/dev:refs/remotes/upstream/dev",
        ] if primary && common.join("fixture-upstream").is_file() => {
            let tip = fs::read_to_string(common.join("fixture-upstream")).unwrap();
            new_ref(&common, UPSTREAM, tip.trim_end());
            eprintln!(
                "From {}\n * [new branch]      dev -> upstream/dev",
                source.display()
            );
        }
        ["ls-remote", "--symref", "--", "upstream", "HEAD"] if primary => {
            assert!(!scenario.is_empty() && scenario != "disabled");
            if scenario == "offline" {
                eprintln!("fixture: remote unavailable");
                return ExitCode::from(128);
            }
            let fetched = common.join(UPSTREAM).is_file();
            let branch = if fetched && scenario == "renamed-default" {
                "refs/heads/trunk"
            } else {
                DEV
            };
            let tip = if fetched && scenario == "remote-moved" {
                "cccccccccccccccccccccccccccccccccccccccc".into()
            } else {
                oid(&common, "fixture-upstream")
            };
            println!("ref: {branch}\tHEAD\n{tip}\tHEAD");
            if scenario == "behind" {
                println!(
                    "ref: refs/remotes/other/topic\trefs/remotes/other/HEAD\n{tip}\trefs/remotes/other/HEAD"
                );
            }
        }
        [
            "for-each-ref",
            "--format=%(refname)%09%(objectname)%09%(symref)",
            "--",
            DEV,
        ] if primary => {
            let target = if scenario == "symbolic" {
                "refs/heads/other"
            } else {
                ""
            };
            println!("{DEV}\t{dev}\t{target}");
        }
        ["merge-base", "--is-ancestor", old, new]
            if primary && *old == dev && *new == oid(&common, UPSTREAM) =>
        {
            if scenario == "diverged" {
                return ExitCode::from(1);
            }
        }
        ["ls-files", "-v", "-z"] if primary => {
            let flag = if scenario == "assume-unchanged" {
                "h"
            } else {
                "H"
            };
            print!("{flag} pin\0");
        }
        [
            "-c",
            "core.fsmonitor=false",
            "status",
            "--porcelain=v1",
            "-z",
            "--untracked-files=all",
            "--ignore-submodules=none",
        ] if primary => {
            if fs::read(cwd.join("pin")).unwrap() == b"local edits" {
                print!(" M pin\0");
            }
        }
        [
            "-c",
            "submodule.recurse=false",
            "merge",
            "--ff-only",
            "--no-squash",
            "--no-autostash",
            "--no-overwrite-ignore",
            target,
        ] if primary => {
            assert_eq!(head(&admin), DEV);
            assert_eq!(*target, oid(&common, UPSTREAM));
            if scenario == "ignored-collision" {
                eprintln!("fixture: ignored file would be overwritten");
                return ExitCode::from(1);
            }
            if scenario == "commit-changed" {
                // Simulate a concurrent writer restoring the previous commit before readback.
                return ExitCode::SUCCESS;
            }
            assert!(matches!(scenario.as_str(), "behind" | "unchecked"));
            fs::write(common.join(DEV), format!("{target}\n")).unwrap();
            checkout(&common, &cwd, target);
        }
        [
            "fetch",
            "--no-tags",
            "--no-prune",
            "--no-recurse-submodules",
            "--no-write-fetch-head",
            "--no-auto-maintenance",
            "--refmap=",
            "--",
            "upstream",
            "refs/heads/dev:refs/remotes/upstream/dev",
        ] if primary => {
            assert!(!matches!(
                scenario.as_str(),
                "current" | "disabled" | "offline"
            ));
            new_ref(&common, UPSTREAM, &oid(&common, "fixture-upstream"));
        }
        [
            "-c",
            "submodule.recurse=false",
            "switch",
            "--no-guess",
            "--no-overwrite-ignore",
            "--",
            "dev",
        ] if primary => {
            assert!(matches!(
                scenario.as_str(),
                "unchecked" | "matching" | "branch-changed" | "dirty-hook"
            ));
            assert_eq!(head(&admin), "refs/heads/other");
            fs::write(admin.join("HEAD"), format!("ref: {DEV}\n")).unwrap();
            checkout(&common, &cwd, &dev);
            if scenario == "branch-changed" {
                fs::write(admin.join("HEAD"), "ref: refs/heads/other\n").unwrap();
            } else if scenario == "dirty-hook" {
                fs::write(cwd.join("pin"), "local edits").unwrap();
            }
        }
        ["rev-parse", "--verify", "--end-of-options", DEV] if primary => println!("{dev}"),
        ["check-ref-format", reference] if primary => {
            assert!(*reference == DEV || reference.strip_prefix("refs/heads/").is_some_and(lane));
        }
        [
            "rev-parse",
            "--symbolic-full-name",
            "--verify",
            "--end-of-options",
            revision,
        ] if primary => match *revision {
            "dev" => println!("{DEV}"),
            "upstream/dev" if common.join(UPSTREAM).is_file() => println!("{UPSTREAM}"),
            revision if revision == dev => {}
            _ => panic!("unexpected symbolic revision: {revision}"),
        },
        ["rev-parse", "--verify", "--end-of-options", revision] if primary => {
            let base = revision.strip_suffix("^{commit}").unwrap();
            match base {
                "upstream/dev" | UPSTREAM => println!("{}", oid(&common, UPSTREAM)),
                "dev" => println!("{dev}"),
                other if other == dev => println!("{dev}"),
                _ => panic!("unexpected base revision: {revision}"),
            }
        }
        ["show-ref", "--verify", "--quiet", reference] if primary => {
            assert!(reference.strip_prefix("refs/heads/").is_some_and(lane));
            return ExitCode::from(u8::from(!common.join(reference).exists()));
        }
        ["worktree", "add", add @ ..] if primary => {
            assert_eq!(
                env::var("GIT_CONFIG_PARAMETERS").unwrap(),
                "'core.fsmonitor'='true' 'core.fsmonitor'='false'"
            );
            let (branch, path, start, no_checkout) = match add {
                ["-b", "lane/math/first", "--", path, UPSTREAM]
                    if common.join(UPSTREAM).is_file() =>
                {
                    ("lane/math/first", *path, UPSTREAM, false)
                }
                [
                    "--no-checkout",
                    "-b",
                    branch @ ("lane/math/first" | "lane/math/broken" | "lane/math/independent"),
                    "--",
                    path,
                    DEV,
                ] if !common.join("fixture-upstream").is_file() => (*branch, *path, DEV, true),
                ["-b", "lane/math/plain", "--", path, DEV] => {
                    ("lane/math/plain", *path, DEV, false)
                }
                _ => panic!("unexpected worktree add: {add:?}"),
            };
            let reference = format!("refs/heads/{branch}");
            let path = Path::new(path);
            let destination = match branch {
                "lane/math/first" => "topic",
                _ => branch.strip_prefix("lane/math/").unwrap(),
            };
            assert_eq!(path, base.join(destination));
            assert_eq!(fs::read_dir(path).unwrap().count(), 0);
            let revision = oid(&common, start);
            new_ref(&common, &reference, &revision);
            let attachment = common.join("worktrees").join(path.file_name().unwrap());
            fs::create_dir(&attachment).unwrap();
            fs::write(
                path.join(".git"),
                format!("gitdir: {}\n", attachment.display()),
            )
            .unwrap();
            fs::write(
                attachment.join("gitdir"),
                format!("{}\n", path.join(".git").display()),
            )
            .unwrap();
            fs::write(attachment.join("HEAD"), format!("ref: {reference}\n")).unwrap();
            eprintln!("Preparing worktree (new branch '{branch}')");
            if !no_checkout {
                checkout(&common, path, &revision);
                return run_hook(&common, &attachment, &"0".repeat(revision.len()), &revision);
            }
        }
        ["show", "-s", "--format=%ct", "HEAD"] if !primary => {
            let timestamp = common
                .join("fixture-commits")
                .join(oid(&common, &head(&admin)))
                .join("timestamp");
            print!("{}", fs::read_to_string(timestamp).unwrap());
        }
        ["config", "--local", "--get", key] if primary => {
            let branch = key
                .strip_prefix("branch.")
                .unwrap()
                .strip_suffix(".worktreeStaleHead")
                .unwrap();
            assert!(lane(branch));
            let marker = common.join("fixture-stale").join(branch);
            if !marker.exists() {
                return ExitCode::from(1);
            }
            print!("{}", fs::read_to_string(marker).unwrap());
        }
        ["merge-base", "--is-ancestor", base, "HEAD"] if !primary && *base == dev => {
            assert_eq!(oid(&common, &head(&admin)), *base);
        }
        ["status", "--porcelain=v1", "--untracked-files=normal"] if !primary => {
            if cwd.join("local-work").is_file() {
                println!("?? local-work");
            }
        }
        [
            "switch",
            "--no-overwrite-ignore",
            "--no-track",
            "-c",
            branch,
            base,
        ] if cwd == source.with_file_name("topic")
            && matches!(*branch, "lane/math/second" | "lane/math/next")
            && *base == dev =>
        {
            assert!(!cwd.join("local-work").exists());
            let old = oid(&common, &head(&admin));
            let reference = format!("refs/heads/{branch}");
            new_ref(&common, &reference, base);
            fs::write(admin.join("HEAD"), format!("ref: {reference}\n")).unwrap();
            checkout(&common, &cwd, base);
            eprintln!("Switched to a new branch '{branch}'");
            return run_hook(&common, &admin, &old, base);
        }
        ["symbolic-ref", "--quiet", "HEAD"] if !primary => println!("{}", head(&admin)),
        ["reset", "--hard", "--no-recurse-submodules", "HEAD"] if !primary => {
            assert!(!cwd.join("pin").exists());
            assert!(
                admin.join("agent-state.json").is_file(),
                "missing attribution before checkout"
            );
            let revision = oid(&common, &head(&admin));
            checkout(&common, &cwd, &revision);
            println!("HEAD is now at {} source", &revision[..7]);
        }
        [
            "hook",
            "run",
            "--ignore-missing",
            "post-checkout",
            "--",
            old,
            new,
            "1",
        ] if !primary && *new == oid(&common, &head(&admin)) && *old == "0".repeat(new.len()) => {
            assert!(cwd.join("pin").is_file());
            return run_hook(&common, &admin, old, new);
        }
        _ => panic!("unexpected Git command in {cwd:?}: {args:?}"),
    }
    ExitCode::SUCCESS
}

#[cfg(not(verus_keep_ghost))]
fn print_row(worktree: &Path, common: &Path, admin: &Path) {
    let reference = head(admin);
    let revision = oid(common, &reference);
    print!("worktree {}\0HEAD {revision}\0", worktree.display());
    if reference == "HEAD" {
        print!("detached\0\0");
    } else {
        print!("branch {reference}\0\0");
    }
}
