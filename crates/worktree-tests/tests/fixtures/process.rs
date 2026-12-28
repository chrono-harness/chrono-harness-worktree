use vstd::prelude::*;

verus! {
fn accepts_stdin(bytes: usize) -> (accepted: bool)
    ensures accepted == (bytes == 0),
{
    bytes == 0
}
}

#[cfg(not(verus_keep_ghost))]
use std::{
    env,
    io::{Read, Write},
    process::{Command, Stdio},
    time::Duration,
};
#[cfg(not(verus_keep_ghost))]
fn main() {
    let mut args = env::args();
    let program = args.next().unwrap();
    if std::path::Path::new(&program).file_name() == Some(std::ffi::OsStr::new("git")) {
        pending_git(args.collect());
        return;
    }
    match args.next().as_deref() {
        Some("temporary-result") => {
            let code: i32 = args.next().unwrap().parse().unwrap();
            let replace = args.next().map(|flag| {
                assert_eq!(flag, "replace");
                env::current_dir().unwrap()
            });
            assert!(args.next().is_none());
            assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
            let path = std::path::PathBuf::from(env::var_os("TMPDIR").unwrap());
            assert_eq!(
                env::var_os("CHRONO_ARTIFACT_DIRECTORY").as_deref(),
                Some(path.as_os_str())
            );
            assert!(env::var_os("CHRONO_PROCESS_FDS").is_some());
            if let Some(root) = &replace {
                assert!(root.join("replace-run").is_file());
                let runs = root.join(".chrono-harness/state/objects/runs");
                assert_eq!(path.parent(), Some(runs.as_path()));
                assert_eq!(path.canonicalize().unwrap(), path);
                assert!(
                    path.file_name()
                        .unwrap()
                        .to_str()
                        .unwrap()
                        .starts_with("run-")
                );
                assert!(!root.join("original-run").exists());
            }
            std::fs::write(path.join("result"), code.to_string()).unwrap();
            if let Some(root) = replace {
                std::fs::rename(&path, root.join("original-run")).unwrap();
                std::fs::create_dir(&path).unwrap();
            }
            std::process::exit(code);
        }
        Some("temporary-owner") => {
            assert!(args.next().is_none());
            let host = chrono_worktree::TemporaryHost::registered_allocate(
                &env::current_dir().unwrap(),
                ".chrono-harness/worktree.json",
                "runs",
                "worker-",
            )
            .unwrap();
            println!("{}", host.path().display());
            std::io::stdout().flush().unwrap();
            assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
        }
        Some("cli-events-v1") => {
            use std::io::BufRead;
            let root = std::path::PathBuf::from(args.next().unwrap());
            assert_eq!(args.next().unwrap(), "chrono-worktree");
            let operation = args.next().unwrap();
            let pid = args.next().unwrap().parse::<u32>().unwrap();
            assert!(args.next().is_none());
            let mode = env::var("WORKTREE_TEST_LOGGER").unwrap();
            match mode.as_str() {
                "extra" => println!(r#"{{"ready":true,"extra":1}}"#),
                "bad" => println!("invalid"),
                _ => println!(r#"{{"ready":true}}"#),
            }
            std::io::stdout().flush().unwrap();
            let frames = std::io::stdin()
                .lock()
                .lines()
                .map(|line| serde_json::from_str::<serde_json::Value>(&line.unwrap()).unwrap())
                .collect::<Vec<_>>();
            std::fs::write(
                root.join("observed.json"),
                serde_json::to_vec(&serde_json::json!({
                    "operation":operation,"pid":pid,"frames":frames
                }))
                .unwrap(),
            )
            .unwrap();
            let code = mode.parse::<i32>().unwrap_or_else(|_| {
                frames
                    .last()
                    .and_then(|frame| frame["exit_code"].as_i64())
                    .unwrap_or(0) as i32
            });
            std::process::exit(code);
        }
        Some("retained-artifacts-v1") => {
            use std::io::BufRead;
            assert!(args.next().is_none());
            let script: Vec<(serde_json::Value, serde_json::Value)> =
                serde_json::from_slice(&std::fs::read("exchanges.json").unwrap()).unwrap();
            let mut input = std::io::stdin().lock();
            let test = std::os::unix::process::parent_id();
            let service = std::process::id();
            // Parallel mocks share stderr. Compose each short record before writing.
            let trace = |stage: &str| {
                let record = format!("retention test={test} mock={service} {stage}\n");
                let _ = std::io::stderr().write_all(record.as_bytes());
            };
            trace(&format!("requests={}", script.len()));
            for (index, (expected, reply)) in script.into_iter().enumerate() {
                let mut line = String::new();
                input.read_line(&mut line).unwrap();
                trace(&format!("read {index}"));
                assert!(line.ends_with('\n'), "missing request terminator");
                assert_eq!(
                    serde_json::from_str::<serde_json::Value>(&line).unwrap(),
                    expected
                );
                if let Some(path) = reply["write_during_open"].as_str() {
                    assert_eq!(expected["operation"], "open-removal");
                    let file = std::fs::File::create(path).unwrap();
                    (&file).write_all(b"fresh").unwrap();
                    file.set_modified(std::time::SystemTime::now() + Duration::from_secs(3600))
                        .unwrap();
                }
                if reply == "end-responses" {
                    use std::os::{
                        fd::AsFd,
                        unix::{net::UnixStream, process::CommandExt},
                    };
                    assert_eq!(index, 0);
                    // Bound the negative case while the peer is still connected. The
                    // parent may close the socket as soon as exec redirects stdout.
                    UnixStream::from(input.as_fd().try_clone_to_owned().unwrap())
                        .set_read_timeout(Some(Duration::from_secs(5)))
                        .unwrap();
                    // Keep the same process and request socket, closing only the response pipe.
                    panic!(
                        "{}",
                        Command::new(env::current_exe().unwrap())
                            .arg("await-request-eof")
                            .stdout(Stdio::null())
                            .exec()
                    );
                }
                if let Some(frames) = reply["frames"].as_array() {
                    for frame in frames {
                        println!("{frame}");
                        std::io::stdout().flush().unwrap();
                    }
                } else if let Some(bytes) = reply.get("content") {
                    let bytes: Vec<u8> = serde_json::from_value(bytes.clone()).unwrap();
                    println!("{}", serde_json::json!({"receive":bytes.len()}));
                    std::io::stdout().flush().unwrap();
                    let mut actual = vec![0; bytes.len()];
                    input.read_exact(&mut actual).unwrap();
                    assert_eq!(actual, bytes);
                    println!("{}", reply["result"]);
                    std::io::stdout().flush().unwrap();
                } else {
                    println!("{}", reply.get("response").unwrap_or(&reply));
                    std::io::stdout().flush().unwrap();
                }
                if let Some(paths) = reply["rights"].as_array() {
                    use rustix::net::{
                        SendAncillaryBuffer, SendAncillaryMessage, SendFlags, sendmsg,
                    };
                    use std::{io::IoSlice, mem::MaybeUninit, os::fd::AsFd};
                    let files: Vec<_> = paths
                        .iter()
                        .map(|p| std::fs::File::open(p.as_str().unwrap()).unwrap())
                        .collect();
                    let fds: Vec<_> = files.iter().map(AsFd::as_fd).collect();
                    let mut buf = [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(32))];
                    let mut control = SendAncillaryBuffer::new(&mut buf);
                    assert!(control.push(SendAncillaryMessage::ScmRights(&fds)));
                    let marker = [reply["marker"].as_u64().unwrap() as u8];
                    assert_eq!(
                        sendmsg(
                            std::io::stdin(),
                            &[IoSlice::new(&marker)],
                            &mut control,
                            SendFlags::empty()
                        )
                        .unwrap(),
                        1
                    );
                }
                trace(&format!("replied {index}"));
            }
            assert_eq!(
                input.read(&mut [0]).unwrap(),
                0,
                "unexpected extra retention request"
            );
            std::fs::write("exchanges-complete", b"joined").unwrap();
            trace("received EOF and wrote joined");
        }
        Some("await-request-eof") => {
            assert!(args.next().is_none());
            assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
            std::fs::write("exchanges-complete", b"joined").unwrap();
        }
        Some("--crate-type=lib") => {
            assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
            serde_json::to_writer(std::io::stdout(), &env::args().skip(1).collect::<Vec<_>>())
                .unwrap();
        }
        Some("--version") => {
            assert!(args.next().is_none());
            assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
            assert!(env::var_os("HOME").is_none());
            if let Ok(path) = env::var("REPLACE_WITH") {
                std::fs::rename(path, program).unwrap();
            }
            match env::var("VERSION") {
                Ok(version) => println!("{version}"),
                Err(_) => {
                    eprintln!("probe failed");
                    std::process::exit(23);
                }
            }
        }
        Some("initialization-busy") => {
            assert!(args.next().is_none());
            eprintln!("checkout initialization is busy");
            std::process::exit(73);
        }
        Some("initialization") => {
            let lock = std::fs::File::open(args.next().unwrap()).unwrap();
            assert!(matches!(
                lock.try_lock(),
                Err(std::fs::TryLockError::WouldBlock)
            ));
            let marker = args.next().unwrap();
            let receipt = serde_json::json!({
                "cwd": env::current_dir().unwrap(), "args": args.collect::<Vec<_>>(),
                "value": env::var("CHRONO_TEST_CHILD_VALUE").unwrap()
            });
            std::fs::write(marker, receipt.to_string()).unwrap();
            std::process::exit(37);
        }
        Some("manager") => {
            assert_eq!(args.next().as_deref(), Some("unload"));
            let code: i32 = args.next().unwrap().parse().unwrap();
            assert!(args.next().is_none());
            assert_eq!(env::var("LC_ALL").unwrap(), "C");
            assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
            assert_eq!(std::fs::read("owner").unwrap(), b"fixture");
            println!("not the diagnostic");
            eprintln!("manager diagnostic");
            std::process::exit(code);
        }
        Some("streams") => {
            let mut bytes = vec![];
            std::io::stdin().read_to_end(&mut bytes).unwrap();
            std::io::stdout().write_all(&bytes).unwrap();
            std::io::stderr().write_all(&[0xff, 0xfe]).unwrap();
            std::process::exit(7);
        }
        Some("sentinel-payload") => {
            use std::os::fd::BorrowedFd;
            let list = env::var("CHRONO_PROCESS_FDS").unwrap();
            let fd: i32 = list.rsplit(',').next().unwrap().parse().unwrap();
            assert!(fd >= 202 && fd != 255);
            // The harness appends the open lineage socket last and keeps it
            // inherited across exec. This mock never closes that descriptor.
            let socket = unsafe { BorrowedFd::borrow_raw(fd) };
            assert_eq!(
                rustix::net::send(socket, b"x", rustix::net::SendFlags::empty()).unwrap(),
                1
            );
        }
        Some("burst") => {
            std::io::stdout().write_all(&[0xab; 4096]).unwrap();
        }
        Some("wait") => std::thread::sleep(Duration::from_secs(10)),
        Some("leave-child") => {
            let exe = env::current_exe().unwrap();
            Command::new(exe)
                .args(["finish-marker", &args.next().unwrap()])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .unwrap();
        }
        Some("finish-marker") => {
            std::thread::sleep(Duration::from_millis(150));
            std::fs::write(args.next().unwrap(), b"finished").unwrap();
        }
        _ => std::process::exit(90),
    }
}

// The pending-view test gives the child a PATH containing only this fixture.
#[cfg(not(verus_keep_ghost))]
fn pending_git(args: Vec<String>) {
    use std::{fs, path::PathBuf};
    let dir = PathBuf::from(env::var_os("PATH").unwrap());
    let cwd = env::current_dir().unwrap();
    let mut stdin = Vec::new();
    std::io::stdin().read_to_end(&mut stdin).unwrap();
    let script: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.join("replies.json")).unwrap()).unwrap();
    let expected = script.as_array().unwrap().iter().find(|response| {
        response["cwd"].as_str() == cwd.to_str()
            && args.first().map(String::as_str) == Some("--no-replace-objects")
            && response["args"] == serde_json::json!(&args[1..])
    });
    let Some(response) = expected.filter(|_| accepts_stdin(stdin.len())) else {
        fs::write(
            dir.join("unexpected"),
            format!("{cwd:?}: {args:?}, stdin={stdin:?}"),
        )
        .unwrap();
        std::process::exit(90);
    };
    if dir.join("timeout").exists() {
        std::thread::sleep(Duration::from_secs(60));
    }
    std::io::stdout()
        .write_all(response["stdout"].as_str().unwrap().as_bytes())
        .unwrap();
    std::process::exit(response["code"].as_i64().unwrap() as i32);
}
