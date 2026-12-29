use vstd::prelude::*;

verus! {
fn exit_code(value: u64) -> (code: Option<u8>)
    ensures match code { Some(v) => value <= 255 && v as u64 == value, None => value > 255 },
{
    if value <= 255 { Some(value as u8) } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    env, fs,
    io::{self, Read, Write},
    path::PathBuf,
    process::ExitCode,
};

// Observe the actual protection request separately from both returned and persisted data.
#[cfg(not(verus_keep_ghost))]
fn report_custody() -> ExitCode {
    use std::io::BufRead;
    assert_eq!(
        env::args().skip(1).collect::<Vec<_>>(),
        ["retained-artifacts-v1"]
    );
    let mode = fs::read_to_string("custody-case").unwrap();
    let observation = mode
        .strip_prefix("observe:")
        .map(|raw| serde_json::from_str::<Value>(raw).unwrap());
    let explicit = observation.is_some() || matches!(mode.as_str(), "explicit" | "refuse-explicit");
    let mut requests = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open("custody-requests")
        .unwrap();
    let mut input_token = 11;
    for line in io::stdin().lock().lines() {
        let request: Value = serde_json::from_str(&line.unwrap()).unwrap();
        writeln!(requests, "{request}").unwrap();
        let action = &request["action"];
        let reply = match request["operation"].as_str().unwrap() {
            "explicit-read-scopes" | "dependencies" => json!({"Ok":null}),
            "scoped-descriptors" => {
                assert_eq!(request["offset"], 0);
                json!({"Ok":0})
            }
            "inventory" if request["fact"]["action"] == "references" => json!({"Ok":null}),
            "observe-maintenance" if explicit => {
                if let Some(case) = &observation {
                    assert_eq!(request, case["request"]);
                    println!("{}", json!({"observation":case["row"]}));
                    case["reply"].clone()
                } else {
                    assert_eq!(request, json!({"operation":"observe-maintenance"}));
                    json!({"Ok":{"samples":[]}})
                }
            }
            "publication" => match action["kind"].as_str().unwrap() {
                "retain-diagnostic" if observation.is_some() => json!({"Ok":null}),
                "read" if explicit => json!({"Ok":29}),
                "release-read" if explicit => {
                    assert_eq!(action["token"], 29);
                    json!({"Ok":null})
                }
                "create-at" => {
                    let path = action["path"].as_str().unwrap();
                    if explicit {
                        let name = path.strip_prefix(".chrono-harness/state/reports/").unwrap();
                        assert!(!name.contains('/'));
                        assert!(
                            name.starts_with("status-")
                                || name.starts_with("maintain-")
                                || name.starts_with("producer-cleanup-")
                        );
                        assert!(name.ends_with(".json") || name.ends_with(".json.inventory.jsonl"));
                    } else {
                        assert!(path.starts_with(".chrono-harness/state/worktrees/check-inputs-"));
                    }
                    assert_eq!(action["producer"], "lifecycle-original");
                    assert_eq!(action["directory"], false);
                    fs::File::create_new(path).unwrap();
                    json!({"Ok":mode != "no-owner"})
                }
                "scope" if action["path"].is_null() => {
                    input_token += 1;
                    json!({"Ok":input_token})
                }
                "scope" => json!({"Ok":17}),
                "protect-consumer" => {
                    let path = action["path"].as_str().unwrap();
                    assert_eq!(fs::metadata(path).unwrap().len(), 0);
                    if mode == "denied" || mode == "refuse-explicit" {
                        json!({"Err":"report protection refused"})
                    } else {
                        json!({"Ok":{"id":"output-42","identity":"inode-37","path":path}})
                    }
                }
                "check-length" | "complete" | "end-scope" | "close" => json!({"Ok":null}),
                _ => panic!("unexpected publication action {action}"),
            },
            _ => panic!("unexpected custody request {request}"),
        };
        println!("{reply}");
        io::stdout().flush().unwrap();
    }
    ExitCode::SUCCESS
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    if env::args().nth(1).as_deref() == Some("retained-artifacts-v1") {
        return report_custody();
    }
    let home = if env::args().nth(1).as_deref() == Some("worktree-inputs-v1")
        || env::var_os("HOME").is_none()
    {
        // Registration and bootstrap reads receive PATH only.
        env::current_dir().unwrap()
    } else {
        PathBuf::from(env::var_os("HOME").unwrap())
    };
    let plan: Vec<Value> =
        serde_json::from_slice(&fs::read(home.join("git-plan")).unwrap()).unwrap();
    let mut stdin = String::new();
    io::stdin().read_to_string(&mut stdin).unwrap();
    let operation = env::args().nth(1).unwrap_or_default();
    let offer =
        chrono_bulk::Receiver::from_env(&operation, chrono_bulk::MAX_BYTES, chrono_bulk::MAX_BYTES)
            .unwrap();
    let wire_len = stdin.len();
    if let Some(receiver) = &offer {
        stdin = String::from_utf8(receiver.read(stdin.as_bytes()).unwrap()).unwrap();
    }
    let call = json!({
        "cwd": env::current_dir().unwrap(),
        "argv": env::args().skip(1).collect::<Vec<_>>(),
        "stdin": stdin,
    });
    let trace = home.join("git-trace");
    let next = fs::read_to_string(&trace).unwrap().lines().count();
    let mut trace = fs::OpenOptions::new().append(true).open(trace).unwrap();
    writeln!(trace, "{call}").unwrap();
    let step = match plan.first().and_then(|p| p["replies"].as_array()) {
        // Maintenance rereads immutable inputs on each owner transaction.
        // Only an exact cwd, argv and stdin match can supply a reply.
        Some(replies) => replies.iter().find(|row| row["call"] == call),
        None => plan.get(next),
    }
    .unwrap_or_else(|| panic!("unexpected Git call {call}"));
    // Each capture case has its own root. Bind only the random leaf, leaving
    // the cwd, remaining paths and command arguments under exact comparison.
    let expanded: Value;
    let step = if let Some(parent) = step["capture_workspace"].as_str() {
        let mut entries = fs::read_dir(parent).unwrap();
        let leaf = entries.next().unwrap().unwrap().file_name();
        assert!(entries.next().is_none());
        let leaf = leaf.to_str().unwrap();
        assert!(leaf.starts_with("capture-"));
        expanded = serde_json::from_str(&step.to_string().replace("$STAGE", leaf)).unwrap();
        &expanded
    } else if let Some(parent) = step["check_reports"].as_str() {
        let mut entries = fs::read_dir(parent).unwrap();
        let path = entries.next().unwrap().unwrap().path();
        assert!(entries.next().is_none());
        let token = path.file_stem().unwrap().to_str().unwrap();
        assert!(token.starts_with("check-inputs-"));
        expanded = serde_json::from_str(&step.to_string().replace("$REPORT", token)).unwrap();
        &expanded
    } else if step["call"]["argv"] == json!(["check-observation-age"])
        && step["call"]["stdin"].as_str().unwrap().contains("$NOW")
    {
        let age: Value = serde_json::from_str(&stdin).unwrap();
        let stamp = age["context"]["observed_at"].as_str().unwrap();
        assert!(stamp.ends_with('Z') && stamp.contains('T'));
        expanded = serde_json::from_str(&step.to_string().replace("$NOW", stamp)).unwrap();
        &expanded
    } else {
        step
    };
    assert_eq!(call, step["call"], "Git call {}", next + 1);
    if let Some(expected) = step["environment"].as_object() {
        for (key, value) in expected {
            assert_eq!(env::var(key).ok().as_deref(), value.as_str(), "{key}");
        }
    }
    if let Some(dir) = step["mkdir"].as_str() {
        fs::create_dir_all(dir).unwrap();
    }
    if let Some(expected) = step["pathspec_controls"].as_str() {
        for key in [
            "GIT_LITERAL_PATHSPECS",
            "GIT_GLOB_PATHSPECS",
            "GIT_NOGLOB_PATHSPECS",
            "GIT_ICASE_PATHSPECS",
        ] {
            assert_eq!(env::var(key).as_deref(), Ok(expected), "{key}");
        }
    }

    if let Some(path) = step["write"]["path"].as_str() {
        fs::write(path, step["write"]["bytes"].as_str().unwrap()).unwrap();
    }
    if let Some(path) = step["save_stdin"].as_str() {
        fs::write(path, stdin).unwrap();
    }
    if let Some(mode) = step["bulk"].as_str() {
        let offer = offer.expect("child needs a new exchange");
        let text = env::var(chrono_bulk::ENV).unwrap();
        let config: Value = serde_json::from_str(&text).unwrap();
        let directory = PathBuf::from(config["directory"].as_str().unwrap());
        let response = directory.join("response");
        let bytes = step["stdout"].as_str().unwrap().as_bytes();
        let mut wire = Vec::new();
        offer.write(&mut wire, bytes).unwrap();
        assert_eq!(wire_len, if mode == "both" { 80 } else { 0 });
        assert_eq!(wire.len(), 80);
        assert_eq!(fs::read(&response).unwrap(), bytes);
        match mode {
            "both" | "file" => (),
            "missing" => fs::remove_file(response).unwrap(),
            "short" => {
                wire.pop();
            }
            "conflict" => wire = b"{}".to_vec(),
            "changed" => fs::write(response, b"{}").unwrap(),
            _ => panic!("unexpected transfer mode"),
        }
        let mut paths = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(home.join("transfers"))
            .unwrap();
        writeln!(paths, "{}", directory.display()).unwrap();
        io::stdout().write_all(&wire).unwrap();
    } else if let Some(path) = step["stdout_file"].as_str() {
        io::stdout().write_all(&fs::read(path).unwrap()).unwrap();
    } else {
        print!("{}", step["stdout"].as_str().unwrap());
    }
    if let Some(stderr) = step["stderr"].as_str() {
        eprint!("{stderr}");
    }
    ExitCode::from(exit_code(step["exit"].as_u64().unwrap()).unwrap())
}
