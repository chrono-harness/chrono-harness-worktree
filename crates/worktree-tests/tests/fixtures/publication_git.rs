use serde_json::{Value, json};
use std::{
    env, fs,
    io::{self, Read, Write},
    path::PathBuf,
    process::ExitCode,
};

fn main() -> ExitCode {
    let home = PathBuf::from(env::var_os("HOME").unwrap());
    let plan: Vec<Value> =
        serde_json::from_slice(&fs::read(home.join("git-plan")).unwrap()).unwrap();
    let mut stdin = String::new();
    io::stdin().read_to_string(&mut stdin).unwrap();
    let call = json!({
        "cwd": env::current_dir().unwrap(),
        "argv": env::args().skip(1).collect::<Vec<_>>(),
        "stdin": stdin,
    });
    let trace = home.join("git-trace");
    let next = fs::read_to_string(&trace).unwrap().lines().count();
    let mut trace = fs::OpenOptions::new().append(true).open(trace).unwrap();
    writeln!(trace, "{call}").unwrap();
    let step = plan
        .get(next)
        .unwrap_or_else(|| panic!("unexpected Git call {call}"));
    assert_eq!(call, step["call"], "Git call {}", next + 1);

    if let Some(writes) = step["writes"].as_array() {
        for write in writes {
            fs::write(
                write["path"].as_str().unwrap(),
                write["bytes"].as_str().unwrap(),
            )
            .unwrap();
        }
    }
    if let Some(path) = step["save_stdin"].as_str() {
        fs::write(path, stdin).unwrap();
    }
    print!("{}", step["stdout"].as_str().unwrap());
    if let Some(stderr) = step["stderr"].as_str() {
        eprint!("{stderr}");
    }
    ExitCode::from(u8::try_from(step["exit"].as_u64().unwrap()).unwrap())
}
