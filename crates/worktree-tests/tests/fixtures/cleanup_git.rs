use vstd::prelude::*;

verus! {
fn object_id_digit(byte: u8) -> (valid: bool)
    ensures valid == ((48 <= byte && byte <= 57) || (97 <= byte && byte <= 102)),
{
    (b'0' <= byte && byte <= b'9') || (b'a' <= byte && byte <= b'f')
}
}

#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    env, fs,
    io::{self, Read, Write},
    path::Path,
    process::ExitCode,
};

#[cfg(not(verus_keep_ghost))]
const CHECKOUTS: [&str; 4] = ["disposable", "historical", "interrupted", "older"];
#[cfg(not(verus_keep_ghost))]
const CONFIG: &str = ".chrono-harness/worktree.json";
#[cfg(not(verus_keep_ghost))]
const INTENT: &str = "chrono-worktree-host-removal.json";
#[cfg(not(verus_keep_ghost))]
const IGNORED_REF: &str = "refs/chrono-worktree/retained-ignored/";
#[cfg(not(verus_keep_ghost))]
const HEAD_REF: &str = "refs/chrono-worktree/retained-head/";
#[cfg(not(verus_keep_ghost))]
const DATA: &str = "generated/data/bytes";
#[cfg(not(verus_keep_ghost))]
const RECOVERY: &str = "generated/recover-me";
#[cfg(not(verus_keep_ghost))]
const MARKER: &str = ".test-interrupt";

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    // The policy bootstrap passes only PATH. Use the private bin directory to
    // find the fixture state for this and all configured invocations.
    let bin = env::var_os("PATH").unwrap();
    let case = Path::new(&bin).parent().unwrap();
    let program = env::args_os().next().unwrap();
    let invocation = Path::new(&program).file_name().unwrap().to_str().unwrap();
    if invocation == "plutil" {
        let args: Vec<_> = env::args().skip(1).collect();
        assert_eq!(&args[..2], ["-convert", "xml1"]);
        assert_eq!(args.len(), 3);
        let plist: serde_json::Value =
            serde_json::from_slice(&fs::read(&args[2]).unwrap()).unwrap();
        assert_eq!(plist["RunAtLoad"], true);
        let mut xml = format!(
            "<key>StartInterval</key><integer>{}</integer>\n<key>ProgramArguments</key>\n",
            plist["StartInterval"]
        );
        for arg in plist["ProgramArguments"].as_array().unwrap() {
            xml.push_str(&format!("<string>{}</string>\n", arg.as_str().unwrap()));
        }
        if let Some(search) = plist["EnvironmentVariables"]["PATH"].as_str() {
            xml.push_str(&format!(
                "<key>EnvironmentVariables</key><key>PATH</key><string>{search}</string>"
            ));
        }
        if let Some(watch) = plist.get("WatchPaths") {
            xml.push_str(&format!("<key>WatchPaths</key>{watch}"));
        }
        fs::write(&args[2], xml).unwrap();
        return ExitCode::SUCCESS;
    }
    if invocation == "cargo" {
        let arguments: Vec<String> = env::args().skip(1).collect();
        let args: Vec<&str> = arguments.iter().map(String::as_str).collect();
        let [
            "install",
            "--locked",
            "--git",
            "https://github.com/chrono-harness/chrono-harness-worktree",
            "--rev",
            "1234567890abcdef1234567890abcdef12345678",
            "--bin",
            "chrono-worktree",
            "--root",
            prefix,
            "chrono-worktree",
        ] = args.as_slice()
        else {
            panic!("unexpected Cargo invocation: {args:?}")
        };
        if case.join("reject-source-build").exists() {
            eprintln!("source worker build failed");
            return ExitCode::from(1);
        }
        let directory = Path::new(prefix).join("bin");
        fs::create_dir(&directory).unwrap();
        fs::write(
            directory.join("chrono-worktree"),
            b"worker from pinned source",
        )
        .unwrap();
        return ExitCode::SUCCESS;
    }
    if invocation == "chrono-distribution" {
        let current = env::current_dir().unwrap();
        assert_eq!(
            Path::new(&env::var_os("MISE_CEILING_PATHS").unwrap()),
            current.parent().unwrap()
        );
        let snapshot = current.join("mise.toml");
        assert_eq!(
            fs::read(&snapshot).unwrap(),
            fs::read(case.join("committed-release")).unwrap()
        );
        fs::write(case.join("distribution-ran"), []).unwrap();
        if case.join("unavailable").exists() {
            eprintln!("fixture release unavailable");
            return ExitCode::from(23);
        }
        let source = case.join("fixture-worker");
        let bytes = fs::read(&source).unwrap();
        let digest = if case.join("wrong-worker-hash").exists() {
            "0".repeat(64)
        } else {
            hex::encode(Sha256::digest(&bytes))
        };
        println!(
            "{}",
            serde_json::json!({"installed":true,"program":"chrono-worktree","path":source,"sha256":digest,"size":bytes.len() + usize::from(case.join("wrong-worker-size").exists())})
        );
        return ExitCode::SUCCESS;
    }
    if matches!(invocation, "launchctl" | "systemctl") {
        let argv = env::args().skip(1).collect::<Vec<_>>();
        let arguments = argv.join(" ");
        let mut stdin = vec![];
        io::stdin().read_to_end(&mut stdin).unwrap();
        assert!(stdin.is_empty());
        let log = case.join("service-manager.log");
        use std::io::Write as _;
        writeln!(
            fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(log)
                .unwrap(),
            "{invocation} {arguments}"
        )
        .unwrap();
        if case.join("replace-service-record").exists() {
            fs::write(
                case.join("coordinator/.git/host/service.json"),
                b"replacement",
            )
            .unwrap();
        }
        if (arguments.starts_with("bootstrap ") || arguments.starts_with("--user enable "))
            && case.join("reject-next-activation").exists()
        {
            fs::remove_file(case.join("reject-next-activation")).unwrap();
            eprintln!("activation refused once");
            return ExitCode::from(1);
        }
        if case.join("reject-service-control").exists() {
            eprintln!("fixture manager refused");
            return ExitCode::from(1);
        }
        let loaded = case.join("loaded-program");
        let once = |name: &str| fs::remove_file(case.join(name)).is_ok();
        if arguments.starts_with("bootstrap ") || arguments.starts_with("--user enable ") {
            let program = if invocation == "launchctl" {
                let plist = fs::read_to_string(&argv[2]).unwrap();
                plist
                    .lines()
                    .find_map(|s| s.strip_prefix("<string>")?.strip_suffix("</string>"))
                    .unwrap()
                    .to_owned()
            } else {
                let label = argv.last().unwrap().strip_suffix(".timer").unwrap();
                let unit = case
                    .join("home/.config/systemd/user")
                    .join(format!("{label}.service"));
                let content = fs::read_to_string(unit).unwrap();
                content
                    .lines()
                    .find_map(|s| {
                        s.strip_prefix("ExecStart=\"")?
                            .split_once("\" ")
                            .map(|(p, _)| p)
                    })
                    .unwrap()
                    .to_owned()
            };
            if !once("stale-once") {
                fs::write(&loaded, &program).unwrap();
            }
            if once("corrupt-once") {
                fs::write(&program, "different bytes").unwrap();
            }
        } else if arguments.starts_with("print ") || arguments.starts_with("--user show ") {
            if once("refuse-readback") {
                eprintln!("fixture readback failed");
                return ExitCode::from(19);
            }
            let program = fs::read_to_string(loaded).unwrap();
            if invocation == "launchctl" {
                assert_eq!(argv.len(), 2);
                assert!(argv[1].contains("/org.fixture.worktree."));
                println!(
                    "{} = {{\n\tpath = /unrelated.plist\n\tprogram = {program}\n}}",
                    argv[1]
                );
            } else {
                assert_eq!(
                    &argv[..4],
                    ["--user", "show", "--property=ExecStart", "--value"]
                );
                assert_eq!(argv.len(), 5);
                assert!(
                    argv[4].starts_with("org.fixture.worktree.") && argv[4].ends_with(".service")
                );
                println!("{{ path={program} ; argv[]={program} maintain ; ignore_errors=no ; }}");
            }
        }
        return ExitCode::SUCCESS;
    }
    let cwd = env::current_dir().unwrap();
    let main = case.join("coordinator");
    let common = main.join(".git");
    let bare_primary = case.join("bare-primary").is_file();
    let registrations = common.join("worktrees");
    let custody = common.join("chrono-worktree-retained-files.git");

    let head = |admin: &Path| {
        let value = fs::read_to_string(admin.join("HEAD")).unwrap();
        let value = value.trim_end();
        match value.strip_prefix("ref: ") {
            Some(branch) => (
                fs::read_to_string(common.join(branch))
                    .unwrap()
                    .trim_end()
                    .to_owned(),
                branch.to_owned(),
            ),
            None => (value.to_owned(), "HEAD".to_owned()),
        }
    };
    let base = head(&common).0;
    let checkout = CHECKOUTS
        .into_iter()
        .find(|name| cwd == case.join(name) && cwd.join(".git").is_file());
    let admin = checkout.map(|name| registrations.join(name));
    let argv: Vec<_> = env::args().skip(1).collect();
    let args: Vec<_> = argv.iter().map(String::as_str).collect();
    let mut input = vec![];
    io::stdin().read_to_end(&mut input).unwrap();
    if cwd == main && args == ["--version"] && input.is_empty() {
        println!("git version 2.47.0");
        return ExitCode::SUCCESS;
    }
    let ["--no-replace-objects", args @ ..] = args.as_slice() else {
        panic!(
            "unexpected fixture Git invocation at {}: {args:?}",
            cwd.display()
        );
    };
    if args != ["mktree", "-z"] {
        assert!(input.is_empty(), "unexpected stdin for {args:?}");
    }

    match args {
        ["cat-file", "blob", "HEAD:pins/source.toml"] if cwd == main => {
            io::stdout()
                .write_all(&fs::read(case.join("committed-source-pin")).unwrap())
                .unwrap();
        }
        ["cat-file", "blob", "HEAD:pins/worker.toml"] if cwd == main => {
            io::stdout()
                .write_all(&fs::read(case.join("committed-release")).unwrap())
                .unwrap();
        }
        ["cat-file", "blob", "HEAD:.chrono-harness/worktree.json"]
            if cwd == main || cwd == common =>
        {
            io::stdout()
                .write_all(&fs::read(common.join("committed-worktree.json")).unwrap())
                .unwrap();
        }
        ["show", object] if cwd == main && *object == format!("{base}:{CONFIG}") => {
            io::stdout()
                .write_all(&fs::read(common.join("committed-worktree.json")).unwrap())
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
        ] if (cwd == main && !bare_primary) || admin.is_some() => {
            let admin = admin.as_deref().unwrap_or(&common);
            let (oid, branch) = head(admin);
            println!(
                "{}\n{}\n{}\n{oid}\n{branch}",
                cwd.display(),
                common.display(),
                admin.display()
            );
        }
        [
            "rev-parse",
            "--is-bare-repository",
            "--path-format=absolute",
            "--git-common-dir",
            "--absolute-git-dir",
        ] if cwd == main && bare_primary => {
            let metadata = if case.join("mismatched-primary").exists() {
                &main
            } else {
                &common
            };
            println!("true\n{}\n{}", common.display(), metadata.display());
        }
        ["worktree", "list", "--porcelain", "-z"] if cwd == main || admin.is_some() => {
            if bare_primary {
                print!("worktree {}\0bare\0\0", main.display());
            } else {
                print!(
                    "worktree {}\0HEAD {base}\0branch refs/heads/main\0\0",
                    main.display()
                );
            }
            for name in CHECKOUTS {
                let admin = registrations.join(name);
                if !admin.is_dir() {
                    continue;
                }
                let path = case.join(name);
                let (oid, branch) = head(&admin);
                print!("worktree {}\0HEAD {oid}\0", path.display());
                if branch == "HEAD" {
                    print!("detached\0");
                } else {
                    print!("branch {branch}\0");
                }
                if admin.join("locked").is_file() {
                    print!("locked\0");
                } else if !path.join(".git").exists() {
                    print!("prunable gitdir file points to non-existent location\0");
                }
                print!("\0");
            }
        }
        ["ls-files", "-v", "-z"] if checkout.is_some() => {
            print!("H {CONFIG}\0H .gitignore\0H source\0");
        }
        [
            "-c",
            "core.fsmonitor=false",
            "status",
            "--porcelain=v1",
            "-z",
            "--untracked-files=all",
            "--ignore-submodules=none",
        ] if checkout.is_some() => {
            if fs::read(cwd.join("source")).unwrap() != b"source" {
                print!(" M source\0");
            }
        }
        [
            "ls-files",
            "--others",
            "--ignored",
            "--exclude-standard",
            "-z",
        ] if checkout.is_some() => {
            for name in [MARKER, DATA, RECOVERY, "unclaimed"] {
                if cwd.join(name).is_file() {
                    print!("{name}\0");
                }
            }
        }
        ["reflog", "show", "--format=%H", "HEAD"] if admin.is_some() => {
            let oid = head(admin.as_deref().unwrap()).0;
            println!("{oid}");
            if oid != base {
                println!("{base}");
            }
        }
        ["show", "-s", "--format=%ct", oid] if cwd == main && *oid == base => {
            let now = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap();
            println!("{}", now.as_secs());
        }
        ["show", "-s", "--format=%ct", oid] if cwd == main || checkout == Some("older") => {
            assert_eq!(*oid, head(&registrations.join("older")).0);
            println!("946684800");
        }
        [
            "config",
            "--local",
            "--get",
            "branch.task.worktreeStaleHead",
        ] if cwd == main => match fs::read_to_string(case.join("explicit-stale")) {
            Ok(oid) => println!("{oid}"),
            Err(e) if e.kind() == io::ErrorKind::NotFound => return ExitCode::from(1),
            Err(e) => panic!("{e}"),
        },
        ["merge-base", "--is-ancestor", ancestor, oid]
            if cwd == main && *oid == base && *ancestor != base =>
        {
            if *ancestor != "b".repeat(64) {
                return ExitCode::from(1);
            }
        }
        ["merge-base", "--is-ancestor", ancestor, oid] if cwd == main => {
            assert_eq!(*ancestor, base);
            assert_eq!(*oid, head(&registrations.join("older")).0);
        }
        ["rev-parse", "--verify", "--end-of-options", "HEAD^{commit}"] if cwd == main => {
            println!("{base}");
        }
        ["rev-parse", "--verify", "--end-of-options", "HEAD^{commit}"]
            if cwd == registrations.join("interrupted") =>
        {
            println!("{}", head(&cwd).0);
        }
        ["rev-parse", "--path-format=absolute", "--git-common-dir"]
            if cwd == main || checkout.is_some() || cwd == registrations.join("interrupted") =>
        {
            println!("{}", common.display());
        }
        ["rev-parse", "--verify", "--end-of-options", "HEAD"]
            if cwd == registrations.join("interrupted") =>
        {
            println!("{}", head(&cwd).0);
        }
        ["symbolic-ref", "--quiet", "HEAD"] if cwd == registrations.join("interrupted") => {
            println!("{}", head(&cwd).1);
        }
        [
            "rev-parse",
            "--verify",
            "--end-of-options",
            branch @ ("refs/heads/task" | "refs/heads/interrupted" | "refs/heads/older"),
        ] if cwd == main => {
            print!("{}", fs::read_to_string(common.join(branch)).unwrap());
        }
        ["worktree", "remove", "--force", "--force", "--", target] if cwd == main => {
            let name = removable(case, target);
            let path = case.join(name);
            assert!(path.join(".git").is_file());
            fs::remove_dir_all(&path).unwrap();
            fs::remove_dir_all(registrations.join(name)).unwrap();
        }
        ["worktree", "remove", "--", target] if cwd == main => {
            assert_eq!(
                env::var("GIT_CONFIG_PARAMETERS").unwrap(),
                "'core.fsmonitor'='false'"
            );
            let name = removable(case, target);
            let path = case.join(name);
            let admin = registrations.join(name);
            assert!(admin.join(INTENT).is_file());
            assert!(!admin.join("locked").exists());
            if path.join(MARKER).is_file() {
                assert_eq!(name, "interrupted");
                fs::remove_file(path.join(".git")).unwrap();
                fs::remove_file(path.join(MARKER)).unwrap();
                eprintln!("fixture interrupted worktree removal");
                return ExitCode::from(75);
            }
            if name == "interrupted" {
                assert!(
                    !path.exists(),
                    "recovery must move the residue before unregistering"
                );
            } else {
                assert!(path.join(".git").is_file());
                fs::remove_dir_all(path).unwrap();
            }
            fs::remove_dir_all(admin).unwrap();
        }
        ["rev-parse", "--show-object-format"] if checkout == Some("disposable") => {
            println!("sha256");
        }
        [
            "init",
            "--bare",
            "--template=",
            "--object-format=sha256",
            "--",
            path,
        ] if checkout == Some("disposable") && Path::new(path) == custody => {
            fs::create_dir(&custody).unwrap();
            fs::create_dir(custody.join("objects")).unwrap();
            println!("Initialized empty Git repository in {}/", custody.display());
        }
        ["rev-parse", "--absolute-git-dir"] if cwd == custody => println!("{}", custody.display()),
        ["rev-parse", "--is-bare-repository"] if cwd == custody => println!("true"),
        ["hash-object", "-w", "--no-filters", "--", paths @ ..] if cwd == custody => {
            let ordinary = case.join("disposable").join(DATA);
            let interrupted = case.join("interrupted");
            assert!(
                paths == [ordinary.to_str().unwrap()]
                    || paths
                        == [
                            interrupted.join(MARKER).to_str().unwrap(),
                            interrupted.join(RECOVERY).to_str().unwrap()
                        ],
                "unexpected hash-object paths: {paths:?}"
            );
            for path in paths {
                let bytes = fs::read(path).unwrap();
                let oid = store_object(&custody, "blob", &bytes);
                println!("{oid}");
            }
        }
        ["mktree", "-z"] if cwd == custody => {
            assert!(
                retained_trees().iter().any(|tree| tree.as_bytes() == input),
                "unexpected tree input: {:?}",
                String::from_utf8_lossy(&input)
            );
            println!("{}", store_object(&custody, "tree", &input));
        }
        ["show-ref", "--verify", "--quiet", reference]
            if is_retention_ref(&cwd, &main, &custody, reference) =>
        {
            let path = ref_path(&cwd, &common, &custody, reference);
            return if path.is_file() {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            };
        }
        ["update-ref", "--no-deref", reference, oid, previous]
            if is_retention_ref(&cwd, &main, &custody, reference) =>
        {
            assert_eq!(*previous, "0".repeat(oid.len()));
            assert_eq!(reference.rsplit('/').next(), Some(*oid));
            if cwd == custody {
                assert!(custody.join("objects").join(oid).is_file());
            } else {
                assert_eq!(*oid, base);
            }
            let path = ref_path(&cwd, &common, &custody, reference);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(path)
                .unwrap()
                .write_all(format!("{oid}\n").as_bytes())
                .unwrap();
        }
        ["symbolic-ref", "--quiet", reference]
            if is_retention_ref(&cwd, &main, &custody, reference) =>
        {
            assert!(ref_path(&cwd, &common, &custody, reference).is_file());
            return ExitCode::from(1);
        }
        ["rev-parse", "--verify", "--end-of-options", reference]
            if is_retention_ref(&cwd, &main, &custody, reference) =>
        {
            print!(
                "{}",
                fs::read_to_string(ref_path(&cwd, &common, &custody, reference)).unwrap()
            );
        }
        ["show", object] if cwd == custody => {
            let (reference, path) = object.split_once(':').unwrap();
            assert!(is_retention_ref(&cwd, &main, &custody, reference));
            assert!(matches!(path, DATA | RECOVERY));
            let oid = fs::read_to_string(custody.join(reference)).unwrap();
            io::stdout()
                .write_all(&read_blob(&custody, oid.trim_end(), path))
                .unwrap();
        }
        _ => panic!(
            "unexpected fixture Git invocation at {}: {args:?}",
            cwd.display()
        ),
    }
    ExitCode::SUCCESS
}

#[cfg(not(verus_keep_ghost))]
fn removable<'a>(case: &Path, target: &'a str) -> &'a str {
    let name = Path::new(target)
        .strip_prefix(case)
        .unwrap()
        .to_str()
        .unwrap();
    assert!(
        CHECKOUTS.contains(&name),
        "unexpected removal target: {target}"
    );
    name
}

#[cfg(not(verus_keep_ghost))]
fn is_retention_ref(cwd: &Path, main: &Path, custody: &Path, reference: &str) -> bool {
    let prefix = if cwd == main {
        HEAD_REF
    } else if cwd == custody {
        IGNORED_REF
    } else {
        return false;
    };
    reference
        .strip_prefix(prefix)
        .is_some_and(|oid| oid.len() == 64 && oid.bytes().all(object_id_digit))
}

#[cfg(not(verus_keep_ghost))]
fn ref_path(cwd: &Path, common: &Path, custody: &Path, reference: &str) -> std::path::PathBuf {
    if cwd == custody {
        custody.join(reference)
    } else {
        common.join(reference)
    }
}

// Keep the mock blobs and mktree wire records in the same independent custody
// directory across invocations. Object IDs are content-derived fixture IDs.
#[cfg(not(verus_keep_ghost))]
fn object_id(kind: &str, data: &[u8]) -> String {
    let mut hash = Sha256::new();
    hash.update(format!("{kind} {}\0", data.len()));
    hash.update(data);
    hex::encode(hash.finalize())
}

#[cfg(not(verus_keep_ghost))]
fn store_object(custody: &Path, kind: &str, bytes: &[u8]) -> String {
    let oid = object_id(kind, bytes);
    fs::write(custody.join("objects").join(&oid), bytes).unwrap();
    oid
}

#[cfg(not(verus_keep_ghost))]
fn retained_trees() -> [String; 5] {
    let blob = |name, bytes: &[u8]| format!("100644 blob {}\t{name}\0", object_id("blob", bytes));
    let directory = |name, tree: &str| {
        format!(
            "040000 tree {}\t{name}\0",
            object_id("tree", tree.as_bytes())
        )
    };
    let data = blob("bytes", b"\0content\r\n");
    let generated = directory("data", &data);
    let retained = directory("generated", &generated);
    let recovery = blob("recover-me", b"raw\0bytes");
    let partial = blob(MARKER, b"") + &directory("generated", &recovery);
    [data, generated, retained, recovery, partial]
}

#[cfg(not(verus_keep_ghost))]
fn read_blob(custody: &Path, oid: &str, path: &str) -> Vec<u8> {
    let mut oid = oid.to_owned();
    let mut components = path.split('/').peekable();
    while let Some(name) = components.next() {
        let tree = fs::read_to_string(custody.join("objects").join(&oid)).unwrap();
        let wanted = if components.peek().is_some() {
            "040000 tree "
        } else {
            "100644 blob "
        };
        oid = tree
            .split_terminator('\0')
            .filter_map(|row| row.split_once('\t'))
            .find_map(|(kind, entry)| (entry == name).then(|| kind.strip_prefix(wanted).unwrap()))
            .unwrap()
            .to_owned();
    }
    fs::read(custody.join("objects").join(oid)).unwrap()
}
