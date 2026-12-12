//! Release acceptance for the version for the admitted tag and public help text.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn program() -> (value: &'static str)
    ensures value@ == "chrono-worktree"@,
{ "chrono-worktree" }

pub fn help_fragment() -> (value: &'static str)
    ensures value@ == "chrono-worktree start"@,
{ "chrono-worktree start" }

pub fn accepts(version_matches: bool, help_matches: bool) -> (accepted: bool)
    ensures accepted == (version_matches && help_matches),
{
    version_matches && help_matches
}
}

#[cfg(not(verus_keep_ghost))]
fn matching_lines(mode: &str, pattern: &str, path: &str) -> Result<bool, String> {
    use std::io::Write;
    let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
    let mut found = false;
    let mut out = std::io::stdout().lock();
    for line in bytes.split(|b| *b == 10) {
        if if mode == "-Fx" {
            line == pattern.as_bytes()
        } else {
            line.windows(pattern.len())
                .any(|part| part == pattern.as_bytes())
        } {
            out.write_all(line)
                .and_then(|_| out.write_all(b"\n"))
                .map_err(|e| e.to_string())?;
            found = true;
        }
    }
    Ok(found)
}

#[cfg(not(verus_keep_ghost))]
fn main() -> Result<(), String> {
    let arguments: Vec<_> = std::env::args().skip(1).collect();
    if arguments == ["--build"] {
        return release_build::build().map_err(|e| e.to_string());
    }
    observe(&arguments)
}

#[cfg(not(verus_keep_ghost))]
fn observe(arguments: &[String]) -> Result<(), String> {
    let [tag, version, help_file] = arguments else {
        return Err("usage: release_observation TAG VERSION HELP_FILE".into());
    };
    // The release source already admitted this tag. Preserve the original shell's byte delimiters.
    let core = tag.strip_prefix('v').unwrap_or(tag);
    let core = core.split_once('-').map_or(core, |(version, _)| version);
    let version_matches = version == &format!("{} {core}", program());
    let help_matches = matching_lines("-F", help_fragment(), help_file)?
        && matching_lines(
            "-Fx",
            "chrono-worktree host-maintenance-notify --host-root ROOT",
            help_file,
        )?;
    let admitted = accepts(version_matches, help_matches);
    if admitted {
        Ok(())
    } else {
        Err(format!("unexpected release observation for {arguments:?}"))
    }
}

#[cfg(not(verus_keep_ghost))]
mod release_build {
    use std::{
        env, fs,
        io::Write,
        path::{Path, PathBuf},
        process::Command,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> + 'a;
    fn exercise(binary: &Path, temp: &Path, tag: &str, run: &mut Run<'_>) -> Result<()> {
        let mut cmd = Command::new(binary);
        cmd.arg("--version");
        let (code, stdout, stderr) = run(&mut cmd, b"")?;
        let version = std::str::from_utf8(&stdout)?
            .trim_end_matches('\n')
            .to_string();
        std::io::stderr().write_all(&stderr)?;
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }
        let mut cmd = Command::new(binary);
        cmd.arg("--help");
        let (code, stdout, stderr) = run(&mut cmd, b"")?;
        fs::write(temp.join("release-help"), stdout)?;
        std::io::stderr().write_all(&stderr)?;
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }

        let path = |file: &str| {
            temp.join(file)
                .into_os_string()
                .into_string()
                .map_err(|_| "release path must be UTF-8")
        };
        super::observe(&[tag.to_owned(), version, path("release-help")?])?;
        Ok(())
    }

    pub(super) fn build() -> Result<()> {
        let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
        let root = PathBuf::from(env::var("CARGO_TARGET_DIR")?).join("release");
        let binary = root.join("chrono-worktree");
        exercise(
            &binary,
            &temp,
            &env::var("GITHUB_REF_NAME")?,
            &mut |cmd, _| {
                let out = cmd.output()?;
                Ok((
                    out.status.code().ok_or("child terminated by signal")?,
                    out.stdout,
                    out.stderr,
                ))
            },
        )?;
        let dist = temp.join("dist");
        fs::create_dir(&dist)?;
        let platform = env::var("PLATFORM")?;
        fs::copy(binary, dist.join(format!("chrono-worktree-{platform}")))?;

        Ok(())
    }

    #[test]
    fn release_calls_use_the_actual_sample_and_check_outputs() -> Result<()> {
        let owner = tempfile::tempdir()?;
        let temp = owner.path();
        let binary = Path::new("/release/program");
        let mut calls = 0;
        let mut mock = |cmd: &mut Command, input: &[u8]| -> Result<_> {
            calls += 1;
            assert_eq!(cmd.get_program(), binary);
            match calls {
                1 => {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--version"]);
                    assert_eq!(input, b"");
                    Ok((0, b"chrono-worktree 1.2.3\n".to_vec(), b"".to_vec()))
                }
                2 => {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--help"]);
                    assert_eq!(input, b"");
                    Ok((0,b"chrono-worktree start\nchrono-worktree host-maintenance-notify --host-root ROOT\n".to_vec(),b"".to_vec()))
                }
                _ => panic!("unexpected release process"),
            }
        };
        exercise(binary, temp, "v1.2.3-rc.1", &mut mock)?;
        assert_eq!(calls, 2);
        let mut failed = 0;
        let result = exercise(binary, temp, "v1.2.3-rc.1", &mut |_, _| {
            failed += 1;
            Ok((7, Vec::new(), Vec::new()))
        });
        assert!(result.is_err());
        assert_eq!(failed, 1);
        Ok(())
    }
}
