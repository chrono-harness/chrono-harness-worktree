//! Dispatch a contributor request to the applicable independently installed provider.
use vstd::prelude::*;

verus! {
#[derive(PartialEq, Eq, Debug)]
pub enum ProviderOutcome { Accepted, Unavailable, Failed }

pub fn provider_outcome(code: u8) -> (outcome: ProviderOutcome)
    ensures
        (outcome == ProviderOutcome::Accepted) == (code == 0),
        (outcome == ProviderOutcome::Unavailable) == (code == 78),
        (outcome == ProviderOutcome::Failed) == (code != 0 && code != 78),
{
    match code {
        0 => ProviderOutcome::Accepted,
        78 => ProviderOutcome::Unavailable,
        _ => ProviderOutcome::Failed,
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{dispatch, refusal_advisory};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{ProviderOutcome, provider_outcome};
    use crate::document::{decode, no_symlink_parents};
    use crate::process::{CommandSpec, observed, validate_command};
    use crate::{CliOutput, configuration};
    use serde::Deserialize;
    use std::collections::BTreeMap;
    use std::path::Path;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Routes {
        exact: Vec<Route>,
        any: Vec<Route>,
        pending: Vec<String>,
        fallback: Vec<String>,
        timeout_seconds: u64,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Route {
        command: Vec<String>,
        present: Option<Vec<String>>,
    }

    fn execute(root: &Path, command: &CommandSpec, input: &[u8]) -> Result<CliOutput, String> {
        let result = observed(root, command, input, None, command.output_limit_bytes, None)?;
        if result.failure.is_some()
            || !result.owned_work_joined
            || !result.stdout_complete
            || !result.stderr_complete
        {
            return Err(format!(
                "incomplete contributor operation {}: {:?} {}",
                command.program, result.failure, result.stderr
            ));
        }
        Ok(CliOutput {
            exit_code: u8::try_from(result.exit_code).map_err(|_| "invalid provider exit")?,
            stdout: result.stdout,
            stderr: result.stderr,
        })
    }

    fn expand(token: &str, values: &BTreeMap<&str, &str>, host: &Path) -> Result<String, String> {
        if let Some(value) = values.get(token) {
            return Ok((*value).to_owned());
        }
        if let Some(name) = token
            .strip_prefix("{env:")
            .and_then(|value| value.strip_suffix('}'))
        {
            if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return Err(format!("invalid contributor environment name {name:?}"));
            }
            return std::env::var(name).map_err(|e| format!("contributor environment {name}: {e}"));
        }
        if let Some(path) = token.strip_prefix("{host}/") {
            crate::document::relative_path(path)?;
            return host
                .join(path)
                .into_os_string()
                .into_string()
                .map_err(|_| "non-UTF8 host path".into());
        }
        Ok(token.to_owned())
    }

    /// An owned refusal uses the same host-declared pending command as a completed allocation.
    pub(crate) fn refusal_advisory(args: &[String], routes: &str) -> Result<CliOutput, String> {
        let allocation = args.get(1..15).ok_or("missing allocation arguments")?;
        let mut request = allocation.to_vec();
        request.splice(2..2, ["--routes".to_owned(), routes.to_owned()]);
        routed(&request, true)
    }

    pub(crate) fn dispatch(args: &[String]) -> Result<CliOutput, String> {
        routed(args, false)
    }
    fn routed(args: &[String], advisory_only: bool) -> Result<CliOutput, String> {
        let [
            root_key,
            root,
            routes_key,
            routes_path,
            kind_key,
            kind,
            name_key,
            name,
            path_key,
            path,
            base_key,
            base,
            selection_key,
            selection,
            disk_key,
            disk,
        ] = args
        else {
            return Err("invalid allocate-contributor arguments".into());
        };
        if [
            root_key,
            routes_key,
            kind_key,
            name_key,
            path_key,
            base_key,
            selection_key,
            disk_key,
        ]
        .map(String::as_str)
            != [
                "--host-root",
                "--routes",
                "--kind",
                "--name",
                "--path",
                "--base",
                "--selection",
                "--allow-low-disk",
            ]
            || !matches!(selection.as_str(), "exact" | "any")
            || !matches!(disk.as_str(), "0" | "1")
        {
            return Err("invalid allocate-contributor request".into());
        }
        let root = std::fs::canonicalize(root).map_err(|e| e.to_string())?;
        let host = root.to_str().ok_or("non-UTF8 host root")?;
        let (config, _) = configuration(&root, ".chrono-harness/worktree.json")?;
        let policy = config
            .allocation
            .as_ref()
            .ok_or("missing allocation policy")?;
        let routes: Routes = decode(
            &std::fs::read(no_symlink_parents(&root, routes_path)?)
                .map_err(|e| format!("{routes_path}: {e}"))?,
        )?;
        let values = BTreeMap::from([
            ("{host}", host),
            ("{kind}", kind.as_str()),
            ("{name}", name.as_str()),
            ("{path}", path.as_str()),
            ("{base}", base.as_str()),
            ("{selection}", selection.as_str()),
            ("{allow-low-disk}", disk.as_str()),
        ]);
        let spec = |argv: &[String]| -> Result<CommandSpec, String> {
            let (program, tail) = argv.split_first().ok_or("empty contributor command")?;
            let command = CommandSpec {
                program: expand(program, &values, &root)?,
                args: tail
                    .iter()
                    .map(|arg| expand(arg, &values, &root))
                    .collect::<Result<_, _>>()?,
                env: BTreeMap::new(),
                timeout_seconds: routes.timeout_seconds,
                output_limit_bytes: config.output_limit_bytes,
            };
            validate_command(&command)?;
            Ok(command)
        };
        if advisory_only {
            return execute(&root, &spec(&routes.pending)?, &[]);
        }
        let fallback = spec(&routes.fallback)?;
        if !policy.kinds.contains(kind)
            || name.is_empty()
            || name.contains('/')
            || base.is_empty()
            || base.starts_with('-')
        {
            return execute(&root, &fallback, &[]);
        }
        let pending = spec(&routes.pending)?;
        let selected = if selection == "exact" {
            &routes.exact
        } else {
            &routes.any
        };
        // Validate all declared commands in the selected route before its first effect.
        let providers = selected
            .iter()
            .map(|route| {
                Ok((
                    spec(&route.command)?,
                    route.present.as_deref().map(&spec).transpose()?,
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let mut diagnostics = String::new();
        for (command, presenter) in providers {
            let mut result = execute(&root, &command, &[])?;
            diagnostics.push_str(&result.stderr);
            match provider_outcome(result.exit_code) {
                ProviderOutcome::Unavailable => continue,
                ProviderOutcome::Failed => {
                    return Ok(CliOutput {
                        stderr: diagnostics,
                        ..result
                    });
                }
                ProviderOutcome::Accepted => {
                    if let Some(presenter) = presenter {
                        result = execute(&root, &presenter, result.stdout.as_bytes())?;
                        diagnostics.push_str(&result.stderr);
                    }
                    if result.exit_code == 0 {
                        // The allocation is committed. Preserve its status when the advisory fails.
                        match execute(&root, &pending, &[]) {
                            Ok(advisory) => diagnostics.push_str(&advisory.stderr),
                            Err(error) => diagnostics.push_str(&format!("{error}\n")),
                        }
                    }
                    return Ok(CliOutput {
                        stderr: diagnostics,
                        ..result
                    });
                }
            }
        }
        let result = execute(&root, &fallback, &[])?;
        diagnostics.push_str(&result.stderr);
        Ok(CliOutput {
            stderr: diagnostics,
            ..result
        })
    }
}
