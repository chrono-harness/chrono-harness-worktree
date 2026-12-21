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
    use crate::document::{decode, no_symlink_parents};
    use crate::process::{CommandSpec, observed, validate_command};
    use crate::verified_lifecycle as policy;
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

    // verus-boundary b6591d8e7d06f3717e3c50dac51130012d6460feea0be048ac9927684c47aea9 Supply the captured process fields to provider_exit and render the native diagnostic or CliOutput.
    fn execute(root: &Path, command: &CommandSpec, input: &[u8]) -> Result<CliOutput, String> {
        let result = observed(root, command, input, None, command.output_limit_bytes, None)?;
        let exit_code = policy::provider_exit(
            result.exit_code,
            result.failure.is_some(),
            result.owned_work_joined,
            result.stdout_complete,
            result.stderr_complete,
        )
        .map_err(|incomplete| {
            if incomplete {
                format!(
                    "incomplete contributor operation {}: {:?} {}",
                    command.program, result.failure, result.stderr
                )
            } else {
                "invalid provider exit".to_owned()
            }
        })?;
        Ok(CliOutput {
            exit_code,
            stdout: result.stdout,
            stderr: result.stderr,
        })
    }

    // verus-boundary ff27a6e03431a03a4298f1e9a2d05a24af59bfc95dc5c0411a0062fd8ea13cbd Bind literal, environment and relative host path observations to contributor_token and provider_environment.
    fn expand(token: &str, values: &BTreeMap<&str, &str>, host: &Path) -> Result<String, String> {
        policy::contributor_token(
            token,
            values.get(token).copied(),
            token
                .strip_prefix("{env:")
                .and_then(|v| v.strip_suffix('}')),
            token.strip_prefix("{host}/"),
            |name| {
                if !policy::provider_environment(name.as_bytes()) {
                    return Err(format!("invalid contributor environment name {name:?}"));
                }
                std::env::var(name).map_err(|e| format!("contributor environment {name}: {e}"))
            },
            |path| {
                crate::document::relative_path(path)?;
                host.join(path)
                    .into_os_string()
                    .into_string()
                    .map_err(|_| "non-UTF8 host path".into())
            },
        )
    }

    /// An owned refusal uses the same host-declared pending command as a completed allocation.
    // verus-boundary 1794be815869f50ef8d7a701bb015ea2080f3d7ce8dc00227d72e31fc3f6fef1 Supply the native allocation arguments and route file to refusal_request and invoke advisory-only routing.
    pub(crate) fn refusal_advisory(args: &[String], routes: &str) -> Result<CliOutput, String> {
        routed(&policy::refusal_request(args, routes)?, true)
    }

    // verus-boundary c8a0faaca89ca9555a2ae64ff053a1ea35cbecab8e6f0ae870400fdb2e288f7a Pass the contributor command arguments to the normal native route.
    pub(crate) fn dispatch(args: &[String]) -> Result<CliOutput, String> {
        routed(args, false)
    }
    // verus-boundary b3428891f6013e7175555cc8d73815e1edb964764fb5a2bc6444190d69a111dc Project the fixed CLI fields, host policy and JSON commands into provider_options, contributor_route and resolve_commands with native command validation and execution.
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
        policy::provider_options(
            [
                root_key,
                routes_key,
                kind_key,
                name_key,
                path_key,
                base_key,
                selection_key,
                disk_key,
            ],
            selection,
            disk,
        )?;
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
                args: policy::resolve_commands(tail.len(), |i| expand(&tail[i], &values, &root))?,
                env: BTreeMap::new(),
                timeout_seconds: routes.timeout_seconds,
                output_limit_bytes: config.output_limit_bytes,
            };
            validate_command(&command)?;
            Ok(command)
        };
        let eligible = policy::provider_eligible(
            policy.kinds.contains(kind),
            name,
            name.contains('/'),
            base,
            base.starts_with('-'),
        );
        let (exit_code, stdout, stderr) = policy::contributor_route(
            advisory_only,
            eligible,
            |advisory| {
                spec(if advisory {
                    &routes.pending
                } else {
                    &routes.fallback
                })
            },
            || {
                let selected = policy::provider_list(selection, &routes.exact, &routes.any);
                policy::resolve_commands(selected.len(), |i| {
                    let route = &selected[i];
                    Ok((
                        spec(&route.command)?,
                        route.present.as_deref().map(&spec).transpose()?,
                    ))
                })
            },
            |command, input| {
                let result = execute(&root, command, input.map_or(&[], |s| s.as_bytes()))?;
                Ok((result.exit_code, result.stdout, result.stderr))
            },
        )?;
        Ok(CliOutput {
            exit_code,
            stdout,
            stderr,
        })
    }
}
