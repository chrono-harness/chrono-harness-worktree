<a id="chrono-harness-worktree-使用说明"></a>
# Using chrono-harness-worktree

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Project and examples](https://github.com/chrono-harness/chrono-harness-main)

Create, manage and clean up task worktrees. Target `dev` for everyday development and pull requests. Stable releases come from `main`.

## Start from a fresh checkout

From the repository root, trust the checked-in mise configuration once, then install the selected tools.

```sh
mise trust
mise run harness-setup
```

Run setup at the start of each task. After it refreshes the rules, read [AGENTS.md](../AGENTS.md) or its [CLAUDE.md alias](../CLAUDE.md). Check local reminders with `mise exec -- chrono-pr pr-reminders`. Query GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` using the actual PR number and full head SHA.

## Read command help

For a build of this revision, run `chrono-worktree --help` for English or `chrono-worktree --help=zh-CN` for Chinese. Older pinned tools may lack this option. On `E_WORKTREE`, keep the receipt, check `status` and follow the [recovery guide](../README.md).

## Choose tool versions

Each `mise run harness-setup` selects the latest public stable release of every selected Chrono tool. The installer verifies the downloads and records the versions and platform digests in `.chrono-harness/state/tool-selection/versions.toml`. [Mise](../.config/mise/conf.d/selected-chrono-harness.toml) reads this receipt for subsequent commands. The [base recipe](../.config/mise/conf.d/chrono-harness.toml) supplies defaults before installation and keeps Rust paired with Verus.

For a persistent exception, keep `tool_versions` in [template answers](template-answers.yml) and the corresponding [installer selectors](installer/request.json) in sync. To try prereleases once, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. The override also accepts `stable` or a `v` tag available for all selected tools. Run ordinary setup again to restore the repository selection. Branches, tags and detached HEAD follow the same rules.

If resolution or verification fails, the previous receipt may still be active. Inspect the error and check `mise which chrono-worktree` and `mise which chrono-inputs` before retrying. Commit any refreshed guide before checking the candidate. The [fixed CI components](ci/fixed-components/action.yml) and [maintenance worker](maintenance-worker.toml) have separate version selections.

<a id="本仓验证"></a>
## Verify changes

Run `mise exec -- ./check.sh` from the repository root. See the [product](../crates/worktree) and [native tests](../crates/worktree-tests). Local and GitHub checks share the Git DELTA, proof roots and native test registration. Units run the three pairs of Verus roots and native tests for owner publication, lifecycle and reminders. The aggregate job reads the original results.

Checks read the platform registration, locate Git on PATH and record actual versions and results. Worktree enumeration uses `git worktree list --porcelain -z`, available since [Git 2.36](https://github.com/git/git/blob/v2.36.0/Documentation/git-worktree.txt). Native checks use system Bash. Build configuration pairs Rust with Verus. Verify downloaded assets against release digests and proof originals against the Verus output contract. See the [dependency decision](https://github.com/chrono-harness/chrono-harness-main/pull/278).

## Switch the managed language

In a clean checkout, select English or Simplified Chinese. Commit the regenerated files and answers together.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

## Local worktree maintenance

Run `mise run harness-setup` in the primary checkout to install or refresh this clone's two-hour maintenance service using the [pinned worker](maintenance-worker.toml). CI and linked checkouts skip installation. `CHRONO_WORKTREE_TIMER=off mise run harness-setup` skips this installation only. To stop an existing service, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` in the primary checkout.

After an upgrade, use `mise exec -- chrono-worktree status --host-root .` to review registrations and protection reasons. Existing registrations require explicit migration. Confirm the checkout's owner, pending work and [cleanup policy](cleanup.json) before running `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy` in the primary checkout for each registered absolute path. If migration fails, preserve the checkout and follow the receipt.

Previously, reuse and deletion depended on creation age (23 and 24 hours respectively). Both now require 24 continuous idle hours since first observation, last managed use and last write. Readers must hold a lease. Active or unknown usage, pending diagnostic handoffs and preservation failures protect the checkout. Maintenance keeps the original branch. Use `original_ref`, `index_ref` and `retained_ref` from the receipt's `source_preservation` to [restore and check the changes](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50) in a new directory.

### Reclaim Cargo caches after task handoff

The two-hour service uses the [primary checkout's script](maintain-linked.sh) under both machine and worktree leases. The [dispatch directory](worktree.json) stays in place. In handed-off linked worktrees, the script checks two cache locations under `.chrono-harness/state/`.

- `<number>-<task>/target/debug/incremental/` holds a task's incremental build files.
- `native-check/check-<suffix>/cargo/debug/incremental/` belongs to one native check. The suffix must be 16 ASCII letters or digits. A single-link `.chrono-native-owner` file must match the allocation's device and inode. The script checks for open allocation handles and readers throughout `cargo`. A test repository beside `cargo` stays intact.

More than 24 hours after the last write or metadata change, the script checks the physical path, volume, Cargo tag and build lock file, Git ownership and index, and open readers. Only single-link rustc object files, pre-LTO bitcode and known incremental tables qualify. Active tasks, unmarked caches, links, lock files, original reports, failure executables and unknown files remain. Failure to read the index or finish deletion is reported.

Read `linked_scratch_maintenance` in the maintenance report for the selected command, exit and output. Compare the actual files and allocated space before and after. Cargo regenerates the released data when needed. Install the selected Worktree reader before enabling this registration. For rollback, remove the dispatch setting first and confirm compatibility before reverting the reader.
