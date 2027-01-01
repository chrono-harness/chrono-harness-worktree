# chrono-harness-worktree

[简体中文](README.zh-CN.md) · [Setup](.chrono-harness/USAGE.md) · [Recovery](#resume-a-failed-enrollment) · [Maintenance](#manage-the-host-service) · [Allocation reference](#configure-contributor-allocation) · [SPEC](spec/catalog.json)

Create, manage and clean up task worktrees. From the repository root, install the [selected tools](.chrono-harness/USAGE.md#choose-tool-versions) and run `mise exec -- ./check.sh` for checks affected by the change. The [installation script](.chrono-harness/ci/install.sh) and mise configuration select pinned Verus.

## Migrate Git configuration for 0.2.0

Set `"git":{"program":"git"}` in the worktree configuration and declare PATH or give an explicit path. Omit `sha256` and `expected_version`. Existing null values mean no constraint. Non-null values fail configuration parsing. Select current host policy by platform with `chrono-git-configs/v1` or point directly to a schema 5 document. Upgrade the registration reader and declarations together. Schema 3 and 4 documents are limited to historical inputs and migration. Identity selectors v2 and v3 have no safe platform-only mapping.

For automatic protection, validate the fixed registrations of a separate Git coordinator as data only after checking common ownership. The invoking checkout always requires schema 5.

The version probe records its actual output. Git commands must supply the capabilities they use. A failed command retains its diagnostic. Each probe and bound command checks the executable before and after running. This catches lasting changes, including during the last command, but cannot establish publisher identity or detect a transient replacement restored between reads. Keep trusted installation and download verification in place.

## Choose a checkout

By default, `start` and `reconstruct` fetch the workflow target. For a feature due on an integration branch, pass its short name when the host registers a full check origin and a feature role.

```sh
chrono-worktree start --host-root . --config .chrono-harness/worktree.json --kind feature --name card --path ../card --base integration/team/one
```

The source and fetched workflows must both recognize the integration branch. The creation receipt records `target_ref`. Resume preserves it. Full and lightweight local checks on registered features validate the origin and fetch the same branch again. A missing receipt, conflicting role or unavailable target stops the check. The workflow judge receives both the original observation and the current time when branch identity is complete.

Upgrade the workflow judge and Worktree before using this option. An older Worktree uses the default target for checks. Keep the original feature checkout and its receipts until validation against the selected branch finishes.

Before assigning work, run `chrono-worktree require-common-dir --anchor CHECKOUT --path TARGET` with the checkout holding the entry point as anchor. If you know the physical common directory use `--common-dir DIR`. This only reads Git and filesystem state, even before enrollment. Compare `common_dir` and `expected_common_dir` in stdout JSON. Exit 0 means the same clone, 1 a different clone. Unverifiable arguments or paths exit 2 with `reason` and `detail` in stderr JSON.

For a host with worktree maintenance, request a contributor checkout and use the returned `path`.

```sh
chrono-worktree allocate --host-root . --kind KIND --name NAME --path DEST --base REV --selection exact --allow-low-disk 0
```

Use `any` to prefer the registered branch, then a clean peer meeting host HEAD age, stale marker and compatibility file requirements. Expect `succeeded` for creation, `reused` for resume and `claimed` for reassignment. Preparation failure retains branch and directory. Submit the same request to resume preparation.

New repositories can set `"initial_remote_default": true` in the template's `.chrono-harness/worktree.json`. After initial installation, run `chrono-worktree start` at the initial commit to create an integration worktree. Run setup there and commit the generated bindings. Worktree verifies the remote default branch name and full parentless commit OID. Subsequent commits use the registered workflow target.

## Sync the main checkout

The host runs `chrono-worktree sync-default --host-root ROOT` at task start and finish. It can also run it immediately after confirming a push or merge to the default branch. `ROOT` can be the root of the main checkout or a linked worktree. The command reads the main checkout's committed `.chrono-harness/worktree.json`. Synchronization is enabled by default. Commit `"sync_default_branch": false` at the top level to disable it and avoid network calls from `sync-default`.

When `chrono-worktree finish` reports `finished`, it runs this synchronization after releasing its leases. A sync failure appears separately in `default_branch_sync` and leaves the `finished` result intact. `finish --artifacts-only` skips synchronization.

Each enabled call checks the registered remote's HEAD. If the main checkout already matches both branch and commit, no fetch is needed. Otherwise, the fetched branch and full commit ID must match remote HEAD before any switch or fast-forward. Successful `start`, `reconstruct` and remote branch allocations such as `allocate --base origin/trunk` reuse their fetch for the same decision. Pinned commits and local baselines skip synchronization.

Only a clean, idle main checkout can switch from a named branch to the existing local default branch. The previous branch and linked worktrees are preserved. The command never forces a switch, resets or stashes changes. It verifies the resulting branch and commit.

Read `default_branch_sync.status` and `default_branch_sync.reason` in the JSON report. For `sync-default`, even a skip or disabled policy returns top-level `status: succeeded` and exits 0. Errors exit 2.

| Sync status | Meaning |
| --- | --- |
| `up-to-date` | The main checkout already matched the remote branch and commit. |
| `switched` | The checkout changed branches. The local default branch already pointed to the target commit. |
| `fast-forwarded` | The local default branch, index and files advanced, switching branches first if needed. |
| `skipped` | A safety check prevented synchronization. Examples include a dirty, busy or detached checkout, a missing or occupied target branch, local history ahead or diverged, or a remote that moved after the fetch. |
| `disabled` | The committed policy disabled synchronization. |
| `error` | Synchronization failed, for example because the remote was unreachable. |

## Save and publish work

1. Run `chrono-worktree checkpoint --host-root . --message-file FILE` to commit current working files and index. An empty message path selects the default. On `host maintenance is busy`, repeat in a separate terminal with `--wait-for-maintenance`. The kernel wakes it when the last holder closes the coordination lease. It rechecks registration and HEAD and takes the checkout initialization lease before an ordinary Git commit. Repeating on a clean checkout returns the same commit.
2. Run `chrono-worktree publish --host-root . --branch BRANCH --commit REV` for a commit on the current branch. Check remote preservation with `required_commit` and `observed_tip`. With `--summary`, success includes remote name and endpoint, branch, requested and observed commits and ancestry. Checkpoint summaries give event, state, full branch ref, parent and commit on stdout. Refusals give `WORKTREE_RETAINED` and a reason on stderr.
3. Once all host writers have joined, `chrono-worktree finalize --host-root . --branch BRANCH --writers-joined 1` combines the steps. With `finalize --summary`, saving precedes destination verification and publication. A mismatch prevents remote publication and retains the local commit.
4. Return a registered linked checkout at its current HEAD with `chrono-worktree mark-stale --host-root . --path WORKTREE`. For a previously failed preparation, commit the contributor's files on the original branch first. After return, `remove-named` checks allocation marker, original branch, ancestry and current return marker under coordination and initialization leases before applying source and ignored-file protection.

## Preview and remove checkouts

Use `chrono-worktree remove-named --host-root . --names "DIR1 DIR2"` for registered directory names or `chrono-worktree sweep-expired --host-root . --base HEAD` for linked checkouts past the host HEAD age threshold. Each result lists path and disposition. Active leases, source to preserve and Git operations protect the checkout. Branch refs still point at their commits. Add `--summary` for itemized receipts.

After publishing a temporary mirror, use `chrono-worktree remove-exact --host-root . --path "$physical_path" --expected-head "$confirmed_commit"`. Supply the exact registered physical absolute path and remotely confirmed full commit OID. Registration, locks, HEAD or source protection mismatches fail and retain the target. Other directories of the same name are irrelevant.

### Preview a manifest

Run `chrono-worktree clean-manifest --manifest FILE --host-root REPO --root DIR` to preview JSON `paths` in input order. Append `--delete` to execute. The root defaults to `/tmp/ie0904`. Default `--min-age-min` is 15 and accepts fractions. Registered worktrees use Git identity. Other files and directories use their own modification times. Inspect each path's eligibility, reason and status plus ordered `would_remove` and `removed` lists. Per-item retention exits 0, usage errors 64 and operation failures 74. `--source` can identify the same repository and existing callers can pass `--base REV`.

### Choose the age policy

Run `chrono-worktree clean-lanes --host-root ROOT --base REV [--report-base LABEL]` for a read-only preview in Git registration order. It excludes the main checkout and lists all linked checkouts. Candidates have registered HEAD commits strictly over six hours old, including dirty or Git-locked trees. Stdout contains item JSON and a `scope: "full"` summary. The host uses `refs/remotes/origin/dev` as Git base and Make's BASE as a display label only. Likewise, `sweep-expired --host-root . --base refs/remotes/origin/dev --report-base LABEL --summary` resolves the base before enumeration. Summary `base_revision` echoes the nonempty label or defaults to the base argument.

Append `--force` to the preview for protected cleanup and an operation report. The longer of six hours and the configured threshold applies. Git locks, source needing preservation, unfinished Git operations, busy leases and registration repairs retain checkouts. Git removal or identity errors fail the summary and exit status. Branches remain.

**Legacy removal can delete uncommitted work and locked trees.** Use it only under the host's explicit existing contract.

- `remove-named --legacy --host-root ROOT --names NAMES [--force] --summary` resolves the entire list first. Each Git removal has 1800 seconds unless force allows waiting to completion.
- `sweep-expired --legacy --host-root ROOT --base REV [--report-base LABEL] --summary` verifies the base and removes checkouts strictly over six hours by registered HEAD commit time. Both commands run from the main checkout, can select an identity-verified linked caller and retain branches. Unregistering an old location leaves a moved directory in place.
- `clean-lanes --legacy --host-root ROOT --base REV [--report-base LABEL] --force` applies the six-hour rule with `scope: "full"`. Omitting final force is a usage error. It can remove unfinished operations and handle missing pointers or paths that pass legacy identity checks. Moved trees remain previewable when reverse registration pointer, common directory and HEAD agree. Protected execution leaves them for named recovery. The caller supplies legacy agent pending hints.

## Manage the host service

Run `chrono-worktree host-maintenance --host-root MAIN` for age cleanup under the host maintenance lock. Inspect `status.json` beside the lock. With `--summary`, a linked worktree can request a round from main and receive busy, completion or failure plus the consumed count.

- From main or a linked checkout use `chrono-worktree host-maintenance-notify --host-root .` to enqueue under main's declared `requests/`. Names are 32 lowercase hexadecimal UUIDv4 digits. Exit 0 reports installation state. An unavailable queue exits 1 with a reason. Busy locks and failures keep requests. Completed rounds acknowledge only requests present at the start.
- Check registration, last receipt and queue count with `chrono-worktree host-maintenance-status --host-root .`.
- With pinned chrono-distribution and mise on PATH, run `chrono-worktree host-maintenance-install --host-root . --label-prefix PREFIX --worker-pin PATH` from either checkout to install or refresh a user service. PATH points to a worker release pin committed in main. Installation verifies the shared clone copy, registers queue events and a 7200-second interval in the launchd or systemd user session, then enqueues a request.
- If main's `automatic_cleanup` selects managed policy, installation instead schedules `maintain` every two hours without an allocation queue and rejects `--legacy`. Check `operation` and `interval_seconds` in the receipt. The pinned worker searches system directories and main's `.chrono-harness/bin`. Install `chrono-harness` there for original retention. Main's path cannot contain a colon. Reinstall with the same prefix to refresh the interval. Uninstall before changing custody. A stopped service, outstanding lease or preservation failure leaves expired objects in place.
- Without a prebuilt worker, pass `--worker-source-pin PATH` to select the committed Worktree Cargo mise configuration with a full Git commit, `chrono-worktree` crate and binary and locked dependencies. Cargo needs Rust to build in a temporary directory. The resident worker takes its name from the binary's SHA-256.
- From either checkout run `chrono-worktree host-maintenance-uninstall --host-root . --label-prefix PREFIX` with the original prefix. The tool checks the clone's service name and unit files before deactivation through the original manager. Existing requests and maintenance results remain readable.

### When a scheduled worker falls behind

Install once with a Worktree installer and release worker that support self-checks. An older registration lacks the pin path and an older worker cannot run this check. On each scheduled invocation the worker compares its executable bytes with the platform checksum in the primary checkout’s committed `--worker-pin` file. Matching bytes require no download or restart. Source builds have no release checksum.

Look for `W_WORKTREE_WORKER_PIN` in the service’s `worker.log` on macOS or user journal on Linux. For `mismatch`, run the next line in the host’s usual installation shell with mise, chrono-distribution and any configured diagnostics on PATH. The command uses the original label prefix and scope. For `unknown`, resolve the reported pin, registration or lock problem first. The diagnostic leaves the maintenance result and active leases intact.

At a launchd wake, the pinned worker checks both output descriptors in the directory containing `service.json`. If `worker.log` has reached 16 MiB, the current invocation continues writing to `worker.log.pending/raw`. A single run can exceed the threshold. On the next wake launchd creates a fresh `worker.log`. Once all writers have released the old file, the worker compresses it and checks the persisted bytes by decoding them before releasing the raw copy. The service retains each generation under `worker.log.<claim digest>/`. If compression saves no space, read `raw` there.

From a generation’s `archive/` directory run `compression_tool -decode -a zlib -i worker.log.deflate | shasum -a 256` on macOS. Compare the result with the first value of `original` in `receipt.json`. The second value gives the decoded byte count. The format is raw DEFLATE. The service keeps these generations and earlier manual archives without an expiry. Linux keeps using the user journal.

If `W_WORKTREE_LOG_ROTATION` appears, preserve the pending directory and check the named file, available space and writers. The next wake can resume interrupted work. A busy writer, changed identity or failed readback prevents removal and leaves the maintenance result intact.

The installer reads the program selected by launchd or systemd and hashes the file before publishing `loaded_program` and `loaded_sha256`. A download or checksum error leaves the old service alone. After an activation or readback failure the installer attempts to restore the previous files and service. Inspect any recovery errors before retrying the same command.

### Recover files after removal

Set `allocation.removal_timeout_seconds` for Git removal alone. Other Git calls use `timeout_seconds`. After interruption following pointer removal, a named retry verifies the previously recorded directory and registration identity and moves remaining files and registration metadata to the receipt's `recovery_directory` before unregistering. Unmatched anomalies remain in place even during automatic maintenance. Failure receipts include preserved local refs.

Select ignored directories with `allocation.retained_ignored_directories`. Worktree saves regular file bytes and Git executable bits and rechecks the whole tree before deletion. Use the independent store under the Git common directory named by `retained_ignored_repository`. There, inspect `retained_ignored_ref` under `refs/chrono-worktree/retained-ignored/` with `git ls-tree -r <ref>` and retrieve files with `git show <ref>:<path>`. Only after recovery and release by all consumers, use `git update-ref -d <ref> <tree-oid>`. Identical content shares a tree ref. Undeclared ignored files, symlinks and nested repositories remain in place. Set `allocation.index_observation_limit_bytes` large enough for either complete list, tracked index flags or ignored files observed before and after preservation. Overflow retains the checkout.

<a id="续作登记失败的工作树"></a>
## Resume a failed enrollment

If `start` created and unlocked the branch but a missing cleanup directory registration caused failure, commit the registration repair there. From the original coordinator run `chrono-worktree resume-start --host-root . --config .chrono-harness/worktree.json --plan .chrono-harness/state/worktrees/resume.json`. Supply the original receipt's repository-relative path and file digest, absolute destination, short branch and current full commit.

```json
{
  "schema": "chrono-worktree-maintenance/v1",
  "operation": "resume-start",
  "receipt": {"path": ".chrono-harness/state/worktrees/start-….json", "sha256": "<original SHA-256>"},
  "path": "/absolute/path/to/worktree",
  "branch": "integration/42-repair",
  "head": "<current commit OID>"
}
```

The command checks the original Git creation, unlock and current attachment before enrolling custody at repaired HEAD. Success preserves creation time and fork point. If publication stops, reuse the plan or continue repository checks from the published record.

<a id="恢复显式清理的登记"></a>
## Reconcile explicit cleanup

Run `finish` first for an enrolled tree. Explicit `cleanup` from the original coordinator locks enrollment before removal and records the terminal state in its receipt. After publication it delivers the result to that enrollment.

If both directory and Git metadata are gone but delivery is incomplete, run `chrono-worktree reconcile-cleanup --host-root . --config .chrono-harness/worktree.json --plan .chrono-harness/state/worktrees/reconcile.json` from the coordinator. Copy `terminal` from the target's `terminal.established` and use the original coordinator's report directory.

```json
{
  "schema": "chrono-worktree-maintenance/v1",
  "operation": "reconcile-cleanup",
  "path": "/absolute/path/to/worktree",
  "head": "<full terminal commit OID>",
  "terminal": "<terminal record SHA-256>",
  "receipt": {"path": ".chrono-harness/state/worktrees/cleanup-….json", "sha256": "<cleanup receipt SHA-256>"}
}
```

Recovery verifies pinned configuration, intent, retained commit and Git registration. Earlier receipts lack pre-removal physical identity. The command checks original Git removal and current absence, keeping terminal records and originals. Subsequent maintenance reports `observed-absent`. Reuse the plan to verify completed handoff.

<a id="固定历史提交的工作树"></a>
## Inspect a historical commit

For self-managed hosts, run the following from main. Committed `.chrono-harness/worktree.json` selects Git and report directory. The destination must be new. The commit must exist locally and may predate host configuration. Success registers detached HEAD at that commit. The host owns later use and removal. With `automatic_cleanup`, use the registered lifecycle entry.

```sh
chrono-worktree checkout-detached --host-root . --commit "$commit_oid" --path ../historical
```

## Maintain several clones

Use `chrono-worktree maintain --host-root PRIMARY --scope /absolute/scope.json` from a trusted, configured primary. The entry publishes one summary. Omit `--scope` for ordinary single-clone maintenance. Keep the local JSON under the operator's control. Start with an empty `owners` array for discovery only. The entry still publishes its receipt.

```json
{
  "schema": "chrono-worktree-scope/v1",
  "roots": ["/work/projects"],
  "owners": [{
    "root": "/work/projects/a",
    "root_id": "1:123",
    "common_id": "1:124",
    "config_sha256": "<SHA-256 of worktree.json>",
    "cleanup_sha256": "<SHA-256 of cleanup.json>"
  }]
}
```

Use absolute physical roots and trusted primary directories. Obtain each decimal device and inode pair from the primary and its physical `.git` directory respectively. Pin the exact bytes of both files in `.chrono-harness/` as lowercase hex. Authorize only independently trusted installations, including their Git metadata, programs, environment and policy. Discovered names and hashes provide no authorization. A primary must be inside the roots or be the entry explicitly listed as an owner. Include its linked checkout locations. Worktree reads directory entries and Git pointers without following symlinks or invoking discovered programs. An unrelated checkout needs no integration. It stays protected.

The existing machine lock covers the whole run. Each listed owner uses its own coordinator and target leases, release conditions, idle clock and retention policy. Each runs at most once. Scope files cannot call other scopes. After adopting a compatible retention owner, a primary can independently select `"expire_local_check_slots":[".chrono-harness/state/collection/check.json"]` and `"expire_collection_baselines":true` on its owner record. These choices apply only to the primary. Missing selected results fail the round.

To include local check reports in enrolled linked checkouts, add `"expire_linked_check_slots":[".chrono-harness/state/collection/check.json"]` to the same owner. Omission keeps the ordinary sweep. Only a fully handed-off terminal checkout with verified policy and attachment, no pending use and an exclusive lease can submit these slots. Runner checks expiry, publication, inputs and readers. A failed report stays protected until an independent handoff. Inspect `local_check_slots` in the source result in `complete_inventory`. Each selected slot must report `released`, `retained` or `unoccupied`. A missing or unrecognized result fails that source. Releasing a slot leaves checkout eligibility to ordinary maintenance.

A Git attachment outside the scope blocks its owner. By default, when only a historical enrollment points outside the roots, maintenance preserves the record and reports `empty`, `pending` or `unknown` under `worktree_status.namespace_issues` without probing the excluded address. Empty metadata cannot establish physical absence. Independent producers can still publish receipts in `producer_drains`. The round remains incomplete and defers retention that depends on the missing observation.

If a checkout and its Git registration disappeared, you can authorize a read-only check of that exact address. In the owner's receipt, use `worktree_status.namespace_issues[].record_path` to locate the enrollment. Check `owner.json` against the coordinator and copy its canonical absolute `path`. Run `shasum -a 256 ledger.json` in that record directory. Add the following field to the corresponding object in `owners`, using the 64 lowercase hex digits from the original file. List each address once per owner. It must be outside every scan root and cannot contain a scan root.

```json
{
  "historical_absences": [
    {"path": "/work/former/task", "ledger_sha256": "<SHA-256 of ledger.json>"}
  ]
}
```

The existing maintenance round checks the named address without scanning its parent. With exclusive access, matching records, confirmed absence and protected originals, the owner reports `record_kind: "historical-absence"` in `worktree_status.worktrees`. The enrollment, task state and required originals stay intact. This observation proves neither handoff nor removal. The usual retention checks still apply. A busy lease, symlink, reused address, Git conflict, changed ledger or missing evidence prevents verification and defers dependent cleanup.

To take one missing registration out of scheduling, add `"retire_registration": true` to its `historical_absences` item. Omission or `false` keeps observation only. The same checks apply. The worker requires a single established generation, exclusive metadata and task leases, and verified custody of each prior failure and its intent. Empty records follow the existing empty-record procedure. Missing, conflicting or busy records stay unresolved. Independent eligible records can still proceed.

The worker prepares `handoff.json` and atomically moves the original directory to `<state_directory>/retired-enrollments/<SHA-256 of the absolute address>` without replacing another record. Check `record_kind` for `historical-retirement`, `action` for `retired`, and `handoff.path` (relative to the owner) against `handoff.sha256`. The original status, failure and evidence survive. Task completion remains unknown and the worker claims no physical removal. Retry an interrupted transfer with the same pinned item. After publication the worker verifies the same receipt and returns `already-retired` without appending history. A missing receipt, changed identity or reused address blocks verification. A `verify-retirement` issue identifies the moved record whose verification failed.

After verification you can drop the item. The archive stays outside the active inventory. Ordinary report expiry still protects required originals, including on hosts without Runner. Each retired address keeps one directory and its generation lease. The address remains reserved to protect the original address-based consumer. Use a different address for new work.

Append the same `--scope /absolute/scope.json` to the managed `host-maintenance-install` command. The 7200-second service pins the file with `--scope-sha256`. A changed file stops dispatch. Reinstalling with the same identity refreshes the worker. Explicitly uninstall before changing or dropping the scope. Before retirement, you can roll back by uninstalling with the scoped worker and installing the previous worker without a scope. Keep an archive-aware worker while transfers or retired records exist.

Read `maintenance_scope` in the entry's `report_path`. Check `complete`, `errors`, `members` and each `owners[].receipt` relative to that owner. Each original links its full inventory and actual actions. Discovery partitions paths into disjoint groups. Overlapping roots share one traversal and each explicit directory has a row. Each hard-link name contributes its own 512-byte block count, so shared blocks can appear more than once. Read errors and identity changes make the observation incomplete. `remaining` is a second non-atomic observation after dispatch. Physical release is unknown. Strict runs return 2 for incomplete coverage. Correct the failed input before the next round. Preserve original reports, unknown attachments, active leases and unfinished work.

### Allow other clients' linked checkouts to coexist

For routine maintenance, set `"read_only_companions": true` alongside `roots` and `owners` in the operator's scope file. Follow the uninstall and reinstall procedure above. The default is false. The option takes effect only with a matching `--scope-sha256`, as supplied by the installed worker. For a strict audit run `maintain --host-root PRIMARY --scope /absolute/scope.json` without the digest, even with the same file. Both forms run the owners' usual maintenance. A digest pins bytes and cannot identify who triggered the command.

When the only gaps are verified Git worktrees without enrollment, the pinned opt-in round can exit 0 with `maintenance_scope.managed_success=true` and `complete=false`. Check `owners[].inventory.read_only_companions` for addresses and `remaining.errors` for changes during the final scan. Each affected owner still has `complete=false`. Its published inventory stays `incomplete` with both coverage flags false and `unknown-declarations` in the original. The worker only observes these checkouts. It does not enroll them, run their programs, use their cleanup policies or reclaim their contents.

The checkout and Git metadata must match in both directions inside the scope. The directory, Git file and metadata must retain their identities. An empty or damaged enrollment, another missing declaration, a failed measurement, a changed attachment or an owner failure prevents this exception. Inspect the original before resuming. To roll back, uninstall, remove the field and reinstall with the previous worker.

<a id="同一台机器如何排队清理"></a>
## Coordinate machine-wide cleanup

On macOS and Linux sharing a local root, Worktree opens `/` read-only and serializes cleanup with exclusive `flock`. Users, projects and clones share the kernel lock without a lock file or permission changes. Roots in containers or chroots with different devices or inodes lack this guarantee.

`maintain`, eventful `maintenance-service`, `host-maintenance`, named, exact and age removal, `clean-lanes --force`, `clean-manifest --delete`, explicit cleanup operations and `retire-evidence` acquire the machine lock before host and target leases. Waiting services keep the queue. Ordinary work, notifications and previews skip this lock. Lock failure protects the target and reports the error. Managed deletion children inherit the lock until the final descriptor closes. On `nested machine cleanup`, run independent cleanup after the current round finishes.

<a id="到期工作树在哪一轮进入清理"></a>
## Determine when a worktree can be removed

**Continuous idle time.** In `chrono-worktree-automatic-cleanup/v2`, set the entire `age_policy` to `{"idle_after_seconds":21600,"preserved_branch_prefix":"retained/"}`. This positive duration covers both reuse and deletion. Keep creation-age fields out of this mode. Migrate existing enrollment through policy migration. Enable only where every consumer uses leases, because an external reader can leave no reliable write time.

Observation begins after exclusive acquisition and attachment verification. Managed use, busy or unverifiable leases reset observation. Changes to worktree files, directories, index, HEAD or HEAD log, including metadata changes, postpone collection. A maintenance round may dispose after six full hours. Undeclared ignored files and unfinished Git operations remain in place.

**Keep an ignored file or symlink in place.** With Worktree 0.6.0 installed, commit `"preserve_ignored_in_place":[{"path":"local/data","kind":"file"},{"path":"local/tool","kind":"symlink"}]` in the coordinator's Worktree configuration. This optional list applies only to age preservation, including older linked checkouts. Use exact, distinct, relative paths outside all artifacts and maintenance directories. Remove the setting before downgrading.

Missing entries are optional. Each present entry must have one link, physical parent directories, the declared type and an exact match in the ignored inventory. Worktree records identity and timestamps under `source_preservation.preserved_ignored` and hashes link text without following it. Matches retain the original checkout. Recovery commits omit these local objects. Independent caches still require both registrations, exclusive access and all usual disposal checks. An unknown ignored entry, identity change, overlap or incomplete inventory stops the attempt. The list grants no ordinary checkout admission or deletion rights.

To use the idle disposal fix in Worktree 0.3.5, install [Runner 0.4.1](https://github.com/chrono-harness/chrono-harness-runner/issues/612) first. Roll Worktree back first. A successful `check-removal` with `observe_writes` reports entries created by this guard and their directly affected parent directories. Only exact matches and the parent timestamps of removed outputs are excluded from further idle checks in this attempt. The scanner still visits every child. Under the removal lease, check eligibility again after measurement and acquisition, then require the same physical output directory. A new observation can advance the timestamp of the same parent directory, never a file or replacement directory. A changed or missing observed entry or an invalid reply stops disposal. Runner 0.4.0 returns null on success, so all custody writes still count toward idle time.

During idle cleanup, check `artifact_disposals` for `verified-absent`. Worktree 0.3.6 stops checking observations for a directory and its contents only after removing that directory and confirming its absence. A replacement needs fresh observations. If the guard recorded the direct parent, Worktree rechecks it before removal and updates its timestamp only if its physical identity still matches afterward. Idle checks continue to scan every remaining child. Writes missing from the guard's `observe_writes` reply still count as activity.

Before a new idle disposal, maintenance asks the custodian about at most one immediate regular file per candidate directory. A confirmed enrollment protects that directory. If every remaining directory is protected, the drain reports `preserved` and `held_cache_roots` without starting a cache generation. With independent work, the receipt covers only the selected directories and the checkout stays pending. After the custodian retires the original, a later eligible round checks again. A missing match grants no permission. Interrupted work retains its recovery path, and a refusal during actual disposal still fails with its original intent and receipt.

**Restore both sets of changes.** Read `original_ref`, `index_ref` and `retained_ref` from the receipt's `source_preservation`. Run `git worktree add --detach "$new_path" "$original_ref"` at a fresh path. In that checkout restore working files with `git read-tree --reset -u "$retained_ref"`, then only staging with `git read-tree "$index_ref"`. Inspect staged, unstaged and untracked files using `git status`. When checkout filters apply, read raw bytes via `git cat-file blob "$retained_ref:$file"`. Recovery branches are local.

**Creation time.** This separate policy uses reuse window R and deletion window D with 0 < R < D. `maintain` processes coordinator enrollments sorted by path. Ordinary linked trees use physical directory creation time. Coordinator and cache-only directories have their own policies. See [enumeration](crates/worktree/src/automatic/service.rs) and [age reading](crates/worktree/src/automatic/age.rs).

For a registered active ordinary checkout without a started retirement intent, observed age a allows reuse when a > R and age-based deletion when a > D. Exactly D passes only the reuse age test. Beyond D, both pass and trigger this round's lease and preservation checks even without pending caches. Verus checks the [production predicates](crates/worktree/src/automatic/age.rs). See [selection](crates/worktree/src/automatic.rs), [contract](crates/worktree/src/verified_lifecycle.rs) and [proofs](crates/worktree-tests/tests/verified_lifecycle.rs) for arbitrary ordered windows, equality and one nanosecond beyond.

Maintenance must read registration and creation time, obtain exclusive access, exclude active and unknown consumers, save commits, staged content and source changes in coordinator Git refs and recheck identity and eligibility. Protected files, missing retirement originals or a continuing lease can defer [actual removal](crates/worktree/src/automatic/age.rs) indefinitely even with hourly maintenance.

**Conditional time bound.** Let t be a point strictly after D when all disposal conditions begin to hold continuously. If a complete round obtains a finite snapshot containing the checkout within S, its zero-based position is k, each visit takes at most B and disposal plus verification takes at most C, the checkout and caches disappear by t + S + (k + 1) × B + C. The production cursor advances exactly once per address. Completion requires an absent path and no conflicting Git registration. See [traversal](crates/worktree/src/automatic/service.rs), [confirmation](crates/worktree/src/maintenance.rs) and [step and timing proof](crates/worktree-tests/tests/verified_lifecycle.rs).

Prior protected rounds can be any finite number. S includes scheduling and snapshot delay. B includes processing earlier addresses. This assumes continuous release by consumers, transfer or expiry of retention obligations, source preservation, stable clocks and directory identity, successful Git and filesystem operations and no recreation. Service outages, indefinite locks, permission failures and persistent omissions leave no fixed wall-clock bound.

In [historical macOS acceptance](https://github.com/chrono-harness/chrono-harness-example/pull/29), a launchd user session used 23 seconds for reuse and 24 for deletion and original retention. Six successful scheduled rounds reclaimed the tree, caches and expired reports. A separate three-second retention experiment expired retirement records during consumption and failed three rounds. An [Ubuntu systemd user timer](https://github.com/chrono-harness/chrono-harness-example/actions/runs/45231805116) reclaimed expired worktrees, Python caches and PR reminders while retaining current reminders.

<a id="复用本地完整检查的上下文"></a>
## Reuse local check context

Local units and collection use `chrono-inputs capture-delta` on both endpoints of the fixed DELTA. Explicit units join selected units before capture. Native full checks use the full input contract.

For Worktree v0.3.3, install Registration v0.2.9 and Inputs v0.2.3 first. These versions support bulk exchange for `worktree-inputs-v1`, `capture`, `capture-delta` and `pair`. With earlier receivers, keep using v0.3.2 for small inputs. Roll Worktree back first. Requests and replies below 64 MiB use pipes if they fit the host budget. Otherwise each command exchanges an 80-byte receipt and a private file bound to the operation, length and SHA-256. Worktree preserves the process result, checks the registration reply limit and compares each decoded Inputs result with its published file. The outer context still carries original paths.

To reuse a context for units or collection, install the selected `chrono-judge-workflow` release outside the worktree on its PATH or configure `check_inputs.observation_age_program`. Its `check-observation-age` compares original UTC time against host `max_age_hours`. Identical valid context keeps its original observation time. Expiry creates a new context. Invalid timestamps, thresholds or command failures preserve the original cause.

Optionally commit `check_inputs.optional_input_file` in the same worktree configuration, for example `.chrono-harness/state/tool-selection/versions.toml` for installer selections. Omission keeps existing checks. The file may be absent. When present its dedicated directory accepts only that named regular file. Preparation reads it before and after work, compares SHA-256 and size and records both observations.

Worktree reads Git and checkout state. The installed `chrono-judge-registration worktree-inputs-v1` validates fixed Git inputs supplied on stdin and returns selected configuration, FILEMAP or paths. With `reserved_files`, Worktree supplies paths and Git modes from the same commit for expansion. Use PATH or `registration_program`. Mise selects Worktree and Registration independently.

Standalone `chrono-worktree-config/v3` can omit `registration_program` and read registered business directories, file paths and branches from the fixed Git commit. A configured judge validates the full registration through the same operation. v1/v2 retain existing installation selection. Hosts enable original retention and file logging through retention.json and logging.json respectively.

Fresh full and scoped collection runs the installed Inputs program on each checkout. For the historical side, Worktree also passes the absolute candidate root and both commits. The candidate supplies Git facts. The detached baseline supplies tracked data without installing or linking old tools. Reuse of a retained toolchain snapshot still requires a successful full local report matching the original context, commit, configuration, snapshot and platform.

<a id="查询已采用的工作树程序"></a>
### Query the adopted executable

Bootstrap uses `chrono-worktree adopted-owner-v1 ROOT SELECTED [--if-installed [COMMIT]]` with absolute host ROOT and registered relative executable SELECTED. It checks adoption receipt, publication intent and result and original, staged and selected file identities. JSON gives build report source commit, location, digest, reading slot, staging record and selected identity. Missing adoption returns `null`. With `--if-installed` an executable mismatch also returns `null`. A supplied COMMIT restricts matches to that source. Corrupt matching records exit 2 with stderr detail.

<a id="清理宿主的滚动日志"></a>
## Maintain logs and retained evidence

With `.chrono-harness/logging.json`, install the separate `chrono-diagnostics` release outside the worktree. Maintenance selects main's `diagnostics_program` or PATH and synchronously checks each `expire-logs-v1 ROOT` result. Diagnostics owns log policy. Partial deletion errors appear in the maintenance report. Without logging configuration this tool is optional.

With `.chrono-harness/retention.json`, Worktree asks installed `chrono-harness retained-artifacts-v1` about business directories before deletion. The custodian checks original consumers, transfers deletion lease descriptors and Worktree rechecks them before removal. Install the mise-selected runner outside the worktree on PATH. A system-PATH service can find the same installation's runner beside the host's Worktree link.

Standalone v3 stores worktree reports and process originals in the registered report directory. During `maintain`, `terminal_history.keep_seconds` also governs standalone reports, defaulting to 24 hours. Copy long-lived reports to durable storage in time. Active processes keep kernel leases. Current registration and unexpired reports protect referenced originals. After expiry and final release, the next successful round holding the directory lease removes them. Scheduled hosts automate this. General custody hosts use their registered retention policy.

A cache-only main checkout releases its first check report registration after check and handoff. Subsequent operations preserve their own originals without renewing the released report. Once the last generation is reclaimed with no pending caches, maintenance verifies and releases the disposal receipt after cache history expires. Registration and kernel leases remain available for another check.

<a id="多个命令复用工作树"></a>
## Share a worktree across commands

Declare operation resources in the coordinator's cleanup.json. The same scopes govern use, check and bootstrap. These first two operations can read source concurrently. Editing documentation conflicts with previewing it.

```json
{
  "operation_scopes": {
    "example.check": {"reads": ["path:src"], "writes": ["path:build"]},
    "docs.preview": {"reads": ["path:src", "path:docs"], "writes": ["path:preview"]},
    "docs.edit": {"reads": [], "writes": ["path:docs"]}
  }
}
```

`path:` selects a worktree-relative file or directory including descendants. Use `checkout` for the whole tree. Git resources are `git:index`, `git:head`, `git:branch` and `git:refs/heads/NAME`. Checkouts have independent indexes but can share a branch ref. Declare both resources when an operation writes both. Only protected commands participate. Other Git clients rely on Git locks.

Once enabled, missing scopes reserve the checkout, its Git metadata and common refs. Conflicting reads and writes prevent entry until the final holding descendant exits. Temporary declarations live in the coordinator's operation-scopes directory. Normal returns, subsequent commands and event maintenance can reclaim expired declarations. Machine or service outages have no fixed cleanup deadline.

<a id="恢复中断的维护操作"></a>
## Hand off disposable outputs

After all readers and writers have joined, call `finish --artifacts-only` on an enrolled linked checkout with a v2 idle policy. Its next eligible `maintain` can release disposable outputs while keeping the checkout. Inspect the terminal receipt and each cleanup receipt's `artifact_disposals`. Release requires both registrations, exclusive use and unchanged directory membership, device, inode, mode, length and modification and change times. The original report directory, links, nested repositories, other volumes and outputs without a matching handoff stay outside early release. Existing retention obligations still apply. An older handoff lacking generation evidence waits for ordinary idle preservation. Replaced outputs cannot reuse the old handoff. Checkout expiry and source preservation follow the original clock.

If an earlier attempt failed while holding the Git lock, keep its receipt. On the next maintenance round, Worktree verifies the failed attempt, handoff and current checkout under an exclusive lease before releasing that lock. Check `cleanup_lock_recovery` in the new cleanup receipt. Roots listed in `held_cache_roots` still contain protected originals. When only the lock was released, `artifact_disposals` is empty and the checkout stays in place.

## Recover interrupted maintenance

Read the exit status and original report path first. Inspect each recorded effect before retrying.

- **Damaged Git metadata.** Inspect directory, branch, HEAD and index with `inspect-rebind`, then apply the returned `rebind` plan. On interruption keep intent, failure, digests and backup. Continue the same transaction with `resume-rebind`. Check staged and unstaged data, modes and symlinks. [Rebinding evidence](https://github.com/chrono-harness/chrono-harness-worktree/issues/127)
- **Conflicting producer migration.** If `migrate --partition-producer` finds conflicts, retain files, original owner and completed registration. Check ownership, move aside only conflicts in your custody and retry the same inputs. Verify reused registration, referenced original records and outstanding references. Completed migration returns `already-current`. [Pagination evidence](https://github.com/chrono-harness/chrono-harness-worktree/issues/128)
- **Evidence aliases.** `retire-evidence` handles each alias under a custody plan. Compare `removed`, `observed_absent` and `failed` against effect records, authoritative originals and surviving copies. Earlier removals can persist on overall failure. [Retirement evidence](https://github.com/chrono-harness/chrono-harness-worktree/issues/129)

<a id="本仓本地检查的清理"></a>
## Clean up local checks

A worktree lease covers `mise exec -- ./check.sh`. Under `.chrono-harness/state/`, inspect `preparation/` for inputs and originals, `worktree/` for unit results and `collection/` for the aggregate. Operation reports manage compiled proof libraries and dependency lists. Native builds use dedicated `native-check/` scratch. Copy needed results to durable storage before daily cleanup.

Paired input manifests and toolchain files in `.chrono-harness/state/inputs/` support later baseline reuse. Like local context, they are `finish-dispose` and need exclusive access plus verified handoff or expiry. Directories predating first adoption retain historical protection.

Each capture leases a dedicated directory under `.chrono-harness/state/input-workspaces/` with its children. Success attempts immediate reclamation. Failure refreshes its time. Maintenance keeps failed or interrupted state for `terminal_history.keep_seconds` or 24 hours by default. Old `.chrono-harness/state/local-inputs-*` and directories without ownership remain.

For verified collection scratch and producer `rolling_directory` whole-directory allocations only, `maintain` applies a six-hour idle floor. Producers and readers hold leases. Exclusive maintenance verifies handoff and source and computes idleness from the latest directory or member modification, without following links or keeping a file inventory. Retain objects under 21600 seconds old, active originals, nested checkouts and other volumes. Longer diagnostic windows still apply. Successful tasks can release their own scratch.

**Managed output directories.** Starting with Worktree 0.4.0, `use --operation` resolves the command at the target commit after import or ordinary migration. The coordinator matches the exact operation name against its current `retained_producers`. A match gives the child the same directory in `CHRONO_ARTIFACT_DIRECTORY` and `TMPDIR`. Check `producer`, `path` and `handoff` in the report’s `artifact_directory`. An unclaimed operation receives no managed directory.

**Daily Git compaction.** The existing two-hour service, explicit `maintain` and event rounds share one clock per coordinator. The first round and the first round due after 24 hours run `git maintenance run --quiet --task=loose-objects` locally. Only after it succeeds does Worktree run `git maintenance run --quiet --task=incremental-repack` separately. This gives Git a chance to create the first pack before indexing it. Either failure preserves the diagnostic and the previous successful timestamp. Linked worktrees share that run. Scope discovery alone never runs Git maintenance. These tasks pack objects in batches without fetching, expiring reflogs or removing worktrees. Git may leave duplicate loose copies until the next run.

Check `git_compaction` in each owner's report and the original Git commands under `processes`. Only `git-exited-zero` saves the observation time in `git-compaction.json` under the coordinator's cleanup state directory. It does not measure space reclaimed. A round reports `not-due` within 24 hours or `busy` on an observed Git maintenance lock. A later race can still make Git skip work and exit zero. A failure leaves the round incomplete. Check the original error before the next round. When the service sleeps or stops, the next eligible round handles missed work once.

Compaction requires the coordinator's own object directory. It rejects `GIT_OBJECT_DIRECTORY` overrides and symlinks on the path to `objects/pack`. Check the host environment and the physical paths if you see this error. A damaged or future timestamp also stops compaction. Preserve it while checking the system clock and the original reports.

Run `mise exec -- chrono-worktree maintain` from main or configure launchd or systemd to own a Unix datagram socket and invoke `chrono-worktree maintenance-service --host-root MAIN`. Disable existing timed entry points before activating the socket. Register this policy in `.chrono-harness/maintenance.json` with the same state_directory as committed cleanup.

```json
{"schema":"chrono-unified-maintenance/v2","state_directory":".chrono-harness/state/automatic-cleanup-v2/","socket":".chrono-harness/state/maintenance.sock"}
```

Events wake the service. Empty queues exit immediately. Otherwise it waits for the exclusive coordinator lease and processes at most 64 events per round. The socket keeps receiving after drain and exit. Stderr references each original report. `maintenance-queue-empty` means the observed queue drained. Expiry changes eligibility. A subsequent event or explicit maintenance starts the next round.

Register named extra cleanup operations under `maintenance_operations` in committed `.chrono-harness/worktree.json`, for example `{"pr-reminders":{"program":".chrono-harness/bin/chrono-pr","args":["pr-reminders"]}}`. Each runs directly from main under coordinator environment, time and output limits. Operations continue independently on failure. The maintenance report retains original statuses, outputs and errors. Unified maintenance with runner custody requires `retained-artifacts-v1 --maintenance-round` to prevent reports waking their own round.

From Worktree 0.5.0, the coordinator can delegate scratch cleanup in linked checkouts to the producer. For this, commit one `linked_scratch_maintenance` object in the same file. Set `directory` to the relative scratch directory without a trailing slash, `program` to the relative path of a tracked coordinator executable and `args` to its fixed arguments. The worker checks the executable against the coordinator commit, runs it from the coordinator and appends the absolute checkout path as one final argument. The producer must accept that argument, use the inherited machine lease and independently check ownership, readers, diagnostic handoff and expiry. Never resolve the executable from the target.

The worker skips the invoking checkout, active work, missing scratch and unavailable leases. It requires a verified terminal handoff and holds the target exclusively through process completion and identity checks. An artifacts-only handoff grants no report expiry or source removal. Inspect each `linked_scratch_maintenance` result and its process receipt. An executed command can reclaim zero directories. Upgrade the worker before enabling this option. Remove the selection before reverting to an older worker.

One calendar batch shares a cutoff. The running scheduler with exclusive access reclaims registered idle directories. Verify, transfer and explicitly adopt preexisting directories first. Ordinary tasks can release entire trees after more than 24 hours and preservation of unique source. Active originals remain. Logs and disposal reports roll after one day and consumer release. Packages live in shared mise storage. Local bin/ contains links only.

## Product requirements

Update behavior, acceptance and prerequisites in the implementation PR. Browse with `mise exec -- chrono-spec list worktree` from the project entry repository. See [requirements](spec/catalog.json) and the [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).

## Configure contributor allocation

`agent-pending` accepts `--tree-hint TEMPLATE` for each listed checkout and `--incomplete-hint TEXT` for a partial observation. In the per-checkout template, `{path}` expands to the checkout path and `{name}` to its basename. Both substitutions use POSIX shell quoting. `--hint TEXT` supplies one general message when the report contains pending checkouts or is incomplete.

### Prepare and resume

Use `create-prepared` to allocate an exact path with a host-specific preparation command.
The command receives the phase (`check` or `prepare`), donor checkout, absolute destination,
base commit and symbolic base (or commit when unnamed). Each phase returns a JSON object.
Code 78 during the initial check hands the request back before creating the branch or path.
The success receipt carries both objects and the maintenance result. A preparation failure
retains the Git registration and reservation. Repeating the request for the same branch,
base commit and path resumes preparation and preserves files already present.

With `--selection any`, an existing registration for the requested branch goes to the resume
provider. Otherwise the allocator inspects the pool under the maintenance and checkout leases.
It prepares an eligible clean peer in place, or creates the requested sibling. A claim receipt
includes the previous branch and HEAD, the reuse reason and the ordered candidate refusals.
An interrupted claim can resume on the same physical checkout and Git registration.
With `--selection exact`, an eligible checkout at the explicitly supplied destination can also
be claimed and prepared. Its initialization lease covers the named checkout through preparation.
A registered branch with incompatible history yields `WORKTREE_FAILED incompatible_base`
when the resume provider holds the selected checkout lease and Git confirms the ancestry mismatch.
The provider retains the checkout, queues maintenance and emits the configured pending advisory.
A dirty or recent target and an already occupied branch produce a refusal and enqueue maintenance once.
Hosts can set `CHRONO_WORKTREE_REFUSAL_ROUTES` to their contributor routes file to print its registered pending advisory after refusal.

An external pool selector runs `chrono-worktree acquire-maintenance-lease --host-root ROOT` with a connected Unix socket as standard output. The Worktree component sends the byte `L` and one locked file descriptor through `SCM_RIGHTS`. The selector owns the lease until it closes the received descriptor or exits. A busy coordinator returns 75 and an invalid lock returns 73. The selector uses `host-maintenance-notify` after its operation.

Use `resume-prepared` for an exact registration that requires an independently selected host
preparation. It calls the same two host phases as `create-prepared` under the allocation leases.
A failed preparation leaves a pending record in the existing checkout’s Git directory. The same
branch, HEAD and base can resume the operation with the original contributor files. Successful
completion emits the normal reused receipt and clone-local maintenance result.

Both contributor resume entries accept `--selection any` to find an existing branch anywhere in
the clone. They require a unique attached registration and run the host check in that checkout
under its initialization lease. The receipt identifies its actual path and lists expired peers.
A busy or ambiguous pool returns 78 before any host preparation starts.

The `resume-registered` entry accepts an exact attached destination, a compatible base and a host
check command. An eligible checkout runs its existing resume preparation and updates its attribution
under the allocation leases. It returns the original branch, resolved base and clone-local maintenance
receipt. Code 78 lets the host continue an inapplicable request with its existing backend.

Hosts whose public allocator follows Git inventory order may pass `--selection first-registered`
to `resume-registered`. This accepts multiple checkouts of the requested branch and uses
the existing checkout leases, identity and compatibility checks. A busy first matching checkout
returns code 78 to the dispatcher. `--selection any` requires a unique match.

### Register providers and leases

`allocate-contributor` runs the providers declared by the host for an exact destination or a
pool request. Pass the allocation arguments and `--routes` with a JSON path relative to the
host root. The document contains `exact` and `any` arrays in precedence order. Each entry has
a `command` argument vector and may supply a `present` argument vector that reads a successful
command's stdout. `fallback` handles requests declined by every provider. `pending` emits
the post-allocation advisory on stderr after a successful provider and presentation.
`timeout_seconds` bounds each declared command. Only exit 78 from a provider advances to the
next one. An execution error or a failed presenter terminates the request.

Arguments use whole tokens `{host}`, `{kind}`, `{name}`, `{path}`, `{base}`, `{selection}`,
and `{allow-low-disk}`. Use `{host}/relative/path` to address a host file and `{env:NAME}` for
one exported argument. The dispatcher passes each value as a single argument, including paths
that contain spaces.

A host that supplies its own allocation command can run it under the checkout lease with
`chrono-worktree with-initialization-lease --host-root ROOT --path DEST [--refusal-file FILE] -- PROGRAM [ARG...]`.
The committed allocation policy in ROOT names the lock directory. DEST resolves from the
invoking directory, including links to a checkout that has yet to be created. The parent holds
the lease until PROGRAM exits. PROGRAM inherits the caller's directory, arguments, standard
streams and environment. A busy checkout or a failure to start PROGRAM returns 73. A child
exit passes through, including the legacy allocator's low-byte encoding of a negative signal.
The optional refusal file is created exclusively when the component cannot acquire the checkout lease or start the command. A started child retains its streams and exit status, including exit 73, and leaves the refusal file absent.

### Check disk space

`allocation-admission` checks a contributor request before the host starts its allocation backend.
It accepts the host’s threshold and remedy text. Invalid inputs preserve the individual usage codes.
For an explicit fresh destination, low available space returns 73 and queues one maintenance request.
Success is quiet. An override, a request for any reusable checkout, or an existing directory allows
the backend to perform its existing allocation and recovery checks.

`check-disk --minimum-available-percent N --low-disk-remedy TEXT --allow-low-disk 0|1 [--reuse-any 0|1] --path PATH [--path PATH]...`
measures each requested path through its closest existing ancestor. It emits one ordered
`worktree_disk` JSON line per path after all checks succeed. A low reading returns 73 with
the caller's remedy unless overridden. The allocator owns any resulting notification.
The check leaves destination directories and the maintenance queue unchanged.
Pass `--reuse-any` with exactly two paths (host and destination) on entry to the allocation backend.
An existing destination directory or a request for any reusable checkout then defers the check
with exit 78 and empty streams unless an explicit override requires immediate disk receipts.
Omit this option for the final check before fresh creation.
