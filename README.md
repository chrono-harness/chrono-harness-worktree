# chrono-harness-worktree

分派工作前可以调用 `chrono-worktree require-common-dir --anchor CHECKOUT --path TARGET`，以持有调用入口的检出为锚点。已知物理公共目录时使用 `--common-dir DIR`。检查只读 Git 和文件系统，适用于尚未登记的工作树。退出码 0 表示同一克隆，1 表示不同克隆，两者均在标准输出的 JSON 中给出 `common_dir` 和 `expected_common_dir`。参数或路径无法核实时退出 2，标准错误 JSON 给出 `reason` 和 `detail`。[公共目录协议](spec/catalog.json)


宿主已有工作树维护服务时，可以通过 `chrono-worktree allocate --host-root . --kind KIND --name NAME --path DEST --base REV --selection exact --allow-low-disk 0` 取得贡献工作树。调用方从结果的 `path` 读取实际位置。把 `exact` 改为 `any` 后，程序先找已登记的同分支，再按宿主配置的 HEAD 年龄、stale 标记及兼容文件选择干净的工作树。新建、续作及改派的状态分别为 `succeeded`、`reused` 和 `claimed`。准备失败时保留分支及工作目录，可以用原请求重新进入准备阶段。[分配协议](spec/catalog.json)

新仓可以在模板的 `.chrono-harness/worktree.json` 里登记 `"initial_remote_default": true`。首次安装后，从初始提交运行 `chrono-worktree start` 创建集成工作树，在新工作树运行 setup 并提交生成的绑定。工作树检查远端默认分支名和无父提交的完整 OID。后续提交使用工作流登记的目标分支。

成功执行 `start`、`reconstruct`，或用 `allocate --base origin/trunk` 这样的远端分支分配工作树后，程序会核对登记远端的默认分支。抓取的分支名和提交均与远端 HEAD 一致时，程序快进已有的同名本地分支。主检出在该分支且干净时，索引和文件一起更新。如果默认分支由另一个任务工作树检出，程序会保留它。收据中的 `default_branch_sync` 给出结果及原因，包括本地领先、历史分叉、工作区有改动和远端已前移。使用固定提交或本地基线分配工作树时跳过同步。

要关闭自动同步，在宿主的 `.chrono-harness/worktree.json` 顶层设置并提交 `"sync_default_branch": false`。省略该字段时启用。

贡献工作树可用 `chrono-worktree checkpoint --host-root . --message-file FILE` 提交工作目录和索引中的当前改动，空消息路径使用默认消息。收到 `host maintenance is busy` 后，在独立终端向同一 checkpoint 命令追加 `--wait-for-maintenance` 可阻塞等待协调租约释放。内核在最后一个持有者关闭租约时唤醒该命令，随后它重新核对登记与 HEAD，取得检出自己的初始化租约，并执行普通 Git 提交。重复执行清洁检出会返回同一个提交。添加 `--summary` 后，成功时标准输出给出事件、状态、完整分支引用、父提交和提交，拒绝时标准错误给出 `WORKTREE_RETAINED` 及原因。使用 `chrono-worktree publish --host-root . --branch BRANCH --commit REV` 将当前分支上的提交发布到配置的远端；结果中的 `required_commit` 和 `observed_tip` 可核对远端保全关系。添加 `--summary` 后，成功的回执包含远端名称和端点、分支、请求提交、观察到的远端提交以及两者的祖先关系。 `finalize --summary` 接到 writer join 后先将当前分支的更改保存为提交，再核对目标分支并发布。目标分支不匹配时保留该本地提交，拒绝远端发布。宿主汇合任务写者后，可调用 `chrono-worktree finalize --host-root . --branch BRANCH --writers-joined 1` 一次完成两步。使用 `chrono-worktree mark-stale --host-root . --path WORKTREE` 把登记的关联工作树标记到其当前 HEAD。[发布协议](spec/catalog.json)

`chrono-worktree remove-named --host-root . --names "DIR1 DIR2"` 按已登记的目录名逐项清理。`chrono-worktree sweep-expired --host-root . --base HEAD` 处理 HEAD 提交年龄超过宿主阈值的关联工作树。结果列出每个检出的路径和处置。活动租约、待保全源码或 Git 操作会保留现场。分支引用继续指向原提交。

临时镜像发布成功后，可用 `chrono-worktree remove-exact --host-root . --path "$physical_path" --expected-head "$confirmed_commit"` 清理单个工作树。路径须与已登记的物理绝对路径完全一致，提交须为远端已确认的完整 OID。命令核对登记、锁、HEAD 和待保全源码。目标不符时返回失败，保留现场。其他同名目录不参与选择。

`chrono-worktree clean-manifest --manifest FILE --host-root REPO --root DIR` 按 JSON 中 `paths` 的原顺序预览，附加 `--delete` 后执行。默认根为 `/tmp/ie0904`，`--min-age-min` 默认 15，可带小数。登记工作树按 Git 身份处理。普通文件或目录按自身修改时间处理。输出保留每个路径、资格、原因、状态和有序的 `would_remove`、`removed`。逐项保留返回 0，用法错误返回 64，操作失败返回 74。调用方可用 `--source` 指定同一仓库，原操作员的 `--base REV` 可继续传入。

宿主原先约定强制移除时，可显式调用 `remove-named --legacy --host-root ROOT --names NAMES [--force] --summary`。它先解析整批名称，按名称移除已登记的关联检出，包括脏树及 Git 锁定树，并保留分支。省略 `--force` 时单个 Git 删除限时 1,800 秒，指定时等待删除完成。`sweep-expired --legacy --host-root ROOT --base REV [--report-base LABEL] --summary` 校验基准并按登记 HEAD 的提交时间移除严格超过六小时的检出。这两个入口均从主检出执行，通过身份校验的关联调用检出也可被选中。移位检出的旧登记可被注销，移动后的工作目录仍在原处。

`sweep-expired --host-root . --base refs/remotes/origin/dev --report-base LABEL --summary` 在枚举清理目标前解析指定的 Git 基准，摘要的 `base_revision` 记录调用方给出的非空标签。省略 `--report-base` 时，摘要记录 `--base` 的值。

公开的工作树预览使用 `chrono-worktree clean-lanes --host-root ROOT --base REV [--report-base LABEL]`。它按 Git 登记顺序检查关联检出，排除主检出并列出其余关联检出，并按登记 HEAD 的提交时间报告严格超过六小时的候选。脏树及 Git 锁定树也可以是到龄候选。预览只读 Git 和检出身份，通过标准输出返回逐项 JSON 和 `scope: "full"` 摘要。BASE 标签只用于回显。宿主以 `refs/remotes/origin/dev` 为 Git 基准，以 Make 的 BASE 值为标签。

在末尾加 `--force` 会使用既有的受保护清理，遵守六小时和宿主配置中较长的阈值，并生成操作报告。带 Git 锁、待保全源码、未完成 Git 操作、忙租约或待修复登记的检出会保留。Git 移除失败与身份核验失败会使摘要和退出状态失败，分支继续保留。显式使用 `clean-lanes --legacy --host-root ROOT --base REV [--report-base LABEL] --force` 可以按六小时规则执行历史清理，回执保留 `scope: "full"`。省略末尾的 `--force` 时，兼容入口返回用法错误。此入口能删除带 Git 锁、未提交改动或未完成操作的到龄检出，也能处理通过旧身份核验的缺失指针或缺失路径。已搬走的检出在 Git 登记反向指针、公共目录和 HEAD 一致时仍可预览。受保护执行把此类登记留给具名恢复。历史宿主的 agent pending 提示由调用方负责。

`chrono-worktree host-maintenance --host-root <主检出>` 在宿主维护锁内执行同一到龄清理，并写入锁所在目录的 `status.json`。从主检出或关联工作树运行 `chrono-worktree host-maintenance-notify --host-root .` 可将一个请求放入主检出所声明的 `requests/`。请求文件以 32 位小写十六进制 UUIDv4 命名。入队返回 0 和服务安装状态，队列不可用时返回 1 和原因。在这两个检出中运行 `chrono-worktree host-maintenance-status --host-root .` 可查看已登记的服务、上次维护收据和排队目录的条目数。忙锁和失败保留请求，本轮完成后只确认开始时收到的请求。维护命令加 `--summary` 可从关联工作树请求主检出运行一轮，并返回锁忙、完成或失败及本轮消费数。使用 PATH 中的固定 chrono-distribution 和 mise，从任一检出运行 `chrono-worktree host-maintenance-install --host-root . --label-prefix PREFIX --worker-pin PATH` 可安装或刷新当前用户的维护服务。PATH 是主检出提交中的 worker 发行 pin。安装器校验复制到克隆共享目录的程序，向 launchd 或 systemd 用户会话登记队列事件和 7200 秒的定时维护，成功后排入一个请求。

主检出的 `automatic_cleanup` 已指向受管策略时，同一安装命令每两小时直接调用 `maintain`，不使用分配队列，也不接受 `--legacy`。安装收据的 `operation` 和 `interval_seconds` 标明实际入口和间隔。定时服务的工作程序按主检出提交的发行固定，受管定时服务先查系统目录，再到主检出的 `.chrono-harness/bin` 查找宿主安装的依赖程序。安装该服务的主检出路径不能含冒号。使用原件保管的宿主要在该目录安装 `chrono-harness`。使用原标签前缀重新安装可刷新旧间隔，切换保管方式前先卸载原服务。服务未运行、租约尚未释放或保全失败时，到期对象会继续留在原处。

若服务平台没有预编译 worker，安装命令可用 `--worker-source-pin PATH` 指向主检出已提交的 Worktree Cargo mise 配置。该配置固定完整 Git 提交，选择 `chrono-worktree` crate、同名可执行文件和锁定依赖。安装器通过 Cargo 将源码构建到临时目录，再用生成文件的 SHA-256 命名常驻 worker。此方式需要可用的 Rust 工具链。

从同一宿主的任一检出运行 `chrono-worktree host-maintenance-uninstall --host-root . --label-prefix PREFIX` 可卸载登记的用户服务。前缀取自宿主原安装约定。它先核对该克隆的服务名和单元文件，再调用原服务管理器停用。队列中的请求和此前的维护结果继续可读。具名删除及到龄清理可加 `--summary` 输出逐项收据。

宿主可用 `allocation.removal_timeout_seconds` 单独指定原生 Git 删除的时限。其余 Git 调用沿用 `timeout_seconds`。若原生删除在指针移除后中断，具名重试核对操作前记录的目录与登记身份，将所有剩余文件和登记元数据保存到收据的 `recovery_directory` 后再注销登记。没有匹配记录的异常检出保留现场，自动维护也会保留它们。失败收据包含已经保全的本地引用。

在 `allocation.retained_ignored_directories` 中可显式选择需要随清理保全的已忽略目录。程序按原始字节和 Git 可执行位保存常规文件，删除前再次核对整棵树。结果中的 `retained_ignored_repository` 是 Git common directory 内的独立保管库；在该目录执行恢复命令。结果项中的 `retained_ignored_ref` 指向其中的 `refs/chrono-worktree/retained-ignored/`。可用 `git ls-tree -r <ref>` 查看内容，`git show <ref>:<path>` 取回文件；拥有者确认已完成恢复，且没有其他消费者后，可用 `git update-ref -d <ref> <tree-oid>` 解除保留。相同内容共享同一个树引用。未声明的忽略文件、符号链接及嵌套仓库留在原位置。清理完整读取两份路径清单：已跟踪路径的索引标记，以及保存前后各自观察到的忽略文件。大仓可将 `allocation.index_observation_limit_bytes` 配置为足以容纳任一清单的字节数。任一清单超限时保留原检出。[清理协议](spec/catalog.json)

旧的分配准备失败后，如果贡献者已把源码提交到原分支，并用 `mark-stale` 归还当前 HEAD，可用 `remove-named` 处置该检出。Worktree 在协调租约和初始化租约内核对分配标记、原分支、祖先提交与当前归还标记，再按已登记的源码和忽略文件保全规则清理。



创建、管理与清理任务工作树。

在仓库根目录运行 `mise exec -- ./check.sh`。检查脚本通过 mise 安装并选择仓库固定版本的 Verus，再运行本次变更涉及的检查。[工具版本](.config/mise/conf.d/chrono-harness.toml) · [安装脚本](.chrono-harness/ci/install.sh)

`agent-pending` accepts `--tree-hint TEMPLATE` for each listed checkout and `--incomplete-hint TEXT` for a partial observation. In the per-checkout template, `{path}` expands to the checkout path and `{name}` to its basename. Both substitutions use POSIX shell quoting. `--hint TEXT` supplies one general message when the report contains pending checkouts or is incomplete.

## 续作登记失败的工作树

若 `start` 已经创建并解锁分支，但清理目录漏登导致失败，先在该分支提交登记修复。从原协调检出运行 `chrono-worktree resume-start --host-root . --config .chrono-harness/worktree.json --plan .chrono-harness/state/worktrees/resume.json`。计划使用原收据的仓库相对路径和文件 SHA-256，以及目标的绝对路径、分支短名和当前完整提交。

```json
{
  "schema": "chrono-worktree-maintenance/v1",
  "operation": "resume-start",
  "receipt": {"path": ".chrono-harness/state/worktrees/start-….json", "sha256": "<原件 SHA-256>"},
  "path": "/absolute/path/to/worktree",
  "branch": "integration/42-repair",
  "head": "<当前提交 OID>"
}
```

程序核对原 Git 创建、解锁和当前附件，在修复后的 HEAD 登记保管方。成功报告保留原分支的创建时间和分叉点。发布中断后可以重用原计划，或从已经发布的记录继续运行本仓检查。

## 恢复显式清理的登记

对已登记的工作树，先运行 `finish`。从原协调检出执行显式 `cleanup` 时，程序在移除前锁定工作树登记，将终结记录写进清理收据。收据发布后，它把处置结果交回同一登记。

若工作树和 Git 元数据均已移除，但登记尚未收到结果，从协调检出运行 `chrono-worktree reconcile-cleanup --host-root . --config .chrono-harness/worktree.json --plan .chrono-harness/state/worktrees/reconcile.json`。计划中的 `terminal` 取自目标登记的 `terminal.established`。收据路径指向原协调者的报告目录。

```json
{
  "schema": "chrono-worktree-maintenance/v1",
  "operation": "reconcile-cleanup",
  "path": "/absolute/path/to/worktree",
  "head": "<终结时的完整 Git 提交 OID>",
  "terminal": "<终结登记的 SHA-256>",
  "receipt": {"path": ".chrono-harness/state/worktrees/cleanup-….json", "sha256": "<清理原件的 SHA-256>"}
}
```

恢复时会核对固定配置、清理意图、留存提交和 Git 登记。旧版收据缺少移除前的物理附件身份。程序据此核实原 Git 移除记录及当前地址缺失，保留终结记录和原件，后续维护报告 `observed-absent`。重复使用同一计划可核对已经完成的交接。

## 固定历史提交的工作树

自行管理工作树的宿主可从主检出运行下列命令。使用当前主检出已提交的 .chrono-harness/worktree.json 选择 Git 和报告目录。目标目录必须尚未创建。历史提交只需在本地对象库中可读，可以早于宿主配置。命令报告成功后，目标登记为该提交的 detached HEAD。宿主管理后续使用与移除。已启用 automatic_cleanup 的主检出继续使用其登记入口。

```sh
chrono-worktree checkout-detached --host-root . --commit "$commit_oid" --path ../historical
```

## 同一台机器如何排队清理

在共享同一本地根目录的 macOS 和 Linux 主机上，Worktree 只读打开 `/`，以独占 `flock` 串行执行清理。不同用户、项目和独立克隆共用内核锁，无需创建锁文件或修改权限。不同容器或 chroot 的根目录如果指向不同的设备或 inode，就不能提供这一保证。

`maintain`、有事件的 `maintenance-service`、`host-maintenance`、具名、精确和到龄移除、`clean-lanes --force`、`clean-manifest --delete`、显式 cleanup 系列和 `retire-evidence` 先等整机锁，再按原规则取得宿主与目标租约。服务等待时保留队列。普通业务、通知和预览不取整机锁。锁失败时保留目标并报错。受管删除子进程继承锁，最后一个描述符关闭后内核自动释放。继承锁的命令再次调用清理会收到 `nested machine cleanup`，应把独立清理留到当前轮次结束后执行。

## 到期工作树在哪一轮进入清理

**按连续闲置时间回收。** 在 `chrono-worktree-automatic-cleanup/v2` 中将整个 `age_policy` 设为 `{"idle_after_seconds":21600,"preserved_branch_prefix":"retained/"}`。正整数秒数同时约束复用和删除，不能混用创建年龄字段。已有登记沿用政策迁移入口。只在所有使用方都接入使用租约的受管检出启用。未登记的外部读者不会留下可靠的文件写入时间。

首次取得排他租约并核实附件后开始观察。受管使用、忙碌或无法核实的租约重置观察。工作树文件、目录、索引、HEAD 和 HEAD 日志的修改或状态变更也推迟回收。维护轮次在窗口满六小时后才可处置，未声明的忽略文件和未完成的 Git 操作留在原处。

**恢复两份修改。** 从回执 `source_preservation` 取出 `original_ref`、`index_ref` 和 `retained_ref`。在全新目录用 `git worktree add --detach "$new_path" "$original_ref"` 取回原 HEAD，在该目录用 `git read-tree --reset -u "$retained_ref"` 取回工作区，再用 `git read-tree "$index_ref"` 仅恢复暂存区。用 `git status` 查看暂存、未暂存和未跟踪文件。若 Git 配置了检出过滤器，可用 `git cat-file blob "$retained_ref:$file"` 读取原始字节。恢复分支仅在本地创建。

**按创建时间回收。** 以下 R、D 规则只适用于另一种独立配置。

`maintain` 枚举协调者登记的工作树，按路径排序并逐项处理。对普通关联工作树，年龄取自物理目录创建时间。宿主配置复用窗口 R 和删除窗口 D，要求 0 < R < D。协调者和仅管理缓存的目录由各自的策略清理。[枚举](crates/worktree/src/automatic/service.rs) · [年龄读取](crates/worktree/src/automatic/age.rs)

**单次访问的保证。** 对已登记、状态为 active、没有已启动退役意图的普通工作树，设本轮读到目录年龄 a。程序在 a > R 时开始复用，在 a > D 时允许按年龄删除。恰好 a = D 时仅通过复用年龄判断。由于 R < D，任何读到 a > D 的访问都同时通过这两项年龄判断，并将工作树送入本轮租约与保全检查，即使没有待清缓存。Verus 直接验证生产代码使用的这两项判定；专属证明覆盖任意有序窗口、阈值相等和越过一纳秒的观察。[年龄判定](crates/worktree/src/automatic/age.rs) · [本轮选择](crates/worktree/src/automatic.rs) · [Verus 合同](crates/worktree/src/verified_lifecycle.rs) · [专属证明](crates/worktree-tests/tests/verified_lifecycle.rs)

**实际删除的条件。** 维护程序必须能读取登记与创建时间，取得排他租约，确认没有活跃或状态未知的使用方。它将需保全的提交、暂存区和源码改动保存到协调者 Git 引用，复核检出身份和清理资格，再移除符合条件的工作树。受保护的文件、不可用的退役原件或持续持有的租约都可以推迟删除。即使维护每小时运行，只要租约一直由使用方持有，工作树就可以一直存在。[源码保全与退役](crates/worktree/src/automatic/age.rs)

**从单轮到时间上界。** 取删除窗口已严格过去、且处置条件开始持续满足的时刻 t。设一次完整维护在 S 时间内取得包含该目录的有限登记快照，目录在快照中的位置为 k（从 0 起）。如果每项访问耗时至多 B，目标目录处置和复核至多 C，则至迟在 t + S + (k + 1) × B + C 可观察到该工作树和其中缓存消失。生产游标每次恰好前进一项，最后一个地址须经 k + 1 步；专属证明将该步数与严格年龄阈值、上述外部时间界连接。完成以实际路径不存在且 Git 无冲突登记为准。[遍历与处置](crates/worktree/src/automatic/service.rs) · [删除确认](crates/worktree/src/maintenance.rs) · [步数与时间界](crates/worktree-tests/tests/verified_lifecycle.rs)

先前受租约保护的轮数可以是任意有限值。这里的 S 包括下一次成功调度和取得其完整快照前的等待；B 包括前序地址的处理开销。使用方持续释放、转存或无需保留、源码已保全、时钟与目录身份稳定、Git 和文件系统操作成功，并且此后没有重新创建同一目录，是该条件界的前提。服务停机、始终持锁、权限失败或登记持续漏项时，可保留目录且没有固定墙钟上界。

历史验收中，示例仓在 macOS 用户会话采用 launchd，将复用窗口缩为 23 秒，删除和原件保留窗口设为 24 秒。六轮定时维护成功，工作树、缓存和到期报告均已回收。另一次把原件保留窗口缩为 3 秒的实验中，退役记录在消费过程中到期，三轮维护报告失败。在 Ubuntu 用户会话中，systemd 定时器实际触发了到期工作树、Python 缓存和 PR 提醒的回收，并保留了仍有效的提醒。[macOS 验收](https://github.com/chrono-harness/chrono-harness-example/pull/29) · [Ubuntu 定时运行](https://github.com/chrono-harness/chrono-harness-example/actions/runs/45231805116)

## 复用本地完整检查的上下文

本地单元、汇总使用 `chrono-inputs capture-delta` 采集固定 DELTA 的两端原件。显式单元与该 DELTA 的已选单元合并后再采集。原生完整检查使用其完整输入合同。

为单元或收集操作复用已有上下文时，worktree 调用已安装的 `chrono-judge-workflow check-observation-age`。请在工作树外安装本仓 mise 声明的固定发行，使可执行文件在 worktree 的 PATH 上可用。宿主有单独安装位置时，可在 worktree 配置的 `check_inputs.observation_age_program` 填写可执行文件路径。

本机检查可在同一份已提交的 worktree 配置中设置 `check_inputs.optional_input_file`。例如，宿主将安装器选定的工具版本保存在 `.chrono-harness/state/tool-selection/versions.toml` 时，可将该字段设为这个相对路径。省略字段可使用原有检查。该文件可以缺席；存在时，专用目录只能包含该名称的普通文件。准备开始和结束时分别读取文件，比较 SHA-256 和字节数，并在准备报告中记录观察。

workflow 判断原始 UTC 时间与宿主设定的 `max_age_hours`。上下文相同且仍有效时，worktree 保留原观察时间。过期时生成本轮上下文。无效时间、无效阈值或命令失败时，准备操作报告原始原因。

工作树读取宿主登记时，通过已安装的 `chrono-judge-registration worktree-inputs-v1` 校验固定 Git 输入。默认从 PATH 解析判官；宿主可以在工作树配置中用 `registration_program` 绑定自己的安装路径。调用方管理 Git 读取和工作树状态，判官从 stdin 接收登记数据并返回选定的配置、FILEMAP 或路径。当选定的 FILEMAP 含有 `reserved_files` 时，Worktree 将同一提交的路径和 Git 文件模式一并交给 Registration，以便展开命中的登记。使用 mise 的宿主分别固定两个命令的发行。

单独选装工作树可以使用 `chrono-worktree-config/v3`，省略 `registration_program`，由工作树读取固定 Git 提交中登记的业务目录、文件路径和分支。配置了判官路径的宿主使用同一工作树操作并交给已安装的判官校验完整登记。v1/v2 的安装选择仍按已有配置解析。原件保管和文件日志分别由宿主的 retention.json 和 logging.json 启用。

### 查询已采用的工作树程序

`chrono-worktree adopted-owner-v1 ROOT SELECTED [--if-installed [COMMIT]]` 供 bootstrap 核对已部署的生命周期程序。ROOT 是宿主绝对路径，SELECTED 是宿主登记的程序相对路径。查询核对采用收据、发布意图、发布结果以及原程序、暂存程序和选中程序的文件身份。成功时输出 JSON，含构建报告的来源提交、位置、摘要、读取该报告的槽位、暂存记录及选中程序身份。没有采用记录时输出 `null`。加 `--if-installed` 后，当前程序与记录不符也返回 `null`。给定 COMMIT 时只匹配该来源提交。已匹配的记录损坏时退出 2，错误写到 stderr。

## 清理宿主的滚动日志

采用 `.chrono-harness/logging.json` 的宿主须在工作树外安装独立发行的 `chrono-diagnostics`。维护时按主检出的 `diagnostics_program` 或 PATH 选择该命令，同步调用 `expire-logs-v1 ROOT` 核对每次结果。日志策略归该命令解释，部分删除失败进入工作树维护报告；没有日志配置时无需安装该程序。

宿主采用 `.chrono-harness/retention.json` 时，worktree 在删除业务目录前向已安装的 `chrono-harness retained-artifacts-v1` 查询这些路径。保管进程检查仍被消费者占用的原件，并把目录删除租约的文件描述符交给 worktree。回收前会再次核对租约。请在工作树外安装本仓 mise 配置选定的 runner 发行。worktree 从 PATH 查找 runner。使用系统 PATH 的维护服务可从宿主的工作树程序链接旁加载同一套安装中的 runner。

单独选装 worktree 时，v3 主机在已登记的报告业务目录中保存工作树报告和进程原件。运行 `maintain` 时，`terminal_history.keep_seconds` 同时决定单工具报告的保留时间。省略该字段时报告默认保留 24 小时。需要长期使用的报告须在窗口内复制到持久存储。活跃进程持有内核租约，仍由现行登记或保留窗口内报告引用的原件继续保留。到期且最后一个引用结束后，由下一次取得目录租约的成功维护轮次删除。宿主配置定时维护后，这一过程自动运行。已配置通用原件保管的宿主使用其登记的保留策略。 仅管理缓存的主检出在本次检查及结果交接完成后释放首次检查报告的登记引用。最后一代已成功回收且无待处理缓存时，维护在缓存历史窗口到期后复核并释放该次处置回执。登记和内核租约保留，可再次运行检查。

## 多个命令复用工作树

宿主可在协调者的 cleanup.json 中，为已登记的 operation 声明此次命令读写的资源。use、check 和 bootstrap 从同一份协调者配置取范围。下面的两个命令可以并行读取源码，写入文档的操作和读取同一文档的操作会互斥。

```json
{
  "operation_scopes": {
    "example.check": {"reads": ["path:src"], "writes": ["path:build"]},
    "docs.preview": {"reads": ["path:src", "path:docs"], "writes": ["path:preview"]},
    "docs.edit": {"reads": [], "writes": ["path:docs"]}
  }
}
```

`path:` 后是相对当前工作树的文件或目录。目录范围包括后代。用 `checkout` 声明整棵树。Git 的 index、HEAD、当前分支与指定的公共引用分别用 `git:index`、`git:head`、`git:branch` 和 `git:refs/heads/名字` 声明。同一仓库中的两个检出有各自的 index，可以竞争同一个实际分支引用。维护方应为实际会写 index 和 ref 的复合操作同时登记这两个资源。只有通过本入口进入并获得保护的命令参加调度；其他 Git 客户端仍使用 Git 自己的锁。

启用此配置后，缺少范围的命令保守地占用当前工作树、其 Git 元数据和公共引用。具体命令只在与当前消费者的读写范围冲突时被拒绝，最后一个仍持有能力的子孙进程结束后可以重新进入。临时声明位于协调者的 operation-scopes 业务目录。正常返回、后续操作和事件触发的维护都可回收到期声明。机器或服务中断期间没有墙钟清理上界。

## 恢复中断的维护操作

维护命令结束后，先读退出码和本次输出给出的原报告路径。退出失败时，按报告中的逐项效果继续处理。

- Git 工作树的元数据受损时，用 `inspect-rebind` 观察工作目录、分支、HEAD 和索引，再用返回的计划执行 `rebind`。发生中断时保留原 intent、失败结果及其摘要和备份。沿同一事务的 `resume-rebind` 计划继续，核对暂存与未暂存内容、文件模式和符号链接。[重绑验收](https://github.com/chrono-harness/chrono-harness-worktree/issues/127)
- `migrate --partition-producer` 准备当前登记时遇到内容冲突，先保留冲突文件、原 owner 和已经写好的登记。确认冲突输入的归属并移开自己保管的冲突文件后，用相同输入重入。核对被复用的登记、回执指向的原记录与尚未释放的引用。已完成的同一迁移返回 `already-current`。[旧分页验收](https://github.com/chrono-harness/chrono-harness-worktree/issues/128)
- `retire-evidence` 按保管计划逐件处置证据别名。将报告中的 `removed`、`observed_absent`、`failed` 与效果记录、权威原件和幸存副本逐项核对。即使操作最终失败，先前的删除也可能已经生效。[别名退役验收](https://github.com/chrono-harness/chrono-harness-worktree/issues/129)

## 本仓本地检查的清理

开发者运行 `mise exec -- ./check.sh` 时，工作树租约覆盖整个检查。准备输入和原报告写入 `.chrono-harness/state/preparation/`，单元结果在 `.chrono-harness/state/worktree/`，汇总在 `.chrono-harness/state/collection/`。各次执行的证明编译库和依赖清单随操作报告管理，原生构建使用专属的 `native-check/` 临时目录。需要保留的结果应在当日清理前复制到持久存储。

本地检查把输入配对清单和工具链文件保存在 `.chrono-harness/state/inputs/`，后续检查可复用该目录中的基线。清理策略把它与本地上下文同列为 `finish-dispose`。维护程序取得独占租约并核实交接或到期条件后才能回收。首次接管前已有的目录受历史保护。

每次采集在当前检出的 `.chrono-harness/state/input-workspaces/` 下创建独立目录。采集者和子进程共享目录租约。成功后尝试立即回收，失败时刷新目录时间供排障。维护轮次按 `terminal_history.keep_seconds` 保留失败和中断现场（未设置时为 24 小时）。旧的 `.chrono-harness/state/local-inputs-*` 和没有归属记录的目录继续保留。

`maintain` 只对归属已核实的采集工作区和生产者的 `rolling_directory` 整目录分配应用六小时空闲下限。生产者及读者必须持有对应租约。维护取得独占，核对交接和源码，以目录及内部成员最近的修改时间计算空闲期。只汇总时间，不跟随链接或记录文件清单。未满 21600 秒、原件仍在使用、含嵌套检出或跨卷时保留。较长的诊断期继续生效，正常完成的任务仍可主动释放自己的临时目录。

在主检出运行 `mise exec -- chrono-worktree maintain` 可显式维护。宿主也可用 launchd 或 systemd 接管 Unix 数据报 socket，并调用 `chrono-worktree maintenance-service --host-root <主检出>`。在 .chrono-harness/maintenance.json 登记以下策略；state_directory 须与已提交的 cleanup 策略相同。宿主应先停用已有定时入口，再启用套接字。

```json
{"schema":"chrono-unified-maintenance/v2","state_directory":".chrono-harness/state/automatic-cleanup-v2/","socket":".chrono-harness/state/maintenance.sock"}
```

业务事件唤醒服务。空队列直接退出；有事件时先等待协调者排他租约，再每次接收至多 64 条并运行一轮。服务清空队列后退出，套接字继续接收事件。单轮结果在 stderr 返回原报告引用；退出状态 `maintenance-queue-empty` 表示已排空当时的队列。到期改变删除资格；如果没有后续事件或显式维护，墙钟本身不会启动一轮。

宿主可在已提交的 `.chrono-harness/worktree.json` 的 `maintenance_operations` 对象中，按名称登记额外的清理操作，例如 `{"pr-reminders":{"program":".chrono-harness/bin/chrono-pr","args":["pr-reminders"]}}`。每个操作从主检出直接运行，使用协调者配置的环境、时限和输出上限；一个负责方失败时，其他操作仍会执行。原始退出状态、输出及错误进入同一维护报告。采用统一维护并使用 runner 保管原件的宿主，还须安装支持 `retained-artifacts-v1 --maintenance-round` 的 runner，防止本轮报告再次唤醒自身。

同一日历批次共用截止时刻。调度器在运行且取得排他租约时回收已登记的空闲目录。首次登记前已有的目录需要核对、转存并显式接管。普通任务工作树在超过 24 小时且唯一源码已保全后可整树回收；仍在使用的原件继续保管。工作树日志和处置报告在一天的窗口及当前使用方结束后滚动。工具包位于 mise 共享安装目录，本仓的 bin/ 只保存链接。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list worktree` 浏览本仓条款。[本产品规范](spec/catalog.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)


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

本地完整检查遇到已安装工具升级时，Worktree 从已登记的上次本地上下文读取两端原件。
固定提交、配置入口和配置摘要相符时，采集器复用该端登记的工具文件，核对文件长度、声明摘要和实际字节，
再用当前采集程序分别生成基线与候选快照。完整本地检查升级带配套文件的工具链时，Worktree 核对上次成功完整报告使用的上下文、基线快照和本机平台。当前 Inputs 采集候选，再按 SHA-256 和长度逐一读取和核对两端的保留文件。缺少适用的完整报告时，采集器仍要求本地文件满足固定声明。
