# chrono-harness-worktree

[English](README.md) · [安装](.chrono-harness/USAGE.zh-CN.md) · [恢复](#续作登记失败的工作树) · [维护](#管理宿主服务) · [分配](#配置贡献者分配) · [规范](spec/catalog.zh-CN.json)

创建、管理与清理任务工作树。

## 迁移到 0.2.0 的 Git 配置

在工作树配置中写入 `"git":{"program":"git"}` 并声明 PATH，也可指定路径。省略 `sha256` 和 `expected_version`。原有的 null 表示无约束，非空值会使配置解析失败。用 `chrono-git-configs/v1` 按平台选择当前宿主配置，或直接指向 schema 5 文档。登记读取器和声明须一并升级。schema 3 和 4 仅供历史输入与迁移使用。身份选择器 v2 和 v3 无法安全地按平台确定唯一配置。

自动保护先核对 Git 公共目录和清理归属，仅将独立协调根的固定登记作为数据校验。调用根始终要求 schema 5。

版本探测记录实际输出。Git 命令按需使用功能，失败时保留诊断。每次探测和绑定命令都在执行前后核对程序，能发现持续到末次调用结束的替换。两次读取间被替换又恢复的程序可能逃过检测。程序来源仍依赖可信安装与下载验真。

## 选择检出

`start` 和 `reconstruct` 默认抓取工作流登记的目标分支。宿主已登记完整检查的创建回执和功能角色时，可以指定功能要交付到的集成分支短名。

```sh
chrono-worktree start --host-root . --config .chrono-harness/worktree.json --kind feature --name card --path ../card --base integration/team/one
```

源提交和抓取提交的工作流都要认可该集成分支。创建回执用 `target_ref` 记录目标，恢复时沿用原值。已登记功能分支的完整检查和轻量检查都会核对原件，再抓取同一目标。缺少回执、角色冲突或目标不可用都会停止检查。分支身份齐全时，工作流判官会收到原观察时间和本次核对时间。

使用新选项前先升级工作流判官和 Worktree。旧版 Worktree 总按默认目标检查，回退时须保留原功能检出和回执，直到用支持所选目标的版本验收。

分派工作前可以调用 `chrono-worktree require-common-dir --anchor CHECKOUT --path TARGET`，以持有调用入口的检出为锚点。已知物理公共目录时使用 `--common-dir DIR`。检查只读 Git 和文件系统，适用于尚未登记的工作树。退出码 0 表示同一克隆，1 表示不同克隆，两者均在标准输出的 JSON 中给出 `common_dir` 和 `expected_common_dir`。参数或路径无法核实时退出 2，标准错误 JSON 给出 `reason` 和 `detail`。[公共目录协议](spec/catalog.zh-CN.json)


宿主已有工作树维护服务时，可以通过 `chrono-worktree allocate --host-root . --kind KIND --name NAME --path DEST --base REV --selection exact --allow-low-disk 0` 取得贡献工作树。调用方从结果的 `path` 读取实际位置。把 `exact` 改为 `any` 后，程序先找已登记的同分支，再按宿主配置的 HEAD 年龄、stale 标记及兼容文件选择干净的工作树。新建、续作及改派的状态分别为 `succeeded`、`reused` 和 `claimed`。准备失败时保留分支及工作目录，可以用原请求重新进入准备阶段。[分配协议](spec/catalog.zh-CN.json)

新仓可以在模板的 `.chrono-harness/worktree.json` 里登记 `"initial_remote_default": true`。首次安装后，从初始提交运行 `chrono-worktree start` 创建集成工作树，在新工作树运行 setup 并提交生成的绑定。工作树检查远端默认分支名和无父提交的完整 OID。后续提交使用工作流登记的目标分支。

## 同步主检出

宿主在任务开始和收尾时调用 `chrono-worktree sync-default --host-root ROOT`，确认默认分支推送或合并落地后也可立即调用。`ROOT` 可以是主检出或关联工作树的根目录。命令读取主检出已提交的 `.chrono-harness/worktree.json`。同步默认启用。在该文件顶层设置并提交 `"sync_default_branch": false` 后，`sync-default` 不访问网络。

`chrono-worktree finish` 完成收尾后，先释放租约，再触发同步。同步失败会单独记入 `default_branch_sync`，收尾结果仍为 `finished`。`finish --artifacts-only` 跳过同步。

启用时，每次调用都核对登记远端的 HEAD。主检出的分支和提交都已相符时无需抓取。否则，只有抓取的分支名和完整提交 ID 均与远端 HEAD 相符，才允许切换或快进。`start`、`reconstruct` 和基于远端分支的分配（如 `allocate --base origin/trunk`）成功后，复用本次抓取结果做同一判断。使用固定提交或本地基线时跳过同步。

只有主检出干净、空闲且位于具名分支时，程序才会切回已有的本地默认分支。原分支和关联工作树保持不变。程序不会强制切换、重置或自动暂存改动。操作后会回读分支和提交。

请读取 JSON 收据中的 `default_branch_sync.status` 和 `default_branch_sync.reason`。`sync-default` 即使跳过或禁用同步，顶层也会报告 `status: succeeded`，退出 0。错误退出 2。

| 同步状态 | 含义 |
| --- | --- |
| `up-to-date` | 主检出的分支和提交原本就与远端相符。 |
| `switched` | 已切回默认分支，该分支原本就指向目标提交。 |
| `fast-forwarded` | 已快进本地默认分支并更新索引和文件，必要时先切回默认分支。 |
| `skipped` | 为保护现场跳过同步。例如主检出有改动、被占用或 HEAD 分离，目标分支缺失或被占用，本地历史领先或分叉，或远端在抓取后已前移。 |
| `disabled` | 已提交的配置关闭了同步。 |
| `error` | 同步失败，例如无法连接远端。 |

## 保存和发布工作

贡献工作树可用 `chrono-worktree checkpoint --host-root . --message-file FILE` 提交工作目录和索引中的当前改动，空消息路径使用默认消息。收到 `host maintenance is busy` 后，在独立终端向同一 checkpoint 命令追加 `--wait-for-maintenance` 可阻塞等待协调租约释放。内核在最后一个持有者关闭租约时唤醒该命令，随后它重新核对登记与 HEAD，取得检出自己的初始化租约，并执行普通 Git 提交。重复执行清洁检出会返回同一个提交。添加 `--summary` 后，成功时标准输出给出事件、状态、完整分支引用、父提交和提交，拒绝时标准错误给出 `WORKTREE_RETAINED` 及原因。使用 `chrono-worktree publish --host-root . --branch BRANCH --commit REV` 将当前分支上的提交发布到配置的远端；结果中的 `required_commit` 和 `observed_tip` 可核对远端保全关系。添加 `--summary` 后，成功的回执包含远端名称和端点、分支、请求提交、观察到的远端提交以及两者的祖先关系。 `finalize --summary` 接到 writer join 后先将当前分支的更改保存为提交，再核对目标分支并发布。目标分支不匹配时保留该本地提交，拒绝远端发布。宿主汇合任务写者后，可调用 `chrono-worktree finalize --host-root . --branch BRANCH --writers-joined 1` 一次完成两步。使用 `chrono-worktree mark-stale --host-root . --path WORKTREE` 把登记的关联工作树标记到其当前 HEAD。[发布协议](spec/catalog.zh-CN.json)

## 预览和移除工作树

`chrono-worktree remove-named --host-root . --names "DIR1 DIR2"` 按已登记的目录名逐项清理。`chrono-worktree sweep-expired --host-root . --base HEAD` 处理 HEAD 提交年龄超过宿主阈值的关联工作树。结果列出每个检出的路径和处置。活动租约、待保全源码或 Git 操作会保留现场。分支引用继续指向原提交。

临时镜像发布成功后，可用 `chrono-worktree remove-exact --host-root . --path "$physical_path" --expected-head "$confirmed_commit"` 清理单个工作树。路径须与已登记的物理绝对路径完全一致，提交须为远端已确认的完整 OID。命令核对登记、锁、HEAD 和待保全源码。目标不符时返回失败，保留现场。其他同名目录不参与选择。

`chrono-worktree clean-manifest --manifest FILE --host-root REPO --root DIR` 按 JSON 中 `paths` 的原顺序预览，附加 `--delete` 后执行。默认根为 `/tmp/ie0904`，`--min-age-min` 默认 15，可带小数。登记工作树按 Git 身份处理。普通文件或目录按自身修改时间处理。输出保留每个路径、资格、原因、状态和有序的 `would_remove`、`removed`。逐项保留返回 0，用法错误返回 64，操作失败返回 74。调用方可用 `--source` 指定同一仓库，原操作员的 `--base REV` 可继续传入。

宿主原先约定强制移除时，可显式调用 `remove-named --legacy --host-root ROOT --names NAMES [--force] --summary`。它先解析整批名称，按名称移除已登记的关联检出，包括脏树及 Git 锁定树，并保留分支。省略 `--force` 时单个 Git 删除限时 1,800 秒，指定时等待删除完成。`sweep-expired --legacy --host-root ROOT --base REV [--report-base LABEL] --summary` 校验基准并按登记 HEAD 的提交时间移除严格超过六小时的检出。这两个入口均从主检出执行，通过身份校验的关联调用检出也可被选中。移位检出的旧登记可被注销，移动后的工作目录仍在原处。

`sweep-expired --host-root . --base refs/remotes/origin/dev --report-base LABEL --summary` 在枚举清理目标前解析指定的 Git 基准，摘要的 `base_revision` 记录调用方给出的非空标签。省略 `--report-base` 时，摘要记录 `--base` 的值。

公开的工作树预览使用 `chrono-worktree clean-lanes --host-root ROOT --base REV [--report-base LABEL]`。它按 Git 登记顺序检查关联检出，排除主检出并列出其余关联检出，并按登记 HEAD 的提交时间报告严格超过六小时的候选。脏树及 Git 锁定树也可以是到龄候选。预览只读 Git 和检出身份，通过标准输出返回逐项 JSON 和 `scope: "full"` 摘要。BASE 标签只用于回显。宿主以 `refs/remotes/origin/dev` 为 Git 基准，以 Make 的 BASE 值为标签。

在末尾加 `--force` 会使用既有的受保护清理，遵守六小时和宿主配置中较长的阈值，并生成操作报告。带 Git 锁、待保全源码、未完成 Git 操作、忙租约或待修复登记的检出会保留。Git 移除失败与身份核验失败会使摘要和退出状态失败，分支继续保留。显式使用 `clean-lanes --legacy --host-root ROOT --base REV [--report-base LABEL] --force` 可以按六小时规则执行历史清理，回执保留 `scope: "full"`。省略末尾的 `--force` 时，兼容入口返回用法错误。此入口能删除带 Git 锁、未提交改动或未完成操作的到龄检出，也能处理通过旧身份核验的缺失指针或缺失路径。已搬走的检出在 Git 登记反向指针、公共目录和 HEAD 一致时仍可预览。受保护执行把此类登记留给具名恢复。历史宿主的 agent pending 提示由调用方负责。

## 管理宿主服务

`chrono-worktree host-maintenance --host-root <主检出>` 在宿主维护锁内执行同一到龄清理，并写入锁所在目录的 `status.json`。从主检出或关联工作树运行 `chrono-worktree host-maintenance-notify --host-root .` 可将一个请求放入主检出所声明的 `requests/`。请求文件以 32 位小写十六进制 UUIDv4 命名。入队返回 0 和服务安装状态，队列不可用时返回 1 和原因。在这两个检出中运行 `chrono-worktree host-maintenance-status --host-root .` 可查看已登记的服务、上次维护收据和排队目录的条目数。忙锁和失败保留请求，本轮完成后只确认开始时收到的请求。维护命令加 `--summary` 可从关联工作树请求主检出运行一轮，并返回锁忙、完成或失败及本轮消费数。使用 PATH 中的固定 chrono-distribution 和 mise，从任一检出运行 `chrono-worktree host-maintenance-install --host-root . --label-prefix PREFIX --worker-pin PATH` 可安装或刷新当前用户的维护服务。PATH 是主检出提交中的 worker 发行 pin。安装器校验复制到克隆共享目录的程序，向 launchd 或 systemd 用户会话登记队列事件和 7200 秒的定时维护，成功后排入一个请求。

主检出的 `automatic_cleanup` 已指向受管策略时，同一安装命令每两小时直接调用 `maintain`，不使用分配队列，也不接受 `--legacy`。安装收据的 `operation` 和 `interval_seconds` 标明实际入口和间隔。定时服务的工作程序按主检出提交的发行固定，受管定时服务先查系统目录，再到主检出的 `.chrono-harness/bin` 查找宿主安装的依赖程序。安装该服务的主检出路径不能含冒号。使用原件保管的宿主要在该目录安装 `chrono-harness`。使用原标签前缀重新安装可刷新旧间隔，切换保管方式前先卸载原服务。服务未运行、租约尚未释放或保全失败时，到期对象会继续留在原处。

若服务平台没有预编译 worker，安装命令可用 `--worker-source-pin PATH` 指向主检出已提交的 Worktree Cargo mise 配置。该配置固定完整 Git 提交，选择 `chrono-worktree` crate、同名可执行文件和锁定依赖。安装器通过 Cargo 将源码构建到临时目录，再用生成文件的 SHA-256 命名常驻 worker。此方式需要可用的 Rust 工具链。

从同一宿主的任一检出运行 `chrono-worktree host-maintenance-uninstall --host-root . --label-prefix PREFIX` 可卸载登记的用户服务。前缀取自宿主原安装约定。它先核对该克隆的服务名和单元文件，再调用原服务管理器停用。队列中的请求和此前的维护结果继续可读。具名删除及到龄清理可加 `--summary` 输出逐项收据。

### 定时维护程序与固定版本不一致

首次使用时，用支持自查的安装器和发行版 worker 安装一次。旧登记没有记录 pin 路径，旧程序也无法执行新逻辑。此后每轮由程序自行比较当前可执行文件与主检出已提交的 `--worker-pin` 文件中本平台的 SHA-256。摘要相同就继续维护，无需下载或重启。源码构建没有发行件校验值。

在 macOS 服务的 `worker.log` 或 Linux 用户日志中查找 `W_WORKTREE_WORKER_PIN`。出现 `mismatch` 时，在宿主平时的安装环境中运行下一行命令，确保 PATH 包含 mise、chrono-distribution 及已配置的诊断工具。命令沿用原标签前缀和作用域。出现 `unknown` 时先排查提示中的 pin、登记或锁问题。诊断保留维护结果和活动租约。

每次 launchd 唤醒服务时，已校验的工作器都会在 `service.json` 所在目录核对两个输出描述符。若 `worker.log` 已达到 16 MiB，本轮继续写入 `worker.log.pending/raw`。单轮输出可以超过阈值。下次唤醒时，launchd 创建新的 `worker.log`。等旧文件的写入者全部退出后，工作器压缩该文件，读回落盘归档并解压核对，成功后才释放重复的原始字节。服务将每一段保存在 `worker.log.<登记摘要>/` 下。压缩不节省空间时直接读其中的 `raw`。

在 macOS 上进入某一段的 `archive/` 目录，运行 `compression_tool -decode -a zlib -i worker.log.deflate | shasum -a 256`。摘要应与 `receipt.json` 中 `original` 的第一个值一致。第二个值是解压后的字节数。压缩格式为原始 DEFLATE。服务继续保存这些分段和之前的手工归档，不设过期时间。Linux 仍使用用户日志。

若出现 `W_WORKTREE_LOG_ROTATION`，请保留待归档目录，检查提示中的文件、剩余空间和写入者。下次唤醒可以接续中断的操作。仍有写入者、身份变化或回读失败时，工作器会保留原件，维护结果不受影响。

安装器从 launchd 或 systemd 回读所选程序并计算文件摘要，通过后才发布 `loaded_program` 和 `loaded_sha256`。下载或校验失败保留原服务。激活或回读失败时尝试恢复原配置和服务，如有恢复错误，先排查再重试原命令。

### 移除后恢复文件

宿主可用 `allocation.removal_timeout_seconds` 单独指定原生 Git 删除的时限。其余 Git 调用沿用 `timeout_seconds`。若原生删除在指针移除后中断，具名重试核对操作前记录的目录与登记身份，将所有剩余文件和登记元数据保存到收据的 `recovery_directory` 后再注销登记。没有匹配记录的异常检出保留现场，自动维护也会保留它们。失败收据包含已经保全的本地引用。

在 `allocation.retained_ignored_directories` 中可显式选择需要随清理保全的已忽略目录。程序按原始字节和 Git 可执行位保存常规文件，删除前再次核对整棵树。结果中的 `retained_ignored_repository` 是 Git common directory 内的独立保管库；在该目录执行恢复命令。结果项中的 `retained_ignored_ref` 指向其中的 `refs/chrono-worktree/retained-ignored/`。可用 `git ls-tree -r <ref>` 查看内容，`git show <ref>:<path>` 取回文件；拥有者确认已完成恢复，且没有其他消费者后，可用 `git update-ref -d <ref> <tree-oid>` 解除保留。相同内容共享同一个树引用。未声明的忽略文件、符号链接及嵌套仓库留在原位置。清理完整读取两份路径清单：已跟踪路径的索引标记，以及保存前后各自观察到的忽略文件。大仓可将 `allocation.index_observation_limit_bytes` 配置为足以容纳任一清单的字节数。任一清单超限时保留原检出。[清理协议](spec/catalog.zh-CN.json)

旧的分配准备失败后，如果贡献者已把源码提交到原分支，并用 `mark-stale` 归还当前 HEAD，可用 `remove-named` 处置该检出。Worktree 在协调租约和初始化租约内核对分配标记、原分支、祖先提交与当前归还标记，再按已登记的源码和忽略文件保全规则清理。

## 开发与待办提示

在仓库根目录运行 `mise exec -- ./check.sh`。检查脚本通过 mise 安装并选择仓库固定版本的 Verus，再运行本次变更涉及的检查。[工具版本](.chrono-harness/USAGE.zh-CN.md#安装工具与选择版本) · [安装脚本](.chrono-harness/ci/install.sh)

`agent-pending` 可用 `--tree-hint TEMPLATE` 为每个检出指定提示，`--incomplete-hint TEXT` 指定观察不完整时的提示。模板中的 `{path}` 和 `{name}` 分别展开为检出路径和末级名称，均使用 POSIX shell 引号。存在待办或报告不完整时 `--hint TEXT` 提供一条通用消息。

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

## 多克隆维护

在可信主检出使用 `chrono-worktree maintain --host-root PRIMARY --scope /绝对路径/scope.json`。省略 `--scope` 沿用单仓维护。范围文件由操作者独立保管。先用空的 `owners` 数组只盘点，入口仍发布回执。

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

目录须为绝对物理路径。两个身份分别取主目录和实体 `.git` 的十进制设备号与 inode，两个小写十六进制摘要取自 `.chrono-harness/` 下对应文件的原始字节。仅登记已独立信任的安装，包括 Git 元数据、程序、环境和策略。发现的路径和摘要不能授权。主检出必须位于范围内，或明确列为入口自身。范围应包含关联树所在位置。盘点只读目录和 Git 指针，不跟随软链接，不运行发现的程序。外部客户端无需接入，未知内容保留。

整轮只取一次机器锁，每个受托仓至多运行一次，沿用自己的协调者、目标租约、交接条件、空闲时钟和保留窗口。范围不能递归调用其他范围。采用兼容的原件所有者后，可在主检出的登记项分别选用 `"expire_local_check_slots":[".chrono-harness/state/collection/check.json"]` 和 `"expire_collection_baselines":true`。这两项仅适用于主检出。选中的结果缺失时标记不完整。

如需处理已登记关联树中的本地检查报告，在同一所有者项增加 `"expire_linked_check_slots":[".chrono-harness/state/collection/check.json"]`。省略时沿用普通维护。只有终态已完整交接、策略和挂接均通过核验、没有待处理的使用记录且已取得独占租约的树才能提交这些槽位。Runner 核对期限、发布代次、输入和读者。失败报告保留到独立交接完成。在 `complete_inventory` 对应来源的 `local_check_slots` 中逐项核对 `released`、`retained` 或 `unoccupied`。结果缺失或无法识别时，该来源报告失败。释放槽位后，仍由普通维护判断检出是否可回收。

当前 Git 关联越界会阻止该所有者执行。默认情况下，只有历史登记越界时，维护保留记录，不探测越界地址，并在 `worktree_status.namespace_issues` 中标明空登记 `empty`、未决 `pending` 或未知 `unknown`。空登记无法证明物理目录已消失。独立生产者仍可在 `producer_drains` 发布回执。整轮标记不完整，依赖缺失观察的保留清理推迟。

若工作树及其 Git 登记均已消失，可单独授权只读核验原地址。按所有者回执中的 `worktree_status.namespace_issues[].record_path` 找到登记目录，核对 `owner.json` 中的协调者，复制 `path` 中的规范绝对路径。在该目录运行 `shasum -a 256 ledger.json`，取原文件的 64 位小写十六进制摘要。在 `owners` 中对应的所有者对象内增加以下字段。每个所有者对同一地址只能列一次。地址必须在所有扫描根之外，也不能包含扫描根。

```json
{
  "historical_absences": [
    {"path": "/work/former/task", "ledger_sha256": "<SHA-256 of ledger.json>"}
  ]
}
```

现有维护轮次只核验点名的越界地址，不遍历其父目录。取得独占租约、核对登记、确认地址缺失并保护原件后，所有者在 `worktree_status.worktrees` 中报告 `record_kind: "historical-absence"`。登记、任务状态和所需原件保持原样。该观察不能证明任务已交接或删除成功。保留期及清理条件照常适用。租约忙、符号链接、地址复用、Git 冲突、账本变化或缺少证据都会阻止核验，依赖它的清理推迟。

要让某条失址登记退出调度，在对应的 `historical_absences` 项内增加 `"retire_registration": true`。省略或填 `false` 仍只观察。原有检查全部适用，还须确认只有一代已建立的登记，独占元数据和任务租约，且逐一核实先前失败及其意图原件的保管情况。空登记沿用原有退役流程。登记缺失、冲突或忙时保留问题，其他独立且合格的登记可继续处理。

执行器先准备 `handoff.json`，再把原目录原子移动到 `<state_directory>/retired-enrollments/<绝对地址的 SHA-256>`，禁止覆盖。核对 `record_kind` 为 `historical-retirement`、`action` 为 `retired`，按相对所有者根目录的 `handoff.path` 查原件并比对 `handoff.sha256`。原登记状态、失败和证据均保留。任务是否完成仍未知，不声称移除工作树。交接中断后用原范围同一项接续。发布后再入会复核同一回执并返回 `already-retired`，不追加历史。回执缺失、身份变化或地址复用会阻止核验。移动后复核失败时，`verify-retirement` 问题行标明原登记的现址。

核验后可移除该点名项。归档不再列入活动清单。即使没有 Runner，普通报告轮转也继续保护所需原件。每个核销地址保留一个目录和原登记租约。原消费者按地址关联，为保护引用，该地址继续保留。新任务请用其他地址。

受管 `host-maintenance-install` 末尾可追加相同的 `--scope /绝对路径/scope.json`。7200 秒定时服务用 `--scope-sha256` 固定范围文件，字节变化拒绝调度。原范围可原样重装。变更或取消先显式卸载。核销前可用当前版本卸载，再按单仓方式安装旧版本。存在未完成交接或已核销登记时，须继续使用能识别该保管目录的版本。

在入口 `report_path` 读取 `maintenance_scope`，核对 `complete`、`errors`、`members` 和相对各主检出的 `owners[].receipt`。原件关联完整清单和实际动作。重叠范围只遍历一次，每个显式目录独立列行。按路径统计 512 字节分配块，同一文件的多个硬链接分别计数，共享块可能重复。读错或身份变化标为不完整。`remaining` 为调度后再次测量，非原子，物理释放未知。严格模式在覆盖不全时返回 2。保留原回执、未知附件、活跃租约和未交接工作，修复失败输入后由后续轮次接续。

### 与其他客户端的关联检出只读共存

例行维护可在操作者的范围文件中，与 `roots` 和 `owners` 同级写入 `"read_only_companions": true`，再按上文卸载和重装。默认值为 false。此选项仅在 `--scope-sha256` 匹配时生效，已安装的服务会传入摘要。手动严格审计用同一文件执行 `maintain --host-root PRIMARY --scope /绝对路径/scope.json`，省略摘要。两种方式都会对受管对象执行原有维护。摘要只固定文件字节，无法证明触发来源。

若所有缺口均来自核实无登记的 Git 工作树，已启用共存且摘要匹配的轮次可以退出 0，报告 `maintenance_scope.managed_success=true` 和 `complete=false`。在 `owners[].inventory.read_only_companions` 核对地址，在 `remaining.errors` 查看末次扫描的变动。相关所有者仍为 `complete=false`，已发布清单仍为 `incomplete`，枚举和测量完整性均为 false，原件保留 `unknown-declarations`。这些外部检出仅接受观察，不自动纳管、不运行其程序、不采用其清理政策、不回收其中内容。

检出与 Git 元数据必须在范围内双向匹配，目录、Git 指针文件和元数据身份保持一致。空登记、登记损坏、其他声明缺失、测量失败、挂接变化或所有者失败均不能按共存放行。核实原件后再接续。回退时先卸载，移除该字段，再安装旧版本。

## 同一台机器如何排队清理

在共享同一本地根目录的 macOS 和 Linux 主机上，Worktree 只读打开 `/`，以独占 `flock` 串行执行清理。不同用户、项目和独立克隆共用内核锁，无需创建锁文件或修改权限。不同容器或 chroot 的根目录如果指向不同的设备或 inode，就不能提供这一保证。

`maintain`、有事件的 `maintenance-service`、`host-maintenance`、具名、精确和到龄移除、`clean-lanes --force`、`clean-manifest --delete`、显式 cleanup 系列和 `retire-evidence` 先等整机锁，再按原规则取得宿主与目标租约。服务等待时保留队列。普通业务、通知和预览不取整机锁。锁失败时保留目标并报错。受管删除子进程继承锁，最后一个描述符关闭后内核自动释放。继承锁的命令再次调用清理会收到 `nested machine cleanup`，应把独立清理留到当前轮次结束后执行。

## 到期工作树在哪一轮进入清理

**按连续闲置时间回收。** 在 `chrono-worktree-automatic-cleanup/v2` 中将整个 `age_policy` 设为 `{"idle_after_seconds":21600,"preserved_branch_prefix":"retained/"}`。正整数秒数同时约束复用和删除，不能混用创建年龄字段。已有登记沿用政策迁移入口。只在所有使用方都接入使用租约的受管检出启用。未登记的外部读者不会留下可靠的文件写入时间。

使用 Worktree 0.3.5 的空闲处置修复前先安装 [Runner 0.4.1](https://github.com/chrono-harness/chrono-harness-runner/issues/612)，回滚时先回滚 Worktree。空闲处置在 `check-removal` 请求中启用 `observe_writes`。除已处置目录的直接父级时间外，后续复查仅排除与本次保管动作精确匹配的新建条目和直接父级时间，仍扫描所有子项。计量及取得删除保护后，在保护内再次复查空闲和目标目录物理身份。仅同一父目录可因新的建档更新时戳，不得覆盖文件或替换目录的旧记录。发现条目变动、丢失或应答不符合约定时停止处置。本次尝试结束后观测失效。Runner 0.4.0 在成功时返回 null，保管写入仍计入闲置时间。

空闲回收时可在 `artifact_disposals` 中查看 `verified-absent`。Worktree 0.3.6 仅在本轮移除目录并核实它已消失后，才停止复查该目录及其内部的旧记录。重建的目录需要新的观察。若保管方已记录直接父目录，Worktree 会在删除前复核它，删除后仅在物理身份仍匹配时更新其时间戳。后续空闲检查仍逐一扫描剩余子项。保管方未在 `observe_writes` 应答中报告的写入仍计入活动。

首次取得排他租约并核实附件后开始观察。受管使用、忙碌或无法核实的租约重置观察。工作树文件、目录、索引、HEAD 和 HEAD 日志的修改或状态变更也推迟回收。维护轮次在窗口满六小时后才可处置，未声明的忽略文件和未完成的 Git 操作留在原处。

**原址保留忽略的文件或符号链接。** 安装 Worktree 0.6.0 后，可在协调者的工作树配置中提交 `"preserve_ignored_in_place":[{"path":"local/data","kind":"file"},{"path":"local/tool","kind":"symlink"}]`。此选项只用于按龄保全，适用于历史关联检出。使用精确、互不重叠的相对路径，避开已登记产物和维护目录。回退程序前先移除此设置。

允许登记项缺失。存在时必须只有一个硬链接，父级均为实体目录，类型与声明相符，路径在忽略清单中精确命中。程序在 `source_preservation.preserved_ignored` 中记录物理身份和时间，仅对链接文本计算摘要，不跟随链接。命中时保留原检出，恢复提交不含这些本地对象。独立缓存仍须通过两端登记、独占及原有处置检查。未登记的忽略项、身份改变、路径冲突或清单不完整都会中止本次尝试。此配置不授予普通检出准入或删除权。

开始新的空闲处置前，维护程序对每个候选目录至多取一个直接子项中的普通文件，向保管方核实登记。确认登记后保留整个目录。若全部剩余目录均受保护，本轮报告 `preserved` 和 `held_cache_roots`，不新建缓存代次。有独立工作时，回执只覆盖选中的目录，检出仍有待办。保管方退役原件后，后续合格轮次重新核验。未命中不授予删除权。中断操作仍按原路径恢复，实际处置遭拒仍报告失败并保留原意图和回执。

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

升级 Worktree v0.3.3 前，先安装 Registration v0.2.9 和 Inputs v0.2.3，支持 `worktree-inputs-v1`、`capture`、`capture-delta` 和 `pair` 批量交换。旧接收端处理小输入时可继续使用 v0.3.2。回退时先恢复 Worktree。请求和响应分别选择通道，小于 64 MiB 且符合宿主预算时走管道，其余情况通过 80 字节回执和私有文件传递，核验操作名、字节数和 SHA-256。Worktree 保留进程结果，检查登记响应上限，逐一比对解码后的 Inputs 结果与发布文件。外层上下文仍传递原件路径。

为单元或收集操作复用已有上下文时，worktree 调用已安装的 `chrono-judge-workflow check-observation-age`。请在工作树外安装宿主所选的发行版，使可执行文件在 worktree 的 PATH 上可用。宿主有单独安装位置时，可在 worktree 配置的 `check_inputs.observation_age_program` 填写可执行文件路径。

本机检查可在同一份已提交的 worktree 配置中设置 `check_inputs.optional_input_file`。例如，宿主将安装器选定的工具版本保存在 `.chrono-harness/state/tool-selection/versions.toml` 时，可将该字段设为这个相对路径。省略字段可使用原有检查。该文件可以缺席；存在时，专用目录只能包含该名称的普通文件。准备开始和结束时分别读取文件，比较 SHA-256 和字节数，并在准备报告中记录观察。

workflow 判断原始 UTC 时间与宿主设定的 `max_age_hours`。上下文相同且仍有效时，worktree 保留原观察时间。过期时生成本轮上下文。无效时间、无效阈值或命令失败时，准备操作报告原始原因。

工作树读取宿主登记时，通过已安装的 `chrono-judge-registration worktree-inputs-v1` 校验固定 Git 输入。默认从 PATH 解析判官；宿主可以在工作树配置中用 `registration_program` 绑定自己的安装路径。调用方管理 Git 读取和工作树状态，判官从 stdin 接收登记数据并返回选定的配置、FILEMAP 或路径。当选定的 FILEMAP 含有 `reserved_files` 时，Worktree 将同一提交的路径和 Git 文件模式一并交给 Registration，以便展开命中的登记。mise 分别选择 Worktree 和 Registration 的版本。

单独选装工作树可以使用 `chrono-worktree-config/v3`，省略 `registration_program`，由工作树读取固定 Git 提交中登记的业务目录、文件路径和分支。配置了判官路径的宿主使用同一工作树操作并交给已安装的判官校验完整登记。v1/v2 的安装选择仍按已有配置解析。原件保管和文件日志分别由宿主的 retention.json 和 logging.json 启用。

完整和指定范围的新采集都用当前 Inputs 程序分别读取两个检出。采集基线时，Worktree 另传候选绝对根和两个提交。候选提供 Git 事实，独立基线检出只提供跟踪数据，不安装或链接旧工具。复用已保留的工具链快照仍须核对成功的本地完整报告与原上下文、提交、配置、快照及平台。

### 查询已采用的工作树程序

`chrono-worktree adopted-owner-v1 ROOT SELECTED [--if-installed [COMMIT]]` 供 bootstrap 核对已部署的生命周期程序。ROOT 是宿主绝对路径，SELECTED 是宿主登记的程序相对路径。查询核对采用收据、发布意图、发布结果以及原程序、暂存程序和选中程序的文件身份。成功时输出 JSON，含构建报告的来源提交、位置、摘要、读取该报告的槽位、暂存记录及选中程序身份。没有采用记录时输出 `null`。加 `--if-installed` 后，当前程序与记录不符也返回 `null`。给定 COMMIT 时只匹配该来源提交。已匹配的记录损坏时退出 2，错误写到 stderr。

## 清理宿主的滚动日志

采用 `.chrono-harness/logging.json` 的宿主须在工作树外安装独立发行的 `chrono-diagnostics`。维护时按主检出的 `diagnostics_program` 或 PATH 选择该命令，同步调用 `expire-logs-v1 ROOT` 核对每次结果。日志策略归该命令解释，部分删除失败进入工作树维护报告；没有日志配置时无需安装该程序。

宿主采用 `.chrono-harness/retention.json` 时，worktree 在删除业务目录前向已安装的 `chrono-harness retained-artifacts-v1` 查询这些路径。保管进程检查仍被消费者占用的原件，并把目录删除租约的文件描述符交给 worktree。回收前会再次核对租约。请在工作树外安装本仓 mise 配置选定的 runner 发行。worktree 从 PATH 查找 runner。使用系统 PATH 的维护服务可从宿主的工作树程序链接旁加载同一套安装中的 runner。

单独选装 worktree 时，v3 主机在已登记的报告业务目录中保存工作树报告和进程原件。运行 `maintain` 时，`terminal_history.keep_seconds` 同时决定单工具报告的保留时间。省略该字段时报告默认保留 24 小时。需要长期使用的报告须在窗口内复制到持久存储。活跃进程持有内核租约，仍由现行登记或保留窗口内报告引用的原件继续保留。到期且最后一个引用结束后，由下一次取得目录租约的成功维护轮次删除。宿主配置定时维护后，这一过程自动运行。已配置通用原件保管的宿主使用其登记的保留策略。 仅管理缓存的主检出在本次检查及结果交接完成后释放首次检查报告的登记引用。后续操作保护各自的原件，不再续用已释放的首次报告。最后一代已成功回收且无待处理缓存时，维护在缓存历史窗口到期后复核并释放该次处置回执。登记和内核租约保留，可再次运行检查。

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

## 交接可回收的产物

所有读写者结束后，在使用 v2 空闲政策的已登记关联检出调用 `finish --artifacts-only`。下次合格的 `maintain` 可先释放可处置产物，保留检出。核对终态回执及清理回执中的 `artifact_disposals`。要求两端登记、独占使用，目录成员、设备号、inode、模式、长度、修改及状态变更时间均未改变。原件报告目录、链接、嵌套仓库、其他卷和缺少匹配交接凭据的产物不提前处置。现有原件保留义务继续生效。缺少代次凭据的旧交接沿用普通空闲保全路径。重建产物不能复用旧交接，整树到期与源码保全仍按原时钟判断。

若上次处置失败并留下 Git 锁，请保留失败回执。下一轮维护会在独占租约下核实失败记录、交接和当前检出，满足条件后释放原锁。查看新清理回执中的 `cleanup_lock_recovery`。`held_cache_roots` 列出的目录仍有受保护的原件。如果只释放了锁，`artifact_disposals` 为空，检出继续保留。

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

**受管产物目录。** 从 Worktree 0.4.0 起，在导入或正常迁移的工作树中运行 `use --operation`，命令取自目标提交。协调者按操作名精确匹配当前 `retained_producers` 登记。命中时，子进程的 `CHRONO_ARTIFACT_DIRECTORY` 和 `TMPDIR` 指向同一专用目录。检查回执的 `artifact_directory.producer`、`path` 和 `handoff`。协调者没有登记该操作时不会分配专用目录。

**每日 Git 压缩。** 现有两小时定时服务、显式 `maintain` 和事件维护共用每个协调者的时间记录。首次维护和此后满 24 小时的第一轮会在本地先执行 `git maintenance run --quiet --task=loose-objects`。成功后才单独执行 `git maintenance run --quiet --task=incremental-repack`。即使仓库原先没有包，Git 也能先生成包，再写多包索引。任一步失败都保留原错和上次成功时间。关联工作树共用一次压缩。只做范围发现时不会压缩。Git 分批打包对象，不拉取远端，不清除 reflog，也不移除工作树。重复的松散对象副本可能保留到下次执行。

查看各仓回执的 `git_compaction` 和 `processes` 中的 Git 原始结果。只有 `git-exited-zero` 会把本轮观测时间记入协调者清理状态目录的 `git-compaction.json`。这个结果无法证明释放了多少空间。未满 24 小时报告 `not-due`，观察到 Git 维护锁报告 `busy`。若观察后发生竞争，Git 仍可能跳过并返回零。失败时本轮报告不完整，请查看原错。休眠或停机期间错过的维护会在下一次到期轮次执行一次。

压缩只允许操作协调者自己的对象目录。遇到 `GIT_OBJECT_DIRECTORY` 重定向，或 `objects/pack` 路径上的符号链接，压缩会停止。请核对宿主环境和物理路径。时间记录损坏或晚于当前时间时也会停止压缩。保留原记录并核对系统时钟和原始回执。

在主检出运行 `mise exec -- chrono-worktree maintain` 可显式维护。宿主也可用 launchd 或 systemd 接管 Unix 数据报 socket，并调用 `chrono-worktree maintenance-service --host-root <主检出>`。在 .chrono-harness/maintenance.json 登记以下策略；state_directory 须与已提交的 cleanup 策略相同。宿主应先停用已有定时入口，再启用套接字。

```json
{"schema":"chrono-unified-maintenance/v2","state_directory":".chrono-harness/state/automatic-cleanup-v2/","socket":".chrono-harness/state/maintenance.sock"}
```

业务事件唤醒服务。空队列直接退出；有事件时先等待协调者排他租约，再每次接收至多 64 条并运行一轮。服务清空队列后退出，套接字继续接收事件。单轮结果在 stderr 返回原报告引用；退出状态 `maintenance-queue-empty` 表示已排空当时的队列。到期改变删除资格；如果没有后续事件或显式维护，墙钟本身不会启动一轮。

宿主可在已提交的 `.chrono-harness/worktree.json` 的 `maintenance_operations` 对象中，按名称登记额外的清理操作，例如 `{"pr-reminders":{"program":".chrono-harness/bin/chrono-pr","args":["pr-reminders"]}}`。每个操作从主检出直接运行，使用协调者配置的环境、时限和输出上限；一个负责方失败时，其他操作仍会执行。原始退出状态、输出及错误进入同一维护报告。采用统一维护并使用 runner 保管原件的宿主，还须安装支持 `retained-artifacts-v1 --maintenance-round` 的 runner，防止本轮报告再次唤醒自身。

从 Worktree 0.5.0 起，要自动维护关联检出中的专属暂存，在协调主检出的同一份配置中提交一个 `linked_scratch_maintenance` 对象。`directory` 是暂存目录相对路径，末尾不加斜线。`program` 是协调主检出中已提交的可执行文件相对路径。`args` 填固定参数。维护程序按协调者提交核对可执行文件，从协调主检出运行，末尾追加关联检出绝对路径作为单个参数。生产者应接受这个参数，沿用继承的整机租约，独立核对归属、读者、诊断交接和期限。禁止从目标检出选择程序。

维护跳过调用者检出、活跃工作、缺失的暂存和无法独占的对象。终态交接核实后，对目标持续独占至进程结束及身份复核。仅交产物不授予报告过期或源码移除权限。逐项查看 `linked_scratch_maintenance` 和进程回执。执行成功时回收量可能仍为零。先升级工作器再启用，回滚时先去除该项。

同一日历批次共用截止时刻。调度器在运行且取得排他租约时回收已登记的空闲目录。首次登记前已有的目录需要核对、转存并显式接管。普通任务工作树在超过 24 小时且唯一源码已保全后可整树回收；仍在使用的原件继续保管。工作树日志和处置报告在一天的窗口及当前使用方结束后滚动。工具包位于 mise 共享安装目录，本仓的 bin/ 只保存链接。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list worktree` 浏览本仓条款。[本产品规范](spec/catalog.zh-CN.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)

## 配置贡献者分配

### 准备和续作

用 `create-prepared` 在精确路径执行宿主准备命令。命令依次收到阶段（`check` 或 `prepare`）、供体检出、绝对目的地、基准提交与符号基准（无名称时为提交）。每个阶段返回一个 JSON 对象。首次检查返回 78 时，在创建分支或目录前将请求交回宿主。成功收据包括两个对象及维护结果。准备失败时保留 Git 登记和预留记录。以相同分支、基准提交和路径重入可继续准备，保留已有文件。

使用 `--selection any` 时，已登记同名分支交给续作程序。否则分配器在维护和检出租约内检查库存，就地准备合格的干净同伴，或创建请求的同级目录。认领收据包括原分支与 HEAD、复用原因和按顺序记录的候选拒绝理由。中断后可在同一物理检出和 Git 登记上续作。`--selection exact` 也可认领显式目的地中的合格检出；该目录的初始化租约持续到准备完成。

续作程序在持有选中检出租约且 Git 确认祖先关系不符时返回 `WORKTREE_FAILED incompatible_base`。保留检出、请求维护并显示已配置的待办提示。目标有修改、太新或分支已被占用时，拒绝并通知维护一次。可将 `CHRONO_WORKTREE_REFUSAL_ROUTES` 指向贡献者路由文件，在拒绝后显示登记的提示。

外部分配器以已连接的 Unix 套接字作为标准输出运行 `chrono-worktree acquire-maintenance-lease --host-root ROOT`。Worktree 用 `SCM_RIGHTS` 发送字节 `L` 和已加锁的文件描述符。选择器持有租约直到关闭收到的描述符或退出。协调者忙时返回 75，锁无效时返回 73。操作完成后选择器调用 `host-maintenance-notify`。

精确登记需要独立选择宿主准备命令时使用 `resume-prepared`。它在分配租约内执行与 `create-prepared` 相同的两个阶段。准备失败在原检出的 Git 目录留下待办记录。使用同一分支、HEAD 和基准即可保留贡献者文件续作。成功后返回通常的复用收据和克隆本地维护结果。

两个贡献者续作入口均接受 `--selection any`，可在整个克隆中按分支查找。要求唯一附着登记，在该检出的初始化租约内运行宿主检查。收据列出实际路径和已过期同伴。库存忙或有歧义时在准备前返回 78。

`resume-registered` 接收精确的已附着目的地、兼容基准和宿主检查命令。合格的检出在分配租约内运行原续作准备并更新归属。返回原分支、解析后的基准及克隆本地维护收据。退出 78 时，宿主可用原有后端接手不适用的请求。

按 Git 库存顺序分配的宿主可向 `resume-registered` 传入 `--selection first-registered`。它允许多个检出使用同一请求分支，并沿用原有的检出租约、身份与兼容性核验。首个匹配项忙时向派发程序返回 78。`--selection any` 仍要求唯一匹配。

### 登记分配程序与租约

`allocate-contributor` 按宿主登记的优先级处理精确位置或库存请求。传入分配参数和 `--routes`，路径相对于宿主根。JSON 的 `exact` 和 `any` 数组按优先级排列。每项含 `command` 参数数组，可加 `present` 参数数组读取成功命令的标准输出。全部程序拒绝时由 `fallback` 接手。分配及展示成功后 `pending` 向标准错误发送提示。`timeout_seconds` 限制每个登记命令。只有分配程序退出 78 才继续下一个。执行错误或展示失败即终止。

参数使用完整占位符 `{host}`、`{kind}`、`{name}`、`{path}`、`{base}`、`{selection}` 和 `{allow-low-disk}`。宿主文件用 `{host}/relative/path`，已导出的参数用 `{env:NAME}`。每个值即使带空格也只传一个参数。

宿主自有分配命令可用 `chrono-worktree with-initialization-lease --host-root ROOT --path DEST [--refusal-file FILE] -- PROGRAM [ARG...]` 取得检出租约。ROOT 已提交的分配政策指定锁目录。DEST 相对于调用目录解析，可包含指向尚未创建检出的链接。父进程持锁到程序退出。程序继承调用目录、参数、标准流和环境。检出忙或程序无法启动时返回 73 并按需独占创建拒绝文件。已启动的子程序沿用自身标准流及退出状态，包括退出 73 或旧分配器用低字节表示的负信号，不创建拒绝文件。

### 检查可用空间

`allocation-admission` 在分配后端启动前检查请求，接受宿主阈值和恢复提示。无效输入沿用各自用法退出码。显式新目录空间不足时返回 73，并入队一次。成功时没有输出。允许覆盖、任意复用或已有目录时，交给后端继续分配和恢复检查。

`check-disk --minimum-available-percent N --low-disk-remedy TEXT --allow-low-disk 0|1 [--reuse-any 0|1] --path PATH [--path PATH]...` 从每个路径最近的现有祖先测量。全部通过后按序逐路径输出一行 `worktree_disk` JSON。空间不足且不允许覆盖时返回 73 及宿主提示。通知由分配器负责。检查不改变目的地和维护队列。进入分配后端时配合 `--reuse-any` 传入恰好两个路径（宿主和目的地）。已有目录或允许任意复用时，除非显式覆盖要求立即给出磁盘收据，否则返回 78，标准流为空。实际新建前最后一次检查省略该选项。
