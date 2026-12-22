# chrono-harness-worktree 使用说明

[English](USAGE.md) · [产品指南](../README.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

创建、管理与清理任务工作树。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

## 安装工具与选择版本

首次检出运行 `mise trust` 和 `mise run harness-setup`。每次安装默认选择各项 Chrono 工具最新的公开正式版。安装器校验下载文件，将版本和平台摘要写入 `.chrono-harness/state/tool-selection/versions.toml`。[mise](../.config/mise/conf.d/selected-chrono-harness.toml) 据此选择后续命令。[基础配方](../.config/mise/conf.d/chrono-harness.toml) 提供安装前的默认值和配对的 Rust、Verus 版本。

要长期指定个别工具的版本，同步修改[模板答案](template-answers.yml)中的 `tool_versions` 和[安装请求](installer/request.json)中对应的选择。要临时试用预发行版，运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`。也可指定 `stable` 或所有已选工具都发布过的精确 `v` 标签。再次运行普通安装即可恢复本仓选择。各分支、标签和 detached HEAD 使用相同规则。

解析或校验失败后，原收据可能仍然生效。先查看错误，用 `mise which chrono-worktree` 和 `mise which chrono-inputs` 核实当前路径，再重试。刷新指南后将其随候选一起提交再检查。[CI 固定组件](ci/fixed-components/action.yml)和[维护程序](maintenance-worker.toml)单独选版。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。完整规则和本仓开发步骤见[中文指南](../AGENTS.zh-CN.md)。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 本仓验证

产品位于 [`crates/worktree`](../crates/worktree)。原生测试位于 [`crates/worktree-tests`](../crates/worktree-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 执行本仓的检查。 本地和 GitHub 使用同一份 Git DELTA、证明根与原生测试登记。单元执行所有者发布、生命周期、待办提醒的三对 Verus 根和原生测试，汇总作业读取原件。

检查按平台读取登记，从 PATH 取得 Git，并记录实际的工具版本和执行结果。Worktree 的工作树枚举使用 `git worktree list --porcelain -z`，该选项从 Git 2.36 起可用。原生检查使用系统 Bash，Rust 和 Verus 由本仓构建配置选择配套工具链。发行摘要用于核对下载的资产，Verus 的证明输出合同用于核对本次检查的证明原件。[Git 2.36 手册](https://github.com/git/git/blob/v2.36.0/Documentation/git-worktree.txt) · [组织依赖准入决定](https://github.com/chrono-harness/chrono-harness-main/pull/278)


## 查看命令帮助

用本次修订构建的 `chrono-worktree --help=zh-CN` 查看中文帮助，`--help` 查看英文帮助。旧版固定工具可能尚未提供该选项。遇到 `E_WORKTREE` 时保留收据，用 `status` 检查状态，再按[恢复指南](../README.zh-CN.md)操作。

## 切换项目语言

要切换项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

## 本地工作树维护

在主检出运行 `mise run harness-setup` 会按[发行固定值](maintenance-worker.toml)安装或刷新本克隆每两小时一次的维护。CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。要停用已有服务，在主检出运行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。

升级后用 `mise exec -- chrono-worktree status --host-root .` 查看登记与保护原因。旧登记不会自动改写。核对目标检出的归属、尚未交接的工作和[清理策略](cleanup.json)后，在主检出逐项运行 `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy`，其中 `path` 是已登记检出的绝对路径。若迁移被拒绝，保留现场并按回执处理。

原策略以创建后 23 小时和 24 小时分别判定复用与删除。现在两者都要求连续空闲 24 小时，首次观察、受管使用和最近写入均须满足窗口。只读访问需使用租约。仍在使用、身份未知、诊断未交接或保全失败的工作继续保留。维护不删除原分支。按回执 `source_preservation` 中的 `original_ref`、`index_ref` 和 `retained_ref` 在新目录[恢复并核对差异](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50)。
