# chrono-harness-worktree 使用说明

[English](USAGE.md) · [产品指南](../README.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

创建、管理与清理任务工作树。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

## 安装工具与选择版本

首次检出运行 `mise trust` 和 `mise run harness-setup`。本仓默认安装策略为 `pinned`。固定配方读取 [.config/mise/conf.d/chrono-harness.toml](../.config/mise/conf.d/chrono-harness.toml)。模板答案 `tool_versions` 可以为每个工具选择 stable、preview 或精确标签。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 会为已选组织工具安装各自最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。各分支、标签和 detached HEAD 使用相同规则。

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
