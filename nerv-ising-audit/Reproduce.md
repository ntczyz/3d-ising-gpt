# 怎样复核这份报告

[中文报告](README.md) · [English instructions](#english) · [检查脚本](verify.py) · [全部文件摘要](SHA256SUMS) · [固定提交](audit/ReleaseReview.json)

## 先核对文件

在仓库根目录运行以下命令。需要 Python 3.10 或更新版本，只用标准库。

```shell
python -B nerv-ising-audit/verify.py
```

脚本检查公开文件的 SHA-256、六个压缩包的内部清单、展开源码与归档的字节对应、目标名称、重放命令的退出码、日志摘要、依赖计数和允许的公理。还会把最后五个应用式逐一对回 [Lean 源码](lean/CriticalField229.lean)。[checks.json](checks.json) 记录各路径的来源。这个动作只读文件，不能独立证明数学命题。若要重新检查证明，请继续到下一节。

可选的 `--source` 接收一份上游 Git 工作目录或 GitHub 源码 ZIP。以下示例假设已在父目录准备好对应固定提交。每项可单独使用。

```shell
python -B nerv-ising-audit/verify.py --source zero ../ising-cubic-pressure-lean
python -B nerv-ising-audit/verify.py --source field ../ising-cubic-field-lean
python -B nerv-ising-audit/verify.py --source partition ../ising-cubic-partition-lean
python -B nerv-ising-audit/verify.py --source critical ../ising-cubic-critical-lean
```

按原始字节比较清单中的全部 226 份 Lean 文件，不限制工作目录中的额外文件。若 Git 改写了行尾，建议直接传入固定提交的源码 ZIP。临界库包含 170 个数学模块和 `proof/` 下五个证明流工具。重放还用到 37 个从上游发布数据构建的证明对象。这三个数字代表不同内容。

## 再重放数学证明

**环境。** 使用 Lean 4.33.1。[项目锁定的 Mathlib](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d)标记为 Lean 4.33.0，已编译缓存不能直接混用。本次采用 [Mathlib 配套修订](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)，核对两树各 9,032 个文件，只有 `lean-toolchain` 不同，8,852 个 Lean 文件逐字节相同。[依赖版本](audit/pins.json) · [比较记录](audit/crosscheck.json)。没有把本仓库较早的 Lean 4.8 开发导入这套环境。

**上游四库。** 从 [upstream.zip](packages/upstream.zip) 中的 `Reproduce.md` 开始。可先只复核零场库。按 `HowToRelated.md` 准备另外三库，按 `RelCritical.md`、`PowerMemory.md` 和 `ReplayStatus.md` 构建临界依赖。需要另取 [beta-v1](https://github.com/NERV-WMY/ising-cubic-critical-lean/releases/tag/beta-v1) 的数据。`SmallKernel.md`、`EmptyKernel.md` 和 `CheckedInputs.md` 分别说明三个独立项目的重放、临界库的依赖和零场物理输入。四个工程包含同名常量，编译时分别准备输出目录。

**内核。** [SplitClosure.lean](audit/SplitClosure.lean)追踪每项目标的类型及证明或定义值。从完整数学库取回使用到的外部声明，再由 Lean 的 [Environment.replay](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Replay.lean) 在空环境重放，最后核对目标的类型和值。只允许 `propext`、`Classical.choice`、`Quot.sound`。临界库的 263,024 项由 205,999 个可达项目声明和 57,025 个外部声明组成。四个上游模块为节省内存使用了较小的 Mathlib 导入表，数学源码保持原样。未重新从 CLMX 全工程生成证明流，未复核所选目标之外的每个定理。

**第 229 轮补证。** 按下表顺序在独立目录查看各包内的说明。部分工具与文件同名，请保留独立副本。先准备对应环境，再按各自的说明取所需依赖。上游数据和工具链在包外。历史脚本按 Windows 的审计目录组织，日志中的 `AUDIT` 是目录占位符。

| 新增内容 | 证据和说明 | 目标 | 重放日志 |
|---|---|---:|---:|
| [专栏判据](Columns.md) | [columns.zip](packages/columns.zip) · `ColumnReadme.md` | [8](evidence/columns.txt) | [51,062](evidence/columns.log) |
| [能量差商](Energy.md) | [energy.zip](packages/energy.zip) · `EnergyComparison.md` | [21](evidence/energy.txt) | [51,058](evidence/energy.log) |
| [ABF 不等式](Abf229.md) | [abf.zip](packages/abf.zip) · `ABF.md` | [36](evidence/abf.txt) | [51,742](evidence/abf.log) |
| [中心估计](Center229.md)和[首达场](Match229.md) | [center.zip](packages/center.zip) · `Readme.md` | [51](evidence/center.txt) | [259,274](evidence/center.log) |
| [临界等温指数](Patch229.md) | [isotherm.zip](packages/isotherm.zip) · `Readme.md` | [140](evidence/isotherm.txt) | [259,600](evidence/isotherm.log) |

[补证源码](lean/)目录包含 1 个专栏模块、5 个能量模块、10 个 ABF 模块、43 个等温补证支持模块和 1 个直接应用文件。早先中心估计的独立合成入口保存在 `center.zip` 中。各组结果有依赖重叠。

最后一组先分别编译 43 个模块，取 135 个支持目标，再将[五个应用式](evidence/IsoApps.log)通过 [ApplicationField229.lean](audit/ApplicationField229.lean) 编成待检表达式。它们和传递依赖一起通过空内核重放。没有把这些表达式作为已证明的定理导入。本机没有在一次前端会话中同时加载两个完整大库。若机器内存充足，可在准备好依赖和 `LEAN_PATH` 后从解开的 `isotherm.zip` 中运行 `python -B BuildRev229.py --join`。`--verify-only` 只检查记录。

公开的 `upstream.zip` 去掉早期讨论摘记和五个打包脚本，整理了两份文档的导语，并将版本冲突示例中的本机目录改成 `AUDIT`。原始核验目标、检查器、重放命令记录和重放日志保持逐字节一致。其余五个压缩包按本轮归档原样提供。大体积的上游缓存、工具链和证明流不随本目录分发。

## 历史文件名对照 · Archive names

若原始复验记录使用旧包名，请按右栏取用公开版。The original notes inside the bundles use these earlier filenames.

| 归档记录中的名称 · Earlier filename | 公开文件 · Published copy |
|---|---|
| `Audit-validated-431-field-partition-critical.zip` or `Nerv-7480f89d9c.zip` | [upstream.zip](packages/upstream.zip) |
| `Columns-431-supplement.zip` or `Nerv-8c911e760f.zip` | [columns.zip](packages/columns.zip) |
| `Energy-431-supplement.zip` or `Nerv-344352d3fa.zip` | [energy.zip](packages/energy.zip) |
| `Nerv-a79f29bb1b.zip` | [abf.zip](packages/abf.zip) |
| `Nerv-4addeaa065.zip` | [center.zip](packages/center.zip) |
| `Nerv-814adc582a.zip` | [isotherm.zip](packages/isotherm.zip) |

## English

[English report](README.en.md) · [Pinned revisions](audit/ReleaseReview.json) · [File and archive index](checks.json) · [SHA-256](SHA256SUMS)

### Check the evidence offline

Run `python -B nerv-ising-audit/verify.py` from the repository root with Python 3.10 or newer. The script checks the public files, embedded manifests, source copies, target lists, replay receipts, permitted axioms and final five application terms. It requires no packages or network access. It reads the recorded results without running Lean.

Use `--source zero PATH`, `--source field PATH`, `--source partition PATH` or `--source critical PATH` to compare the corresponding pinned source checkout or source ZIP. These options are repeatable. Byte comparisons cover all 226 listed Lean files, including five proof-stream helpers in the critical project in addition to its 170 math modules. Other files in a checkout are ignored. Use the original ZIP if Git changed line endings.

### Recheck the proofs

1. Use Lean 4.33.1. The project's [locked Mathlib](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d) specifies Lean 4.33.0. We used the [matching revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The [comparison](audit/crosscheck.json) found one difference among 9,032 files, `lean-toolchain`. All 8,852 Lean source files matched byte for byte. The repository's earlier Lean 4.8 work uses a separate environment.
2. Unpack [upstream.zip](packages/upstream.zip). Start with `Reproduce.md` for the zero-field project. See `HowToRelated.md` for the other projects and `RelCritical.md`, `PowerMemory.md` and `ReplayStatus.md` for the critical build. Obtain the original sources, Mathlib, toolchain and [beta-v1 proof streams](https://github.com/NERV-WMY/ising-cubic-critical-lean/releases/tag/beta-v1) separately. Build each project in its own environment because names overlap. The recorded scripts follow the Windows audit layout. `AUDIT` is a directory placeholder.
3. See `SmallKernel.md`, `EmptyKernel.md` and `CheckedInputs.md` in that bundle. [SplitClosure.lean](audit/SplitClosure.lean) collects the dependencies of types and values. It obtains external declarations from the full library and uses [Lean replay](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Replay.lean) from an empty environment. Each selected type and value is compared with its original. Only `propext`, `Classical.choice` and `Quot.sound` were permitted. The critical run covered 205,999 project declarations and 57,025 external dependencies. Four modules used reduced Mathlib imports during compilation. We used the published proof exports without regenerating them from the full CLMX development.
4. For the independent supplement, follow the five rows of the table above in order. Keep separate copies of each archive because some filenames overlap. The [source folder](lean/) includes 60 files across the five stages. For the last stage, read `Readme.md` in [isotherm.zip](packages/isotherm.zip). The 43 supporting modules were compiled separately. [ApplicationField229.lean](audit/ApplicationField229.lean) serialized the [five applications](evidence/IsoApps.log) as untrusted terms. The empty-kernel check covered 135 support targets and those five applications together. The combined frontend build requires more memory. On a suitable machine, with prerequisite libraries on `LEAN_PATH`, run `python -B BuildRev229.py --join` inside that archive's extracted directory. The `--verify-only` option checks receipts only.

For publication we left out the early discussion notes and five packaging scripts from `upstream.zip`, edited the introductions of two notes and replaced a local directory in a toolchain diagnostic with `AUDIT`. The target lists, checker, replay receipts and replay logs are byte-identical to the audit records. The other five archives are unchanged.
