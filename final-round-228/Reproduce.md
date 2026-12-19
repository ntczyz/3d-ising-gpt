# 如何复验最终轮

**简体中文** · [English](Reproduce.en.md)　|　[核验结论](README.md) · [推导与假设](Derivation.md) · [数值复核](Numerics.md) · **复验步骤**

本目录针对 [Li 等人 2026 年 12 月 18 日稿件](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf)，可单独下载。核验主定理不需要原稿 PDF、作者的 Lean 文件、蒙特卡洛样本或仓库的早期轮次。请保留 `modules/` 子目录以及文件原始字节。仓库已关闭 Git 自动换行转换。

## 1. 先核对文件

在仓库根目录或解压目录运行下面的命令。已经进入 `final-round-228/` 时略过第一行。离线核对和 Lean 启动脚本用 Python 3.9 或更新版本，建议用 Python 3.10 以上以便运行全部数值程序。

```sh
cd final-round-228
python -B -X utf8 Run228.py --files-only
```

[Run228.py](Run228.py) 逐一核对 [SHA256SUMS](SHA256SUMS) 中的文件，检查两份合并源码的固定摘要、导入项、47 个模块的源码及依赖记录，并比较归档的公理输出。离线模式不会调用 Lean。摘要用于检查文件是否与此版本一致，获取来源应以仓库的提交为准。

## 2. 查看证明陈述与假设

1. 在 [IsingPressure.lean](IsingPressure.lean) 搜索 `def cubicZ`、`def entry`、`def item` 和 `theorem exactSolution`。最后一个定理的参数为 `(K h : ℝ) (hk : 0 ≤ K)`。结论包含周期立方格的体积极限、绝对收敛和每个正整数截断阶的单侧误差。Lean 中求和从 `j = 0` 开始，对应公式的 `n = j + 1`。
2. 在 [IsingCritical.lean](IsingCritical.lean) 搜索 `pressureDerivative`、`zeroFieldLimit`、`magnetBound`、`fieldFloor` 和 `criticalRecovery`。最后一项显式要求 `0 < Kc`、`sharp Kc`、`regularBelow Kc`。精确定义见[日志末尾](IsingCritical.log)，物理依据见[推导与假设](Derivation.md)。
3. [主日志](IsingPressure.log)有 120 条 `depends on axioms` 输出。[合并日志](IsingCritical.log)已含这 120 条，并增加 40 条。共 160 条，涉及 159 个不同的声明，`Yang192.unit` 检查了两次。检查的公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。公理记录不能替代对物理前提的检查，其条数也不等于手稿定理数。

## 3. 从源码重编译

本目录的 [lean-toolchain](lean-toolchain) 固定 Lean 4.8.0，[lakefile.lean](lakefile.lean) 固定 [Mathlib v4.8.0 的具体提交](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac)。安装好 Lean 版本管理工具、Git 和 Python 后，在本目录执行。首次获取依赖需要联网。最后两行分别核验两种源码布局，可按需只执行其中一行。

```sh
lake update
lake exe cache get
lake env python -B -X utf8 Run228.py
lake env python -B -X utf8 Run228.py --modules
```

- 默认模式先编译包含 36 个模块的压强文件，再用它编译另外 11 个模块组成的临界附件。只想核验压强时，在配置好依赖的本目录执行 `lake env lean -j 1 -s 4096 IsingPressure.lean`。
- `--modules` 按 [Checked228.json](modules/Checked228.json) 里的依赖顺序分别编译 [43 个本轮目标和 4 个第 192 轮依赖](modules/)。逐模块输出见 [Verified228.log](modules/Verified228.log)。这两种布局对应同一批证明。
- 脚本把编译产物写入临时目录，检查退出状态、诊断和各声明的公理列表。成功时末行显示 `PASS. All 160 axiom reports match the archive.` 已有同版本 Mathlib 环境时，也可以在该环境中用 `lake env python -B -X utf8 /path/to/final-round-228/Run228.py`。

本次复验采用本地 Lean 4.8.0 与已配置的 Mathlib 依赖缓存。另将 `Mathlib/` 下 4,326 份源码统一换行后与官方版本的 Git 文件对象逐一核对，均相符。见 [Provenance228.json](Provenance228.json)。此项核对只覆盖源码，未独立认证缓存二进制，也未从空环境重跑在线安装。

## 4. 有限计算与数值复核

在同一目录执行。请使用默认模式，避免 `-O` 或 `PYTHONOPTIMIZE` 关闭断言。前三个脚本使用标准库，`Boxes228.py` 用到 Python 3.10 引入的 `int.bit_count`。比热复算另需 `mpmath`。本次使用 Python 3.11.7 和 `mpmath` 1.3.0，可通过 `python -m pip install mpmath==1.3.0` 安装该依赖。

```sh
python -B -X utf8 Boxes228.py 12
python -B -X utf8 Check228.py
python -B -X utf8 Trace228.py
python -B -X utf8 Heat228.py
```

第一行将重算的 JSON 打印到终端。若希望自动与 [BoxResult228.json](BoxResult228.json) 比较，可把第一行换成下面这条命令，无需覆盖存档。

```sh
python -B -X utf8 -c "import json, pathlib, Boxes228 as b; assert b.solve(12) == json.loads(pathlib.Path('BoxResult228.json').read_bytes()); print('OK')"
```

[Check228.py](Check228.py) 和 [Trace228.py](Trace228.py) 使用归档的 JSON。单独下载本目录时，前者会跳过一次与旧连通支撑表的可选比较。完整仓库另有 `proof196/Cubic196.json` 与 `proof225/Series225.py`，可自动比到前八阶。[Heat228.py](Heat228.py) 用稿件表 2 的参数复原比热中心曲线。有关这些输入及结果的限制，见[数值复核](Numerics.md)。

[系数与临界根记录](Check228.log) · [迹和范数记录](Trace228.log) · [比热记录](Heat228.log) · [返回核验结论](README.md)
