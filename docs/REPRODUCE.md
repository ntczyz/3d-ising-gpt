# 复现说明

> 这是一个“研究档案 + 可重编工程”，不是一键 `pip install` 的软件包。  
> 最可靠的复现证据是 `Verify132.log`：它逐文件列出退出码、SHA-256 和公理依赖。  
> 若你要从源码重编，请先读下面的“已知问题”，尤其是 `Replay131.py` 里的本机绝对路径。

---

## 1. 环境要求

| 组件 | 版本/说明 |
|---|---|
| Lean | `leanprover/lean4:v4.8.0`（见 [lean-toolchain](../lean-toolchain)） |
| mathlib | `v4.8.0`（见 [lakefile.lean](../lakefile.lean)） |
| Python | 3.11（本项目在本机用 3.11.7 跑通） |
| Python 包 | `mpmath`（区间算术）、标准库 `fractions`/`decimal`；部分脚本用 `sympy`/`numpy` |
| 操作系统 | 原项目在 Windows 上运行；Lean/Python 代码本身跨平台，路径需改 |
| 磁盘 | 源码约 11 MB；完整 mathlib 构建/缓存数 GB |

---

## 2. 最快验证：读日志，不重编

打开 [Verify132.log](../Verify132.log)，看前三行：

```text
Lean 4.8.0, ...
65 round-132 targets; 223/223 local modules verified
Private dependency-ordered replay. Compiled snapshots match current source SHA-256.
```

然后每个模块一行：

```text
SomeModule132.lean exit=0 sha256=...
'SomeModule132.theorem_name' depends on axioms: [propext, Classical.choice, Quot.sound]
```

这能回答：

- 哪些模块被重编过；
- 源码哈希是否与编译快照一致；
- 关键定理依赖哪些公理（`native_decide` 会多出 `Lean.ofReduceBool`）。

同样的格式见 [Verify131.log](../Verify131.log)（83 个目标、199/199）和 [Verify130.log](../Verify130.log)（48 个源文件、137 个模块）。

---

## 3. 从源码编译单个文件

在仓库根目录：

```bash
# 1) 安装 elan/Lean 4.8.0（若未安装）
#    具体安装方式见 https://leanprover-community.github.io/get_started.html

# 2) 获取 mathlib v4.8.0 的构建缓存
lake exe cache get

# 3) 编译一个不依赖太多本地模块的文件
lake env lean Ising.lean
```

`Ising.lean` 只导入 `Lean`，应该最先通过。它包含：

- `spinSum` / `even_degree_filter`：偶度子图求和；
- `cube_spectrum` / `cube_bound`：2×2×2 小盒谱；
- `rooted_squares` / `rooted_hexagons`：单位方格/六环计数；
- `quartic_obstruction`：对 Degang Zhang 2021 四阶系数的反例。

如果 `lake exe cache get` 对 4.8.0 失败（老版本缓存可能已下线），需要本地构建 mathlib；这会很慢。

> `lakefile.lean` 只声明了 4 个 `lean_lib`（`SizeFlow`、`PerronSeam`、`LowerDimensional`、`TiltedVariational`），**不覆盖全部 746 个文件**。其余文件用 `lake env lean File.lean` 逐个编译，或走 `Replay131.py` 的依赖排序。

---

## 4. 全量重编：`Replay131.py`

`Replay131.py` 是项目自己的“私有构建 + 依赖排序 + 增量重试”脚本。它做四件事：

1. 扫描 `*.lean`，解析 `import` 依赖；
2. 只编译文件名以 `--round` 结尾的目标及其本地依赖；
3. 用源文件 SHA-256 + 依赖哈希 + mathlib manifest 哈希做缓存键；
4. 把结果写到 `VerifyN.log`，并校验源文件在编译期间没有被改。

### 4.1 先改路径

打开 [Replay131.py](../Replay131.py)，看第 26–29 行：

```python
lean = temp / "IsingLean480/lean-4.8.0-windows/bin/lean.exe"
mathlib = temp / "ising-mathlib4-v4.8.0"
work = temp / "ising-replay131-v1"
```

这是本机路径。换机后改成你的 Lean 可执行文件和 mathlib 检出目录。

### 4.2 运行

```bash
python Replay131.py --round 132 --jobs 1
```

预期输出：

```text
65 round-132 targets; 223/223 local modules verified
```

`--jobs 1` 是最稳的；项目记录里并发过高曾导致内存不足/哈希保护。

### 4.3 注意

- 脚本会把 `*.csv`、`*.dat`、`*.txt` 复制到临时 `src/`；这些是 Lean `readFile`/`include_str` 的输入；
- 如果编译期间源文件被改，脚本会检测到并重跑；
- `native_decide` 的模块会较慢，且依赖 `Lean.ofReduceBool`；
- Windows 路径含中文/空格时，确保 Python 以 UTF-8 读取。

---

## 5. 只跑 Python 数值证书

很多数值结果有独立 Python 脚本。它们通常只依赖 `mpmath`/`fractions`，但有些脚本硬编码了本机路径或数据文件名。建议先读脚本头部 20 行。

代表性脚本：

| 脚本 | 作用 | 备注 |
|---|---|---|
| `Tube27.py` | 复算 24 柱管的下界增益 | 用 mpmath.iv 区间；输出应与 `Tube27.md` 表一致 |
| `Screw27.py` | 复算螺旋商格上界 | `python Screw27.py 22 26 27 624` |
| `CuboidLT130.py` | 48 阶低温系数的小盒差分 | 与 `BrickLT130.lean` 交叉校验 |
| `AnimalsLT130.py` | 连通支集包含排除 | 与 48 阶表比对 |
| `Probe44.py` | 十阶截断压力的反检验 | 有向舍入 |
| `LineCheck44.py` | 直线主态布尔格递推 vs 直线段乘积 | 长度 10 的 1024 个掩码 |
| `Verify130.py` | 第 130 轮重编驱动 | 路径需改 |

> 这些脚本的输出是“数值证据”，不是 Lean 定理。引用时请同时给出 `.md` 文件里的范围说明。

---

## 6. 数据文件

仓库包含项目用到的有限数据：

- `*.csv`：谱、宽度、管、三源表；
- `*.dat`：标签/族数据；
- `*.txt`：Pade 表、Perron 多项式、长表；
- `*.json`：样本/系数；
- `*.png`：几何图。

最大的几个文件约 2.5 MB（`ProofTable36.dat`）、1.2 MB（`Perron97.txt`）、0.95 MB（`Jet36Labels.dat`），均在 GitHub 单文件限制内。

`checkpoints/` 里的 364 个 ZIP（约 794 MB）**没有上传**。它们是本机归档，不是复现必需；`Verify*.log` 和源码已足够重编。

---

## 7. 已知问题

1. **路径本机化。** `Replay131.py`、`Verify130.py` 和部分 Python 脚本含本机绝对路径；换机必须改。
2. **mathlib 版本老。** v4.8.0 的缓存可能不再由 `lake exe cache get` 提供；本地构建耗时很长。
3. **不是所有文件都能单独编译。** 有些文件依赖同轮的其他模块；用 `Replay131.py` 的依赖排序，或先编译被 import 的文件。
4. **`native_decide` 的公理。** 依赖 `Lean.ofReduceBool`；这不等于“证明有问题”，但审计时要单列。
5. **物理桥接是纸面。** 即使 Lean 文件通过，也不等于“从物理模型到无限体自由能”的整条链形式化；每个 `.md` 文件会写范围。
6. **数值不是端到端 Lean。** Tube27/Screw27 的浮点执行、区间算术、GKS、热力学极限分别属于程序/纸面证据。
7. **没有 CI。** 仓库没有 GitHub Actions；`Verify132.log` 是一次本机重编记录，不是持续集成。
8. **没有许可证。** 复用代码/数据前请联系仓库所有者。

---

## 8. 建议的复现顺序

1. 读 `Verify132.log` 前 3 行 + 任选 3 个模块的 SHA/axiom 行；
2. `lake env lean Ising.lean`（最小依赖）；
3. 读 `Tube27.md`/`Screw27.md`，跑 `Tube27.py`/`Screw27.py`（数值证书）；
4. 读 `Resume130.md`/`Resume131.md`，跑 `CuboidLT130.py`/`AnimalsLT130.py`（低温系数交叉校验）；
5. 改 `Replay131.py` 路径，跑 `--round 132 --jobs 1`（全量重编）；
6. 读 `ProofGapIndex39.md`，确认每个你关心的主张的“纸面/Lean”边界。

---

## 9. 一键检查清单

- [ ] `lean-toolchain` = `leanprover/lean4:v4.8.0`
- [ ] `lakefile.lean` 的 mathlib 固定为 `v4.8.0`
- [ ] `Verify132.log` 第 2 行 = `65 round-132 targets; 223/223 local modules verified`
- [ ] `Verify131.log` 第 2 行 = `83 round-131 targets; 199/199 local modules verified`
- [ ] `Tube27.md` 的下界 = `0.77749749466378`
- [ ] `Screw27.md` 的上界 = `0.77904369571431`
- [ ] `Resume130.md` 的 $a_{48}$ = `-70354044348`
- [ ] `Resume130.md` 的尾界 = $\frac{2}{25}(70\vert w\vert)^{50}$
- [ ] `ProofGapIndex39.md` 覆盖 81 个文件/383 行
- [ ] 你引用的每个数字都能在对应 `.md`/`.lean` 中找到
