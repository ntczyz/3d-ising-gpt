# 第 188 轮　复核、存档与继续研究

2026 年 12 月 13 日。先读[本轮结论](Resume188.md)与[上轮问题](Resume187.md)。目标始终是求解零外场、均匀最近邻耦合的简单立方三维 Ising 模型。全程保留 $K$，高温变量为 $t=\tanh K$。

## 对照表

| 要核对的主张 | 数学说明 | 直接检查 |
|---|---|---|
| 普通自旋二点函数的两步数据给 776 | [格点与投影](Band188.md) | [Walk](Walk188.lean)、[Star](Star188.lean)、[Sharp](Sharp188.lean) |
| $[t^6]c_1=32$ 可单独读出整条十阶修正 | [七图与极值](Short188.md) | [Box](Box188.lean)、[One](One188.lean)、[Closure](Closure188.lean) |
| 对任意距离的差分消项和边界 | [距离公式](Distance188.md) | [Transfer](Transfer188.lean)、[Shift](Shift188.lean)、[Formal](Formal188.lean)、[Long](Long188.lean) |
| 无限格八阶九个正距离及零距离核对 | [截面提取](Geom188.md)、[圈枚举](Loop188.md) | [矩形数据](Tube188.json)、[圈表](Loop188.json)、[证书](Certificate188.lean) |
| 外圈全阶递推、十二阶内外圈拆分 | [格点最短路](Shell188.md)、[跨阶消项](Cross188.md) | [Cross](Cross188.lean)、[Next](Next188.lean)、[ZeroGF](ZeroGF188.lean) |
| 首项与外圈在每个距离的二次代数方程及非有理性 | [两变量求和](State188.md) | [Joint](Joint188.lean)、[Scale](Scale188.lean)、[March](March188.lean)、[Degree](Degree188.lean) |

## 快速核验

在本目录运行以下命令。前四条只需 Python 标准库，保留断言。检验时使用了 Python 3.11.7。

```powershell
python -B -X utf8 Pin188.py
python -B -X utf8 Audit188.py
python -B -X utf8 Evaluate188.py 100 --radius 5 --test
python -B -X utf8 State188.py 2 --x 3/16 --test
```

* [Pin188](Pin188.py) 交叉核对脚本、输入表、矩形根位置、各阶 Newton 坐标、差分边界、外圈计数、距离递推与链接。结果留在 [Pinned188.json](Pinned188.json)，用 `--save` 可在核对后更新记录。[Audit188](Audit188.py) 核对 Lean 记录中的源码散列、依赖对象散列、公理和出错标志。两者读取已保存的记录。
* [Evaluate188](Evaluate188.py) 给任意非负整数距离的 $A_0$ 至 $A_6$ 和指定阶外圈增量。不要将输出中单列的四点系数再叠加到整行。
* [State188](State188.py) 在指定有理 $x=\tanh^2K$ 处返回外圈全阶子和的精确有理数对。可对照直接二项式和。它不能求出完整 $c_n$。

## 从源文件重算

```powershell
python -B -X utf8 Recompute188.py
python -B -X utf8 Replay188.py
python -B -X utf8 Pin188.py
```

[Recompute188](Recompute188.py) 只复制计算脚本到新的空目录，重算 12 张整数表。计算结束再与本目录的固定数据比较。使用 NumPy 1.26.3、Numba 0.59.0，12 张表的 JSON 内容和字节均相同，详见[重算清单](Recomputed188.json)。不同系统更换换行符也会改变字节散列，恢复时应直接使用压缩包内的文件。计算步骤相互引用同一批低阶表，重复计算保证可复现。真正采用不同数学途径的例子有正距离矩与零距离圈枚举，以及二维协方差矩阵与三维柱外圈增量。

[Replay188](Replay188.py) 使用本机 Windows Lean 4.8.0 和同版 mathlib 缓存，按导入依赖编译本轮每份 Lean 源码。编译器位于 `%TEMP%/IsingLean480/lean-4.8.0-windows/bin/lean.exe`，mathlib 位于 `%TEMP%/ising-mathlib4-v4.8.0`。可通过 `ISING_LEAN_CACHE` 改根路径。路径逻辑在 [Verify136](Verify136.py) 和重放脚本中，本机还使用 `E:/Temp/ising147-analysis/lib` 的离线补充库。`ISING_REPLAY_DIR` 可指定空的产物目录。默认会重编本轮源码，`--continue` 只复用源文件、依赖与目标散列都匹配的结果。压缩包不附带编译器、mathlib 或可执行编译产物。

本轮最终从空产物目录重放 34 份源码，[日志](Verified188.log) 记录 223 条公理报告，零警告。[清单](Checked188.json) 含每个文件的源码、依赖对象与编译结果散列。所有报告只涉及标准的 `propext`、`Classical.choice`、`Quot.sound` 或不依赖任何公理。没有新增公理、未完成证明和依靠原生求值算子的证明。

## 证明范围与复算成本

从配分函数到传递表示、无穷格逐阶稳定、谱带投影与最短路径对应仍包含书面证明。Lean 直接检查小图、格点路数与局部投影算术，在显式条件下证明各阶递推和求和式。大截面表由外部整数程序产生，Lean 接收有限初值后检验证书。尚无从 Gibbs 测度到完整答案的端到端形式证明。

* 小图直接用密集向量重算会产生大型中间项。[Pack188](Pack188.lean) 使用整数位块，另用 [Tiny188](Tiny188.lean) 做小规模逐坐标交叉核验。位宽依据见[短输入说明](Short188.md)。
* 某些远距离差分的中间量超过 64 位。[Wide188](Wide188.py) 将整数拆成以 $2^{28}$ 为底的四段并检查进位。实际计算只传播差分所需的向量。
* Lean 中同一恒等式的写法会影响消耗。先把通用环恒等式单独证明，再代入嵌套级数，可避免在匹配时展开整个级数。局部定义、下标取后继及库引理名的错误属于编译问题，只有模型的实际反例或数学矛盾才计入否定结果。

## 备份和后续

单轮压缩包收录本轮全部源码、数据、笔记、验证记录及直接引用的上轮说明。完整快照由 [checkpoint.py](checkpoint.py) 另存，覆盖历史各轮，排除缓存、Git 元数据与旧压缩包。两种存档都用 `SHA256SUMS.json` 按文件校验。需追溯更早轮次时用完整快照。

接续研究应保留已经求完的外圈，优先处理[总报告末节](Resume188.md)列出的内圈贡献。判断是否取得进展的一个具体标准是能否在不输入 248、12968 的条件下同时恢复它们，并给出任意阶规则。本轮没有声称三维模型已有完整解析解，也没有声称它不存在。
