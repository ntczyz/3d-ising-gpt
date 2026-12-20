# NERV-WMY 的三维 Ising 模型 Lean 复核

**简体中文** · [English](README.en.md) · [零场逐式核对](ZeroField.md) · [复验步骤](Reproduce.md) · [上游四库证据包](packages/upstream.zip) · [返回研究首页](../README.md)

**复核日期为 2026 年 12 月 20 日。** [NERV-WMY 的零场压强库](https://github.com/NERV-WMY/ising-cubic-pressure-lean/tree/d38861e450ff514ee01b2e63c94f488a833cd47e)从有限立方格的自旋配分函数出发，证明了热力学极限的双角积分级数、绝对收敛和显式截断误差。这个结果覆盖所有铁磁耦合 $K\ge0$，包含临界点。下表四个固定版本的选定目标在 Lean 4.33.1 中均通过空内核重放。

## 原作者证明了什么

每一行都链接到原作者的代码。点击目标数可看完整名称，点击最后一列可读独立复核日志。

| 上游代码与固定提交 | 核对的主要结论 | 数学模块 | 目标 | 重放的可达声明 |
|---|---|---:|---:|---:|
| [零场压强 · d38861e](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic.lean#L13-L30) | 双角积分级数、截断和周期体积误差、[自由边界极限](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Free.lean) | 23 | [64](evidence/zero.txt) | [50,052](evidence/zero.log) |
| [实外场 · 93efa9a](https://github.com/NERV-WMY/ising-cubic-field-lean/blob/93efa9a5d6129f183543f23168044723d714f018/Cubic.lean#L63-L88) | 任意均匀实场的配分函数与压强级数 | 22 | [61](evidence/field.txt) | [50,109](evidence/field.log) |
| [有限体 · a16b5de](https://github.com/NERV-WMY/ising-cubic-partition-lean/blob/a16b5decfc4c2ad7edb6daad00eb0220e451475a/Cubic.lean#L11-L32) | 零场周期立方格的单角积分与精确离散求和 | 6 | [13](evidence/partition.txt) | [37,746](evidence/partition.log) |
| [临界行为 · 74685f8](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Exponent.lean#L15-L33) 和 [beta-v1](https://github.com/NERV-WMY/ising-cubic-critical-lean/releases/tag/beta-v1) | 临界阈值、指数判据、有序侧自发磁化指数 $\beta$ 的存在性 | 170 | [410](evidence/critical.txt) | [263,024](evidence/critical.log) |

目标包括定义与定理。可达声明含 Lean、Mathlib 和项目的传递依赖，各行有重叠。临界组有 346 项阈值目标与 64 项指数目标。审核保留了原定理的全部假设。四库的 [Git 提交](audit/ReleaseReview.json) 和[核验清单](checks.json)可供逐项核对。

## 零场主公式

简单立方格上 $\sigma_i=\pm1$，周期盒边长 $N\ge3$。每条无向最近邻键计一次，配分权重为 $\exp(K\sum_{\langle i,j\rangle}\sigma_i\sigma_j+h\sum_i\sigma_i)$。$p_N=N^{-3}\log Z_N$ 是无量纲压强，每点自由能为 $-k_BT p_N$。

设 $B_n(K)$ 为上游 [`two_angle_limit`](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic.lean#L23-L29) 中的两角积分，辅助立方格边长为 $n+1$。在 $h=0$ 时，

$$
p(K,0)=\lim_{N\to\infty}p_N(K,0)
=3K+\sum_{n=2}^{\infty}\frac{3(1-B_n(K))}{2(n-1)(n+2)}.
$$

记 $S_M$ 为截到 $n=M$ 的有限和，$M\ge1$，$T_M=\tfrac12(1/M+1/(M+1)+1/(M+2))$。作者证明了

$$
|p-S_M|\le T_M,\qquad |p_N-p|\le2T_N .
$$

这是一个有余项控制的精确表示。读者可以逐步检查[积分如何回到真实格点、分母为何非零、端点如何收敛](ZeroField.md)。这个界假定积分精确计算。另一个有限体公式直接求和需 $2^{3N^3}$ 个角点。积分变量数固定并不保证实际计算代价低，级数收敛也不足以允许在临界点逐项求导。

## 两条不同的临界路径

* **上游结果。** 在零场由有序相改变温度。NERV-WMY 使用 [CLMX 的空间结果](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/f339630163792719524599b8a05268244be3bf3a)证明 $\lim_{t\downarrow0}\log m_+(K_c+t)/\log t=\beta$，并给出 [`1/4 < β ≤ 1/2`](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Exponent/Formula.lean#L12-L23)。[原库的结果清单](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/data/results.csv)将 $\delta$ 列为判据。作者的[零场文章](https://zhuanlan.zhihu.com/p/2116588747387056350)与[有场文章](https://zhuanlan.zhihu.com/p/2117602009205446045)涉及不同的量，详见[专栏公式核对](Columns.md)。
* **本仓库的第 229 轮补证。** 固定 $K=K_c$，取 $h\downarrow0$，磁化定义为压强的外场右导数 $M=\partial_h^+p$。在上述团队的格点证明基础上，[补证](Patch229.md)得到对数等温指数存在。令 $G(r)$ 表示零场临界自由边界极限中的轴向二点相关，$P=\lim_{r\to\infty}G(2r)/G(r)$。结论为

$$
\lim_{h\downarrow0}\frac{\log M(K_c,h)}{\log h}
=\frac{-\log P}{2\log 8+\log P}=\frac{1}{\delta},
\qquad 3\le\delta<5 .
$$

该关系有文献先例。参见 [Goel，定理 1.3](https://hexagonmath.org/pdf/2612.03270v2#page=1) 和 [Li、Mei、Xia，推论 1.2](https://arxiv.org/pdf/2612.27027#page=2)。补证未确定 $P$ 与 $\delta$ 的精确数值、振幅或比热指数。补证使用独立的 [`Rev229` 源码](lean/CriticalField229.lean)与[重放记录](evidence/isotherm.log)，单独计数。

## 如何复核

在仓库根目录用 Python 3.10 或更新版本运行

```shell
python -B nerv-ising-audit/verify.py
```

该命令离线核对文件、源代码与归档的对应、声明名单和重放记录。实际 Lean 重放需要另外准备工具链和原库依赖。见[复验说明](Reproduce.md)和[核验器源码](audit/SplitClosure.lean)。

临界库使用了上游发布的证明流。本次未从 CLMX 的原始工程重新导出它们。为适应可用内存，最后四个上游模块精简了 Mathlib 汇总导入，核验时由完整数学库重新取得可达依赖。第 229 轮的 43 个支持模块分别编译，最后五个[直接应用式](evidence/IsoApps.log)经空内核重放，没有在同一前端进程中加载两个完整大库。
