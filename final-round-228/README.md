# 最终轮 228　独立核验三维 Ising 模型的算术级数解

**简体中文** · [English](README.en.md)　|　**核验结论** · [推导与假设](Derivation.md) · [数值复核](Numerics.md) · [复验步骤](Reproduce.md)

核验对象为 Jinzheng Li、Yuqi Li、Yidi Qi 和 Hao-Yu Sun 的 [*An exact solution to the three-dimensional Ising model: the arithmetic construction*](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf)，稿件日期为 2026 年 12 月 18 日。下文使用 PDF 页序，印刷页码比它小 3。

**我们从周期立方格的自旋配分函数出发，在 Lean 4 中独立证明了手稿定理 5.3 和 6.1 的压强级数。** 结论适用于所有有限的铁磁耦合 $K\ge0$ 和任意实均匀外场 $h$，含零场及临界温度。PDF 第 4 页把精确解定义为收敛级数，每阶系数可由局部玻尔兹曼权重通过有限公式求得。按这个定义，主公式成立。证明还给出整数多项式结构和全域一致余项界，推导不依赖拟合数值或微分伽罗瓦论证。

本结果没有给出零场的 Onsager 型有限维闭式，也没有确定临界指数的精确数值。零场压强作为温度函数是否满足高阶线性微分方程，仍未由这项工作解决。这里不判断历史优先权。

[主证明](IsingPressure.lean) · [磁化与临界点](IsingCritical.lean) · [47 份原始模块](modules/) · [逐模块日志](modules/Verified228.log) · [复验程序](Run228.py) · [文件校验表](SHA256SUMS)

## 直接可以使用的公式

取周期立方格边长 $L\ge3$，每个格点的自旋为 $\sigma_i=\pm1$，每条最近邻边只计一次。$K=J/(k_BT)\ge0$，$h$ 是无量纲均匀外场。令

$$
 Z_L=\sum_\sigma \exp\!\left(K\sum_{\langle i,j\rangle}\sigma_i\sigma_j+h\sum_i\sigma_i\right),
 \quad \psi(K,h)=\lim_{L\to\infty}\frac{\log Z_L}{L^3},\qquad y=e^{-4K}.
$$

每自旋自由能为 $-k_BT\psi$。独立机证给出

$$
 \psi(K,h)=3K+\log(2\cosh h)-
 \sum_{n=1}^\infty \frac{P_n(y)}{n}
 \left(\frac{1-y}{4\cosh^2 h}\right)^n,\qquad
 P_n(y)=\sum_{k=0}^{2n}a_{n,k}y^k,\quad a_{n,k}\in\mathbb Z.
$$

这里 $P_n$ 就是手稿的 $\mathrm{Pal}_n$。例如 $P_1=1+y+y^2$，$P_2=3+6y+9y^2+8y^3+7y^4$。固定第 $n$ 阶时，边长 $L>2n$ 的任何一个周期立方格就够了。实际计算可以使用更小的长方体组合。

若 $\psi_N$ 只取前 $N$ 项，$N\ge1$，则

$$
0\le \psi_N-\psi\le \frac{\operatorname{sech}^{\,2N+2}h}{\sqrt N}.
$$

这条界覆盖 $h=0$ 和 $K=K_c$，直接保证全域一致收敛，无需假定临界点处有解析性。计算系数的成本仍会随阶数增加。比如只按这条通用零场界保证 $10^{-3}$ 的绝对精度，需要取 $N=10^6$ 才足够。实际误差可能小得多。

## 核验到哪一步

| 结论 | 证据和限制 |
|---|---|
| 定理 4.3、4.4、5.3、6.1的系数与压强结论 | [独立 Lean 主文件](IsingPressure.lean) 中的 `stableTable`、`palEq`、`palDegree` 和 `exactSolution`。主定理只要求实参数和 $K\ge0$。[运行日志](IsingPressure.log) |
| 正场磁化、零场右极限、式（8.4）及 $m_{\rm sp}^2\le4r\,m_r$ （$r\ge1$） | [第二份 Lean 文件](IsingCritical.lean) 的 `pressureDerivative`、`zeroFieldLimit`、`magnetBound` 和 `magneticSquare`，基于同一个无限体压强。 |
| 临界点式（8.3） | `criticalRecovery` 验证最小正根的存在、收敛与上界的单调收紧。保留 $K_c>0$、定量尖锐性和亚临界响应有界性为输入。[日志尾部](IsingCritical.log) 打印了这些条件。 |
| 式（8.8）至（8.9） | 在 $0<K_c<K$、$r\ge1$ 和 `sharp Kc` 条件下，Lean 已证明积分前的 `fieldFloor`。另核对了 Beta 积分、渐近估计和前三个有理数。未将整个积分极限形式化。 |
| Kummer 迹、圆分范数、斜平面方程、磁化渐近及附录 G | 做了纸面核查。对迹和范数另做了[精确算例与失效对照](Trace228.log)。没有复现第 3 至 8 节的每一条 Lean 原证。 |
| 附录 D | [独立重建比热](Heat228.log)得到 45/50 和最大相对偏差 0.6734529%。这里采用稿件给出的 $T_c$ 和 $\alpha$ 作为输入。没有独立生成全部 34 阶磁化率数据。 |

## 如何理解这些结果

每个有限截断对 $h$ 都是光滑偶函数，但无限和可以在有序相产生尖点。证明先在正场求导，再取 $h\downarrow0$，因此和自发磁化相容。另一个区别在临界温度的估计上。式（8.3）确实是收敛的上界构造，但表 2 的 **4.51151873** 来自 34 阶磁化率外推。两种估计不可互相替代。

这篇稿件也采用了垂直 $(1,1,1)$ 的斜平面划分（PDF 第 42 至 46 页）。它保留所有有限自旋集合对应的边界相互作用。该稿件在 $|t|\le1/32$ 内证明压缩性，再通过唯一性识别压强。因此它支持我们此前保留高阶反馈的思路，尚未得到维数固定的跨层递推。

**零场问题仍有空间。** 定理 6.8 固定超越数 $y$ 后讨论外场变量。零场沿 $\xi=(1-y)/4$ 同时改变两个变量。PDF 第 88 至 89 页明确给出这种限制为何可能消掉超越性的例子。它没有证明三维零场解析表示不存在。

## 原稿和独立证明的来源

截至 **2026 年 12 月 19 日 09:21 UTC**，[稿件指定的公开仓库](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/tree/7684b6cec54a9375f7e52d24d1ed847e0a1ce588)只查到 `main` 分支及[一笔提交](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/commit/7684b6cec54a9375f7e52d24d1ed847e0a1ce588)，文件树仅含 `Ising-Galois.pdf`，其 Git 文件对象与核验用 PDF 一致。当时公开的分支、引用、发布页和合并请求中均未找到 Lean 源码。[核查记录](Provenance228.json)只描述这一时间点，后续上传不在本次结论范围内。

PDF 第 9 页称第 3 至 8 节的全部定理已在一份 Lean 4 文件中验证，数值部分除外。我们未复跑作者的原始证明。本目录提供本项目独立编写的证明及其核验记录。封面的 `arXiv:submit/8459785` 是投稿标识，提交说明中预计上线的日期也不足以判定刊发或同行评审状态。

本轮保留了两种等价的源码组织方式。[公理检查](IsingCritical.log)共输出 160 条记录，涉及 159 个不同的声明，`Yang192.unit` 在两个位置被检查。复验时请同时阅读定理的假设，特别是临界点部分的 `sharp` 和 `regularBelow`。

[从格点推到级数](Derivation.md) · [核对前 12 阶和 50 个比热点](Numerics.md) · [本地运行 Lean](Reproduce.md)
