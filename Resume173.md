# 第 173 轮　正主特征向量的偶模式系数下界

[第 172 轮](Resume172.md)说明哪些偶模式不能直接删除。本轮进一步问，这些模式的系数至少有多大？

设截面是有限连通图 $G=(V,E)$，位串 $x$ 表示自旋 $\sigma_i(x)=(-1)^{x_i}$。令 $\chi_k(x)=\prod_{i\in k}\sigma_i(x)$，并使用对称传递矩阵

$$
d(x)=\prod_{ij\in E}(1+t\sigma_i(x)\sigma_j(x)),\qquad
S(x,y)=d(x)\exp\left(K\sum_i\sigma_i(x)\sigma_i(y)\right)d(y).
$$

均匀铁磁模型取 $K>0$ 和 $t=\tanh(K/2)$，这里除去了与构型无关的因子 $\cosh(K/2)^{2|E|}$。Lean 允许 $0<t<1$ 和 $K>0$ 独立变化。

## 定量结论

给定严格正的特征向量 $Sf=Lf$，令 $H$ 为非空且对异或封闭的一组位串。若边集 $s$ 的奇度顶点恰为 $k$，则

$$
\frac{\sum_{x\in H}\chi_k(x)f(x)}{\sum_{x\in H}f(x)}\ \ge\ t^{|s|}.
$$

例如，若 $k$ 只有两个顶点，取连接它们的最短路径，距离为 $r$ 就得到 $t^r$。一般情形可在所有满足边界条件的边集中取边数最少的一个。$H$ 取全空间就得到普通 Walsh 系数与常数系数之比。这里按 $f$ 加权，层内平衡相关通常按 $f^2$ 加权。

[Ratio173.lower_bound](Ratio173Main.lean) 证明乘回正分母的版本。边界条件在 Lean 中写成对每一构型都成立的边积等式。正特征向量的存在性引用有限维 Perron–Frobenius 定理。

## 证明与复验

1. [Ratio173.lean](Ratio173.lean) 用 $s$ 对高温展开的每个子图作异或平移。每条重叠边少两次幂，由非负性得到水平因子的系数比较，再传给完整 Fourier 矩阵的两行。
2. [Ratio173Vector.lean](Ratio173Vector.lean) 将行比较传给非负谱向量。对子群 $H$ 的投影写成在湮灭子上求和，平移后得到同一指标集合。
3. [Ratio173Main.lean](Ratio173Main.lean) 从瑞利商取等条件推出 $f$ 的自旋反转对称性。借助第 172 轮的正性论证，证明 Walsh 坐标非负，消去这条辅助假设。

Lean 4.8.0 验证了 3 个目标文件，含依赖共 25 份源码、68 条公理报告、0 警告。运行 `python verify_rounds.py 173` 核对记录，或用 `lake env python verify_rounds.py --replay 173` 重新编译。

这个估计还没有给出有限参数闭合。下一步优先将边不交的多条路径合并成一个双曲正切下界，或借正性检验主向量试探族。目标仍为零场均匀最近邻简单立方三维 Ising 模型的解析解。

---

[上一轮](Resume172.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked173.json) · [验证日志](Verified173.log)
