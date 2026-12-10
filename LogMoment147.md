# 固定两根格边的能量协方差：对数矩的临界次数

在无限三维简单立方铁磁 Ising 模型中取零场、任意固定 $0<K<K_c$。令 $\epsilon_x=\sigma_x\sigma_{x+e_1}$，$c_n=\operatorname{Cov}_K(\epsilon_0,\epsilon_{ne_3})$，$b_n=e^{2\xi_K(e_3)n}c_n$。Ott 与 Velenik 的定理 1.2 对所有充分大的 $n$ 给出

$$0<\frac l{(n\log n)^2}\le b_n\le\frac h{(n\log n)^2}.$$ 

常数 $l,h$ 可以不同并依赖 $K$。这一已发表的物理输入不需要精确渐近常数。可把格边换成两个固定非空偶数自旋集。定理适用的温度使实际能量协方差具有指数衰减，这里检验的是消去该指数之后真实模型的距离系数。[Ott–Velenik 原文，第 3 页](https://www.unige.ch/~velenik/papers/OV18.pdf#page=3)

LogMoment147.lean 从上式出发给出三个无穷级数的严格结论。写 $H_n=\sum_{j=1}^n1/j$，则

$$\sum_n n b_n<\infty,\qquad \sum_n n b_n\log n=+\infty,\qquad \sum_n n b_n H_n=+\infty.$$

形式证明的 `moments` 给出首项 `Summable`，后两项 `¬Summable`。由最终每项为正可知其部分和向正无穷发散。具体地，对模型序列 $1/[n(\log n)^p]$ 只将下标 0、1 按 2 的数值计，以便全程单调。Mathlib 的柯西凝聚判别法将第 $k$ 个二进块对应到 $(k\log 2)^{-p}$。故对于任意自然数 $p$ 原级数当且仅当 $p>1$ 收敛。将 $n b_n$ 夹在常数倍的 $p=2$ 基准内，将其对数加权后夹在 $p=1$ 基准内。用 $\log(1+1/j)\le 1/j$ 累加得 $H_n\ge\log(n+1)$。整个比较允许任意有限个首项，也未对 $b_n$ 作单调假设。

## 直接验证 Dirichlet 边界差商发散

`dirichlet_slope` 对任何 $d_n,w_n\ge0$ 作了更一般的验证。若 $\sum d_n$ 收敛，$\sum d_n w_n$ 发散，则对每个实数 $L$，存在 $s_0>0$，使一切 $0<s\le s_0$ 满足

$$ \frac{\sum_n d_n-\sum_n d_n e^{-s w_n}}{s}>L.$$

取某个 $N$ 使 $\sum_{n<N}d_nw_n>2L$，再取 $s_0=(1+\sum_{n<N}w_n)^{-1}$。前 $N$ 项有 $0\le sw_n\le1$，故 $1-e^{-s w_n}\ge s w_n/2$。后续项为非负，直接取真正的无穷和即得。应用中令 $d_n=n b_n,w_n=\log n$，略去至多有限项。这些项若加回只贡献有限的边界斜率。真实 Dirichlet 级数 $H(-1+s)=\sum b_n n^{1-s}$ 在边界具有有限值，但其向右差商为负并趋向负无穷。在 Dirichlet147 的亚纯延拓论证中，这排除了一个既非极点又全纯的边界点。

LogMoment147.log 记录了真正的 Lean 4.8 编译，四个主定理均仅使用 mathlib 的标准公理，未添加物理公理或跳过证明。外部定理到物理量的识别及复亚纯延拓在另文讨论。这不改变热力学压力关于温度的问题。
