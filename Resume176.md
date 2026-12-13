# 第 176 轮　由单个等距子列恢复全部距离与最近邻能量

接续[第 174 轮](Resume174.md)、[第 175 轮](Resume175.md)。上轮独立归档 SHA-256 为 beaa7a77e5a63dafd5d052ce2cd11b7a242bc0758880942054658d408675a6b2。均匀、零场、简单立方三维 Ising 仍为原目标。K 是任意有限正实数。以下只用第 148 轮的正谱和逆矩上界，不用三次下界、体压强或临界指数。

## 重建公式

若 $c_n=\int\lambda^n\,d\nu$，$0<\lambda\le1$，取任意 $d\ge1$ 及 $0\le s\le d$。令 $C_r=c_{dr}$，$\Delta C_r=C_r-C_{r+1}$，$a_0=1$，$a_{j+1}=a_j(1-s/[d(j+1)])$。定义

$$
L_N(r,s)=\sum_{j=0}^{N-1}a_j\Delta^j C_{r+1}.
$$

则

$$
0\le c_{dr+s}-L_N(r,s)\le a_N\Delta^N C_r.
$$

这可视作对正半轴谱值取 d 次方根的显式运算。第 174 轮排除了用单一函数的有限阶有理微分式恢复 d 组的方案。这里使用全部阶数的有限差分，两结论相容。对每个固定 K，第 148 轮若给出极限谱列的偶逆矩最终有界，则对任意正整数 q 存在 $B_{d,q}(K)$，对所有 $r\ge0$、$k\ge1$ 及 $N\ge qk$ 同时成立

$$
0\le c_{dr+s}-L_N(r,s)\le B_{d,q}(K)\,k^{-q}.
$$

可以取有限截面谱列逆矩 $b_{dq}$ 的任意最终上界。有极限积分时也可直接取极限逆矩。上界常数依赖温度、步长和幂次；不推断任意温度一致的指数收敛。界控制的是精确输入下的截断误差，不控制有舍入误差的高阶差分。

* $d=2,s=1$ 时 $a_j=\binom{2j}{j}/4^j$，前两项是 $c_{2r+2}+(c_{2r+2}-c_{2r+4})/2$。公式在实际层序中用偶距离恢复奇距离，未使用温度替换。
* 取 $s=r=0$ 时所有权重为 1。令 $u=\langle\varepsilon_0\rangle$，由 $\varepsilon_0^2=1$ 有 $c_0=1-u^2$，故

$$
u^2=1-\lim_{N\to\infty}\sum_{j=0}^{N-1}\Delta^j C_1 .
$$

输入仅为 $c_d,c_{2d},\ldots,c_{Nd}$。铁磁模型取非负平方根。若已知的是未中心化的二键期望 $u^2+c_n$，不能直接把它们当作 $c_n$ 来用。公式没有消去对高距离相关数据的依赖。

## 证明与 Lean 范围

单个谱点 x 的下多项式为 $l_N=x^d\sum_{j<N}a_j(1-x^d)^j$，上多项式为 $h_N=l_N+a_N(1-x^d)^N$。N 正时有
$x h_N'=s l_N$，$x l_N'-s l_N=(dN-s)x^d a_{N-1}(1-x^d)^{N-1}$。所以 $l_N/x^s$ 不减，$h_N/x^s$ 不增，它们在 1 处相等。乘以 $x^{dr}$ 后作正谱求和即得夹界。误差幂次来自 $k x^d (1-x^d)^k\le1$ 取 q 次幂。原点无谱原子由逆矩有限保证。

* [Recover176Bounds](Recover176Bounds.lean) 与 [Recover176Interval](Recover176Interval.lean) 证明权重、求导与单谱点上下界。
* [Recover176Difference](Recover176Difference.lean) 证明有限谱的差分和求和公式。
* [Recover176Tail](Recover176Tail.lean) 将上下界与任意幂次传给普通矩极限。
* [Recover176Exact](Recover176Exact.lean) 的 certificate、recover、all_rates、local_energy、positive_distances，分别证明误差、收敛、全部幂次、恢复局部能量平方及有限截断不依赖零距离输入。正谱、普通矩收敛、相应的逆矩上界或 $c_0=1-u^2$ 直接列为前提。没有声称从三维格点定义到全部前提已端到端形式化。

Lean 4.8.0，5 个目标、含依赖 6 份源码、28 条公理报告，0 警告，无原生判定。首次运行缺少 Mathlib 的 Deriv.Pow 和 Deriv.Inv 两个编译缓存，已用同一版源码补编。复验 python Replay176.py 和 python Audit176.py。日志 SHA-256 为 c2510e2f9f9a7cc81823c137a948f479296fce22c9a60b6a87bbe0ae8c55150e。
