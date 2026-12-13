# 第 175 轮　缩半时奇偶两组距离如何分开

接续[第 174 轮](Resume174.md)。上轮独立归档 SHA-256 为 a0c1670219165eea59f03e8e387ef9b31e2abe682b4d000252a4e998d66c2e02。这里使用第 169 轮的真实周期格和规范轨道。所有恒等式允许任意逐键实耦合，包括均匀 K。

取 $2m\times2n\times2p$ 周期盒，三条边长均为正偶数。沿 $x$ 轴的横键 $\varepsilon_j$ 在 $(0,0,j)$ 起步。按 $s_v=q_v\alpha_{A(v)}\beta_{B(v)}$ 分解，定义代表上的横键符号 $d_j=q_{0,0,j}q_{1,0,j}$。令 $b_r=\beta_{0,0,r}\beta_{1,0,r}$ 为 B 粗格上的键。对 $r$ 按 p 取模，

$$
\varepsilon_{2r-1}=d_{2r-1} b_r,\qquad
\varepsilon_{2r}=d_{2r} b_r.
$$

故 $P_r=\varepsilon_{2r-1}\varepsilon_{2r}=d_{2r-1}d_{2r}$ 是不依赖轨道代表选择的四自旋量。它取同向或反向两根横键的乘积，不是四条边自旋积的闭环。对固定 q，令 $\langle\cdot\rangle_{B,q}$ 为 B 格耦合 $J^B(q)$ 的期望。精确概率和中心化量为

$$
\pi_q=\frac{Z_A(q) Z_B(q)}{2 Z},\qquad
T_r(q)=d_0\langle b_0b_r\rangle_{B,q}
-\langle\varepsilon_0\rangle\langle b_r\rangle_{B,q}.
$$

设 $c_j=\operatorname{Cov}(\varepsilon_0,\varepsilon_j)$。对 $a=\pm1$，

$$
\boxed{c_{2r-1}+a c_{2r}=2\sum_{q:P_r=a}\pi_q d_{2r-1}T_r(q).}
$$

因此奇偶差只从异号扇区获得。同号扇区对和的贡献可以用相同的粗格期望求。这里仅将参考横键中心化一次，保留了条件均值随 q 变化产生的协方差。若替换成各粗格内协方差的平均，会漏掉这项。

对这根柱子上的 p 个相邻层对，所有 $2^p$ 个符号向量都实现，每个向量恰有 $2^{6mnp+1-p}$ 个代表。证明在细格对每个指定偶层翻转 x 坐标为偶数的格点，按任意两向量的异或选择翻转层，然后使用等大小轨道计数。计数等多不保证物理权重相等，不能仅凭它断言所有求和方法都具有指数复杂度。

* [Marked175Edge](Marked175Edge.lean) 核验周期 2r 与 2r−1 坐标、同一粗键、四自旋量不变。
* [Marked175Law](Marked175Law.lean) 核验正性、归一化、原周期盒期望及任意只依赖 B 自旋的条件求和。
* [Marked175Contrast](Marked175Contrast.lean) 的 contrast 已用 Lean 证明上式，包含参考键等于目标键的情形。
* [Marked175Count](Marked175Count.lean) 的 all_profiles 给出任意长度的精确计数。源码中 m、n、p 按前驱编码。

以上为有限周期盒恒等式。与第 174 轮的自由盒结果联用时须另证相同物理极限，不能直接把有限盒的扇区计数视作无限体积定理。若采用相同极限，奇偶和与差只是第 174 轮奇偶母函数经去首项、移位、可逆线性变换所得，故也保留微分代数独立性。

Lean 4.8.0，4 个目标、含依赖 24 份源码、71 条公理报告，0 警告，无原生判定。复验 python Replay175.py 和 python Audit175.py。日志 SHA-256 为 41efe966ca7d1324d93d17c642fc0fba2cb90d924e78c83f0bdfd5cc688ea3cb。
