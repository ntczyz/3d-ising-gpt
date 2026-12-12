# 第 159 轮　角边界的逐对交换与前缀符号

沿用 [第 158 轮](Flip158.md) 的双链角矩阵，$t=\tanh K$，中心行是任意给定的两个自旋 $c$。在 [Bridge158](Bridge158.lean) 的 Bell 基中记第 $i$ 行的两个符号为 $s_i,r_i$，相位 $p_i=-s_i r_i$，中心符号 $z=A(c)\prod_i p_i$。此处 $A(c)=\sigma_1(c)\sigma_2(c)$。按从中心到外缘的顺序列出

$$
z,\ r_1,\ s_1,\ r_2,\ s_2,\ldots,\ r_n,\ s_n.
$$

## 一次只交换两个符号

把边界中与中心相接的两条物理键合成第一个因子，作用在 $(z,r_1)$。把相邻行 $i,i+1$ 之间的两条物理键合成下一个因子，作用在 $(s_i,r_{i+1})$。所有这些符号对互不相交。最外端 $s_n$ 留下。

对当前一对 $(u,v)$，在原状态上的系数和交换两符号的系数分别为

$$
a(t;u,v)=\frac{1-t^2uv}{4},\qquad
b(t;u,v)=\frac{t(1-uv)}4.
$$

仅与中心直接相连的那一对，其交换系数另乘 $\sigma_1(c)$。同号时交换系数为零，异号时交换等于将这两个符号都反号。首对的 $z$ 由其余标签决定，翻转 $r_1$ 也会翻转 $z$。在异号子的两维子空间，非中心局部矩阵为
$$
\begin{pmatrix}(1+t^2)/4&t/2\\t/2&(1+t^2)/4\end{pmatrix}
$$
且行列式是 $((1-t^2)/4)^2$。局部满足这一自由费米子恒等式，并不意味着完整角矩阵的谱是独立乘积。

[Flip159](Flip159.lean) 给出局部系数、原始 Ising 权重展开及行列式。[Flip159Head](Flip159Head.lean) 处理中心和紧邻中心的首条内部双键。[Flip159Move](Flip159Move.lean) 用从外侧到内侧的相位积不变性将公式推广至任意位置。[Flip159Gate](Flip159Gate.lean) 把逐点恒等式变为矩阵等式。[Flip159Wire](Flip159Wire.lean) 证明逐对矩阵可交换，并按固定顺序把它们相乘得到每条边界上的 links 矩阵 $L_c$。Bell 基的逆归一化统一采用 [Corner158Block](Corner158Block.lean) 的 rep，因子 $2^{-n}$ 只作用一次。

## 只需一个符号的横键递推

令 $d_i$ 表示第 $i$ 对的符号积，即 $d_1=z r_1$，$d_i=s_{i-1}r_i$ 对 $i\ge2$。从 $\alpha_0=A(c)$ 出发，

$$
\alpha_i=-d_i\alpha_{i-1},\qquad
W_{\rm transverse}=\prod_{i=1}^n(1+t\alpha_i).
$$

[Flip159Bit](Flip159Bit.lean) 定义上述从左端开始的递推。[Flip159Carry](Flip159Carry.lean) 证明 $\alpha_i=s_i\prod_{j>i}p_j$，与 [Corner159Charge](Corner159Charge.lean) 从另一端计算的横键乘积相同。[Flip159Keep](Flip159Keep.lean) 则证明当任一单键、全部 links 或整条 wire 的矩阵元非零时，输入输出两侧整组 $\alpha_i$ 相等，也保留每个 $d_i$。因此在每个给定的 $d$ 块中，横键权重是确定的正标量。整体矩阵等式为

$$
\operatorname{rep}(\operatorname{diag}(\operatorname{wire}(c)))=
\operatorname{diag}\left(\prod_i(1+t\alpha_i)\right)L_c.
$$

## 非负性与中心全反号

[Flip159Positive](Flip159Positive.lean) 的 links_nonneg 证明 $0<t<1$ 且中心第一个自旋为正时，$L_c$ 的所有矩阵元都非负。links_bar 证明对一切实数 $t$，若把中心两个自旋同时反号为 $\bar c$，则
$$
L_{\bar c}(u,v)=p(u)p(v)L_c(u,v),\qquad p(u)=\prod_i p_i(u).
$$
该式也解释了中心首个自旋为负时必须保留的符号。

这些结论在任意边长上由 Lean 4.8 核验，适用范围是双链角矩阵中的边界权重。由内层角矩阵向外递推时仍有其他矩阵相乘，尚未证明整体只需这一个前缀符号。[校验表](Flip159Checks.json) 覆盖本组源码与验证日志。

