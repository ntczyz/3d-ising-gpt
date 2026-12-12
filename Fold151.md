# 第 151 轮　从一个首次返回根恢复全部主态观测量

横截面有 $N$ 个点，取 $0<K<\infty$，$q=e^K$，$t=\tanh K$。沿用 [第 150 轮的首次返回截断](Fold150Return.md) 及其归一化。$T=HVH$，$H_i=\exp[(K/2)\sum_{uv\in E}i_ui_v]$，$V_{ij}=\prod_a(1+t i_a j_a)/2$。配置记为 $i,j\in\{\pm1\}^N$。设 $\alpha$ 和 $\Omega$ 是 Perron 根和正单位主向量。整层自旋反号记为 $i\mapsto-i$。

**结论。** 只要求解一次原始零场模型的正标量根 $F_R(z_*)=1$，$R\ge2$。从该根处的配置访问次数构造正单位向量 $x$，有
$$
 \frac1{z_*}\le\lambda:=x^\mathsf T T x\le\alpha,\qquad
 1-\langle x,\Omega\rangle^2\le
 \cosh(NK)\left(1-\frac1{\alpha z_*}\right).
$$
若 $1\le \alpha z_*\le L_R$，全部有界自伴观测量 $O$，$\|O\|\le1$，同时满足
$$
 \boxed{\left|x^\mathsf T O x-\Omega^\mathsf T O\Omega\right|
       \le 2\sqrt{\cosh(NK)(1-L_R^{-1})}.}
$$
最简取 $L_R=(1-\delta^{R-1})^{-1}$，$\delta=1-(1+q^{2(D+2)})^{-1}$，$D$ 为横向最大度。此时误差至多 $2\sqrt{\cosh(NK)}\,\delta^{(R-1)/2}$，给出固定横截面的显式指数率。下面还给出用已算出的向量收紧误差的办法。$N$ 趋于无穷时这个界没有一致常数。

## 1　只用一个根的配置占据数

一层截断对保留集合 $P$ 操作，把返回长度一至 $R$ 的路径加起来，中间点均落在余集。逐次展开后，最后的标量是有限正和
$$
 F_R(z)=\sum_\gamma z^{\ell_\gamma}\prod_{r=0}^{\ell_\gamma-1}T_{i_r i_{r+1}},
 \quad i_0=i_{\ell_\gamma}=o,
$$
$o$ 为最终锚点。每次先按上一层保留集合的命中时刻唯一分段，展开不重复。每个词在中间不访问锚点。令各项在 $z=z_*$ 时为 $w_\gamma$，总和一。记 $n_{\gamma i}=\#\{0\le r<\ell_\gamma:i_r=i\}$，并定义
$$
 m=\sum_\gamma w_\gamma\ell_\gamma,\qquad
 \nu_i=\frac1m\sum_\gamma w_\gamma n_{\gamma i},\qquad
 \mu_i=\frac{\nu_i+\nu_{-i}}2,\qquad x_i=\sqrt{\mu_i}.
$$
这里按长度加权，分母要用平均词长。不能令每个词先除自己的长度再平均。锚点的自环及每个 $i\ne o$ 的长度二返回 $o\to i\to o$ 均保留，后者在第一次排除 $i$ 时合成，之后作为单步保留。故 $\nu_i>0$，$x$ 是偶的正单位向量。

计算不必列出词。若 $\mathcal F(B)$ 表示由初始矩阵 $B$ 逐步截断得到的标量，对 $B=z_*T$ 有
$$
 m\nu_i=\sum_j B_{ij}\frac{\partial\mathcal F}{\partial B_{ij}}(B).
$$
每项的乘积法则恰好数出从 $i$ 出发的步数。用反向矩阵乘法就能一次取得所有配置的访问次数，见 [Fold151.py](Fold151.py)。若给某个配置函数 $a(i)$ 加层内场 $u$，矩阵改成 $T_{ij}e^{u(a(i)+a(j))/2}$，则 $F_u/(z_* F_z)=\sum_i\nu_i a(i)$，右边即同一份数据。当 $a$ 是偶函数时它等于 $x$ 给出的观测。反号平均保证全部奇观测严格为零。

## 2　闭路权给出一个可检验的变分不等式

任取正向量 $y$，令 $P_{ij}=T_{ij}y_j/(Ty)_i$。它是行随机矩阵。对这个矩阵使用同样的返回截断，总和至多一。可由首次返回事件互斥直接得到，也可逐步用第 150 轮的非负核上界。闭路中相邻的 $y_j$ 乘积相消，因此对 $a_i=z_*(Ty)_i/y_i$，
$$
 \sum_\gamma w_\gamma\prod_i a_i^{-n_{\gamma i}}\le1.
$$
对每个词使用两次 $\log u\le u-1$，
$$
 \sum_i n_{\gamma i}(1-a_i)
 \le \log\prod_i a_i^{-n_{\gamma i}}
 \le \prod_i a_i^{-n_{\gamma i}}-1.
$$
以 $w$ 加权即得
$$
 \sum_i\nu_i\frac{(Ty)_i}{y_i}\ge \frac1{z_*}.
$$
取 $y=x$。由于 $T$ 与反号操作可交换，$(Tx)_i/x_i$ 也是偶函数。将 $\nu$ 换成 $\mu=x^2$ 后，左侧恰为 $\lambda=x^\mathsf T T x$。这一步只用标量根及其闭路权，无需估计温度导数或磁场导数。

## 3　保真度和非对角观测

令
$$
 A_{ij}=\frac{T_{ij}+T_{i,-j}}2
 =\frac{H_i H_j}{(2\cosh K)^N}\cosh\!\left(K\sum_a i_a j_a\right),\qquad
 g=\frac1{\cosh(NK)}.
$$
单点纵向核的本征值为 $1,t$。因此 $T$ 半正定，且和反号算子可交换。$A$ 就是其偶投影，仍半正定。正主态由唯一性为偶，故 $A\Omega=\alpha\Omega$，$Ax=Tx$。对任意 $i,j$，
$$
 A_{ii}\ge\alpha\Omega_i^2,\qquad
 A_{ij}\ge g\sqrt{A_{ii}A_{jj}}\ge g\alpha\Omega_i\Omega_j.
$$
第一式可由 $A$ 的 Gram 分解和 Cauchy 不等式证明。第二式来自 $\cosh u\ge1$。若 $N$ 是奇数，还可把 $g$ 换成 $\cosh(K)/\cosh(NK)$，因为奇数个符号之和不可能为零。下文数值统一使用前者。

$B=A-g\alpha\Omega\Omega^\mathsf T$ 逐项非负，对称，且 $B\Omega=(1-g)\alpha\Omega$。对每一对配置使用
$$
 2x_ix_j\le x_i^2\Omega_j/\Omega_i + x_j^2\Omega_i/\Omega_j
$$
便有 $x^\mathsf T B x\le(1-g)\alpha$。故
$$
 g\alpha(1-\langle x,\Omega\rangle^2)\le\alpha-\lambda\le\alpha-1/z_*.
$$
对自伴 $O$，差值为 $(x-\Omega)^\mathsf T O(x+\Omega)$，绝对值至多 $\|x-\Omega\|\|x+\Omega\|=2\sqrt{1-\langle x,\Omega\rangle^2}$。

特别地令 $G$ 为翻转掩码，$S$ 为 Walsh 掩码，$C(S,G)=\sum_i\chi_S(i)\Omega_i\Omega_{i^G}$。若 $|S\cap G|$ 为偶数，算子是自伴符号置换，范数一。为奇数时两项反号相消，$x$ 和 $\Omega$ 上都精确为零。这样一次计算即可同时逼近所有 $C$，包括任意体数的对角自旋观测和翻转重叠。

## 4　事后误差与新的主根夹界

令
$$
 U=\min\left\{L_R/z_*,\max_i (Tx)_i/x_i\right\},\quad
 r=Tx-\lambda x,\quad d=\lambda-(1-g)U.
$$
有 $\lambda\le\alpha\le U$。在偶扇区内，除主根外的每个本征值不超过 $(1-g)\alpha\le(1-g)U$，因为上节 $B$ 在正交补上等于 $A$。若 $d>0$，
$$
 \boxed{\quad |x^\mathsf T O x-\Omega^\mathsf T O\Omega|\le 2\|r\|/d,\qquad
 \lambda\le\alpha\le\lambda+\|r\|^2/d.\quad}
$$
取 $x$ 在 $A$ 各本征向量上的平方投影为 $p_i$，本征值为 $a_i$，记 $u=(1-g)U$。则 $\|r\|^2=\sum_i p_i(a_i-\lambda)^2$。非主项离 $\lambda$ 至少 $d$，所以 $\|r\|^2\ge d^2(1-\langle x,\Omega\rangle^2)$。另一方面逐项 $(a_i-\alpha)(a_i-u)\ge0$，加权展开得到 $\|r\|^2\ge(\alpha-\lambda)(\lambda-u)$，即 Temple 型上界。若 $d\le0$，保留前一节的界。

## 5　数值核对与 Lean 范围

[原始数据](Fold151.json) 共 45 组双精度计算。对单横键 $q=5/4$，另在 $R=2,3$ 直接枚举 12、399 个不同的闭路词，逐态核对访问次数与反向求导结果。对从两点至九点的截面，在同一个零场主根上计算全部 $4^N$ 个 $C(S,G)$ 与真主向量的差。

下表取 $K=0.221654626$ 作为临界附近试值，$3\times3$ 自由截面，按坐标和递增，全正锚点。误差与界的数值是浮点核对，并未做有向取整认证。最右列取理论界、事后界及平凡上界 $2$ 三者的最小值。

| $R$ | $\alpha z_*-1$ | $1-\lambda/\alpha$ | 全部 262144 个 $C$ 的最大绝对误差 | 误差界代入值 |
|---:|---:|---:|---:|---:|
| 2 | 0.70515 | 0.04588 | 0.2288 | 2 |
| 4 | 0.09417 | 0.0006436 | 0.03151 | 0.1992 |
| 8 | 0.008505 | $8.132\cdot10^{-6}$ | 0.004125 | 0.02069 |
| 16 | 0.0001792 | $5.579\cdot10^{-8}$ | 0.0003135 | 0.001690 |
| 32 | $1.083\cdot10^{-7}$ | $1.088\cdot10^{-13}$ | $4.354\cdot10^{-7}$ | $2.361\cdot10^{-6}$ |

第一条角点横边的精确对角化参考值为 $0.263604057709$，$R=32$ 的恢复值为 $0.263603632332$。按行优先编号的前四个点的四点自旋积，参考值 $0.075219364045$，恢复值 $0.075219223899$。这一做法恢复了所有阶的同层信息，仍需处理指数个横截面配置。它没有给出无限横截面的闭式解。

[Fold151.lean](Fold151.lean) 和 [编译记录](Fold151.log) 完成了有限路径加权不等式、由占据数到 Rayleigh 下界、Gram 对角估计、逐项正下界、保真度、符号置换观测、谱权形式的残差及 Temple 界。形式化中路径总质量和随机核截断不等式作为假设。实际截断到路径计数的对应、反号对称与偶投影、物理 Gram 分解及谱权对应仍为文中证明。
