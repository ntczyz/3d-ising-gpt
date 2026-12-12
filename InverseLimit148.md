# 从有限传递谱到无限体积的逆矩

衔接 [ThermoTail148](ThermoTail148.md) 第 5 节和 [Growth148](Growth148.md)。将逐渐增大的自由横截面编号为 $n$。在每个截面，令 $\lambda_{ni}\in(0,1]$ 为归一化传递的特征值，$w_{ni}\ge0$ 为中心化横键向量在该方向的平方投影。记
$$
 E_n f=\sum_i w_{ni} f(\lambda_{ni}),\qquad
 b_{n,r}=E_n(\lambda^{-r}),\qquad E_n1\le1.
$$
每个 $n$ 只需有限项，允许总原子数随 $n$ 变化。

## 已验证的极限命题

假定所有非负整数 $k$ 的普通矩 $E_n(\lambda^k)$ 随 $n$ 收敛。再假定每个偶数阶 $2m$ 的逆矩从某个截面起有共同上界，截面起点和上界均可依赖 $m$。则每个固定 $r\ge0$ 都有有限极限 $b_r=\lim_n b_{n,r}$，且
$$
 0\le b_0\le1,\qquad b_r\le b_{r+1},\qquad
 b_{r+1}^2\le b_r b_{r+2}.
$$
对每阶最终成立的任意常数上下界都传给极限。若 $b_1>0$，则 $a_i=b_{i+1}/b_1$ 从 $1$ 开始，严格为正，单调不减，且对数凸。

## 截断多项式和一致误差

设 $P_D(x)=\sum_{k=0}^{D-1}(1-x)^k$。在 $0<x\le1$ 上令 $z=(1-x)^D$，由归纳有
$$
 Dx z+z\le1,\qquad 1-(1-z)^r\le rz,\qquad
 x P_D(x)=1-z.
$$
因此
$$
 0\le x^{-r}-P_D(x)^r,\qquad
 D\left(x^{-r}-P_D(x)^r\right)\le r x^{-r-1}.
$$
先在有限横截面乘权求和。去掉有限个初始截面后有界的偶数阶上界可补上初段，再通过单调性覆盖奇数阶。取 $B_{r+1}$ 为这样得到的上界，便有
$$
 0\le b_{n,r}-E_n(P_D^r)\le r B_{r+1}/D \qquad(D>0).
$$
右端与截面无关。固定 $D$，$P_D^r$ 是多项式，故中间近似随 $n$ 收敛。给定容许误差，先选大 $D$，再用近似序列的柯西性比较任意两个大截面，实数完备性给出极限。有限谱的对数凸性由对 $\sqrt{w_i\lambda_i^{-r}}$ 和 $\lambda_i^{-1}\sqrt{w_i\lambda_i^{-r}}$ 使用 Cauchy 不等式得到，取极限时只需要乘法和序关系的连续性。

## 与谱测度的衔接及形式化范围

若 $\nu$ 是 $[0,1]$ 上具有上述普通矩极限的谱测度，则对每个固定 $D$，$E_n(P_D^r)\to\int P_D^r\,d\nu$。令 $D$ 递增，$P_D(x)$ 在正半轴的谱区间上升到 $x^{-1}$，在 $0$ 处等于 $D$。一致误差给出 $\int P_D^r\,d\nu\to b_r$。取 $r=1$ 排除 $\nu$ 在零点有原子，再由单调收敛定理得到 $b_r=\int\lambda^{-r}\,d\nu$。

[InverseLimit148.lean](InverseLimit148.lean) 和 [编译记录](InverseLimit148.log) 验证了上面有限谱序列的极限命题、误差估计、最终上下界的传递和归一化。主要定理为 `even_bounds`、`uniform_error`、`inv_cauchy`、`inverse_limit`、`limit_properties`、`eventual_lower`、`eventual_upper` 与 `shifted_normalized`。实际 Ising 模型中普通矩的收敛、锥形区域对逆矩的估计，以及本节把数值极限认作谱测度积分的步骤仍是书面论证。
