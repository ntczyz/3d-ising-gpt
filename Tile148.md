# 有限二分截面上的逆传递和归一化迹

本文是 [ThermoTail148](ThermoTail148.md) 第 2 节和第 4 节的有限矩阵部分。令截面有 $N$ 个格点，$L=2^N$ 个自旋配置，$K>0$，$t=\tanh K$，$q=\exp K$。本文用 $M$ 表示该文的 $L_A$，避免同配置数混淆。对截面中的每根横边只计一次，
$$
 D_{\sigma\sigma}=\prod_{ij\in E}
 \begin{cases}q&\sigma_i=\sigma_j,\\q^{-1}&\sigma_i\ne\sigma_j,\end{cases}
 \quad V_{\sigma\tau}=\prod_i\frac{1+t\sigma_i\tau_i}{2},
 \quad M=VD.
$$
在单点 Walsh 基上 $V$ 的两个特征值是 $1,t$。竖向配分权中每个格点的 $2\cosh K$ 已除去。故若 $p_V$ 表示大截面 $\log\rho(M)/N$ 的极限，物理约定的每点 $\log Z$ 为 $p=\log(2\cosh K)+p_V$。

## 棋盘翻转和一步反演

用 $b$ 表示黑格子集，$\sigma^b$ 表示将它们翻转。令 $C(\sigma)=\prod_i \sigma_i$，$(Uf)(\sigma)=C(\sigma)f(\sigma^b)$。所有边两端颜色不同，故 $D(\sigma^b)=1/D(\sigma)$。$U$ 是带符号的置换，$U^{-1}=U^T$。即使黑点有奇数个，此式也成立，这时不能把 $U^{-1}$ 换成 $U$。

单点核 $v_t(s,r)=(1+tsr)/2$ 满足
$$
 \sum_{r=\pm1}v_{1/t}(s,r)v_t(r,z)=\mathbf1_{s=z},\qquad
 v_{1/t}(s,\epsilon r)\,\epsilon r=t^{-1}s\,v_t(\epsilon s,r),
$$
其中 $\epsilon=-1$ 在黑点，其他点取 $+1$。对各点作直积即得 $V^{-1}=V(1/t)$、$V^{-1}U=t^{-N}UV$。又 $D^{-1}U=UD$，所以
$$
 \boxed{U^{-1}M^{-1}U=t^{-N} M^T.}
$$
这里 $D$ 的顺序很重要。右边转置对应 $DV$。若将对角权各分一半写作 $T=D^{1/2}V D^{1/2}$，同一计算有 $U^{-1}T^{-1}U=t^{-N}T$，故条件数为 $t^{-N}\rho(T)^2$。

## 实际注入与平方和

若上一步内部算符为 $U_{\rm old}X_{\rm old}^TX_{\rm old}$，注入新层的 $U_{\rm new}$ 后，令 $X=X_{\rm old}\otimes I_{\rm new}$。按旧点、新点的顺序列出配置，输入为 $UX^TX$。执行一次逆共轭，再去掉前面的 $U$，得到
$$
 U^T M^{-1}U (X^TX)M=t^{-N}(XM)^T(XM).
$$
该式适用于任意实矩阵 $X$，无需假设这一层之前的算符与 $M$ 对易。重复使用时，之前的标量因子直接乘入。对固定截面也有
$$
 U^T M^{-k}U M^k=t^{-Nk}(M^k)^TM^k.
$$

所有 $\chi_S P_F$ 对归一化迹内积 $L^{-1}\mathrm{tr}(A^TB)$ 正交归一。翻转集不同时置换没有固定点，翻转集相同则求和等价于 Walsh 特征的正交性。因而末态 $U$ 的系数是去掉左边 $U$ 后的归一化迹。令 $c\ge0$，
$$
 \frac1L\mathrm{tr}(c X^TX)=\frac{c}{L}\sum_{i,j}X_{ij}^2
 \ \ge\ \frac{c}{L^3}\left(\sum_{i,j} X_{ij}\right)^2 .
$$
最后使用了 $L^2$ 个矩阵元的 Cauchy 不等式。全一矩阵给等号，因此一般不能在此省掉一个 $L$。增长区域取 $c=t^{-\sum_r N_r}$ 即得 [ThermoTail148](ThermoTail148.md) 的式 (7)。

## 核验范围

[Tile148.lean](Tile148.lean) 以任意有限格点类型和真实布尔自旋写出 $V$、$U$ 及横向 Boltzmann 乘积。它证明单点核的直积逆、二分翻转权、$U$ 正交、非对称 $M$ 的一步反演、固定截面任意步的矩阵恒等式、任意输入 $X$ 的平方和更新和带 $2^{3N}$ 因子的归一化迹界。[编译记录](Tile148.log) 列出所用公理，没有使用原生判定。对称相似变换、Walsh 基提取、跨不同大小截面的张量嵌入、格点几何和无穷体积极限是书面推导。
