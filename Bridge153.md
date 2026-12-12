# 孤立辅助点的精确消去

固定有限横图 $(I,E)$、$(J,G)$，令 $u,w$ 分别为两图的格点顺序。辅助图在左，目标图在右。用零位表示正自旋，$+$ 表示全正配置。取 $K>0,\ t=\tanh K,\ q=e^K$。传递矩阵使用 [Pauli149Sandwich](Pauli149Sandwich.lean) 的归一化 $T=HVH$，其中

$$
 H(x,x)=q^{\frac12\sum_{(i,k)\in E}\sigma_i(x)\sigma_k(x)},\qquad
 V(x,y)=\prod_i\frac{1+t\sigma_i(x)\sigma_i(y)}{2}.
$$

总图取无交并，按先 $u$ 后 $w$ 的顺序逐点固定为正。每个格点只收取前一步切口上首返用时至多 $R$ 的路径。设 $\mathcal P_{R,u}$ 为沿 $u$ 的全部消元操作。矩阵保持在原空间，已消去位的负自旋行列全部补零。所有下述恒等式适用于 $R\in\mathbb N$，其中 $R=0$ 的单点消元得零。应用标量正根界时使用 $R\ge2$。

## 一般辅助图的矩阵多项式

记 $B=T_{I,E}$。令 $X$ 为任意目标矩阵，物理情形取 $X=T_{J,G}$。顺序 $u$ 覆盖 $I$ 时，

$$
 \mathcal P_{R,u}\big(z(B\otimes X)\big)
 =|+\rangle\langle+|_I \otimes C_{R,u}(B,X,z),
 \qquad
 C_{R,u}(B,X,z)=
 \sum_{\gamma\in\mathrm{words}(R,u)}
 z^{\ell(\gamma)}\,w_B(\gamma)\,X^{\ell(\gamma)}.                 \tag{1}
$$

[Words151](Words151.lean) 的词 $\gamma$ 只记录内部辅助自旋，因此 $\ell=|\gamma|+1$，$w_B$ 包括首尾两条端点边，空词恰含一条边。每词的次数为真实层数，介于 $1$ 和 $R^{|u|}$。若 $R=0$ 且 $u$ 非空，则词集为空。式 (1) 的证明按插入的旧切口顶点唯一分词，真实长度相加，标量权相乘，同时把目标矩阵幂相乘。按所有辅助和目标中间态求和恰为总图矩阵乘法。消去剩余点时补零结构保持，故

$$
 \operatorname{test}_{R,u\mathbin{+\!\!+}w}(B\otimes X,z)
 =[\mathcal P_{R,w}(C_{R,u}(B,X,z))]_{++}.                    \tag{2}
$$

右边无需目标图的特征值或特征向量。$X$ 允许非对称、含负项，故任意只改变目标核的扰动仍可直接代入。正性和谱界的使用条件另行检验。

## 孤立辅助点

令 $E=\varnothing$，$u$ 无重复且覆盖全部 $m=|I|$ 个孤立点。此时 $B=V$。给定 $R\ge1$ 和 $t$，定义 $F_0(X)=X$，再定义

$$
 H=\tfrac12\big(F_j(X)+F_j(tX)\big),\qquad
 L=\tfrac12\big(F_j(X)-F_j(tX)\big),\qquad
 F_{j+1}(X)=H+\sum_{r=0}^{R-2} L H^r L.                     \tag{3}
$$

$R=1$ 时和为空。**$R=2$ 时 $F_{j+1}(X)=H+L^2$**。则

$$
 C_{R,u}(V,X,z)=F_m(zX),\qquad
 \operatorname{test}_{R,u}(V,z)=f_m(z),                     \tag{4}
$$

其中 $f$ 按式 (3) 做标量递推。若 $Xv=xv$，则 $F_m(zX)v=f_m(zx)v$。使用相同 $t$ 的孤立点仍有竖直相互作用。将 $t$ 置零会改变式 (3)。

证明取已经消去的前缀 $p$ 和未消去位中的任意集合 $D$。写

$$
 W_{p,D}v(a,b)=\mathbf 1_{\{a|_p=+\}}\,\chi_D(a)\,v(b).
$$

由竖直传递的 Walsh 字符恒等式 $V\chi_D=t^{|D|}\chi_D$，按 $p$ 的长度归纳得

$$
 \mathcal P_{R,p}(V\otimes X) W_{p,D}
 = W_{p,D} F_{|p|}(t^{|D|}X).
$$

增加未在 $p,D$ 的位 $i$，把 $W_{p,D}$ 按该位正负分为 $P,N$。有 $P+N=W_{p,D}$，$P-N=W_{p,D\cup\{i\}}$。故现有核 $M$ 满足 $MP=PH+NL$、$MN=PL+NH$。一步直接回到正位给 $H$，先到负位、留在负位 $r$ 步再回正位给 $LH^rL$。这证明式 (3)，计算中无需假设各矩阵交换。最后令 $p=u,D=\varnothing$，由全正切口读取式 (4)。

求值时置 $Y_{0,a}=t^a X$，$0\le a\le m$。第 $j+1$ 行的第 $a$ 项只依赖上一行 $Y_{j,a},Y_{j,a+1}$，新行只保留 $0\le a<m-j$。返回 $Y_{m,0}$。共 $m(m+1)/2$ 个更新。$R=2$ 时每个更新只需一次目标矩阵平方和线性运算，可仅存两行。这里按矩阵运算计费，未计有理数位长、求根次数和后缀消元。目标空间维数仍为 $2^{|J|}$。$m$ 的增长不引入 $2^m$ 维辅助核。

## Lean 和独立检验

* [Bridge153](Bridge153.lean)、[Bridge153Degree](Bridge153Degree.lean)、[Bridge153Order](Bridge153Order.lean) 核实边集互斥、边数、各点度数、总图真实传递分解，以及拼接顺序的覆盖、无重复和前后缀。
* [Bridge153Words](Bridge153Words.lean)、[Bridge153Read](Bridge153Read.lean) 的 **physical_prefix**、**physical_entry**、**readout** 给出式 (1)、(2)。
* [Bridge153Step](Bridge153Step.lean)、[Bridge153Wave](Bridge153Wave.lean)、[Bridge153Iso](Bridge153Iso.lean) 的 **isolated_wave**、**isolated**、**isolated_readout**、**isolated_two** 证明孤立点递推。
* [Bridge153Scalar](Bridge153Scalar.lean) 的 **auxiliary_test**、**scalar_two**、**scalar_triangle**、**matrix_triangle** 验证标量读数和相邻两项更新。
* [Bridge153Factor](Bridge153Factor.lean) 的 **factor_readout**、**isolated_factor** 允许任意目标核。**compressed_eigen**、**iterate_eigen** 给出特征向量上的标量作用。
* [Bridge153Check.py](Bridge153Check.py) 用精确有理数独立构造自旋矩阵和拼接图，在真时钟路径上按每轮命中时刻筛词，逐项比较切口全矩阵、后缀对角元及孤立点三角表。[记录](Bridge153Check.json) 含 21 个模型、135 项检查，覆盖 $R=0,1,2,3$，空图、单边图和最多四个孤立点。三、四个孤立点时直接比较完整自旋消元和三角表，跳过逐词枚举。

式 (1) 至 (4) 为有限矩阵恒等式。谱根的存在、唯一性、误差界与体积极限需要分别论证。
