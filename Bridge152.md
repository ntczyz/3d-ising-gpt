# 周期拼接词的三维块条件分布

固定任意有限横图 I、最大度上界 D，$K>0$，$t=\tanh K$，$q=e^K$。横图可含奇环。第 150 轮中 $T=HVH$，每条竖边已有 $2\cosh K$ 的归一化。消元顺序 $l=u\mathbin{+\!\!+}w$ 无重复且覆盖全图。记 $j=|u|$，截断 $R=n+2\ge2$，取唯一正根 $z_*$。置

$$
 c=q^{D+2},\quad a=1+\frac1{2c^2},\quad
 \delta=\frac{c^2}{1+c^2},\quad L=(1-\delta^{R-1})^{-1},
 \quad B=\frac{\log(2aL)}{\log a}.
$$

按根定义的权独立拼接 $k+1$ 个词，$k\ge0$。每条轨迹长 $M=m+1$，按其长度加权，再在 M 个真实到达层中均匀取一个时间原点 s。令 p 为周期、时间原点和整条自旋轨迹的联合概率。

## 结果

取任意非负整数 b 和任意形状 $C\subseteq\{0,\ldots,b-1\}\times w$。这里 w 表示顺序后缀中出现的格点集合。把 C 的时间偏移加上 s，模 M 后得到实际块 $C_{m,s}$。若 b 大于周期，落到同一格点的多个偏移只重采一次，读数中可重复出现。令 $p'$ 为保持 m、s 和块外自旋不变，按真实周期 Ising 条件分布重新抽取块内所有位一次后的联合概率。则

$$
 \|p-p'\|_{\mathrm{TV}}\le b p_j\le b B (1-1/B)^j,\qquad
 p_j=\frac{\mathbb E\sum_{h=0}^{M-1} 1_{\{x_h|_u=+\}}}{\mathbb E M}. \tag{1}
$$

对任何有限取值读数，投影后的总变差不增。特别是 C 上全部自旋的联合分布也满足 (1)。任意绝对值不超过一的实读数 f 有

$$
 \left|\mathbb E_p[f-\mathbb E_{\mathrm{Ising}}(f\mid C_{m,s}^{\,c})]\right|
 \le 2 b B (1-1/B)^j.                                                 \tag{2}
$$

取整个后缀的 b 层也无需乘横向面积。$p_j$ 部分的界对逐 m、s 预先指定的形状 $C_{m,s}\subseteq\{s,\ldots,s+b-1\}\times w$ 仍成立，形状不依赖自旋。

## 权与条件化

[Bridge152Cycle.lean](Bridge152Cycle.lean) 用所有 M 层的周期自旋作为变量。图权是

$$
 W(x)=\prod_{h\in\mathbb Z/M}\left(
       \prod_i \frac{1+t x_{h,i}x_{h+1,i}}{2}
       \prod_{\{i,j\}\in E}q^{x_{h,i}x_{h,j}}\right)
     =\prod_{h\in\mathbb Z/M}T(x_h,x_{h+1}).
$$

合法拼接事件 $\mathcal A$ 要求整个到达列表属于给定的 $k+1$ 词集合。合法轨迹的最后一层必为全正，故周期乘积逐项等于从全正出发的原路径权。按 [Words151](Words151.lean) 的唯一解码，每条轨迹只计一次。对每个 m、s、x 有

$$
 p(m,s,x)=\frac{1_\mathcal A(x) z_*^M W(x)}{\mathbb E M}.
$$

一条轨迹有 M 个不同的时间标记，因而此式已归一化。[Bridge152Law.lean](Bridge152Law.lean) 给出归一化证明和重采样转移核。重采样时的权为 $W(x[C_{m,s}\leftarrow y])$，归一分母为对所有替换 y 的和。抽样时不附加合法拼接条件，最后一层若属于实际块也可以改变。该定义保留短周期的一层自环或两层重边，恰与传递矩阵相符。

## 误差为何只计层数

固定窗口，称窗口内每层在 u 中都至少有一个负自旋为好事件。此时首次违背全正的位置不超过 j。重设任何后缀自旋都不改变这些位置，窗口外保持原样。于是 [Words151Rank](Words151Rank.lean) 的 pack_same 保证好事件上拼接资格不变。反方向也成立，因为是否满足好事件只读取 u。由此，在好事件上带权指标只依赖块外自旋和物理权 W。[Fold151RankBlock](Fold151RankBlock.lean) 中的 event_identity 给出 $f-\mathbb E_{\mathrm{Ising}}(f\mid C^c)$ 的带权和严格为零。

补事件上残差至多 2，且补事件指标至多为 $\sum_{d=0}^{b-1}1_{\{x_{s+d}|_u=+\}}$。固定 d 时，$s\mapsto s+d$ 是周期层的置换。对 s 求和恰得 b 倍的前缀命中数。这给 (2) 中先用 $2bp_j$ 的界。取符号读数 $\operatorname{sgn}(p-p')$ 后用总变差等于半个绝对差和，得到 (1) 的第一步。[Tail151](Tail151.lean) 给出第二步。

## Lean 边界和独立检查

* [Bridge152](Bridge152.lean)、[Bridge152Event](Bridge152Event.lean) 验证周期移位计数、好事件下逐层 rank 保持和窗口残差。
* [Bridge152Average](Bridge152Average.lean)、[Bridge152Bound](Bridge152Bound.lean) 接通全部真实长度及标量根。**solve_block** 含根存在唯一性，**entire_suffix** 直接处理整个后缀。
* [Bridge152TV](Bridge152TV.lean)、[Bridge152Marginal](Bridge152Marginal.lean) 给出联合概率的总变差、任意有限读数投影及归一性。**block_tv** 允许在重采后读任意有限函数。
* [Bridge152Shape](Bridge152Shape.lean)、[Bridge152Joint](Bridge152Joint.lean) 处理只重采指定不规则形状。**shape_tv** 保留实际前缀比例，**joint_tv** 同时给出完整概率及指定块联合分布的指数界。
* [Bridge152Check.py](Bridge152Check.py) 用 $q=2,t=3/5,R=2$ 检查 16 组固定周期。两点链、三点链与三角形上逐条枚举合法词，按每个时间原点及实际形状重采，直接比较双方完整概率、形状分布及 $bp_j$。固定长度下根因子消去，全程用整数与精确有理数。[结果](Bridge152Check.json) 包含短周期、跨缝和不规则块。

上述结论针对有限图上的长度加权周期律。任意依赖全轨迹的读数可能随词数改变。对真正局部的读数，要将固定词数的式子解释成无限长平稳过程，还要核对其所需时间窗口及循环词边际的一致性。结果将原律和用其自身块外分布做 Gibbs 重采样的概率比较。它未控制远处边界对该块的物理影响，不能直接把 (1) 当作距无限体积 Gibbs 块分布的误差。
