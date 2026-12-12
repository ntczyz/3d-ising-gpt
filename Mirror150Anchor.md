# 全局反向、逐点消元的单侧界与局域配分因子

使用 [Mirror150](Mirror150.md) 的 $T=HVH$，令 $q=e^K$，$t=\tanh K$，$K>0$，正主特征对为 $(\alpha,h)$。以下只用单份自旋。取一个锚点 a 和不重复列表 $l=(i_1,\ldots,i_{N-1})$，恰好覆盖其余所有点。记 $J$ 为已经固定为正的点集，初始 $J=\{a\}$。设 $r_i(J)$ 为从 i 到 J 的横边数。

**结论。** 只需按所选次序检查

$$
\deg(i)+2\le d+2r_i(J)                                               \tag{1}
$$

便能将 [ReturnSpectral150.lean](ReturnSpectral150.lean) 的统一指数 $D+2$ 改成 d。具体做法如下。

1. 只保留 $x_a=y_a=+$，取 $T_a(x,y)=T(x,y)+T(-x,y)$，其余条目置零。初态为 $A=zT_a$。
2. 依次取 $i\in l$，$\Pi=\operatorname{diag}(1_{x_i=+})$，$Q=1-\Pi$，以 $\sum_{j=0}^{R-1}\Pi(AQ)^j A\Pi$ 替换 A。令 $J\gets J\cup\{i\}$。统一取 $R\ge2$。
3. 末态全正对角元等于一的方程有唯一正根 $z_R$，且

$$
1\le\alpha z_R\le(1-\delta^{R-1})^{-1},\qquad
\delta=1-\frac{1}{1+q^{2d}}.                                         \tag{2}
$$

[Mirror150AnchorRoot.lean](Mirror150AnchorRoot.lean) 的 **Mirror150.Anchor.certified** 在有限图上以 [IsingPair150](IsingPair150.lean) 的正主特征对及 (1) 为输入验证此式。$z_R$ 的计算不含 h 或 $\alpha$。锚点操作一次性将起始矩阵的实际支撑折半，后续每步再折半。

## 改进从哪里来

全局反向 $x\mapsto -x$ 与 T 交换。正归一主特征向量的唯一性推出 $h(x)=h(-x)$。对 $x_a=+$ 有

$$
\sum_{y:y_a=+}\bigl(T(x,y)+T(-x,y)\bigr)h(y)
   = \sum_y T(x,y) h(y)=\alpha h(x).
$$

令 $y^i$ 为翻转 i 的配置，$m_i(y)$ 为 i 的异号邻边数。对横边半权 H 逐边整理得

$$
 q^{2m_i(y)}H(y)=q^{\deg(i)}H(y^i).
$$

竖边改变的倍数最多是 $(1+t)/(1-t)=q^2$。因此当 $y_i=-$、$y_J=+$ 时，$m_i(y)\ge r_i(J)$，从而有**单侧**比较

$$
 T(x,y)\le q^d T(x,y^i),\qquad h(y)\le q^d h(y^i).                    \tag{3}
$$

后一式由 T 对称且 $Th=\alpha h$ 推出。比较 y 与 $y^i$ 时右端点以外的整个历史保持相同。事实上，就算不要求 $y_J=+$，只要 $\deg(i)+2\le d+2m_i(y)$，(3) 仍逐项成立。把这个纯端点条件保存在每个尚未处理的 i 上，则任意非负左乘、非负求和或右乘与翻转 i 无关的旧门都保持 (3) 的矩阵部分。$T_a$ 及其所有旧截断均属此类。只有执行当前一步时才用旧门支撑推出 $y_J=+$。

将 $AQh$ 的非零项按 $y\mapsto y^i$ 与 $A\Pi h$ 配对，两因子各付 $q^d$，得 $A\Pi h\ge(1-\delta)Ah$。这恰是 [ReturnLower150](ReturnLower150.lean) 递推所需的命中界。门外行列归零，保留支撑内用同一 h。高端检验用 $z=(1-\delta^{R-1})^{-1}/\alpha$，低端检验用 $z=\alpha^{-1}$。最后的标量在 $z\ge0$ 连续严格递增，得到 (2)。

* [Mirror150Anchor.lean](Mirror150Anchor.lean) 证明精确半权恒等式、异号边数下界、真实 T 的单侧比较。
* [Mirror150AnchorStep.lean](Mirror150AnchorStep.lean) 证明端点条件穿过任意旧截断、特征向量界与命中界。
* [Mirror150AnchorFold.lean](Mirror150AnchorFold.lean) 证明全局反向、正主态对称性、锚点精确投影。
* [Mirror150AnchorChain.lean](Mirror150AnchorChain.lean) 沿任意满足 (1) 的次序证明标量两端界。[Mirror150AnchorRoot.lean](Mirror150AnchorRoot.lean) 证明唯一性并确定区间。上述模块均用 Lean 4.8 独立编译。

## 常用次序

开边界矩形从角点起逐行扫描。未固定 i 的上邻和左邻若存在，均已固定。内点有两个已固定邻点，故 $\deg(i)+2-2r_i(J)=2$。起始行或起始列上的非角点有一个，得到 3。其余边点至多 3，其余角点至多 2。因此统一可取 $d=3$，原最大度方法为 6。周期边界只需按已处理集连通的次序，每个新点至少有一个旧邻点，四度图可取 $d=4$。这些几何检查是 (1) 的书面实例。

一个顺序限制来自边界长度。当 d 至多 2，加入新点时，已处理集与外部之间的横边数改变 $\deg(i)-2r_i(J)\le0$。因而任一前缀割宽至多为锚点度数。大开矩形无法仅靠换次序达到统一 $d=2$。例如长宽均大于四时，观察首次有某一整行或整列均处理完的时刻。若先完成整行，则此刻除至多一列外，每列仍含未处理点，每一这样的列都贡献至少一条割边。若同一刻也完成一列，还可从其余各行各取至少一条割边。先完成整列的情形相同。

## 局域配分因子与第一层反馈

下面的代数分解先对未加锚点的 $A=zT$ 书写，锚点情形须相加全局反向两项。给任意 S，把内部配置记为负位集 $F\subseteq S$，外部配置记为 x。令 $B=A_{\varnothing,\varnothing}$，$\gamma=q^{-2}$，定义外部对角矩阵

$$
D_F(x)=q^{-|\partial_{E[S]}F|-
       \sum_{i\in F,j\notin S,\,ij\in E}x_j}.
$$

这里 $\partial_{E[S]}F$ 只数 S 内跨越 F 的边。与内部全正相比，左、右半横权分别贡献 $D_F,D_G$，异号竖边各贡献 $\gamma$。于是精确分块为

$$
 A_{F,G}=\gamma^{|F\triangle G|}D_F B D_G.
$$

若 $S=\{i\}$，写 $D=D_{\{i\}}$。单点第 $j+1$ 步首返在 $j\ge1$ 时的贡献为 $\gamma^2 B(D^2B)^j$。在未命中块 $DBD$ 的谱半径小于一时，全部首返之和在保留块为

$$
 (1-\gamma^2)B+\gamma^2 B(I-D^2B)^{-1}.
$$

这只涉及半尺寸的 B 和 i 邻点上的对角因子。在 $z=\alpha^{-1}$，未命中块严格收缩，由 [Mirror150](Mirror150.md) 第 6 节保证。公式对未锚定的原始首步成立。一般截断后得到的矩阵未必仍有这种单点块分解。

更一般地，给内部历史 $F_0=F_m=\varnothing$，保留外部中间配置求和，得到

$$
 \gamma^{\sum_{\ell=0}^{m-1}|F_\ell\triangle F_{\ell+1}|}
 B D_{F_1}^2 B\cdots D_{F_{m-1}}^2 B .
$$

因此对给定外边界自旋历史，可以把所有合规内部历史求和为仅依赖外边界历史的配分因子。若 S 没有内边且没有跨点的时钟约束，内部恰分解为若干独立二态竖链。逐点首返的嵌入时间限制会耦合各链，不能直接把这些单链因子相乘。即使没有此限制，上式也保留了边界的时间依赖。

## 独立整数与有理数复核

[Mirror150Check.py](Mirror150Check.py) 在三点开链和三角形上从 [Mirror149Check.py](Mirror149Check.py) 的独立两类核出发，验证一次传递与三次掩码截断的全部 32768 个跨基矩阵元等式。每个图另验五次交替插入后的矩阵元、每个可能闭合标记的迹，以及锚点后的逐项比较和首次返回前五个反馈项。所有检查均使用整数或精确分数，[结果](Mirror150Check.json) 包括迹与支撑计数。
