# 真实末态下的历史核

## 字序、物理核和边界

设横行字母空间 $X=\{\pm1\}^I$，按每行内横图 $F$ 定义
$D(x)=\prod_{(i,j)\in F}(1+t x_i x_j)$。相邻行及相邻时刻的核均取
$V(x,y)=\prod_{i\in I}(1+t x_i y_i)/2$，$t=\tanh K,\ K>0$。每个点的两态矩阵有本征值 $1,t$，所以 $V$ 严格正定、可逆且逐项为正。$D$ 逐项为正。

核心深度为 $L\ge1$，附加行记作深度 0，核心行深度为 $1,\ldots,L$，时间方向从 0 到 $L$。同质假设要求附加行与核心每一行使用同一横图 $F$，左右边缘均自由。令 $h(x_0,\ldots,x_L)$ 为全截面 $VD_{\rm slab}$ 的正右主向量。每一个字母 $v_i$ 选定**到达时刻** $i$ 的附加行配置。让 $A_b$ 为 [Channel154Attach](Channel154Attach.lean) 的 attach。考察矩阵

$$
 R(u,v)=[A_{v_1}A_{v_2}\cdots A_{v_L} h_{v_L}](u),
 \qquad h_{v_L}(x_1,\ldots,x_L)=h(v_L,x_1,\ldots,x_L).
$$

$u=(u_1,\ldots,u_L)$ 依空间深度从浅到深，$v=(v_1,\ldots,v_L)$ 依时间从早到晚。第一矩阵靠左，末态被最后一个字母选取。$A_b$ 不含附加行本身的纵向转移 $V(v_{i-1},v_i)$。若需要完整固定历史权，额外乘这些正因子，固定初始附加行时仅改变列缩放。

令 $z_{0,j}=u_j,\ z_{i,0}=v_i$，内部格点 $z_{i,j}\in X$，$1\le i,j\le L$。令

$$
 Z_h(u,v)=\sum_z h(z_{L,0},\ldots,z_{L,L})
 \prod_{i=1}^L\prod_{j=1}^L
 D(z_{i,j})\,V(z_{i-1,j},z_{i,j})\,V(z_{i,j-1},z_{i,j}).
 \tag{1}
$$

则 $R(u,v)=2^{|I|L^2}(\prod_i D(v_i))Z_h(u,v)$。每个到达时刻有 $L-1$ 条核心内部的深度接触和 1 条附加接触，各在 attach 内使用未经 $2^{|I|}$ 归一化的权，而实际时间边使用 $V$。这解释了全部常数。改用含 $\cosh K$ 的物理归一化还会有公共正数。对 $h\equiv1$，式 (1) 已由 [Bridge155History](Bridge155History.lean) 验证，且允许时间长度与核心深度不同。

## 沿对角线拆开

设 $d_i=z_{i,i}$。将对角点权 $D(d_i)$ 全取到公共正对角矩阵，其余点权归入各自半边。下三角取所有到达层每行 $i$ 的深度边 $0\to1\to\ldots\to i$，和从行 $i-1$ 到行 $i$ 的时间边 $1\le j<i$。其中包括由旧对角点向下的竖边。上三角转置后与此完全相同，末态只归下三角。若 $T_h(v,d)$ 表示下三角求和，则

$$
 Z_h(u,v)=\sum_d T_1(u,d)\left(\prod_iD(d_i)\right)T_h(v,d).
 \tag{2}
$$

$h\equiv1$ 的归一化历史核已由 [Bridge155Rank](Bridge155Rank.lean) 和 [Seed154](Seed154.lean) 证明可逆。因此可从 (2) 取 $h=1$ 得 $T_1$ 可逆。只需证明 $T_h$ 可逆。一般 $Z_h$ 无须关于两条输入边对称。

## 每步消去两行

令 $s$ 为形式初始点，仅零阶时有用。定义 $T_n^s(a,d;h)$ 有 $n$ 行，其中 $a,d$ 均为 $n$ 个状态的字，末态函数有 $n+1$ 个位置。第 $i$ 行为
$(z_{i,0},\ldots,z_{i,i})=(a_i,z_{i,1},\ldots,z_{i,i-1},d_i)$。记

$$
 S(b,e;x_1,\ldots,x_r)=
 \prod_{j=1}^r D(x_j)\,\prod_{j=1}^{r+1}V(x_{j-1},x_j),
 \qquad x_0=b,\quad x_{r+1}=e.
$$

矩阵每项为

$$
 \sum_z h(z_{n,0},\ldots,z_{n,n})
 \prod_{i=1}^n \left[S(a_i,d_i;z_{i,1},\ldots,z_{i,i-1})
 \prod_{j=1}^{i-1} V(z_{i-1,j},z_{i,j})\right].
$$

约定 $T_0^s=h(s)$，$T_1^s(a,d;h)=V(a_1,d_1)h(a_1,d_1)$。允许末态另带左右外部指标 $\lambda,\mu\in Y$，即使用 $h_{\lambda,\mu}$，矩阵的行和列分别为 $(a,\lambda)$ 与 $(d,\mu)$。初始 $Y$ 只有一个元素。

若有 $n+2$ 行，剥去第一列和最后一行。记输入为 $(a_0,a_1,\ldots,a_n,b)$，对角为 $(d_0,d_1,\ldots,d_n,e)$，并记 $a=(a_1,\ldots,a_n), d=(d_1,\ldots,d_n)$。令 $y_i$ 为原第 $i+1$ 行的第 1 个内部点，$y_0=d_0$。将底层编入

$$
 h'_{(b,\lambda),(e,\mu)}(u_0,\ldots,u_n)
 =
 \sum_{x_0,\ldots,x_n}
 S(b,e;x_0,\ldots,x_n)
 h_{\lambda,\mu}(b,x_0,\ldots,x_n,e)
 \prod_{j=0}^n V(u_j,x_j).
 \tag{3}
$$

于是

$$
\begin{aligned}
 T_{n+2}^{s}((a_0,a,b),(d_0,d,e);h_{\lambda,\mu})
 &= V(a_0,d_0)\sum_y
 \left[\prod_{i=1}^n V(a_i,y_i)D(y_i)V(y_{i-1},y_i)\right]\\
 &\hspace{2em}\cdot T_n^{d_0}(y,d; h'_{(b,\lambda),(e,\mu)}).
\end{aligned}                                                    \tag{4}
$$

直接逐边核查可见，第一行给出 $V(a_0,d_0)$，中间 $n$ 行的第一列给出方括号，底行的全部水平边与内部点权和由倒数第二行落下的 $n+1$ 条竖边恰成 (3)。余格点平移 $(-1,-1)$ 后保持三角形式。$n=0$ 时，$u_0=d_0$，要保留从 $d_0$ 落到末行中心的边。$n=1$ 时，余三角中唯一的水平边也必须保留。

对矩阵右核中的候选列系数，先改变 $a_0$，用 $V$ 可逆逐块固定 $d_0$。接着改变 $a$，用 $V^{\otimes n}$ 可逆逐点固定 $y$。剩余因子 $\prod_i D(y_i)V(y_{i-1},y_i)$ 严格为正，可逐行相除。若所有 $d_0$ 下更小的矩阵以 $h'$ 为末态均可逆，就得到原矩阵可逆。重复 (4) 每步降低两阶，外指标始终在行、列两侧一一保留。

## 镜像梯形与严格正定的输入

式 (3) 将末态长度从 $r+2$ 降为 $r$，左右各添一个外指标。连续应用 $p=\lfloor L/2\rfloor$ 次，按原网格看，保留下来的梯形由第 $i=p+1,\ldots,L$ 行的深度 $L-i\le j\le i$ 组成。两侧观测沿斜边进入。它以 $j=L/2$ 为镜面。$L=2p$ 时初态为中心固定的 $d_p$。$L=2p+1$ 时初始一行含两个点，仍有一条 $V$ 边。早先已经剥下的左侧权不影响秩。

条件如下。对 $h_{\lambda,\mu}$，若总位置数为 $2r$，要求
$h_{\lambda,\mu}(x_1,\ldots,x_r,y_r,\ldots,y_1)$ 对 $(x,\lambda),(y,\mu)$ **整体严格正定**。若为 $2r+1$，要求每个固定中心 $c$ 下
$h_{\lambda,\mu}(x_1,\ldots,x_r,c,y_r,\ldots,y_1)$ 具有同一性质。这里左右的 $x,y$ 均从外向内。

此性质经 (3) 保持。奇数宽固定输入中心时，求和中心的每一选择都有正权。左右分别作用可逆的 $V$ 张量积和逐点非零的对角权，得到严格正定矩阵的合同变换。偶数宽的中心接触边是正定核 $V$，其余左右权对称。先按对应中心位逐项乘 $V$，再施加相同的合同变换即可。逐项乘的核在重复索引下只保证半正定，但其对角严格正，故与原严格正定核逐项相乘仍严格正定。零阶结尾就是某个固定中心下的正定核，一阶结尾还需同样的 $V$ 逐项乘。此论证说明整体正定为何足够；仅检查各外指标固定后的正性无法代替。

## 主向量的反射正定机制

下面给出需单独审查的输入原理。零场同质矩形截面上的全正向量从全 1 初态按 $VD_{\rm slab}$ 迭代、除以主本征值幂后趋于正主向量的正倍数。沿横向中线反射的半正锥在迭代下不变，因此极限属于该锥。可借助支撑的不变性排除核。

令 $K$ 为一侧半截面的纵向 $V$ 张量积乘半截面横向权对角矩阵，$P_b$ 投影到半截面最内横行取 $b$。偶总宽时，忽略公共正常数，$h$ 满足 $h=\sum_{b,c}V(b,c)K P_b h P_c K^\top$。由 $V$ 严格正定，$S=\operatorname{range}h=\sum_b K P_b S$。奇总宽时固定中心 $c$ 下，$h_c$ 是所有 $K_b h_b K_b^\top$ 的正权和，$K_b=K\,\operatorname{diag}V(\cdot,b)$。所有 $h_c$ 有同一支撑 $S$，每个可逆 $K_b$ 保持 $S$，再由 $V$ 可逆得到所有 $K P_b$ 保持 $S$。

两种情形均得 $KS=S$ 及 $P_b S\subseteq S$。因 $K P_b K^{-1}$ 在最内横行的作用为 $V P_b V^{-1}$，左右夹 $P_i,P_j$ 即可得到该横行全部矩阵单位的非零倍数。这里 $0<t<1$ 确保 $V,V^{-1}$ 各元素非零。于是 $S=S'\otimes\mathbb R^X$。固定末行的每个 $b$ 后，较薄半截面的所有 $K'_b$ 保持 $S'$，按厚度归纳至无余行得到满支撑。这一步需要同质镜像几何及非零主向量；一般逐项正的任意末态未必有该性质。


## 形式证明与核对范围

[Bridge155](Bridge155.lean) 至 [Bridge155Rank](Bridge155Rank.lean) 把全 1 末态的附着历史改写为矩形格点和，证明时间和深度互换对称，以及物理正方形自由核可逆。[Bridge155Cut](Bridge155Cut.lean) 对带末态的方格剥下一行一列。[Bridge155Split](Bridge155Split.lean) 的 `weighted_split` 验证式 (2)，任意有限字母表均适用，不要求 $V$ 本身对称。[Bridge155Combine](Bridge155Combine.lean) 中 `weighted_matrix` 是矩阵形式，`free_full` 证明自由三角核可逆，`weighted_full` 对物理权用 $T_h$ 可逆推出 $Z_h$ 可逆。

[Bridge155Glow](Bridge155Glow.lean) 定义式 (3)，[Bridge155Peel](Bridge155Peel.lean) 的 `tri_peel` 验证式 (4)。[Bridge155Lower](Bridge155Lower.lean) 与 [Bridge155Full](Bridge155Full.lean) 中的 `tri_full` 将整体可逆归约到宽 1、2 的起步和式 (3) 保持给定性质。反射正定起步、保持和主向量严格正定分别由并行的 Corner155 与 Words155 模块处理。这里的归档只含 Bridge155 本支文件，使用的外部定义包括 Bridge155Weighted 与 Flip155Strip。

[Bridge155Check.py](Bridge155Check.py) 的 [记录](Bridge155Check.json) 包含 8 组横宽和深度，每组 4 个末态幂次，固定 $t=2/5$。清掉公共分母后，用整数逐项检查历史矩阵、对角分解和梯形剥离，5 组小例还直接枚举方格。用模 $1000000007$ 消元均得满秩。这些有限次幂末态是精确例子，不能替代主向量定理。

真实主向量另试 33 组。双精度报告其中 24 组满秩，另 9 组数值病态。[高精度复核](Bridge155Precise.py) 在全局翻转偶子空间分别用 70 与 100 位十进制精度幂迭代，归一化列后消元，9 组均为数值满秩，[行列式绝对值](Bridge155Precise.json) 的 13 位有效数字也相符。这些浮点核对只用于识别数值误判。
