# 多层自旋积的直接计算与误差

固定任意有限横图 $(J,G)$ 和无重复满序 $w$，$N=|J|$，$D$ 为最大度上界。取 $K>0$，$q=e^K$，$t=\tanh K$，真实目标核 $X=T_{J,G}(t,q)$ 采用 [Bridge153](Bridge153.md) 的竖边归一化。取截断 $R=n+2$，$n\ge0$。辅助图含 $m=2k$ 个无横边格点，保留与目标图相同的纵向温度。取正根 $x,y$ 满足 [Solution153](Solution153.lean) 的 ScalarSystem，

$$
 f_m(x)=1,\qquad [\mathcal P_{R,w}(F_m(yX))]_{++}=1.
$$

$\mathcal P$ 表示沿所列顺序做逐点截断首返。$F_0(Y)=Y$，第 $j+1$ 步令 $H=(F_j(Y)+F_j(tY))/2,\ L=(F_j(Y)-F_j(tY))/2$，再取 $H+\sum_{r=0}^{R-2}LH^rL$。$f_m$ 为同一标量递推。$R=2$ 时每一步只需要 $H+L^2$。两个正根存在且唯一，实际多层矩只使用 $y$。

## 目标与公式

给定 $b=d+1\ge1$ 个纵向时层和各时层的任意有限子集 $C_0,\dots,C_d\subseteq J$，目标是

$$
 \mathbb E\prod_{r=0}^d \chi_{C_r}(X_r),\qquad
 \chi_{C_r}(i)=\prod_{j\in C_r}\sigma_j(i).
$$

$X_r$ 在此式中表示第 $r$ 层的自旋配置。取空集即可跳过某层。多次出现的同一自旋按奇偶化简。真实平稳分布由正本征对 $Xh=\alpha h,\ \sum_i h_i^2=1$ 确定，初始分布为 $h_i^2$，转移为 $P_{ij}=X_{ij}h_j/(\alpha h_i)$。

附加 $d+2$ 个状态，分别为等待 $\bot$ 和还需读取的层数 $d,d-1,\ldots,0$。状态 $0$ 已完成。对到达配置 $j$ 定义矩阵 $C(j)$，非零项为

$$
 C_{\bot,\bot}=C_{0,0}=1,\quad C_{\bot,d}=\chi_{C_0}(j),\quad
 C_{r,r-1}=\chi_{C_{d-r+1}}(j)\quad(1\le r\le d).
$$

把目标矩阵替换为 $Y_{(i,r),(j,s)}=y X_{ij}C(j)_{rs}$。在 $F_m(Y)$ 上沿 $w$ 做消元，各次固定只检查物理位，始终保留附加状态。取物理全正行列上的小矩阵 $A$。记 $Q$ 为除等待位以外的单位对角投影。令 $\ell$ 为同参数下单词的期望真实长度，[Bridge153Response](Bridge153Response.md) 证明它严格为正并可用常值读数一的导数计算。则

$$
 \widehat M_{m,d}(C)=\frac{[A Q A^d]_{\bot,0}}{\ell}.                 \tag{1}
$$

式 (1) 全程使用 $2^N(d+2)$ 阶或更小的矩阵。三角表上有 $m(m+1)/2$ 次更新，后缀物理消元有 $N$ 次。没有按层列举整个过去的组合，算法也无需先估计 $P$。成本仍依赖 $2^N$、截断、数值精度和求根次数。若给出任意有界的分层乘积，直接用相应层函数替换字符即可。

## 收敛与显式界

设

$$
 c=q^{D+2},\quad a=1+\frac{1}{2c^2},\quad
 L=\frac{1}{1-(c^2/(1+c^2))^{n+1}},\quad
 \theta=1-\frac{\log a}{\log(2aL)},\qquad C_*=4\log(2aL)+2.
$$

有 $0<\theta<1$。[Bridge154Solution](Bridge154Solution.lean) 的 **direct_error** 给出

$$
 |\widehat M_{2k,d}-M_d|
 \le (1+2q^{4N}+d) C_*\theta^k .                               \tag{2}
$$

取任意自然数 $p$ 满足 $q^4\theta^p\le1$，**direct_uniform** 给出

$$
 |\widehat M_{2(pN+k),d}-M_d| \le (d+3) C_*\theta^k.              \tag{3}
$$

**direct_solution** 证明两个标量正根存在、分母为正，以及固定 $n$ 时对任意有限层数和格点子集的收敛。$R=2$ 已足够。式 (3) 对图宽的统一性使用了随 $N$ 增长的辅助点数。这里的物理目标是固定有限横图上无限纵向的平稳律。式 (2)、(3) 自身不控制横向边界误差。

## 为什么标记可以跨词缝

[Bridge154](Bridge154.lean) 的 **chain_words** 证明每条边允许带任意有限阶实矩阵，路径标签按真实时间先后相乘。辅助点消元时，每个未处理辅助字符 $\chi_D$ 上的初始作用为 $t^{|D|}Y$。按新辅助点的正负位分解，截断返回正位的作用仍为三角表递推。[Bridge154Wave](Bridge154Wave.lean)、[Bridge154Cut](Bridge154Cut.lean) 的 **compress** 将任意有限附加状态接到目标图，后缀的门与该分解交织。

把单词写为内部顶点列表再接最终全正层，故每词至少有一个到达点。按根 $y$ 得到的权为 $y^{|p|}\prod M(p_{r-1},p_r)$，这里 $M=T_{I\sqcup J}$ 且 $p_0=+$。根方程使总质量为一。由 [Bridge154Insert](Bridge154Insert.lean) 和 [Bridge154Series](Bridge154Series.lean)，$A$ 为单词中所有到达点的标记有序乘积的平均。$AQ$ 保证窗口起点在第一词内，随后 $d$ 个独立词保证任一起点都能再读满 $d$ 层。[Bridge154Clock](Bridge154Clock.lean) 的 **read_starts** 逐条路径证明每个起点恰好计一次。分子因此等于第一词上所有起点的读数总和的期望。除以 $\ell$ 即按第一词的长度加权再均匀选起点。常值一的归一性也由此得到。

## 误差证明中的反向条件化

关键是对**任意给定的未来**控制一步反向条件平均。设 $\psi(i,j,v)$ 依赖当前出发配置、到达配置和其后的完整未来列表 $v$，且 $|\psi|\le1$。对每个固定的到达点 $j$、未来 $v$ 及出发辅助自旋 $c_0$，假定

$$
 \sum_i X_{j_J,i}\, h_i\,\psi((c_0,i),j,v)=0 .
$$

令倾斜边权为 $(x/\alpha)M_{ij}(1+s\psi(i,j,v))$，$|s|\le1/2$。先固定整条未来，再从右向左累积。对语言 $\mathcal A$ 和函数 $g(i,v)$，写 $S_\mathcal A g$ 为路径从各出发点走到给定右端点的加权和，其中每步所读未来都包含其后实际已知的路径。按旧切口的第一个中间顶点分词，令 $p$ 为新命中投影，$\bar p=1-p$，$S_r$ 为尚未施加起点门的至多 $r$ 步首返，则

$$
 S_{r+1}g=p S_\mathcal A g + S_r(\bar p S_\mathcal A g).
$$

这条恒等式已在 [Bridge154Adaptive](Bridge154Adaptive.lean) 的 **seek_back** 证明。由条件零均值和 $X$ 对称性，辅助前缀上 $v_B\otimes h$ 的反向作用严格与 $xB$ 的辅助返回相符。辅助根归一后，取 $g=1\otimes h$ 得 $S_\mathcal A g\le g$。对目标门，截断词类随 $r$ 递增，故

$$
 S_{r+1}(pg)+S_{r+1}(\bar p g)=S_{r+1}g
 \le pg+S_r(\bar p g)\le pg+S_{r+1}(\bar p g).
$$

消去同项得 $S_{r+1}(pg)\le pg$，上界经每个目标门保留。见 [Bridge154Major](Bridge154Major.lean)、[Bridge154Inter](Bridge154Inter.lean) 和 [Bridge154Top](Bridge154Top.lean)。最终对任意固定未来，第一词倾斜总权至多一。[Bridge154Tilt](Bridge154Tilt.lean) 利用对数不等式得到

$$
 s\,\frac{\mathbb E\sum_{\text{第一词各步}}\psi}{\ell}
 \le \log\alpha-\log(x/y)+2s^2 .
$$

给任意只看前 $d+2$ 层且绝对值至多一的读数 $F$，置
$H(j,v)=\sum_i P_{ji} F(i,j,v)$，$\psi=(F-H)/2$，其中函数只读目标位。条件零均值成立。在第一词内逐步求和，$F$ 按出发点求和转为按到达点求和时只多出首尾两项。首尾均全正，续接独立词后两项期望完全相同。[Bridge154Reach](Bridge154Reach.lean)、[Bridge154Seam](Bridge154Seam.lean) 的 **peel** 证明这一步，含不同读数所需未来词数相差一的处理。[Bridge154Retreat](Bridge154Retreat.lean) 以细致平衡证明真实平稳律下同一反向条件化保持期望。取 $s=\pm\theta^k/2$，由 [Read153](Read153.lean) 的 calibration，每消一层引入的误差至多 $C_*\theta^k$。最后一层用第 153 轮的单边误差界。[Bridge154Estimate](Bridge154Estimate.lean) 的 **estimate_bound** 对所有有界前缀函数成立，[Bridge154Moment](Bridge154Moment.lean) 的 **spin_product**、**direct_eq** 再接到式 (1)。

## 独立计算

* [Bridge154Check.py](Bridge154Check.py) 用精确有理数比较 33 组标记矩阵和显式逐词路径。包含 $R=2,3$、最多七层、跨多个词、首尾移位和空层。这里 $q=16/9,\ t=175/337,\ y=3/5$，后者仅是代数测试值，另用单词总质量显式归一化。又在 $t=1/5,\ x=5/4$ 的精确辅助根处检查 32 个未来与倾斜组合，最大总权为 $1072571/1250000$。[精确记录](Bridge154Check.json)。
* [Bridge154Values.py](Bridge154Values.py) 不预先使用本征对，二分求物理根 $y$，以双数求分母，最后再独立对角化对照。[浮点记录](Bridge154Values.json) 的 $R=2,\ m=40$ 样例如下。掩码中第 $i$ 位为一表示乘对应自旋。列出的偏差是浮点对照值，严格误差界仍用 (2)、(3)。

| 目标图和温度 | 逐层掩码 | 直接计算 | 本征对对照 | 绝对偏差 |
|---|---|---:|---:|---:|
| 两点单边，$K=0.25$ | 1, 0, 3, 2 | 0.02012067077 | 0.02012066953 | $1.24\times10^{-9}$ |
| 三点链，$K=0.35$ | 1, 0, 2, 0, 4, 1 | 0.02277932889 | 0.02277932323 | $5.66\times10^{-9}$ |

两个独立检查使用 [Bridge153Check.py](Bridge153Check.py) 和 [Bridge153SlopeCheck.py](Bridge153SlopeCheck.py) 的低阶矩阵操作。
