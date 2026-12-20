# 第 229 轮　从临界零场二点函数到完整等温指数

[五个应用式](lean/CriticalField229.lean) · [主定理的量词与证明](lean/PrefixRev229Sharp.lean) · [实际读数](lean/PrefixRev229Readout.lean) · [Lean 4.33.1 源码和重放记录](packages/isotherm.zip) · [四库核验报告](README.md)

## 先看结论

在三维最近邻简单立方格上，配分函数的权重为
$\exp(K\sum_{\langle i,j\rangle}\sigma_i\sigma_j+h\sum_i\sigma_i)$。每条无向键只计一次。设 $K\ge0$，$p(K,h)$ 是每点对数配分函数的热力学极限。下文使用
$$
M(K,h)=\partial_h^+p(K,h),\quad
W(K,h)=p(K,h)-p(K,0),\quad
A(K,h)=\partial_K^+p(K,h)-\partial_K^+p(K,0).
$$
令 $K_c=\texttt{Cubic.onset}$，$G(r)$ 是零场临界自由边界极限中相距 $r$ 格的轴向二点相关。每个固定位置先取自由盒极限。以下各式的外场取正值，$K$ 固定为 $K_c$ 时省去自变量 $K$。

**`Rev229.actualIsotherm`** 证明存在 $P,q,\delta$，满足
$$
\begin{aligned}
 P&=\lim_{r\to\infty}\frac{G(2r)}{G(r)},& 0&<P<1/2,\\
 q&=\lim_{h\downarrow0}\frac{\log M(K_c,h)}{\log h}
   =\frac{-\log P}{2\log 8+\log P}=\frac1\delta,& \frac15&<q\le\frac13,\\
 \lim_{h\downarrow0}\frac{\log W(K_c,h)}{\log h}&=1+q,&3&\le\delta<5.
\end{aligned}
$$
没有给定任何临界指数存在的前提。$2\log8+\log P>0$ 也在结论中。两条对数极限意味着 $M=h^{q+o(1)}$、$W=h^{1+q+o(1)}$。它们允许对数修正，不能据此声称 $M/h^q$ 收敛到正的振幅。定理明确采用压强右导数，未另证所有可能的无限体 Gibbs 态对磁化的定义都相同。

**这里对原工作的依赖很大。** [NERV-WMY 的结果清单](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/data/results.csv)将有序侧零场的 $\beta$ 列为存在性结论，将固定 $K_c$ 的 $\delta$ 列为判据。[NERV-WMY 的临界证明流](https://github.com/NERV-WMY/ising-cubic-critical-lean/releases/tag/beta-v1)接入了 [CLMX 的零场工作](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/f339630163792719524599b8a05268244be3bf3a)，并建立了正边界比较、有限图不等式、热力学压强及其读数。本轮从这些已有证明取得同一个临界态的空间估计，再用下面两侧的比较落实这个 $\delta$ 判据。此处的新增证明未归入原作者代码。

标度关系本身有文献先例。写 $\Delta=-\log P/(2\log2)$，上式为 $q=\Delta/(3-\Delta)$。[Goel 的第二版，定理 1.3 与首页脚注](https://hexagonmath.org/pdf/2612.03270v2#page=1)讨论更强的状态方程，并说明所附 Lean 按哪些输入分层。[Li、Mei、Xia 的推论 1.2](https://arxiv.org/pdf/2612.27027#page=2)从二点函数幂次条件得到等温指数。这里未重证那些文章的全部结论，不主张首创这条关系。

## 为什么真实零场输入可以用于同一个外场模型

写 $m_R=\sqrt{G(R)}$。在立方体 $[-r,r]^3$ 外固定全正边界时，记中心零场期望为 $c_r$。本次从同一个真实自由态取到 $C\ge1$、$d>1$ 和常数 $J$，有
$$
\begin{gathered}
m_R>0,\quad m_R^2=G(R),\quad G\ \text{非增},\quad G(R)R^d\le J\quad(R\ge1),\\
0\le c_r\le C m_{r+1},\qquad a\,m_a\le C R\,m_R\quad(1\le a\le R),\\
\langle\sigma_0\sigma_x\rangle^{\rm free}_{K_c,0}\ge G(x_1+x_2+x_3)
\quad(x_i\in\mathbb N).
\end{gathered}
$$

* [坐标与数据结构](lean/PrefixRev229Axes.lean)将三维非负整坐标放入整数格，两点元组的第一个坐标取原点。[MMS](lean/PrefixRev229MMS.lean)直接用上游的 `axial_antitone` 和 `axial_le_spinCorrelation`，并将两个自旋的乘积与同一个元组矩对齐。
* [共同的零场见证](lean/PrefixRev229Control.lean)从 `criticalState_nonempty`、`free_limits`、`direct`、`Static.actual` 得到自由态与空间比较。输入的增长幂小于 1，故对 $R/a\ge1$ 可用一次幂代替。正边界中心通过 `Window.plus_mean` 和同一个 `Line.average` 对齐。[本地读法](lean/PrefixRev229Geometry.lean)保留了 $r+1$ 的半径偏移。
* [严格衰减见证](lean/PrefixRev229FastExport.lean)保留 `Static.fast` 的严格 $d>1$。通过 $R^d=\exp(d\log R)$ 的读法，[在本地实数上](lean/PrefixRev229FastRead.lean)推出 $\log P\le-d\log2<-\log2$。对两处读出的自由矩函数，使用同一有限盒极限的唯一性。这一步避免把不同证明中的临界态随意拼接。

## 核心比较

取 $R\ge1$，令 $B=C^2+C/m_1$，校准场取为
$$
 h_R=\frac{1}{R^3m_R}.
$$
[两侧比较](lean/PrefixRev229Sandwich.lean)给出
$$
\frac{m_R}{54C^2}\ \le M(K_c,h_R)\ \le (2C+1880 B^2)m_R .
$$
两个常数都和半径无关。

### 上界怎样保留半径

取 $U=BRm_R$。由 [空间比值](lean/PrefixRev229Coord.lean)，$U\ge1$，且 $(r+1)c_r\le U$ 对 $0\le r<R$ 同时成立。[原库的两窗比较](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/FieldPatch/Geometry.lean)用两个互不相邻的条件区域将远点二点相关控制在 $c_r^2$ 以内。对距离为 $n+1$ 的壳，$n\ge1$ 时选择 $r=\lfloor(n-1)/2\rfloor$，故 $(n+1)^2$ 乘相关至多 $9U^2$。$n=0$ 单独用相关不超过 1。每壳恰有 $24(n+1)^2+2$ 个点，所以[对整个球求和](lean/PrefixRev229Radial.lean)得到 $(234R+1)U^2$ 的上界。

将这个总和代回[场的局部变化](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/FieldPatch/Variation.lean)，先取压强极限，再用 $M(h)\le2W(2h)/(2h)$，得到
$$
 M(h)\le 2c_R+8h(234R+1)U^2.
$$
代入 $h_R$，两个项均为 $m_R$ 的有界倍数。[场变分与压强](lean/PrefixRev229Patch.lean)

### 下界为什么需要保留连通项

在边长 $N$ 的有限环面引入辅助自旋，把场项变成到辅助顶点的键。保留自由盒内两端完整落在盒中的正向键。开盒的负向外边界项为零。[逐键核对](lean/PrefixRev229Link.lean)与[交换两份样本的内区自旋](lean/PrefixRev229Swap.lean)证明盒外及辅助自旋的倍数在归一化时精确抵消。[格边单调性](lean/PrefixRev229EdgeExpect.lean)使有场环面的原始二点相关至少等于开盒相关。对连通项仍须减掉 $M_N^2$。[辅助自旋消去](lean/PrefixRev229Ghost.lean)

选取 $x\in\{0,\ldots,R-1\}^3$。MMS 下界与尺度比给 $\langle\sigma_0\sigma_x\rangle\ge m_R^2/(9C^2)$。先固定 $R$，对这有限多个 $x$ 取同一个足够大的开盒，使其二点期望都至少为 $z=m_R^2/(18C^2)$。嵌入边长更大的环面，$R^3$ 个点没有重叠。由其他连通项的非负性，
$$
 \partial_h M_N(K_c,h)\ge R^3\{z-M_N(K_c,h)^2\}.
$$
在 $[h/2,h]$ 积分并用 $M_N$ 的单调性。将上端磁化换成正场压强的右割线，以固定步长取 $N\to\infty$，之后才令步长趋零。得
$$
 hR^3(z-M(h)^2)\le2M(h).
$$
在 $h=h_R$ 处，若 $M(h_R)\le m_R$，则 $z\le3m_R M(h_R)$，得到声称的下界。若 $M(h_R)>m_R$，下界直接成立。[求和](lean/PrefixRev229Group.lean) · [正场积分](lean/PrefixRev229Integrate.lean) · [进入体极限](lean/PrefixRev229Bulk.lean)

## 从特殊场推广到所有正场

令 $R=2^k$。轴向倍比的对数作 Cesàro 平均，得到
$$
 \frac{\log m_{2^k}}k\longrightarrow\frac{\log P}2,\qquad
 \frac{\log h_{2^k}}k\longrightarrow-3\log2-\tfrac12\log P.
$$
第一个极限由双侧比较也适用于 $\log M(h_{2^k})/k$。第二个极限严格为负，因为 $h_{2^k}\le B/2^k$。[取斜率](lean/PrefixRev229Rates.lean) · [分母非零](lean/PrefixRev229Negative.lean)

对任意充分小的 $h>0$，找第一个 $h_{2^{k+1}}\le h$ 的下标，此时 $h<h_{2^k}$。$k$ 随 $h\downarrow0$ 趋于无穷。以 $k$ 同时归一化 $\log h$、$\log M(h)$，利用压强凸性给出的 $M$ 单调性各自夹逼，最后相除。这一步没有要求采样场单调，也没有要求相邻整数行在各自的根上同序。[首次跨越](lean/PrefixRev229Locate.lean) · [任意场](lean/PrefixRev229Fill.lean) · [指数](lean/PrefixRev229Isotherm.lean)

严格上界 $P<1/2$ 给 $q>1/5$。[ABF](Abf229.md) 的三次不等式给 $q\le1/3$，后者没有用到能量指数存在。[区间证明](lean/PrefixRev229PowerInterval.lean)

## 专栏里哪些读数可以直接使用

令 $j\ge1$，$h_j=e^{-j}$，$L_j=1+\lceil24/h_j^2\rceil$，$S_L$ 是[上游有场截断和](https://github.com/NERV-WMY/ising-cubic-field-lean/blob/93efa9a5d6129f183543f23168044723d714f018/Cubic/FieldSeries.lean)。`Rev229.actualReadout` 给出
$$
 -\frac1j\log\frac{S_{L_j}(K_c,h_j)-S_{L_j}(K_c,0)}{h_j}\ \longrightarrow q .
$$
[代码](lean/PrefixRev229Readout.lean)中从 $j-1$ 起编号。$\log$ 使用 Lean 的实对数定义。[原库的 `probe_log_error`](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Critical/Resolution.lean) 与 `field_lower` 给 $0<h<1$ 时的探针严格为正，故每个 $j\ge1$ 都可取通常意义的对数。这里仍以真正的 $K_c$ 为输入，截断规模随 $j$ 指数增长。没有得到计算指定小数位数所需的步数。

对所有 $0<h\le1$，从[原有的场变分界](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/FieldPatch/Result.lean)与[正边界中心估计](Center229.md)还能直接得到一个较粗的全区间界
$$
M^5\le D h,\quad h^4\le D A^5,\quad W^5\le D h^6,\quad (W/A)^5\le D^2h^2 .
$$
同一个 $D>0$ 可用，与外场无关。[五次幂](lean/PrefixRev229Fifth.lean) · [能量和比值](lean/PrefixRev229FifthMeter.lean)

[首达温标](Match229.md)的分母间隔现在可以加强。对每个收敛子列 $b=\lim \log A/\log h$，有 $2q\le b\le1-q$ 及 $1+q-b>2/5$。`Rev229.actualResidual` 对作者的热标度公式取 $u=1+q$，保留 $b$ 的存在性与具体可观测量的 `Matches`。不能据此宣布比热指数已严格求出。

## 如何复核

[核验包](packages/isotherm.zip)含 43 个模块的编译依据、相同源文件、5 个直接应用式、空内核驱动、依赖清单和结果。依赖于[四库核验包](packages/upstream.zip)、[专栏](packages/columns.zip)、[场能量](packages/energy.zip)、[ABF](packages/abf.zip)和[上一组合成](packages/center.zip)。大体积的工具链、上游仓库和发布的证明流另取。

* `Rev229.actualIsotherm`、`actualReadout`、`actualResidual`、`actualMeter`、`actualFree` 的[直接应用源文件](lean/CriticalField229.lean)可在内存足够的机器统一编译。本机对 43 个支持模块逐个用 Lean 4.33.1 和 `--trust=0` 严格编译。没有在同一前端会话里同时加载两套大库。
* 合成时由 `ApplicationField229.lean` 编码[相同五个常量应用](lean/CriticalField229.lean)，作为待检数据。`SplitClosure.lean` 从零环境递归重放类型、证明值和依赖。检查 135 个支持目标和 5 个应用，覆盖 259,600 个可达声明。140 项全部匹配，只涉及 `propext`、`Classical.choice`、`Quot.sound`。独立记录见 `rel-critical/checked/logs/Split.IsoReplay.log`。上述数量与此前核验重叠，不能相加。
* 这里验证的是右导数和探针的等温指数。这个论证使用了上游的零场空间估计，无法仅凭有限批整数系数完成。
