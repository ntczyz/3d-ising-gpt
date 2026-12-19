# 从自旋构型到算术级数

**简体中文** · [English](Derivation.en.md)　|　[核验结论](README.md) · **推导与假设** · [数值复核](Numerics.md) · [复验步骤](Reproduce.md)

本说明对照 [Li 等人的手稿](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf)。下面的 Lean 名称都可以在 [IsingPressure.lean](IsingPressure.lean) 或 [IsingCritical.lean](IsingCritical.lean) 中搜索。命名空间为 `Audit228`。首先核对作者要证明的量，再说明我们如何独立得出同一公式。

## 1　格点、归一化与负号

周期格是 $T_L=(\mathbb Z/L\mathbb Z)^3$，$V=L^3$。每个顶点沿三个正轴各出一条边。边长从 3 开始，可以排除环和重边。负自旋集合为 $S$，$b(S)$ 是两端异号的边数，$e(S)$ 是两端都在 $S$ 内的边数。于是

$$
\sum_{\langle i,j\rangle}\sigma_i\sigma_j=3V-2b(S),\qquad
\sum_i\sigma_i=V-2|S|,\qquad b(S)=6|S|-2e(S).
$$

令 $q=e^{-2K}$，$y=q^2$，$t=e^{-2|h|}$，并记

$$
 Q_L(t,y)=\sum_S t^{|S|}y^{b(S)/2},\quad
 H_L(t,y)=\sum_{S\ni o} t^{|S|}y^{b(S)/2}.
$$

$H_L$ 表示固定根点为负的分子，与论文的对数导数系数 $H_m[Q]$ 区分。整体翻转自旋后 $Z_L=\exp((3K+|h|)V)Q_L$。这一步固定了耦合常数、外场和体积的归一化。Lean 中见 `cubicZ`、`torCount`、`normalizedZ`、`cutEqual` 与 `cutHalf`。

平移不变性给出 $V H_L=t\partial_t Q_L$。由于 $Q_L(0)=1$，比值 $H_L/Q_L$ 在原点作形式展开时只需整数加乘。若 $r_i$ 是按重数计算的根，则

$$
 G_m=-[t^m]\frac{H_L}{Q_L}
 =-\frac mV[t^m]\log Q_L
 =\frac1V\sum_i r_i^{-m}\qquad(m\ge1).
$$

特别地 $G_1=-y^3$，负号与式（3.30）一致。Lean 中 `pinDeriv` 负责根点与整体之间的换算，`markThread`、`markValue` 和 `directCorrect` 处理重根也适用的多项式等式。

## 2　为什么任意一阶会在有限体上稳定

论文利用删除顶点后的占据比，证明第 $m$ 阶只看半径 $m-1$ 的邻域。独立机证用另一种换位法。设 $L,M>2m$，在两格上各选一组负自旋 $S,T$，满足 $|S|+|T|=m$。把两个根点都平移到 $(m,m,m)$，在共同区域中用最大坐标距离分层。

* 半径 $0,1,\ldots,m$ 有 $m+1$ 层。两个构型合计至多占用 $m$ 层。取同时为空的最小半径 $r$。
* 交换距离严格小于 $r$ 的两个内部构型。两组负自旋的并集不变，故再做一次会选择同一半径并复原。
* 最近邻边无法跳过空层。内部边贡献成对交换，与空层相接的边也是如此。外部边不变。边长恰为 $2m+1$ 时，跨周期边的两端在最外层或其外，仍满足上述比较。因而总负自旋数和总割边数均不变。
* $r>0$ 时根点是否占据随内区交换。$r=0$ 时两边根点都未占据。因此
  $[t^m]\bigl(H_L Q_M\bigr)=[t^m]\bigl(Q_L H_M\bigr)$。

对所有 $j\le m$ 应用同一论证，再利用两个常数项都是 1，得到比值系数逐阶相等。Lean 中的 `hole`、`occupiedCross`、`periodicAligned`、`pinCross`、`torNewton`、`stableTable` 把这个论证接到了真实周期格。它消除了先假定无限体稳定的循环。

## 3　构造整数系数，保留温度

固定要计算的 $n$，可选 $L=2n+3$，写 $Q_k=[t^k]Q_L$、$H_k=[t^k]H_L$。执行

$$
 U_{0,k}=H_{k+1},\qquad
 U_{j+1,k}=U_{j,k+1}-U_{j,0}Q_{k+1},\qquad
 G_{j+1}=-U_{j,0}.
$$

每一次都减去当行常数项乘以 $Q_L$，再把余下的系数前移一位。计算 $G_1,\ldots,G_n$ 只用 $j+k<n$ 的三角区域。`zStep` 是 $\mathbb Z[y]$ 上的实现。因为 $b(S)/2\le3|S|$，逐次有 $\deg G_j\le 3j$。

把 $Q_L$ 的零点投影到 $\lambda_i=(1+\operatorname{Re}r_i)/2$。有限体 Lee–Yang 圆定理给出 $|r_i|=1$，正实点 1 不可能是根。因此 $0\le\lambda_i<1$。机证复用第 192 轮的 `Yang192.unit`，连同其来源合在主文件里。`torSplit` 用代数基本定理处理所有重数。对 $m_{L,n}=V^{-1}\sum_i\lambda_i^n$ 展开 $(2+r_i+r_i^{-1})^n$，共轭幂配对后，正好得到式（4.26）

$$
 \frac{4^n}{2}m_{L,n} =
 C_n(y)=\frac12\binom{2n}{n}+
 \sum_{j=1}^n\binom{2n}{n+j}G_j(y)\qquad(L>2n).
$$

由稳定性，左侧不再随 $L$ 改变，记相应矩为 $m_n$。中央二项式除以二是整数。`momentNewton` 和 `numeratorExact` 证明此等式，`numeratorDegree` 给出次数至多 $3n$。

**任意阶整除有一个简短的独立证明。** 对这个固定体积，每个 $\lambda_i\le \sum_j\lambda_j=V m_1$。因而

$$
 0\le C_n(y)\le (2V C_1(y))^n,\qquad 0\le y\le1.
$$

在 $y=1$，$Q_L=(1+t)^V$，全部 $\lambda_i$ 为零，故 $C_1(1)=0$。固定 $n$ 后 $V$ 只是常数，所以 $C_n(y)=O((1-y)^n)$。在整数多项式环逐次除以首一因式 $y-1$，每次都用单侧连续性证明余数为零，再恢复符号。这给出

$$
 C_n(y)=(1-y)^nP_n(y),\qquad P_n\in\mathbb Z[y],\quad \deg P_n\le2n.
$$

这与 PDF 第 30 至 31 页的定理 4.4 一致。证明不需要跟踪单个根随温度如何分裂，也不需要 $P_n$ 的每个系数非负。Lean 中见 `valueBound`、`dividesRate`、`numeratorDiv`、`palEq`、`palDegree`、`intSeries`。原稿也注明了这个整除现象的历史来源，参见 [Bessis、Drouffe、Moussa](https://doi.org/10.1088/0305-4470/9/12/015) 和 [Moussa 的矩问题](https://www.numdam.org/item/AIHPA_1983__38_4_309_0/)。

## 4　为什么能到达零场和临界温度

令 $u=\tanh |h|$，$w=1-u^2$。取模平方时每个根只计一次，于是

$$
 \left(\frac{Q_L(t,y)}{(1+t)^V}\right)^2
 =\prod_i(1-w\lambda_i),\qquad
 \psi_L=3K+\log(2\cosh h)-\frac12\sum_{n\ge1}\frac{m_{L,n}w^n}{n}.
$$

平方产生前面的 $1/2$。若 $V$ 为奇数，可能多出根 $-1$，对应 $\lambda=0$，贡献为零。零场 $w=1$ 在每个有限体仍满足 $w\lambda_i<1$。这只解决有限格，交换无限体极限还需要与 $L$ 无关的估计。

磁化每自旋至多为 1。用 $Q_L$ 在非负 $t$ 上单调和上式的对数导数，得到 $u V^{-1}\sum_i(1-w\lambda_i)^{-1}\le1$。对各阶分别取 $u=1/\sqrt{n+1}$，利用

$$
 x^n(1+n(1-x))\le1,\qquad
 1-wx=u^2(1+n(1-x)),\quad 0\le x\le1,
$$

便有 $0\le m_{L,n}\le1/\sqrt{n+1}$。这个界同时适用于稳定矩。固定 $N$，前 $N$ 项在 $L>2N$ 时一致。有限体与无限级数的尾部都在 $[0,w^{N+1}/\sqrt N]$ 内，故可先令 $L$ 增大，再令 $N$ 增大。整个过程无需假设临界点光滑或指定临界指数。

主证明的关键入口依次为 `foldedRoots`、`spinBound`、`momentBound`、`tailEstimate`、`squeezeMoments`、`pressureLimit`、`itemEqual`、`exactSolution`。其中 `L+3` 遍历所有边长至少为 3 的周期立方格。`entry n k` 的定义由有限集合、整数多项式和除法组成。Lean 文件含非计算段，系数的有限定义与可高效执行的算法须分别评估。

## 5　自发磁化和临界温度

对固定的 $K\ge0$，在 $h>0$ 令 $u=\tanh h$，$w=1-u^2$，$m_0=1$。此时 $w<1$。逐项求导有局部几何级数控制，得到

$$
 \partial_h\psi(K,h)=u\sum_{j\ge0}m_j w^j,\qquad
 m_{\rm sp}(K)=\lim_{h\downarrow0}\partial_h\psi(K,h)=\inf_{h>0}\partial_h\psi(K,h).
$$

第二个等号来自凸性。先把每个构型的权重除以配分函数，对归一化指数用凸性，再对构型求和得到 $\log Z_L$ 凸。取体积极限保留凸性，正场导数非负且单调。`pressureDerivative`、`convexPressure`、`zeroFieldLimit` 没有预设磁化的临界行为。

设 $X_N=\sum_{j=0}^N m_j$，取 $u_N=1/\sqrt{N+1}$。对 $0\le x\le1$ 直接相乘可证

$$
 \frac1{1-(1-u_N^2)x}\le\sum_{j=0}^N x^j.
$$

先在足够大的同一个有限体上对所有根平均，允许左侧几何和截断在任意阶 $M$，再令 $M$ 趋于无穷，即得 $m_{\rm sp}\le u_N X_N$。Lean 中对应 `compareWindow`、`magCutoff`、`magnetBound`。另由 $m_j$ 单调不增，有 $m_{\rm sp}\le ru+m_r/u$。当 $m_{\rm sp}>0$ 代入 $u=m_{\rm sp}/(2r)$ 即得 $m_{\rm sp}^2\le4r m_r$。零值情形显然成立，见 `magneticSquare`。

### 式（8.3）的外部输入

* 取 $0<K_c<\infty$。有序相满足 $1-(K_c/K)^2\le m_{\rm sp}(K)^2$。这是 `sharp` 的内容。依据是 [Duminil-Copin 与 Tassion 定理 2.1](https://arxiv.org/pdf/1502.03050#page=9) 和[勘误](https://doi.org/10.1007/s00220-018-3118-8)。把文献的正相磁化识别为零场右导数，是使用该物理输入时的常规衔接。
* 对 $0\le a<K_c$，存在 $B,\delta$，使 $0\le K\le a$、$0<h<\delta$ 时 $\partial_h\psi\le B\tanh h$。这就是 `regularBelow`。由 [Ott 推论 1.4](https://arxiv.org/pdf/1905.12928#page=5) 的联合解析性、场反演对称性和紧性得出，$K=0$ 附近也可用高温展开。这里只需要亚临界紧区间上的有界性。

从这两个命题到式（8.3）已在 [IsingCritical.lean](IsingCritical.lean) 中证明。外部命题作为 `criticalRecovery` 的显式参数出现。公理检查通过并不意味着这些参数已有无条件的 Lean 证明。

在 $X_N^4\le N+1$ 处，磁化上界给出 $m_{\rm sp}^2\le1/\sqrt{N+1}$，从而

$$
 K\sqrt{1-(N+1)^{-1/2}}\le K_c.
$$

$K=0$ 时 $X_N=1$，$K$ 足够大时上述不等式失败，因此连续性给出正阈值根。闭性给出最小正根 $K_N$，等价于最大的 $y_N=e^{-4K_N}$。任意阈值根的上极限都至多为 $K_c$。反过来，固定 $a<K_c$，`windowBound` 利用非负级数的有限部分和及正场响应界，给出 $X_N\le B$，排除了根一直留在 $[0,a]$ 内。于是 $K_N\to K_c$，并且

$$
 U_N=\min_{1\le n\le N}\frac{1}{K_n\sqrt{1-(n+1)^{-1/2}}}
 \quad\text{单调下降到}\quad 1/K_c=k_BT_c/J .
$$

这里完全没有用 $X_N$ 随 $K$ 单调的假设。

### 式（8.8）另一条极限

令 $y_c=e^{-4K_c}$。在 $K>K_c$ 上，用指数函数的凸性和 `sharp`，得到 $y_c-y\le1-(K_c/K)^2\le4r m_r(y)$，见 `fieldFloor`。以下为纸面复核。代 $r=n^2$，令 $I_n=\int_0^1y^n m_r(y)\,dy$，逐项用 Beta 积分有

$$
 4(r+1)(n+1)(n+2)I_n
 =\frac{8(n+1)(n+2)}{4^r}\sum_{k=0}^{2r}
 \frac{a_{r,k}}{\binom{r+n+k+1}{r+1}}=\widehat y_n^{\,n+2}.
$$

系数 $r+1$ 与分母下标 $r+1$ 必须一起出现。把逐点下界乘以 $y^n$ 从 0 积到 $y_c$，得 $y_c^{n+2}\le4r(n+1)(n+2)I_n$。反向估计要用更强的亚临界解析性。在 $y\ge y_c+\epsilon$ 上，关于 $w$ 的母函数在 1 附近有公共解析邻域，非负系数保证 $m_r\le C_\epsilon(1+\delta)^{-r}$。在其余区间用 $m_r\le1$。开 $n+2$ 次方后，多项式因子消失，$r=n^2$ 使指数项也消失。故 $\widehat y_n\ge y_c$ 且极限是 $y_c$。最初几项可以大于 1。

## 6　其余关键论证的纸面核对

**迹和范数（PDF 第 17 至 20、32 页）。** 顶点次数 $d\le6$，顶点选项为 $s\in\{0,1\}$，邻边在该端选中的次数为 $p$。指数为 $p-ds$。七次单位根平均只保留 7 的倍数，而 $|p-ds|\le6$，于是邻边选择必须和顶点一致。孤立点的两个选择都合法。对全部 $m$ 次单位根旋转 $t$ 后相乘，对数中只留 $m$ 的倍数次。求 $t^m$ 系数时指数展开只有线性项参与，故式（3.19）没有额外的 $m$。最后在 $y$ 方向用 $2n+1$ 个相位可分离从 0 到 $2n$ 的指数。主 Lean 证明直接用有限配分多项式和整数长除法绕过这些中间表示。精确对照见 [Trace228.log](Trace228.log)。

**斜平面（PDF 第 42 至 46 页）。** 整数坐标变换 $(\ell,i,j)\mapsto(-i,-j,\ell+i+j)$ 行列式为 1。每点向下恰有三个邻点，活动度为 $t\prod_{d\in\{0,e_1,e_2\}}[y+(1-y)n_{i+d}]$。在 $|t|\le1/32$ 的区域，范数估计 $7e^{1/4}/32<1/3$ 使条件概率展开收敛。移位后的系数范数再获得 $1/2$ 因子。有限支持近似和正传递矩阵上下界用于识别压强。这个压缩性只对高场小圆盘成立，零场需另用唯一性与收敛论证。

**磁化渐近（PDF 第 58 至 59 页）。** 正场公式使 $\sqrt{1-w}\sum_{j\ge1}m_jw^j\to m_{\rm sp}$。正极限时 Karamata 定理给出部分和除以 $\sqrt n$ 趋于 $2m_{\rm sp}/\sqrt\pi$。零极限时取 $w=e^{-1/n}$ 并直接上估部分和即可。用矩的单调性比较相邻比例区间的平均值，得到 $\sqrt{\pi n}\,m_n\to m_{\rm sp}$。代回零场余项产生 $\sqrt{\pi N}(\psi_N-\psi)\to m_{\rm sp}$。在临界点另用[自发磁化连续性](https://arxiv.org/pdf/1311.1937) 才能加强到小 $o$。

**比热指数（PDF 第 61 至 63 页）。** 式（8.10）假设正幅度的幂律发散。压强斜率有界迫使 $0<\alpha<1$。二阶差分消掉仿射项，三次取值的截断总误差至多 $2/\sqrt N$，因为三项误差均在同一个单侧区间。另加温标替换误差至多 $12|K_N-K_c|$。先固定步长取 $N\to\infty$，再缩小步长，才能恢复指数。式（8.12）、（8.13）不能独立证明幂律本身。

**微分超越性（PDF 第 54、82 至 89 页）。** 正边界低温展开中，半割边数为 $s$ 的有限集合体积至多为 $\phi(s)=(s/3)^{3/2}$。当 $s=3\ell^2$，边长 $\ell$ 的立方体达到等号。对数里的非线性乘积因严格凸性达不到最高次，故该首项保留下来。若存在最小总次数微分关系，取偏导后首个非零的 $y$ 阶将给出固定非零线性算子。该算子作用于最高次项，首系数是次数的非零下降阶乘组合，只可能在有限多个次数上消掉。其余项的次数至多 $\phi(s-1)+O(1)$，与无界的相邻差矛盾。再通过有限个级数列的非零小行列式，可将结论传给固定超越数 $y$ 的外场变量。

这一步没有给出任意代数 $y$ 的结论，也无法直接固定 $h=0$。例如 $(\xi-(1-y)/4)F(\xi,y)$ 在固定超越 $y$ 时仍可微分超越，沿零场曲线却恒为零。附录 G 明确承认这一限制。第 6.8 定理只排除满足文中关于角积分、代数函数与解析分支条件的表示。

**降维（PDF 第 77 至 81 页）。** 各向异性情形令 $K_3=0$，配分函数按平面分解，归一化后的 Newton 和逐阶等于二维结果。零场再借助已知 Onsager 公式求和。四维到三维同理，最高度数变为 8，投影需 9 个相位。降维检查支持归一化的正确性，尚不能反过来只用二维解求出层间耦合不为零时的有限闭式。


[返回核验结论](README.md) · [数值复核](Numerics.md) · [复验步骤](Reproduce.md)
