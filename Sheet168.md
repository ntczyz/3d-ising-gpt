# 第 168 轮　平面相位求和与四自旋模型

沿用 [Phase167](Phase167.md) 的周期格、端口与相位约定。粗格尺寸为 $m\times n\times p$，三边均至少为 2，每个粗格点有 $A,B$ 两块。只考虑原标签在 $B$ 块、对偶标签在 $A$ 块，且各非零标签都是 $(0,e_1)$ 的子族。下面允许这些标签在各自的平面内任意重叠组合，并对可行组合逐项求和。其他方向的标签、奇数对偶代表和全格公共因子不包含在本子族的求和中。

## 归一化与面内自由度

设 $t=\tanh K$，$K$ 为任意有限实数。令 $P=1+6t^2+t^4$，$M=4t(1+t^2)$，$B_0=1-t^2$。由[物理端口公式](Vacuum166.md)，从每项提出全零标签的系数 $(P^3/16)^{2mnp}$，余下权重为
$$
\alpha^{|\lambda|}\beta^{|r|}(-1)^\Phi,\quad
\alpha=M/P=\tanh(4K),\quad
\beta=B_0^4/P^2=\cosh^{-2}(4K)=1-\alpha^2.
$$
$\lambda_i,r_i$ 为第 $i$ 层两个 $n\times p$ 的二进制掩码，竖线计 1 的总数。记 $A=np$，$H=4K$，$C=\cosh H$，$J=\log C$。以下 $S$ 表示已提出上述因子的双标签和，每组标签仅计一次。

在周期平面上定义 $D=\Delta_y^+\Delta_z^+$，$D^*=\Delta_y^-\Delta_z^-$，差分均取模二。令 $R$ 为逐行逐列和均为偶数的平面掩码空间，$T$ 为总和为偶数的空间。两个差分算子均以
$$L=\{h_{yz}=a_y+b_z\}=R^\perp,\qquad \kappa=|L|=2^{n+p-1}$$
为核。事实上 $Df=0$ 时纵向相邻两行之差沿横向为常量，累加后即得该表示。其维数为 $n+p-1$，由秩及逐行逐列异或为零得 $\operatorname{im}D=\operatorname{im}D^*=R$。

## 哪些标签被计入

若仅允许 $q<m$ 个连续层有非零标签，原、对偶掩码各自恰遍历 $R^q$。若允许全部 $m$ 层，两个可行集合均为
$$\mathcal H=R^m+\operatorname{diag}(T).$$
这里 $\operatorname{diag}(T)$ 表示各层完全相同的总偶矩阵。全层的维数为 $m(n-1)(p-1)+n+p-2$。

证明必要性时，沿 $z$ 轴将共享位异或到 $xy$ 平面。每个 $A$ 块的四角标签均为零，其四个位必同为 $g(i,j)$。投影后的 $B$ 块读取 $g(i-x,j-y)$，其中 $x,y$ 为两个端口坐标。第二方向标志为零使 $g(i,j-1)+g(i-1,j-1)=0$。故 $g$ 与第一坐标无关，第一方向标志是 $g$ 的横向差分。于是 $\lambda_i$ 的行和在各层相同且总偶。沿另一轴投影同理得到列和。若留有空层，公共行列和都为零。交换两种块后，对 $r$ 也成立。

充分性可用[上轮面片](Phase167.md)逐层实现 $\lambda_i=D^*c_i$ 与 $r_i=D f_i$。各层相同的总偶掩码可另加一项实现。以原端口为例，在共享边 $A_i\to B_{i+x}$ 赋值 $a(i_2,i_3)x_2+b(i_2,i_3)x_3$，它在 $A$ 上仿射，在 $B$ 上不依赖 $x_1$。第一标志为 $a$ 沿第三轴的差分加 $b$ 沿第二轴的差分，分别附带一个可逆平移。平面连通，横纵两类相邻点对张成所有总偶矩阵。对偶端口交换两侧即可。

## 单面与开放叠层

先取第 0 层，其余为空。对任意 $r=D f$ 有 $\Phi=\lambda\cdot f$，与 $f$ 的选取无关。用所有 $f$ 替代所有 $r$ 时除以 $\kappa$。若 $\lambda\notin R$，存在某一整行或整列 $l\in L$ 使 $\lambda\cdot l=1$，平移 $f\mapsto f+l$ 使该项求和为零。所以可将 $\lambda$ 的求和延伸到所有掩码，并逐位消去，得到
$$
S_1=\kappa^{-1}\sum_f \beta^{|D f|}\prod_v(1+\alpha(-1)^{f_v}).
$$
令 $\sigma_v=(-1)^{f_v}$，$\square_v\sigma$ 为以 $v$ 起始的四个方角自旋之积。由 $1+\alpha\sigma=e^{H\sigma}/C$ 及 $\beta^d=e^{J(-1)^d}/C$，
$$
\boxed{S_1=\frac{1}{\kappa C^{2A}}\sum_\sigma
\exp\left(H\sum_v\sigma_v+J\sum_v\square_v\sigma\right).}
$$
因此每个格点磁场为 $4K$，每个方格耦合为 $\log\cosh(4K)$。两个因子各贡献一个 $C^{-1}$。

在第 $0,\ldots,q-1$ 层重复面片，$q<m$。由共享边读取法向两端，
$$
\Phi=\sum_i r_i\cdot(c_i+c_{i+1})
=\sum_i\lambda_i\cdot(f_i+f_{i-1}),\qquad f_{-1}=c_q=0.
$$
映射 $(l_i)\mapsto(l_i+l_{i-1})$ 在 $L^q$ 上可逆，故同样能用平移消去所有 $\lambda\notin R^q$ 的附加项。结果为
$$
S_q=\frac{1}{\kappa^q C^{2qA}}\sum_\sigma
\exp\left(H\sum_{i,v}\sigma_{i,v}\sigma_{i-1,v}
+J\sum_{i,v}\square_v\sigma_i\right),\qquad \sigma_{-1,v}=1.
$$
左端固定为正，右端自由。此处开放指激活层的边界，原三维格仍取周期边界。

## 全部周期层

取 $b\in T/R$ 的一套矩阵代表，令 $r_i=b+D f_i$。每个 $r$ 对唯一 $b$ 有 $\kappa^m$ 个原像。上述恒定层修正项不改变相位。原端口修正项在 $A$ 上不含 $x_1$，与对偶的双点代表相乘给正号。对偶的恒定修正与 $c_i+c_{i+1}$ 配对后沿周期求和为零。故仍有 $\Phi=\sum_i\lambda_i\cdot(f_i+f_{i-1})$，下标按模 $m$。

原标签在 $\mathcal H$ 上求和。正交补为
$$
\mathcal H^\perp=\{(l_i)\in L^m:\ \sum_i l_i\in\{0,\mathbf1\}\}.
$$
用此空间上的字符平均表示 $\lambda\in\mathcal H$ 的指示函数，逐位求和时 $f_i+f_{i-1}$ 被替换为 $f_i+f_{i-1}+l_i$。若 $\sum l_i=\varepsilon\mathbf1$，可以写成 $l_i=h_i+h_{i-1}+\varepsilon[i=0]\mathbf1$，其中 $h_i\in L$。平移 $f_i$ 即可吸收 $h_i$。每种 $\varepsilon$ 有 $\kappa^{m-1}$ 个 $l$，故
$$
S_{\rm per}=\frac{\sum_{b\in T/R}\sum_{\varepsilon=0}^1 Z(b,\varepsilon)}
 {2\kappa^m C^{2mA}},
$$
$$
Z(b,\varepsilon)=\sum_\sigma\exp\left(
H\sum_{i,v}(-1)^{\varepsilon[i=0]}\sigma_{i,v}\sigma_{i-1,v}
+J\sum_{i,v}(-1)^{b_v}\square_v\sigma_i\right).
$$
$|T/R|=2^{n+p-2}$，每个符号图在各层共用。不能在全周期时直接套用开放叠层的常数或边界。

## 条带递推与宽二闭式

在单平面把 $u,v$ 视为相邻的 $n$ 位列，$w(u)$ 是周期列上相邻位不同的次数。列传递矩阵为
$$
T_{uv}=(1+\alpha)^{n-|u|}(1-\alpha)^{|u|}\beta^{w(u+v)},\qquad S_1=\kappa^{-1}\operatorname{tr}(T^p).
$$
每列整体翻转不改变相邻列间的因子，故只需 $2^{n-1}$ 个状态。每对互补列的单列权相加。宽度 $n=2$ 时，提出每列的 2，得到
$$
U=\begin{pmatrix}1+\alpha^2&(1+\alpha^2)\beta^2\\
(1-\alpha^2)\beta^2&1-\alpha^2\end{pmatrix},\quad
S_{1,2\times p}=\tfrac12\operatorname{tr}(U^p).
$$
设 $\Delta=\alpha^4+\beta^4-\alpha^4\beta^4$。由迹为 2、行列式为 $1-\Delta$，
$$
s_0=s_1=1,\qquad s_{j+2}=2s_{j+1}-(1-\Delta)s_j,\qquad
\boxed{s_p=\tfrac12[(1+\sqrt\Delta)^p+(1-\sqrt\Delta)^p].}
$$
$p=2$ 给出 $1+\alpha^4+\beta^4-\alpha^4\beta^4$，恰是最小负相位例的四项和。

## 核验范围

* [Sheet168](Sheet168.lean) 验证 $K$ 到两个权比的变换和热权常数。[Sheet168Fourier](Sheet168Fourier.lean) 在给定平移消项条件下验证延伸求和、逐位 Fourier 消元及逐格热权相乘。[Sheet168Strip](Sheet168Strip.lean) 对给定二阶矩阵证明迹递推与闭式。几何可行集、周期扭转、从端口到模型及条带矩阵的对应依上文纸笔推导。
* 运行 python -B Sheet168.py 重建[核验记录](Sheet168.json)。脚本用 [Phase167](Phase167.py) 的原始共享端口矩阵检验可行空间维数及全部标签对的实际符号，按整数比较双标签和与正权自旋和。共 8 组，含单面、开放叠层、周期全层以及 $t=0,-2/5,1/3$。另有 6 个条带实例，宽二检验至长度 64。所有分式精确相等。
* 上述公式对指定标签子族求和。其他标签方向仍须纳入完整三维配分函数，宽二闭式的适用范围是该子族的单平面条带。

