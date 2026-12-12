# 第 159 轮　负场消元点给出正场 Perron 根的双边读数

对任意固定正 $K$，记 $t=\tanh K$。本节把 [第 158 轮](Words158.md) 的一位有符号消元与一组一阶响应结合。负场点只用于计算，最后的 Perron 根仍对应真实正权。节点数由首位的邻居种类决定。取重复节点时还可用矩阵乘法计算。

## 负场点与删行

$C=C_n$ 是自由角矩阵，$n\ge1$。真实外权 $W=\operatorname{diag}(w_c)>0$。按头部某一自旋 $i$ 的正负排列，记 $W=\operatorname{diag}(F,G)$，$F,G$ 各为 $m$ 阶，$2m=\dim C$。写
$$S=\sqrt W C\sqrt W=\begin{pmatrix}A&B\\B^\mathsf T&D\end{pmatrix},\qquad
f_z(\lambda)=\det(I-z\operatorname{diag}(I,\lambda I)S).$$
$S$ 与 $M_c=WC$ 相似。由角矩阵递推，$C$ 及 $S$ 对称严格正定且逐项正。令 $\alpha=\lambda_1(S)$，$z_*=\alpha^{-1}$，$z_0=\lambda_1(A)^{-1}>z_*$。本节只在 $0<z<z_0$ 计算。

[Words158Split](Words158Split.lean) 的分解给
$$f_z(\lambda)=p q\,\det(I-z(F+\lambda G)L),\quad
L=s^2P(I-ztFP)^{-1}+r^2Q(I+ztFQ)^{-1},$$
其中 $r=(1+t)/2,\ s=(1-t)/2$，$p,q$ 为两个母因子，$P,Q$ 由头部内点固定正负求和得到。$P,Q$ 严格正定，因为它们的直和与 $C$ 以可逆矩阵合同。又 $r^2P+s^2Q=tP+s^2(P+Q)\succ tP$，所以 $z<z_0$ 时两个逆都存在。

定义 $b_j$ 为 $F_{kk}/G_{kk}$ 的不同取值。它们只看该位的局部环境，
$$b_j=\exp\!\big[2K(c_i+\textstyle\sum_{a\sim i}\sigma_a+
     \mathbf1_{n\ge2}\sigma_{\text{下一行 }i})\big].$$
横向自环不计，非自环重边逐条计。简单图上不同值最多 $\deg(i)+1+\mathbf1_{n\ge2}$ 个。在 $\lambda=-b_j$ 时，$E=z(F-b_jG)$ 的相应一类对角元为零。把其余下标记为 $U$，有
$$L(I-EL)^{-1}=L+L_{:,U}(I-E_U L_{UU})^{-1}E_U L_{U,:}.$$
故响应
$$T_z(b)=-\left.\partial_\lambda\log f_z(\lambda)\right|_{\lambda=-b}
 =\operatorname{tr}\big[zG L(I-z(F-bG)L)^{-1}\big]$$
只需余下子块的逆。即使被删的行也须计入最后的迹。另用 $b_0=0$，这次保留全 $m$ 阶。没有对 $2m$ 次行列式逐项插值。

## 反馈谱与单次证书

在 $A$ 块先消元，
$$f_z(\lambda)=\det(I-zA)\det(I-\lambda U_z),\qquad
U_z=zD+z^2 B^\mathsf T(I-zA)^{-1}B.$$
设 $U_z$ 的本征值按降序为 $\mu_1,\ldots,\mu_m$，严格正。$U_z/z$ 随 $z$ 按半正定序不减，故 $\mu_1(z)$ 严格递增。$z=z_*$ 时正好 $\mu_1=1$。当 $z\uparrow z_0$，$B$ 的每项为正保证与 $A$ 的主向量有非零耦合，因此 $\mu_1\to\infty$。有
$$
\mu_1\le z\alpha\le1\quad (z\le z_*),\qquad
1\le z\alpha\le\mu_1\quad (z\ge z_*).
$$

选 $J\ge1$ 个不同正消元点 $b_1,\ldots,b_J$。由
$$T_z(b)=\sum_i\frac{\mu_i}{1+b\mu_i}$$
和差商递推可得
$$N_j=(-1)^j\prod_{\nu=1}^j(1+b_\nu)
 [0,b_1,\ldots,b_j]T_z=\sum_i h_j(\mu_i),\qquad
 h_j(x)=x\prod_{\nu=1}^j\frac{(1+b_\nu)x}{1+b_\nu x}.$$
[Words159.at_zero](Words159.lean) 精确验证该消去式。令 $N=N_J,\ E_0=N_{J-1}$，
$$L_*=\frac{N}{(1+b_J)E_0-b_J N}.$$
分母严格正，将 $L_*$ 展开即为 $\mu_i$ 的加权平均，权重正比于 $\mu_i^J/\prod_\nu(1+b_\nu\mu_i)$。因而 $L_*\le\mu_1$。当 $\mu_1\ge1$ 时 $N\ge\mu_1$。由此只需在一个 $z$ 处采样就有
$$\boxed{\min(1,L_*)\le z\alpha\le\max(1,N).}$$
[Words159Bound.certificate](Words159Bound.lean) 证明上述标量判据。若选 $N_J=1$ 的唯一正根 $z_L$，立即得到 $L_*/z_L\le\alpha\le1/z_L$。特别地，无须预先知道余谱。

为避免近节点差商的相消，还可在已删行的逆里保留整个响应矩阵
$$R_b=\sqrt{zG}\,L(I-z(F-bG)L)^{-1}\sqrt{zG}
    = U_z(I+bU_z)^{-1}.$$
后一等式由在负号块作任意对角改动的块消元，或从 $R_0=U_z$ 的连续更新得到。所有 $R_b$ 可交换，所以
$$N_J=\operatorname{tr}\!\left[R_0\prod_{\nu=1}^J(1+b_\nu)R_{b_\nu}\right].$$
此式允许重复节点。例如只用一个删行点 $b$，对 $((1+b)R_b)^J$ 可用二进制乘方。$b$ 越小，$x<1$ 的副模式抑制越好；删行最多的点可能不同。重复节点时直接使用 [trial](Words159Bound.lean)，不用要求节点互异的差商版。这个稳定公式仍然涉及半阶矩阵运算，与在同一 $U_z$ 上直接做矩阵幂相比，未证明时间复杂度优势。

## 两次定根和实耦合误差

$N_J(z)$ 严格递增，端点为零和无穷大。另取 $N_J=N_{J-1}$ 的任意正根 $z_U<z_0$。这样的根必存在，因为
$$N_J-N_{J-1}=\sum_i h_{J-1}(\mu_i)\frac{\mu_i-1}{1+b_J\mu_i}.$$
在 $z<z_*$ 时各项严格负。趋于 $z_0$ 时首项趋于正无穷，其他项的负部有界。于是 $z_L\le z_*\le z_U$。记 $H_J=\prod_\nu(1+b_\nu)$ 和 $\lambda_i=\lambda_i(S)$，则
$$\boxed{
1-z_L/z_*\le H_J\sum_{i\ge2}(z_L\lambda_i)^{J+1},\qquad
z_U/z_*-1\le H_J\sum_{i\ge2}(z_U\lambda_i)^J.}$$

证明取 $0<x\le1$。由 $I-zA\succ0$ 的合同消元，$\#\{\mu_i>x\}$ 是 $zS-\operatorname{diag}(I,xI)$ 的正惯性指数，故不超过 $\#\{z\lambda_i>x\}$。这给 $\min(\mu_i,1)\le z\lambda_i$。在下根处 $h_J(\mu_1)\le\mu_1$，其余用 $h_J(x)\le H_J x^{J+1}$。在上根处首项对差的贡献至少 $(\mu_1-1)/(1+b_J)$，负项只能来自 $\mu_i<1$，负部至多 $H_{J-1}\mu_i^J$。[Words159Error](Words159Error.lean) 的 lower_error 和 upper_error 给出以此比较及穿越条件为前提的完整标量估计。

## 固定尺寸的高温首项

以下为书面展开。固定 $n\ge1$、含 $w$ 个点的有限简单横图，$K\downarrow0$，$J$ 固定。将 $C_n(0)$ 的共同常数因子除去。角矩阵的零阶为全 1，一阶为零。二阶中带外自旋的项只能是上边与左边各用同一头部内点的一条边。其他项若存在仅改动共同常数。因此以 $h_a$ 表示第 $a$ 个头部自旋在所有边界字上的取值向量，
$$C_n(t)\propto \mathbf1\mathbf1^\mathsf T+t^2\sum_{a=1}^w h_a h_a^\mathsf T+O(t^3).$$
两侧再乘物理对角外权的平方根 $\sqrt W$。首项随 $t$ 变化仍为秩一。置 $x=z\alpha$，在 $x=1$ 附近，$t=0$ 时反馈首根为 $x/(2-x)$。负块上被分组的一个头部自旋成为常数，其余 $w-1$ 个字符相互正交且垂直于常数。投影到首项秩一向量的正交补后，$B^\mathsf T(I-zA)^{-1}B$ 中只含一个二阶修正因子的项都被另一侧秩一因子消去。每个剩余字符在半边界上的平方范数为全字空间的一半。因此 $x=1$ 时恰有 $w-1$ 个副值以 $t^2/2$ 起步，其余为 $O(t^3)$。

所有 $b_\nu\to1$，故 $N_J(z_*)-1=(w-1)t^{2J+2}/2+O(t^{2J+3})$。在 $t=0,x=1$，$N_J$ 对 $x$ 的导数为 $J+2$，$N_J-N_{J-1}$ 的导数为 1。对邻近的两根作隐式展开可得
$$1-z_L/z_*=\frac{w-1}{2(J+2)}t^{2J+2}+O(t^{2J+3}),\qquad
 z_U/z_*-1=\frac{w-1}2t^{2J}+O(t^{2J+1}).$$
这不提供对体积一致的无隙结论。

## 数值与机械验证范围

[Words159Check.py](Words159Check.py) 在路径横图用删行后的负场一阶响应及差商做两次定根，再直接求 $S$ 与 $U_z$ 的本征值核对。矩阵先按最大行和等比例缩放，故相对误差不变。[20 组浮点记录](Words159Check.json) 中两种 $N$ 计算的最大绝对差约 $2.5\times10^{-12}$。下表取 $w=4,n=2$ 的一个内点。全矩阵 256 阶，零点响应需 128 阶，四个负场响应分别使用 112、80、80、112 阶。小于数值误差的差值不能作为严格精度保证。

| $t$ | $1-z_L/z_*$ | $z_U/z_*-1$ | 单次证书宽 $1-L_*$ |
|---:|---:|---:|---:|
| 0.15 | 2.93e−9 | 6.33e−7 | 1.63e−6 |
| 0.25 | 1.25e−6 | 6.61e−5 | 3.14e−4 |
| 0.50 | 2.19e−10 | 3.99e−8 | 2.59e−5 |

三件 Lean 4.8 源码的同名日志仅列标准公理。形式化范围是有限标量差商递推、单点证书与谱矩界。矩阵分块到反馈谱、惯性比较、根的连续性和高温阶数使用以上书面证明。

