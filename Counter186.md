# 第 186 轮　有限个代数特化可以同时丢失逆矩信息

这里给出[温度微分超越路线](Temperature186.md)的一个逻辑边界。任给有限集 $S\subset\overline{\mathbb Q}$，可以构造一族正谱，使所有 $z\in S\cup\{0\}$ 处的 $G_*(K,z)$ 同时对 $K$ 微分代数。逆矩仍有三次极阶和指定的二次修正。甚至可以同时保留附录中从真实格点导出的 $b_1-c_1$ 恒等式。

这是谱数据的反例。没有把这族谱实现成三维 Ising 格点，也没有判定真实模型的 $G(K,0)$ 是否微分代数。本文是纸笔论证。

## 1　要保留的数据

令 $t=\tanh K$。取

$$
p_*=\log 2+3\log\cosh K+P(t),\qquad
u_*=\frac{p_*'}3=t+\frac{1-t^2}{3}P'(t),\qquad v=1-u_*^2,
$$

其中 $P\in t^4\mathbb Q[t^2]$ 任意。可取 $P=0$，也可代入任意有限阶的约化压强高温截断。设

$$
W=2\sinh(2K)e^{-2p_*}=t(1-t^2)^2e^{-2P(t)}=t+O(t^3).
$$

下文只需充分小的实 $K>0$。所得谱 $\nu_*$ 支持在 $(0,1]$，记

$$
c_n^*=\int\lambda^n\,d\nu_*,\quad
b_j^*=\int\lambda^{-j}\,d\nu_*,\quad
G_*(K,z)=\int\frac{d\nu_*}{1-z\lambda}.
$$

它将满足 $c_0^*=v$，每个固定 $n$ 有 $c_n^*=t^{2n}(1+O_n(t^2))\in\mathbb Q[[t^2]]$，故 $[K^r]G_*\in\mathbb Q[z]$ 且次数不超过 $\lfloor r/2\rfloor$。每个 $b_j^*$ 在 $K=0$ 亚纯，极阶和实温增长分别为

$$
D_j=\frac{j^3}{6}-\frac{j^2}{2}+O(j),\qquad
\log b_j^*=\big(2p_*-\log(2\sinh(2K))\big)
 \left(\frac{j^3}{6}-\frac{j^2}{2}\right)+O_K(j).
$$

## 2　先构造有限谱

将 $S$ 中非零点及其全部代数共轭去重，记为 $S'$, 并置

$$
Q(X)=\prod_{\zeta\in S'}(1-\zeta X)\in\mathbb Q[X],\qquad m=\deg Q,\qquad A=\coth(2K)=\frac{1+t^2}{2t}.
$$

选 $m+3$ 个节点 $x_i=\alpha_i t^2$，其中 $\alpha_0=1$，其余 $\alpha_i$ 为互异的 $(0,1)$ 中的有理数。设

$$
f_i=t^2(x_i^{-1}-x_i)=\alpha_i^{-1}-\alpha_i t^4,\quad
\bar f=\frac1{m+2}\sum_{i=1}^{m+2} f_i,\quad
R=\frac{4t^2 A(A-u_*)}{v}.
$$

由于 $u_*=t+O(t^3)$，有 $R=1+t^2+O(t^4)$，而 $f_0=1-t^4$，$\bar f(0)>1$。故

$$
h=\frac{R-f_0}{\bar f-f_0}=\frac{t^2}{\bar f(0)-1}+O(t^4)
$$

在小正温度参数下属于 $(0,1)$。取 $w_0=v(1-h)$ 和 $w_i=vh/(m+2)$ 对 $i>0$。有限谱 $\nu_0=\sum_i w_i\delta_{x_i}$ 的质量为 $v$，并且

$$
\int(\lambda^{-1}-\lambda)\,d\nu_0=\frac{v}{t^2}\big((1-h)f_0+h\bar f\big)=4A(A-u_*).
$$

节点和权重都是 $t$ 的有理函数。因 $dt/dK=1-t^2$，在任何固定 $\zeta$ 的有限谱特化 $\sum_i w_i/(1-\zeta x_i)$ 都对 $K$ 微分代数。

## 3　加入无限谱并精确补偿

先引入正尾谱

$$
\mu=\sum_{\ell\ge2}W^{s_\ell}\delta_{y_\ell},\qquad
y_\ell=W^{2\ell^2},\qquad
s_\ell=2\left\lceil\frac{4\ell^3}{3}\right\rceil+2\ell^2.
$$

记 $B(X)=XQ(X)$。使用有理插值权重

$$
L_i(y)=\frac{B(x_i)}{B(y)}
\prod_{k\ne i}\frac{y-x_k}{x_i-x_k}.
$$

对 $F(X)=1, X, X^{-1}$ 或 $(1-\zeta X)^{-1}$（$\zeta\in S'$），$B(X)F(X)$ 都是次数至多 $m+2$ 的多项式。对这一个多项式在 $m+3$ 个节点应用拉格朗日插值并除以 $B(y)$，得

$$
F(y)=\sum_i L_i(y)F(x_i).
$$

所有出现的分母在足够小的正 $K$ 下非零。令

$$
q_i=\sum_{\ell\ge2}W^{s_\ell} L_i(y_\ell),\qquad
\nu_*=\mu+\sum_i(w_i-q_i)\delta_{x_i}.
$$

在足够小的复 $t$ 圆盘内，$y_\ell/t^2$ 一致有界，$Q(y_\ell)$ 一致远离零。乘积中的每个因子等于 $(y_\ell/t^2-\alpha_k)/(\alpha_i-\alpha_k)$。于是 $|W^{s_\ell}L_i(y_\ell)|\le C|t|^2|W|^{s_\ell-2\ell^2}$，各项在原点可去，和正规收敛。因 $\ell=2$ 起 $s_\ell-2\ell^2\ge22$，有 $q_i=O(t^{24})$，其幂级数为有理系数偶级数。有限权重 $w_0\to1$，$i>0$ 的 $w_i/t^2$ 均趋向正数，故所有修正后的权重严格为正。

插值确保 $\nu_*$ 与 $\nu_0$ 在上述各 $F$ 上有相同积分。因此在 $S\cup\{0\}$ 上特化后仍微分代数，同时 $b_1^*-c_1^*=4A(A-u_*)$。普通矩的首项来自 $x_0=t^2$。尾项为 $\sum_{\ell\ge2}W^{s_\ell+2n\ell^2}$，每一幂次只有有限项参与，给出第 1 节的有理系数与次数界。

## 4　逆矩的极阶和实温增长

尾谱第 $j$ 个逆矩为 $\sum_{\ell\ge2}W^{-E_j(\ell)}$，其中

$$
E_j(\ell)=2(j-1)\ell^2-\frac83\ell^3-\epsilon_\ell,\qquad 0\le\epsilon_\ell<2.
$$

固定 $j$ 时只有有限项可能出现极点，其余项在小圆盘内正规收敛。去掉 $\epsilon_\ell$ 后的三次式在 $\ell\ge0$ 上对 $j\ge1$ 的最大值为 $(j-1)^3/6$，取于 $(j-1)/2$。取最近整数使最大值至多损失 $O(j)$，例如以 $a=(j-1)/2$ 记，偏离 $a$ 距离 $h$ 的损失恰为 $2(j-1)h^2+8h^3/3$。因此

$$
\max_{\ell\ge2}E_j(\ell)=\frac{(j-1)^3}{6}+O(j).
$$

因 $W=K+O(K^3)$，极阶最大的尾项首系数均为正。有限部分极阶至多 $2j$，故大 $j$ 时 $D_j$ 恰为上式的最大值。对固定小正 $K$，$\ell\le j$ 的和至多为 $j W^{-D_j}$，$\ell>j$ 的和由 $\sum_{\ell>j} W^{2\ell^3/3}$ 控制，有限部分为 $\exp(O_K(j))$ 以内。以单一最大项作下界即得实温增长式。

因此，即使要求控制逆矩的两个最高次系数、保持 $p_*'=3u_*$，并加入下一节的一阶局部恒等式，仍不能由这些数据推出指定代数点的温度微分超越。要判定真实 $G(K,0)$，还需利用模型的其他结构。

## 附录　真实三维格点上的一阶恒等式

在均匀零场简单立方格的高温区，令 $\chi=\sigma_i\sigma_j$ 为面内最近邻键，$u=\langle\chi\rangle$，$c_n$ 为此键与沿竖直方向平移 $n$ 层的同一键之间的协方差，$b_1$ 为其第一逆矩。则

$$
\boxed{b_1-c_1=4\coth(2K)\big(\coth(2K)-u\big).}
$$

沿用[第 148 轮](ThermoTail148.md)有限截面记号 $L=VD$，$D$ 为面内对角权重，$V$ 为竖直传递，$L\eta=\alpha\eta$，归一化 $\sum_\sigma D(\sigma)\eta(\sigma)^2=1$。$Z_i$ 表示乘以 $\sigma_i$，$X_i$ 表示翻转该自旋。单点矩阵直接给出

$$
V^{-1}Z_i V=Z_i(A+B X_i),\qquad A=\coth(2K),\quad B=\operatorname{csch}(2K).
$$

在有限截面先用本截面的键均值 $u_{\rm tube}$。$\chi=Z_iZ_j$，故未中心化逆矩为

$$
b_1^{\rm tube}+u_{\rm tube}^2
=\eta^{\mathsf T}D\chi L^{-1}\chi L\eta
=\eta^{\mathsf T}(A+B X_i)(A+B X_j)D\eta .
$$

每项的翻转矩阵 $X_F$ 对称，转置后得到中间层平均 $\mathbb E[\eta(\sigma^F)/\eta(\sigma)]$。由 $L\eta=\alpha\eta$，下一层 $\tau$ 给定 $\sigma$ 的条件律是 $V(\sigma,\tau)D(\tau)\eta(\tau)/(\alpha\eta(\sigma))$，故这一比值是 $\exp(-2K\sum_{k\in F}\sigma_k\tau_k)$ 的条件均值。代入 $A+B e^{-2Ks}=2A-s$（$s=\pm1$），即

$$
b_1^{\rm tube}+u_{\rm tube}^2
=\mathbb E[(2A-\sigma_i\tau_i)(2A-\sigma_j\tau_j)].
$$

右边四自旋项等于 $c_1^{\rm tube}+u_{\rm tube}^2$。取横截面极限时，局部期望收敛，第一逆矩可用第 148 轮的第二逆矩界控制零谱点附近的尾部。两条竖键平均仅在取各向同性极限后替换为 $u$，从而得到所示恒等式。

## 加强　把充分大阶的极点阶数逐个匹配

上述尾谱还可以替换成一族精确匹配[细化公式](Refined186.md)的尾谱。记

$$D(m)=m(m+1)(2m+1)/3-2m^2-2m+5,\quad
s_m=2m^2-2,\qquad t_m=2m s_m-2D(m).$$

这里 $D(m)$ 是反向向量的极点阶，$t_m$ 仅为整数指数。取
$\widetilde\mu=\sum_{m\ge4}W^{t_m}\delta_{W^{s_m}}$。$s_m,t_m$ 为正偶整数，$t_m-s_m$ 从 $m=4$ 时的 160 起按三次增长，故第 3 节的补偿估计、正性和插值恒等式全部保留。

对逆矩阶数 $j$，每个节点贡献的极点阶为 $L_m(j)=s_m j-t_m$。恰有

$$L_{m+1}(j)-L_m(j)=(4m+2)(j-2m-2).$$

所以 $j=2m,2m+1$ 时第 $m$ 个节点都取到最大值，偶数处允许并列。两者分别是 $2D(m)$ 和 $D(m)+D(m+1)$。有限节点部分的极点阶至多 $2j$，对于 $j\ge8$ 已低于前述最大值。所有最强项正号相加。这给出一个正谱，对每个 $j\ge8$ 都保留同一条奇偶极阶公式，且仍可以在任意预先指定的有限组代数权重上得到微分代数函数。实温下由单节点下界与尾和上界同样得到 $\log b_j^*=(-\log W)\max_m L_m(j)+O_K(\log j)$。

两条支撑直线恒等式见 [Shell186Refined](Shell186Refined.lean) 中的 `supporting` 和 `matches_poles`。该构造没有强制匹配真实 Laurent 首系数或所有局部 Gibbs 恒等式。
