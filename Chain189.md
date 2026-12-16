# 第 189 轮　直接回到原模型的最近邻自旋相关

## 1　给每道径向割独立的权

本页改取单根柱为中心，横向半径 $r=|i|+|j|$。这是与[横键根的四点投影](Projection189.md)不同的划分。每条横边都连接相邻半径，给跨入第 $r$ 圈的横边活动度 $\lambda_r$，纵边取 $s$。三维均匀线为 $s=\lambda_r=t=\tanh K$。

考查 $U_m=\langle\sigma_{0,0,0}\sigma_{0,0,m}\rangle$。翻转某一圈以外的全部柱说明每个 $\lambda_r$ 只含偶次。令 $\lambda_r=0$ 时外部断开，对 $U_m$ 无影响，故每个有贡献的非常数横边单项式跨过前 $R$ 道割且每道至少两次。记
$$
U_m=p(m)+\sum_{R\ge1}\sum_{a_1,\ldots,a_R\ge1}
 C_{a_1,\ldots,a_R}(m;s)\prod_{j=1}^R\lambda_j^{2a_j}.
$$
$p(m)=s^{|m|}$。固定总次数只须有限个横截面。下文求所有 $a_j=1$ 的子和，完整保留 $s$。

## 2　单个象限内的更新

在一个象限，两条有序单调路由同一起点出发，第 $d$ 步首次相遇的方案数
$f_d=4\binom{2d-2}{d-1}-\binom{2d}d$，见[第 188 轮路径计数](Shell188.md)。[接触层推导](Contacts189.md)的两种算子为 $\mathcal K,\mathcal L$，分别作用于不同柱和同一柱。令向量 $F_R$ 为一个象限贡献，$T_R$ 为一条轴的贡献。按两路第一次再相遇计数，
$$
F_0=T_0=p,\qquad
F_R=\sum_{d=1}^R f_d\mathcal L\mathcal K^{d-1} F_{R-d},\qquad
T_R=\mathcal L T_{R-1}.
$$
终点必须相同，因而两路同属某个象限。轴上全重合的路径对被相邻象限各数一次，故 $R\ge1$ 的全格系数为 $4(F_R-T_R)$。

取 $x=\lambda^2$，定义 $F=\sum_R F_R x^R$，$T$ 同理。令 $A=\sum_{d\ge1} f_d x^{d-1}\mathcal K^{d-1}$，则 $F=p+x\mathcal L A F$。对于轴取 $A=I$。定义
$$
S=(I-x\mathcal K A)^{-1}=
\begin{cases}
(I-4x\mathcal K)^{-1/2}&\text{象限},\\
(I-x\mathcal K)^{-1}&\text{轴}.
\end{cases}
$$
第一行来自 $1-\sum_{d\ge1}f_d u^d=\sqrt{1-4u}$，选择常数项 1。

## 3　两坐标消元

令 $c=(1+s^2)/(1-s^2)$，$q(m)=(|m|+c)p(m)$。使用偶延拓的内积 $\langle u,v\rangle=u(0)v(0)+2\sum_{j\ge1}u(j)v(j)$。精确地
$$
(\mathcal K-\mathcal L)v=q\langle p,v\rangle+p\langle q-cp,v\rangle .
$$
因为 $q(m+j)=q(m)p(j)+p(m)(q(j)-c p(j))$ 对 $m,j\ge0$ 恒成立，$j=0$ 处只计一次。[Column189.lean](Column189.lean) 已对任意截断证明。对每个 $s$ 的固定系数，足够大的截断后即稳定。

在偶延拓的整轴上 $\mathcal K$ 为普通卷积。记
$$
J(\theta)=\frac{1-s^2}{1-2s\cos\theta+s^2},\qquad
\langle H\rangle_\theta=\frac1{2\pi}\int_0^{2\pi}H(\theta)\,d\theta .
$$
$p,q$ 的傅里叶变换分别是 $J,J^2$。令
$$
b_Q=(1-4xJ^2)^{-1/2},\qquad b_A=(1-xJ^2)^{-1},\qquad
M_i=\langle J^i b\rangle_\theta\quad (i=0,1,2).
$$
在任一情形下，设 $Y=F$ 或 $T$，$b$ 为对应的乘子。由 $\mathcal K-\mathcal L$ 的二坐标公式，有 $Y=S(\alpha p+\eta q)$。用
$xJ^2\widehat A\, b=b-1$ 以及 $\langle J\rangle_\theta=1,\ \langle J^2\rangle_\theta=c$，代入原式得
$$
\begin{pmatrix}M_1&M_2\\M_0-1&M_1\end{pmatrix}
\binom{\alpha}{\eta}=\binom10,\qquad
\alpha=\frac{M_1}{M_1^2-(M_0-1)M_2},\quad
\eta=\frac{1-M_0}{M_1^2-(M_0-1)M_2}.
$$
行列式在 $x=0$ 为 1。用 $2s\cos\theta\,J=(1+s^2)J-(1-s^2)$，得到
$$
2sY(1)=1+s^2-(1-s^2)\alpha .
$$
[Renew189.lean](Renew189.lean) 从三个矩和两个算子的假设证明双向代回、二元消去和最近邻读出。真实格边与算子、角积分与卷积的对应仍用本页的书面证明。

所以 $U_1$ 中每圈只穿越两次的子和，连同零横边项，等于
$$
\boxed{U^{\mathrm{min}}_1(s,x)=s+\frac{2(1-s^2)}s(\alpha_A-\alpha_Q).}
$$
按系数解读，$s=0$ 的可去项可用乘清分母的等式处理。对一般距离也只需将 $(\alpha J+\eta J^2)b$ 乘 $\cos(m\theta)$ 后取均值。三维完整模型还包含某一圈多于两次穿越的项。此处只在高温原点论证，不能据子和奇点推出完整模型的临界点。

## 4　原格点上哪里第一次漏项

对任意有限横截面，以所有掩码用 Walsh 传递，主向量只在偶掩码上有值。仍用 $f,\eta,G$ 的归一化，翻转最中柱坐标为 $o$。直接在相邻两层插入 $\sigma_o$，得
$$
U_1=\frac{\sum_{m\ \mathrm{even}}s^{|m\triangle\{o\}|} f_m^2}
{\sum_{m\ \mathrm{even}}s^{|m|} f_m^2}.
$$
[Physical189.py](Physical189.py) 以独立的径向标记和纵边变量计算上式。次数 $i$ 的 $f_m$ 若用于最终标量，另一项至少占 $|m|/2$ 次，同时竖向至少占 $|m|-1$ 次，故可舍去 $i+3|m|/2>N+1$ 的项。若它先进入主向量迭代，则先乘 $s^{|m|}$，再使掩码减少 $l$ 位时至少用 $l/2$ 次，故同一界依然适用。对面内乘积单独生成的边集合，异或边界 $M$ 来自输入、输出两端掩码的对称差，用 $|M|\le |m_{\rm in}|+|m_{\rm out}|$ 得相同上界。

在均匀线上，用不同个数的额外穿越对分类。下表 $e=\sum_j(a_j-1)$。

| 温度阶 | $e=0$ 或无横边 | $e=1$ | $e=2$ | 合计 |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 1 |
| 3 | 4 | 0 | 0 | 4 |
| 5 | 40 | 0 | 0 | 40 |
| 7 | 392 | 64 | 0 | 456 |
| 9 | 3900 | 2292 | −92 | 6100 |

七阶所缺的两个非零单项式为
$$80s\lambda_1^2\lambda_2^4-16s\lambda_1^4\lambda_2^2.$$
九阶的 $e=1$ 按 $s^3$ 和 $s$ 分别为 $1380+48$ 和 $400+496-32$。$e=2$ 则为 $-44+128-176$。原始支撑分类在 [Spin189.json](Spin189.json)。总数与[独立圈枚举](Loop188.md)相合。

[Angle189.py](Angle189.py) 对角积分使用
$$
\langle J^m\rangle_\theta=(1-s^2)^{1-m}\sum_{i=0}^{m-1}\binom{m-1}i^2s^{2i}\quad (m\ge1).
$$
这是把两个几何分母的 $m$ 次幂展开取常数项，再用二项式卷积得到。[Height189.py](Height189.py) 直接沿相遇与不同柱两种核传播。两条途径在均匀线到 $t^{41}$ 一致，另以格点在九阶内按半径逐项核对。

## 5　单圈上精确为零的一族

取 $d$ 根互不横向连接的叶柱，每根与中心柱有相同的横向权 $\lambda$。此时偶掩码由选中的叶子集合确定，中心是否出现取决于叶子数的奇偶性。令 $f_j$ 表示某一固定 $j$ 元叶集合的主态坐标，$y=s^2$。精确方程
$$
\alpha f_j=\sum_{i=0}^d s^{i+(i\bmod 2)} f_i
\sum_{\ell}\binom j\ell\binom{d-j}{i-\ell}\lambda^{i+j-2\ell},
\qquad f_0=1
$$
来自两个集合交集大小为 $\ell$。设 $f_1=a\lambda+b\lambda^3+d_5\lambda^5+\cdots$，$f_2=c_2\lambda^2+e_4\lambda^4+\cdots$，$f_3=f_3^*\lambda^3+\cdots$。则
$$
a=(1-y)^{-1},\quad c_2=(1+y)/(1-y)^2,\quad b=(d-2)y/(1-y)^3.
$$
带回 $U_1$ 后
$$
\boxed{[\lambda^2]U_1=\frac{d s}{1-s^2},\qquad
[\lambda^4]U_1=\frac{d(d-4)s^3}{(1-s^2)^3}.}
$$
具体地，一片叶子独自出现四次的权为 $-3s^3/(1-s^2)^3$，每对不同叶子各出现两次的权为 $2s^3/(1-s^2)^3$，可由 $d=1,2$ 读出。三维简单立方格 $d=4$，所以 $4(-3)+6\cdot2=0$，这个抵消覆盖所有纵向阶数。这里仅涉及第一圈，没有与第二圈混合的横边。

继续到六次，$d=4$ 给
$$
\boxed{[\lambda^6]U_1=
-\frac{4s^3(11+48s^2+70s^4+48s^6+11s^8)}
{(1-s^2)^5(1+s^2)^2}.}
$$
[Star189.lean](Star189.lean) 在给出局部系数方程后证明缩放、消项和六次有理式。相应格点传递的展开由另一份程序核对到总次数 31。
