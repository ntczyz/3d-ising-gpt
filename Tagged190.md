# 第 190 轮　把绝对值放到每条路径上

[旧的 Walsh 展开](Transfer190.md)有一族四条不相撞的行走。在 $t=0.218$，它们每层单独的总量指数增长。现在从同一局部条件分布重新展开，把离散差分传给一个指定的格点。这个格点移动时仍需记录周围自旋，因而没有得到固定数目的标量递推。

## 一　一次更新的三个非负系数

$\sigma^{v,\pm}$ 代表把第 $v$ 个自旋置为 $\pm1$。定义
$$
D_v f(\sigma)=f(\sigma^{v,+})-f(\sigma^{v,-}),\qquad
S_i f=(1-p_i)f(\sigma^{i,-})+p_i f(\sigma^{i,+}).
$$
$p_i$ 是下一个自旋为正的概率。对原模型可以用
$$p_i(\sigma)=\frac{q^{N_-}}{q^{N_-}+q^{N_+}},\qquad q=e^{-2K},$$
$N_\pm$ 分别是邻域中正负号的相应个数。亦可用[多项式规则](Series190.md)，由当前自旋的符号把反转概率换成置正概率。两者都满足 $0\le p_i\le1$、随配置保序以及 $p_i(-\sigma)=1-p_i(\sigma)$。

令 $a=p_i(\sigma^{v,-}),b=p_i(\sigma^{v,+})$。在 $i\ne v$ 时，
$$
D_v S_i f(\sigma)=(1-b)D_v f(\sigma^{i,-})
 + bD_v f(\sigma^{i,+})+(b-a)D_i f(\sigma^{v,-}).
$$
当 $i=v$，右边换为 $(b-a)D_v f(\sigma)$。直接相减并在中间插入一个混合项即可。三个系数非负，但它们的和一般超过 1，不能把它们单独当作一个随机游走的转移概率。热浴时除非 $i\sim v$，否则 $b-a=0$。在同一点更新时，热浴把原来的差异消去。每个分支只有一个标记点。

## 二　按路径逐条求和

取有限支撑的观测 $f$。令历史 $W_0$ 为空，每次在序列最前面加一批更新，$W_{m+1}=A_m W_m$，按时间从左到右书写，作用到函数时从右向左。每批仅需在传播范围内取有限个点。$P_m(f)=W_m f(+)$，$+$ 为全正配置。给定一批 $A_m=S_{i_1}\cdots S_{i_\ell}$，
$$
P_m(f)-P_{m+1}(f)
=\sum_{j=1}^\ell [1-p_{i_j}(+)]
D_{i_j}\!\left(S_{i_{j+1}}\cdots S_{i_\ell} W_m f\right)(+).
$$
把第一节的恒等式逐次展开到最末端，得到有限路径表 $\mathcal P_m$。每条路径的非负前因子 $w_\gamma$ 是沿途系数的乘积，还要乘末端的 $D_{v_\gamma} f(\eta_\gamma)$。从始至终不需要知道平衡态。设 $f=\chi_A$，并记 $M_A=\sum_{u\in A}\sigma_u$，则
$$
D_v\chi_A=2\,{\bf1}_{v\in A}\prod_{u\in A\setminus\{v\}}\sigma_u,\qquad
|D_v\chi_A|=D_v M_A.
$$
因此有**逐条取绝对值后的精确等式**
$$
\boxed{\sum_{m<L}\sum_{\gamma\in\mathcal P_m}
 |w_\gamma D_{v_\gamma}\chi_A(\eta_\gamma)|
= |A|-P_L(M_A)\le |A|.}
$$
保序和整体翻转对称性给出末项非负。对黑白交替更新，取极限的依据同[全实温度证明](Series190.md)，故
$$
\langle\chi_A\rangle^+
 =1-\sum_{m\ge0}\sum_{\gamma\in\mathcal P_m}w_\gamma D_{v_\gamma}\chi_A(\eta_\gamma),\qquad
\sum_{m,\gamma}|w_\gamma D_{v_\gamma}\chi_A(\eta_\gamma)|=|A|(1-m^+).
$$
$m^+$ 为单点自发磁化。它只在求和完成后的总量等式中出现。计算各项时无需输入 $m^+$。三维最近邻只需 $|A|=2$ 和六个邻居。现在允许按标记轨迹、最后一次转向、最大半径、所用坐标等任意重新分组。绝对收敛指每个实温度上的这些完整权重。把 $(1-p_i)$ 等系数另行拆成有符号的幂后没有相同的保证。

## 三　证明状态

* [Tag190.lean](Tag190.lean) 对任意底层点集证明单步交换、非负性和乘积自旋导数的模。
* [Stream190.lean](Stream190.lean) 证明任意批次和任意历史的差分传播、末端取模得到的总和、总量非负及其界。
* [Atoms190.lean](Atoms190.lean) 把路径真的列成列表，证明加法前逐项取绝对值就得到该总量。`representation` 在给出时间极限的条件下证明带符号路径和。
* [Heat190.lean](Heat190.lean) 对有限邻居上的热浴概率和多项式概率分别核验所需保序、翻转对称及绝对可和性。整数格的有限传播和无限体积极限的几何衔接仍按[书面论证](Series190.md)。
