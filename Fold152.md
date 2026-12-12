# 第 152 轮　双副本给出偶数自旋积的平方误差界

三维最近邻模型中，固定任意有限偶集 $A\subset\Lambda$。若知道一个有限盒在全正边界下的磁化与目标乘积的期望，就能同时控制任意外部配置对该乘积的影响。结论适用于各向同性 $K\ge0$，包括临界参数。文中的严格有限图比较已经实编 Lean。后文把它接到三维条件期望、路径展开与无限体积时，逐条注明额外输入。

## 1　有限图定理

给定任意有限图，内边耦合 $J_e\ge0$。允许重边。用 $\langle\cdot\rangle_h$ 表示按下列权重归一化的期望，$\chi_A=\prod_{i\in A}\sigma_i$，$m_i^h=\langle\sigma_i\rangle_h$。

$$
 W_h(\sigma)=\exp\left(\sum_{\{i,j\}}J_{ij}\sigma_i\sigma_j+\sum_i h_i\sigma_i\right).
$$

逐点 $H_i\ge |u_i|$ 即可，$u$ 可以正负混合。记 $\Delta_A=\langle\chi_A\rangle_H-\langle\chi_A\rangle_u$。则偶数基数的 $A$ 满足

$$
 0\le \Delta_A\le
 \sum_{\{i,j\}\subseteq A}(m_i^H m_j^H-m_i^u m_j^u)
 \le \frac{(\sum_A m_i^H)^2-(\sum_A m_i^u)^2}{2}
 \le \frac{(\sum_A m_i^H)^2}{2}.
 \tag{1}
$$

第一项和按不同的无序点对计算。Lean 的 ising_diagonal 把对角修正写到左边，直接等价于第一条上界。中间的不等式用 $|m_i^u|\le m_i^H$，亦可直接用不扣对角项的 ising_even。特别地，对两个不同点，
$$
 \operatorname{Cov}_H(\sigma_i,\sigma_j)\le
 \operatorname{Cov}_u(\sigma_i,\sigma_j).
 \tag{2}
$$

在三维简单立方格，取每条内边 $J_e=K$，每条穿界边 $(i,j)$ 给内部端点添加一项场 $H=K$ 与 $u=K\eta_j$，$\eta_j=\pm1$ 是外部配置。正场比较系统固定，已经同时覆盖全部外边界。可将场逐条输入，不必合并同一点的场。

## 2　从真实格边拆成两色

独立取 $\sigma\sim H,\ \tau\sim u$。令 $P=\{i:\sigma_i=\tau_i\}$，在 $P^c$ 有 $\tau_i=-\sigma_i$。固定 $P$ 后，一条边的总指数等于同色时的 $2J_{ij}\sigma_i\sigma_j$，异色时为零。场在 $P$ 上为 $H+u$，在 $P^c$ 上为 $H-u$，均非负。于是给定 $P$，两色上的 $\sigma$ 独立，都是铁磁模型。

以下用 $V(P)$ 和 $W(P^c)$ 表示两色的配置权。各自仍在全图的所有自旋上求和，只启动支持集完全包含在相应颜色内的因子。两色的无关自旋共贡献 $2^{|I|}$，$I$ 为全顶点集。因此同色集合的概率正比于
$$
 w(P)=Z(V(P))Z(W(P^c)),\qquad
 \sum_P w(P)=2^{|I|}Z(H)Z(u).
$$
[Fold152Split](Fold152Split.lean) 的 exchange 在两套填充坐标之间交换互补部分，证明各项乘积拆分并追踪这一常数。[Fold152Ising](Fold152Ising.lean) 的 Term.product 逐条验证原始权和两色权的恒等式。

## 3　为什么颜色满足 FKG

对自旋群上的字符 $\chi$，单个铁磁权因子 $e^{J\chi}$ 和 $e^{J\chi}-1$ 的 Walsh 系数均非负。对任意固定翻转 $p$，$e^{J\chi(x)}e^{J\chi(px)}$ 为常数 1 或 $e^{2J\chi(x)}$。乘积权保留这些性质。字符之和非负，故所有 Walsh 系数非负的函数在铁磁权下期望非负。对两个字符 $f,g$，协方差分子乘 2 是

$$
 \sum_{x,y}W(x)W(y)(f(x)-f(y))(g(x)-g(y)).
$$

改写 $y=px$，固定 $p$ 后得到非负因子 $(1-f(p))(1-g(p))$ 乘以 $W(x)W(px)f(x)g(x)$ 的求和。线性推广给出 GKS 第二不等式。

对支持因子集 $U,V$，在公共部分 $U\cap V$ 上对各自多出的两个乘积用 GKS 第二不等式，得到
$$
 Z_U Z_V\le Z_{U\cap V}Z_{U\cup V}.
$$
新增因子的乘积减一仍有非负 Walsh 系数，故配分函数不减。对启动因子集 $E(P)$，
$$
 E(P\cap Q)=E(P)\cap E(Q),\qquad
 E(P\cup Q)\supseteq E(P)\cup E(Q).
$$
第二个关系可能严格，横跨两差集的边就是例子。用配分函数单调性处理多出的边。补集交换并与交，不改变乘积格不等式的方向。两色相乘后得到
$$
 w(P)w(Q)\le w(P\cap Q)w(P\cup Q).
$$
由四函数定理，非负的递增函数与非负的递减函数在此分布下协方差非正。以上各步在 [Lattice](Fold152Lattice.lean)、[GKS](Fold152GKS.lean)、[Support](Fold152Support.lean) 中从有限和证明。

## 4　奇数自旋积与零对角项

对正场系统、奇数基数的 $B$，
$$
 0\le\langle\chi_B\rangle\le\sum_{i\in B}\langle\sigma_i\rangle.
$$
左边是 GKS 第一不等式。右边令 $D=\sum_{i\in B}\sigma_i-\chi_B$，翻升一个自旋至多使乘积增加 2，故 $D$ 单调递增。全翻转下它变号。相反场对正场的似然比是自旋的递减函数，期望为 1。用 FKG 比较 $D$ 和反场下的 $D$，得 $\langle D\rangle\ge-\langle D\rangle$。Lean 在 $D$ 上加上 $|B|+1$ 使其非负，由反向 FKG 完成。这里使用场项及双点边的常规自旋 FKG。任意高体键未必满足该步。

令 $f_i(P)$ 是 $P$ 上第 $i$ 点的条件磁化，点在另一色则置零。令 $g_i(P)$ 是 $P^c$ 上对应的量。GKS 保证二者非负，随 $P$ 扩大，$f_i$ 不减而 $g_i$ 不增。令 $F=\sum_A f_i,\ G=\sum_A g_i$，则
$$
 2E f_i=m_i^H+m_i^u,\qquad
 2E g_i=m_i^H-m_i^u.
$$
若 $|A\cap P^c|$ 为偶，则 $\chi_A(\sigma)-\chi_A(\tau)=0$。若它为奇且 $|A|$ 为偶，两个颜色上的目标集均为奇。条件期望差恰为两色奇积期望乘积的 2 倍，位于 $[0,2FG]$。于是
$$
 \Delta_A\le 2 E(FG)\le2(EF)(EG).
$$
再利用逐点 $f_i g_i=0$，对 $f_i$ 与 $\sum_{j\ne i}g_j$ 分别用反向 FKG，
$$
 E(FG)+\sum_i(E f_i)(E g_i)\le (EF)(EG).
$$
代回即得 (1)。这些步骤分别见 [Odd](Fold152Odd.lean)、[Project](Fold152Project.lean)、[Bound](Fold152Bound.lean) 和 [Pair](Fold152Pair.lean)。

## 5　前缀保护读数

取固定的真三维盒 $\Lambda$，目标 $A\subseteq\Lambda$。用 $\mu$ 表示任意满足该盒 Ising 条件方程的 Gibbs 态。给定有限外邻点后，盒内恰是上面的某组 $u$。因此
$$
 \langle\chi_A\rangle_+-\tfrac12(\sum_A m_i^+)^2
 \le \mu(\chi_A)\le \langle\chi_A\rangle_+ .
$$
有限盒两端点都能从一组全正边界权计算。若前缀保护后的读数 $r_A$ 相对真实重采样的残差绝对值至多 $\varepsilon$，那么
$$
 \boxed{|r_A-\mu(\chi_A)|\le\tfrac12(\sum_A m_i^+)^2+\varepsilon.}
 \tag{3}
$$
两种外场混合都落在同一区间，误差只加一次区间宽度。[Fold152Read](Fold152Read.lean) 的 ising_read 直接处理任意两组有限的边界分布，假设其中读数组的重采样残差界已经给定。

按 [Bridge152](Bridge152.md) 取横截面全在前 $j$ 位之后的真实盒，跨 $b$ 个连续物理层。用 $B=\log(2aL)/\log a$ 表示第 151 轮的秩常数，得 $\varepsilon=2bB(1-1/B)^j$。为使盒内与所有穿界边是简单立方格的真实邻接，需要横向预留足够空间，纵向周期长度至少 $b+2$。独立词的数量大于等于 $b+2$ 即足够。较短的周期若仍保留，需另行处理别名或重边。将 Bridge152 的周期填充物理权逐个识别为本文件的 Term 索引属于纸面接合，有限混合界本身已经 Lean 验证。

## 6　对衰减速度的含义

令 $d\ge1$ 是 $A$ 到盒外的最小图距离，$t=\tanh K$。有一个无需临界输入的高温估计
$$
 m_i^+\le 6\cdot 5^{d-1}t^d,\qquad
 |r_A-\mu(\chi_A)|\le \frac{18}{25}|A|^2(5t)^{2d}+\varepsilon.
 \tag{4}
$$
把外部正自旋识别为一个幽灵点 $g$，保留每条穿界边。在无场扩张图上 $\langle\sigma_i\sigma_g\rangle=m_i^+$。高温展开的分子是奇点集恰为 $\{i,g\}$ 的边子集之和，每个子集含一条从 $i$ 到 $g$ 的简单路径。按固定规则只选其中一条，删除其前 $d$ 条边并记录该前缀。由前缀和剩余子图可复原原子集。对固定前缀，终端为 $x$，剩余边的奇点集是 $\{x\}\triangle\{g\}$，允许一切剩余边得到的权和与原分母之比为 $\langle\sigma_x\sigma_g\rangle\le1$。首步至多 6 种，每个后续步至多 5 种。这就给出第一式。该路径论证是纸面证明，Lean 的 high_temp_rate 验证由第一式的磁化总和界到第二式的代数。只有 $5t<1$ 时 (4) 给出指数衰减。

临界时，三维最近邻全正边界磁化趋零可用 [Aizenman、Duminil-Copin、Sidoravicius](https://arxiv.org/abs/1311.1937) 的定理，故固定偶数目标的 (3) 随盒扩大、$b(1-1/B)^j\to0$ 而趋零。如额外采用 [Pei 的预印本](https://arxiv.org/abs/2612.12311) 所述三维有线单臂界 $m_0^+=O(d^{-c'})$，$0<c'<1/88128$，将每个目标点放在其自身半径 $d-1$ 的内接盒中心，边界正场单调性给出 $O_A(d^{-2c'})+\varepsilon$。这两项外部临界输入均未在这里形式化。有限夹界 (1) 与 (3) 本身不依赖它们。低温时本界一般不趋零。任意尺寸下的全正盒权如何在低维闭合仍未解决。

## 7　整数核验与文献范围

[Fold152Cube.py](Fold152Cube.py) 以 $q=e^K=2349/1882$，即 $K\approx0.2216546645$，穷举真实 $2\times2\times2$ 盒。12 条内键和 24 条外键共给出 36 条键。每个角点有三个独立外邻点，故外场有 $4^8=65536$ 种向量。立方体置换、反射与全局反转将它们归为 1036 个轨道。若 $q=a/b$ 且总失配数为 $l$，全部权乘以公共常数后为整数 $a^{2(36-l)}b^{2l}$。整数 Walsh 变换同时给出 256 个未归一矩，比较时均交叉相乘。共覆盖 8,323,072 个非空偶集比较、8,388,608 个奇集比较和其中 1,835,008 个不同点对的协方差比较。奇集检验包含 $|\langle\chi_A\rangle_u|\le\langle\chi_A\rangle_H\le\sum_A m_i^H$。详见 [数值摘要](Fold152Cube.json)。最近邻全正期望约 0.708974，任意外场中最大降幅约 1.044424，平方界为 1.355237，显示小盒上仍有余量。

双副本颜色分解的直接前例是 [Lebowitz 1974 年的 GHS and other inequalities，第 89–90 页](https://cmsr.rutgers.edu/images/people/lebowitz_joel/publications-archived/jll.pub_101.pdf#page=3)，其中等场时两色分别受双倍场与零场。这里保留一组支配场和一组有符号场。[Ding、Song、Sun 的推论 1.3](https://arxiv.org/pdf/2107.09243) 给出任意场的双点协方差不超过零场值，和 (2) 组合后可从两边夹住协方差。另有 [Messager 与 Miracle-Solé 的边界条件研究](https://doi.org/10.1007/BF01040105)，本轮仅核到摘要。未确认 (1) 在既有文献中是否以完全相同的形式出现，不主张首创。

## 8　复核顺序

Lean 4.8.0 编译次序为 Fold152Lattice、Fold152GKS、Fold152Support、Fold152Odd、Fold152Split、Fold152Project、Fold152Bound、Fold152Ising、Fold152Pair、Fold152Read。每个源码有同名日志，所列核心定理仅依赖 propext、Classical.choice 与 Quot.sound。用 Python 执行 Fold152Cube.py 即可重新生成整数检验摘要。[SHA256 校验表](Fold152Checks.json) 包含本轮 Fold152 系列源码、记录与本文。
