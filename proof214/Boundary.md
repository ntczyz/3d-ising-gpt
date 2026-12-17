# 第 214 轮　从同一组温度多项式读出自发磁化和零场压强

2026 年 12 月 17 日。简单立方格，最近邻铁磁耦合 $K=\beta J\ge0$，$h\ge0$ 是均匀、确定的无量纲场，取热力学极限后再令 $h\downarrow0$。下文的实际物理量为

$$
 m_*(K)=\lim_{h\downarrow0}\langle\sigma_0\rangle_{K,h},
 \qquad
 P(K)=p(K,0)-3K,\qquad
 p(K,h)=\lim_{L\to\infty}L^{-3}\log Z_L(K,h).
$$

**增量。** [第 202 轮](../proof202/Fejer.md)给了全温 $O(1/N)$ 的零场压强逼近。[第 213 轮](../proof213/Sparse.md)给了系数如何生成及其代价。本轮证明一阶误差的系数正是自发磁化。因而从同批多项式能独立读出有序相的序参量，还能**全温一致**地消去压强误差的这一项。在三维临界点得到 $o(1/N)$ 不需要 Pei 的幂次估计。$N$ 表示高场展开阶数，不能把它换成交叉截面的边长。

## 1　直接求值公式

在基底自旋全正的约定中，$x=e^{-4K}$，$y=e^{-2h}$。令 $D$ 为负点集，$e(D)$ 为两端均负的键数。在边长 $L$ 的周期立方体上取

$$
 W_L(x,y)=\sum_D y^{|D|}x^{3|D|-e(D)},\qquad
 u_j(x)=\frac j{L^3}[y^j]\log W_L(x,y),\quad L>j,\quad L\ge3.
$$

稳定性和完整系数的产生方法见 [213 的第 2–5 节](../proof213/Sparse.md)。以下 $u_j$ 约去参数 $x$。只为 $1\le j<2N$ 求一次系数即可。写

$$
 T_N=\frac12\left(\frac1N+\frac1{N+1}\right),\quad
 U_N=T_N+\sum_{j=1}^{N-1}\frac{(N-j)(N+1-j)}{jN(N+1)}u_j .
$$

则有

$$
 \boxed{\displaystyle
 m_*(K)=\lim_{N\to\infty}\widehat m_N,\quad
 \widehat m_N=\frac{U_N-U_{2N}}{T_N-T_{2N}}},\qquad
 \boxed{\displaystyle
 p(K,0)=3K+\lim_{N\to\infty}\widehat P_N,\quad
 \widehat P_N=U_{2N}-T_{2N}\widehat m_N.} \tag{1}
$$

两种估计都是 $x$ 的有理系数多项式。下文证明

$$
 \sup_{K\ge0}\max\left(|\widehat m_N-m_*|,\;N|\widehat P_N-P|\right)\longrightarrow0,
 \qquad
 \sup_{K\ge0}\left|\frac{U_N-P}{T_N}-m_*\right|\longrightarrow0 . \tag{2}
$$

因此有不依赖另一个未知函数的精确级数。例如 $P=\widehat P_1+\sum_{i\ge0}(\widehat P_{2^{i+1}}-\widehat P_{2^i})$ 绝对且一致收敛。$m_*$ 的同类级数一致收敛，未由 (2) 推出其绝对收敛。用到的三维输入只有配分函数多项式的系数。第 213 轮的生成上界保持为 $\exp(O(N^{2/3}))$ 次比特运算。数值进位、系数生成和渐近外推在这里各负其责。无穷级数仍有不断增长的计算成本，未得到固定阶闭合递推或临界点闭式。

## 2　何以能够从局部整数数据取到边界

采用 [第 202 轮](../proof202/Fejer.md)的 Lee–Yang 单位圆表示。有限环面根取倒数记为 $\zeta$，按重数、除以体积取概率平均。任意有限个矩在足够大环面上稳定，因而存在唯一弱极限 $\mu_K$，例如由紧性和三角多项式稠密性。写

$$
 -u_j=\int\Re(\zeta^j)\,d\mu_K,\quad
 M_K(r)=m(K,-\tfrac12\log r)
 =\int\frac{1-r^2}{|1-r\zeta|^2}\,d\mu_K
 =1-2\sum_{j\ge1}u_jr^j,\qquad 0<r<1.
$$

这里没有假设零点有平滑密度。正场极限可由根的连续有界测试函数取得，或者由对数的局部一致收敛与求导取得。$M$ 从 $r=0$ 附近的 1 单调降到 $m_*$，这是场的单调性。再定义

$$
 A_n(\zeta)=\sum_{j=0}^{n-1}\zeta^j,\quad
 B_n=\frac1n\int |A_n|^2\,d\mu_K
     =1-2\sum_{j=1}^{n-1}(1-j/n)u_j\quad(n\ge1),\qquad B_0=0 .
$$

记 $r_n=1-1/n$。保留 [Poisson202](../proof202/Poisson202.lean) 里最后被 1 代替的因子，得到

$$
 0\le B_n\le\tfrac52 M_K(r_n)\qquad(n\ge2),\qquad
 U_N-P=\sum_{n>N}\frac{B_n}{n^2-1},\qquad
 T_N=\sum_{n>N}\frac1{n^2-1}. \tag{3}
$$

后两个等式分别由相邻阶差分 $U_N-U_{N+1}=B_{N+1}/((N+1)^2-1)$ 及 $T_N$ 的望远镜和得到，$U_N\to P$ 使用第 202 轮的一致估计。注意 $U_N$ 的首项误差系数有可能非零。例如零温延拓 $x=0$ 时 $B_n=1$，$U_N=T_N$，$P=0$，而 (1) 在所有阶正好给出 $\widehat m_N=1$ 和 $\widehat P_N=0$。

## 3　有限阶可计算的夹界

取 $N\ge2,r=r_N$，用同一组小阶数据求

$$
 J_N=1-r^{2N}-2\sum_{j=1}^{N-1}r^j(1-r^{2(N-j)})u_j
     =(1-r^2)\int |A_N(r\zeta)|^2\,d\mu_K .
$$

相对于 Poisson 核，它多了一个因子 $|1-(r\zeta)^N|^2$。由 $r^N\le1/2$ 得 $M_K(r)\le4J_N$ 且 $J_N\le(9/4)M_K(r)$。从 (3) 因而有全温的一侧证书

$$
 \boxed{U_N-\min(5/2,10J_N)T_N\ \le P\le U_N}. \tag{4}
$$

它对原上界 $U_N$ 有效。外推后的 $\widehat P_N$ 不保证仍在 $P$ 上方。实际可对若干阶的区间取交。由 $m_*(K_c)=0$、正场下对 $K$ 的单调性可知，(4) 的宽度在 $0\le K\le K_c$ 一致为 $o(1/N)$，这一步不需要下节的单项恢复定理。

若引入 [Pei 手稿的定理 1.2 及推论 1.3](https://arxiv.org/html/2612.12311v1)，则对任意固定 $0<c<1/176257$ 有 $M_{K_c}(r_N)=O(N^{-c})$。确切地，手稿给 $c=c'/(2+c')$，其中 $0<c'<1/88128$，且 $-\frac12\log(1-1/N)\le 1/N$。于是 (4) 在该区间宽度为 $O(N^{-1-c})$，(1) 的压强误差同阶，磁化误差 $O(N^{-c})$。这些幂次只作为该外部输入的推论。固定 $K<K_c$ 时有限零场磁化率给出 $M_K(r_N)=O_K(1/N)$，对应压强界 $O_K(N^{-2})$。

## 4　为什么低温的首项不会振荡

仅有 $M_K(r)\to m_*$ 通常不足以把加权平均换为单个系数。这里还有根模等于 1 带来的增量控制。以下省略温度下标。令 $a_n=nB_n$，则 $a_0=0,a_1=1$，

$$
 a_{n+2}-2a_{n+1}+a_n=-2u_{n+1},\qquad
 M(r)=\sum_{n\ge0}w_n(r)B_n,\qquad
 w_n(r)=\frac{(1-r)^2}r\,nr^n,\qquad\sum_n w_n(r)=1. \tag{5}
$$

这个恒等式直接来自二次差分，$0\le B_n\le3$ 保证所需各和绝对收敛。再用 $A_{\ell+d}=A_\ell+\zeta^\ell A_d$ 和 $2|ab|\le t|a|^2+|b|^2/t$，得到

$$
 |a_{\ell+d}-a_\ell|\le t a_\ell+(1+1/t)a_d,\qquad
 |n-N|\le t^2N\ \Longrightarrow\ |B_n-B_N|\le12t \quad(0<t\le1).
$$

第二式用 $\ell=\min(n,N)$，并把 $N|B_n-B_N|$ 控制在 $|a_n-a_N|+|N-n|B_n$ 以下。这排除了窄尖峰。

### 4.1　从正场数据聚焦到第 $N$ 阶

这里半径改为 $\rho=1-1/(2N)$。记 $\delta=t^2,\ c=\rho^N,\ g_n=1-(\rho^n-c)^2$。有 $1/2\le c<1$，$0\le g_n\le1$。对任意整数 $k\ge0$，令

$$
 W=\sum_{n\ge0} w_n(\rho)g_n^k,\qquad
 u=1-(\delta/12)^2,\qquad v=1-(\delta/6)^2 .
$$

本小节的 $u,v$ 是两个数，勿与 $u_j$ 混淆。

* 在 $N\le n\le N+\lfloor\delta N/6\rfloor$，用 $1-\rho^d\le d/(2N)$ 得 $g_n\ge u$。此时 $n\le2N$，$\rho^n\ge1/4$，$w_n(\rho)\ge1/(16N)$。这段至少有 $\delta N/6$ 项，故 $W\ge(\delta/96)u^k$。
* 若 $d=|n-N|\ge\delta N$，由 $\rho^d(1+d/(2N))\le1$ 得 $1-\rho^d\ge\delta/(2+\delta)\ge\delta/3$。较小指数对应的幂至少 $1/2$，故 $g_n\le v<u$。
* 任意 $j\ge0$ 的探针都能用正场函数求值。由 (5) 有
$$
 \sum_{n\ge0} w_n(\rho)(\rho^n)^j (B_n-m_*)
 =
 \rho^j\left(\frac{1-\rho}{1-\rho^{j+1}}\right)^2
 \big(M(\rho^{j+1})-m_*\big).
$$
系数介于 0 与 1 之间。乘一次 $g_n$ 相当于在探针序号上做一次 $(1-c^2,2c,-1)$ 三项线性组合，绝对系数和 $2+2c-c^2\le3$。令 $D=\max_{0\le j\le2k}|M(\rho^{j+1})-m_*|$，则 $\big|\sum w_ng_n^k(B_n-m_*)\big|\le3^kD$。

把 $B_N$ 插入该和，近处用 $12t$，远处用 $3v^k$。得到可核查的常数

$$
 \boxed{|B_N-m_*|\le12t+
 \frac{96}{\delta}\left[3(v/u)^k+(3/u)^kD\right].} \tag{6}
$$

先选小 $t$，再选足够大但固定的 $k$，最后增大 $N$。右边的 $D$ 用于证明，不进入 (1) 的求值。不能先把 $k$ 随 $N$ 任意放大。

### 4.2　三维物理输入与极限顺序

全温一致性需要 $M_K(r)\to m_*(K)$ 对 $K\ge0$ 一致。对有限 $K$，自发磁化在 $K\ne K_c$ 的连续性见 [Raoufi 的推论 1](https://arxiv.org/pdf/1710.07608#page=4)，在三维临界点的连续性与消失见 [Aizenman–Duminil-Copin–Sidoravicius](https://arxiv.org/abs/1311.1937)。对固定 $r<1$，$M_K(r)$ 的连续性由 $|u_j|\le1$ 及正场级数的一致收敛给出。可将温度参数区间紧化为 $x\in[0,1]$。在 $x=0$，$M=1$；自发磁化也趋于 1。一个简短理由是 Griffiths 单调性允许删去垂直键，用二维正相磁化下界。在正边界方格内，原点若为负必有包围它的闭轮廓。长 $\ell$ 的指定轮廓概率由翻转内部控制在 $e^{-2K\ell}$，候选数至多 $C\ell^2 3^\ell$。由此得到与体积无关且随 $K\to\infty$ 消失的缺陷上界。故在整个紧区间，按 $r$ 增大逐点单调降至连续极限，Dini 定理及单调夹挤即给出所需的一致性。亚临界有限磁化率也可由[有限程尖锐性结果](https://arxiv.org/abs/1502.03050)得到。

于是 $\eta_N=\sup_{K\ge0,\ n>N}|B_n-m_*|\to0$。由 (3) 的正系数直接得到
$$
 \left|\frac{U_N-P}{T_N}-m_*\right|\le\eta_N,\qquad
 \widehat m_N=\frac{\sum_{N<n\le2N}B_n/(n^2-1)}
                    {\sum_{N<n\le2N}1/(n^2-1)}.
$$
因此 $|\widehat m_N-m_*|\le\eta_N$，$|\widehat P_N-P|\le2T_{2N}\eta_N\le\eta_N/N$。这比把两个阶数的误差当作独立噪声更紧，原因是两尾重叠部分全消去了。证明了 (2)。

## 5　核查范围与反例

[Checks214.py](Checks214.py) 的输出见[原始记录](Checks214.log)。它独立按每条三点坐标纤维是否非常值计算割边数。固定第一平面后用两个坐标的置换和转置分组，完整计入 $2^{27}$ 种三维周期配置。对 $x=1,1/2,2/5,1/32$，使用精确有理数及对数的有理上下界核查 (3)、(4) 和中间块公式。固定 $L=3$ 的大阶系数只用于有限尺寸核查，不能作为热力学极限下的大阶系数。有限体积若固定不变，正侧零场磁化为 0。

**不能省去一致性输入。** 一维链上，$M(r)=(1-r)/\sqrt{(1-r)^2+4xr}$，从而 $B_n=n^{-1}\sum_{j<n}P_j(1-2x)$，$P_j$ 为勒让德多项式。每个 $x>0$ 的 $m_*$ 均为 0，然而固定 $N$ 后令 $x\downarrow0$，$\widehat m_N\to1$。故在一维若把所有低温都放进上确界，误差不会趋于零。记录中还以 $x=N^{-4}$ 检验该现象。另一个控制组混合单位圆均匀测度与 $-1$ 点质量，均匀分量 $3/7$，其边界极限非零，能检出漏减低温一阶项的错误。

## 6　Lean 到了哪一步

最终接口是 [Result214.lean](Result214.lean) 中的 `Boundary214.polynomial_solution`，参数空间可以是任意集合。令参数为 $K$，三组输入为

1. [Roots214](Roots214.lean) 的 `realises`。任意有限长度的 $u$ 矩表和任意一个固定的 $0<r<1$ 能由有限单位圆正概率分布同时实现，矩精确，径向函数值允许任意小误差。这在实际模型中由 [Lee–Yang 圆定理](https://doi.org/10.1103/PhysRev.87.410)、第 213 轮的稳定性和正场极限给出。
2. 正场 $M_K(r)\le1$，来自单个自旋取值为 $\pm1$。
3. 对 $K$ 一致的单侧磁化极限，物理证明见第 4.2 节。

给定三组输入，Lean 直接证明 $U_N$ 有极限 $p_0$，并对任意 $\epsilon>0$ 从某一阶起同时有 $|\widehat m_N-m_*|\le\epsilon$ 和 $|\widehat P_N-p_0|\le\epsilon/N$。主证明不需要额外假设 $B_N$ 收敛、振荡有界、高场级数求和公式成立或压强尾项存在。极限 $p_0=P$ 的热力学识别复用第 202 轮。另一路 [Bounds214](Bounds214.lean) 的 `cappedGap` 在径向单调性下给出 (4) 中 $10J_N$ 那侧，固定常数界复用 202。

| 环节 | 核心源文件 |
| --- | --- |
| 根的径向乘子、有限系数展开、加权和 | [Radial](Radial214.lean) · [Expand](Expand214.lean) · [Cap](Cap214.lean) |
| 有限根实现到无穷级数、二次差分到 (5) | [Roots](Roots214.lean) · [Circle](Circle214.lean) · [Abel](Abel214.lean) |
| 增量、峰值内外差距与归一化 | [Osc](Osc214.lean) · [Gap](Gap214.lean) · [Mass](Mass214.lean) |
| 三项探针、远端贡献与一致极限 | [Probe](Probe214.lean) · [Leak](Leak214.lean) · [Focus](Focus214.lean) |
| 尾界、两阶恒等式与更紧的正权平均 | [Tail](Tail214.lean) · [Dual](Dual214.lean) · [Couple](Couple214.lean) |
| 合成 | [Through](Through214.lean) · [Bounds](Bounds214.lean) · [Result](Result214.lean) |

[核验清单](Checked214.json)及[完整日志](Verified214.log)由 `python -B -X utf8 proof195/replay.py --round 214` 复核。Lean 4.8.0，18 个本轮目标，连同依赖共有 23 个源文件，93 份公理报告只出现 `propext`、`Classical.choice` 和 `Quot.sound`，无警告，无原生判定。外部物理输入、三维有限矩从格点构建的全过程、极限的物理指认和 Pei 的手稿均未整体形式化。

[历史路线核对](../research/routes/214-boundary.scan.json)与[中途接续说明](../research/CONTINUE-214.md)保留早期设想和证据。本轮没有证明一般意义上的“解析解不存在”，也没有证明极限关于 $K$ 在临界点解析。
