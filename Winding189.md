# 第 189 轮　把三维的层间传递按二维集体相关来写

## 设定与两个结论

取任意有限平面 $\Lambda$，每层是同一零场自旋分布 $\mu$，对整层翻转不变。实际模型取二维简单方格，面内耦合 $K$。纵向在这一页用自然耦合 $k$，最后恢复 $k=K$。这与[按横向分块的计算](Slab189.md)中使用 $s=\tanh k$ 不同。全程不用估计临界点。

纵向周期 $H\ge4$ 为偶数。定义
$$
T_{\sigma\tau}=\mu(\tau)e^{k\sum_i\sigma_i\tau_i},\qquad
P_\infty=\log\lambda_{\rm top}(T),\qquad
P_H=H^{-1}\log\operatorname{tr}T^H .
$$
已抽掉各层独立时的配分函数。这里按整层计，求单格量再除以 $|\Lambda|$。$k=0$ 时 $T$ 为秩一投影，主根 $\lambda=1$ 简单。对 $k$ 求导给一整个界面的纵向最近邻相关之和。 对某一点单独的纵向耦合求导给该点的最近邻函数。下面的计算均可解释为 $k=0$ 附近的形式幂级数。

1. 对 $[k^m](P_H-P_\infty)$，任何出现的单个平面连通自旋相关至多为 $m-H+2$ 点。低于 $H$ 时整个差为零。因此首项只含平面二点矩阵，下一允许阶只需再加平面四点。此结论对任意阶、任意有限平面成立。
2. 令 $G_{xy}=\langle\sigma_x\sigma_y\rangle_\mu$，对任意 $i,j,l$ 记 $M_{xijl}=\langle\sigma_x\sigma_i\sigma_j\sigma_l\rangle_\mu$，允许点重合。设
$$
F_{xy}=\frac16\sum_{i,j,l}M_{xijl}M_{yijl}
        -\frac12\operatorname{tr}(G^2)(G^2)_{xy}.
$$
有
$$
\boxed{P_H-P_\infty=\frac{k^H}{H}\operatorname{tr}G^H+
        k^{H+2}\operatorname{tr}(G^{H-2}F)+O(k^{H+4}).}
$$
平面为任意有限均匀铁磁图时，按矩阵元素逐项有
$$\boxed{-\tfrac13 G^4\le F\le G^4.}$$
四次方是矩阵乘法。以上不是对整个温度函数的余项估计。

## 一　先把高度部分完全分开

把 $m$ 条纵向键编号。每个键的一端在偶层，另一端在奇层。对每个水平层内的自旋矩用连通累积量 $\kappa$ 展开。零场对称性令每个块大小为偶数，独立层使每个块只能在同一高度。这样得到两份对 $[m]$ 的偶块分划 $\pi,\rho$，每个键号在两侧各属于一个块，在块间给一条边。不同块可以有相同高度，即使同层也不必合并。取对数时按连通分量的集合分划相消，只留这张二分多重图连通的情形。

固定偶侧某块高度为 0，令 $h_L(\pi,\rho)$ 数相邻高度差 $1$ 的赋值个数。$L=\infty$ 在整轴赋值，$L=H$ 在模 $H$ 的环上赋值。单键可向上也可向下，但给定相邻的偶、奇层后，实际边唯一。纵向按每层计，固定偶侧起点的因子恰为 $1/2$，来自 $H/2$ 个偶起点除以 $H$。对自由长区间，距边界超过 $m$ 时所有连通图的赋值均能放入，因此相同的因子适用于无限高。于是
$$
[k^m]P_L=\frac{1}{2m!}
 \sum_{\pi,\rho\ \text{连通}} h_L(\pi,\rho)
 \sum_{x_1,\ldots,x_m}\prod_{D\in\pi\sqcup\rho}\kappa(x_i:i\in D).
$$
固定一条键的水平位置，乘 $m$，即得相应最近邻函数的 $k^{m-1}$ 系数。只需离线计算与平面无关的高度整数。

对 $m=2,4,6,8$，偶块分划数为 $1,4,31,379$。[Winding189.py](Winding189.py) 对每对分划逐个判连通，选一棵树赋高度并对剩余边检查。六阶纵向配分函数求导后的七类收缩系数如下。各类只列一个代表，水平位置全部求和。栏中数字是各块的大小，以及两侧块交集的非零大小。八阶表按这三个特征**汇总**，不假设八阶非同构图一定由三个特征区分。

| 偶侧 | 奇侧 | 交集 | 直线系数 | 周期 4 减直线 |
|---|---|---|---:|---:|
| 222 | 222 | 111111 | 10 | 6 |
| 222 | 42 | 21111 | 18 | 6 |
| 42 | 42 | 222 | 3 | 0 |
| 42 | 42 | 3111 | 3 | 1 |
| 222 | 6 | 222 | 1 | 0 |
| 42 | 6 | 42 | 1/2 | 0 |
| 6 | 6 | 6 | 1/120 | 0 |

可见整个六点块和一部分四点块从差中消失。若只取四层周期量自身，这些高阶项依然存在。

## 二　任意偶周期的消项证明

把整轴高度按模 $H$ 投影。根固定为零，两个整轴赋值投影相同则每条边的有向高度差相同，因为 $+1,-1$ 在模 $H$ 下不同。连通性推出两赋值相同。能还原为直线的高度赋值逐个抵消。

将环的每个相邻层间隔叫作一个位置，总计 $H$ 个。若环上有一处没有被任何边经过，就沿那里剪开环，所有相邻高度仍相差一；再把根移回零，就构造出一个直线赋值。故余下的赋值必须经过所有 $H$ 处。若某块有 $d$ 个端点，它周围的 $d$ 条键最多覆盖两处，剩下的 $m-d$ 条至多再覆盖 $m-d$ 处。这证明
$$H\le 2+m-d.$$
[Lift189.lean](Lift189.lean) 的 `gap_lift`、`lift_unique` 和 `degree_bound` 直接在任意有限标号边集上证明这三步。每一条边在有关图中恰好对应一个键号。

若 $H=4$，任意连通二分图根固定后均有 $2^{|\pi|+|\rho|-1}$ 种环赋值。若去掉平行边后是树，在整轴上逐点上移或下移也有相同个数。消项不依赖四点函数的具体数值。


## 三　用真实传递矩阵把前几族绕行求和

令 $\langle f,g\rangle_\mu=\sum_\sigma\mu(\sigma)f(\sigma)g(\sigma)$。按整层翻转的奇偶性分块。偶块去掉主投影后从 $k^2$ 开始，奇块从 $k$ 开始。设 $y=k^2$，$\lambda=1+d y+e y^2+\cdots$，用核与 $\mu$ 相乘定义算子
$$
 A(\sigma,\tau)=\sigma\cdot\tau,\quad
 B(\sigma,\tau)=(\sigma\cdot\tau)^3/6,\quad
 C(\sigma,\tau)=(\sigma\cdot\tau)^5/120 .
$$
奇块除以 $k\lambda$ 后
$$
 N(y)=A+y N_1+y^2N_2+\cdots,\qquad
 N_1=B-dA,\quad N_2=C-dB+(d^2-e)A.
$$
其中 $d=\operatorname{tr}(G^2)/2$。从 $\operatorname{tr}(T/\lambda)^H$ 的对数直接得到
$$
 [k^{H+2j}](P_H-P_\infty)=\frac1H[y^j]\operatorname{tr}N(y)^H,
 \qquad 2j<H.
$$
限制严格小于是因为偶块和对数二次项从 $2H$ 开始。$H=4$ 时不能用 $j=2$ 的简式。

令 $P$ 把平面坐标向量映为单自旋函数，$Q$ 是在 $\mu$ 下的伴随。则 $A=PQ,\ G=QP$。循环移动迹内的因子可得
$$
\begin{aligned}
d_{H,0}&=\operatorname{tr}(G^H)/H,\\
d_{H,1}&=\operatorname{tr}(A^{H-1}N_1)=\operatorname{tr}(G^{H-2}F),\quad F=QN_1P,\\
d_{H,2}&=\operatorname{tr}(A^{H-1}N_2)
 +\tfrac12\sum_{i=0}^{H-2}\operatorname{tr}(N_1A^i N_1A^{H-2-i}).
\end{aligned}
$$
[Trace189.lean](Trace189.lean) 对非交换环上的循环迹验证一次、二次标记的公式，以及任意矩形矩阵的降维。$d_{H,2}$ 中间的两个 $N_1$ 若相邻，能在同一平面出现六点函数。按 $H$ 求母函数时，$\sum_{i\ge0}z^i A^i=I+zP(I-zG)^{-1}Q$。故任意位置的两处反馈可用同一个平面预解式处理。对固定 $j$，将 $N(y)=A+\Delta N$ 代入 $-\log\det(I-zN(y))$，正次 $[y^j]$ 部分只需
$$
 [y^j]\sum_{p=1}^j\frac{1}{p}
 \operatorname{tr}\left[(z(I-zA)^{-1}\Delta N)^p\right] .
$$
先按所有 $H$ 求和，再取所需偶数 $H>2j$。这里高度 $H$ 已消为一个标记，不必对每个 $H$ 重新对角化。$j$ 不固定时，所需平面数据仍随阶数上升。

## 四　首反馈的逐项定界

写 $X=(G_{xi}G_{jl},G_{xj}G_{il},G_{xl}G_{ij})$，$Y$ 将 $x$ 换成 $y$，$J_x=(\sum X-M_{xijl})/2$。铁磁零场下，对每一个配对都有 $0\le J_x\le X_a$。下界用第 136 轮的有限图 Lebowitz 证明。对上界，取两个独立副本 $\sigma,\tau$，令 $q_i=\sigma_i\tau_i$。当 $q$ 固定，$\sigma$ 在 $q$ 相等的边上取 $2K$、其余边取零。此时任意四点的未归一化自旋和非负。用
$$1+q_x q_i-q_x q_j-q_i q_j=(1-q_xq_j)(1-q_iq_j)\ge0$$
乘该和再对 $q$ 求和，得到 $M_{xijl}+X_1-X_2-X_3\ge0$。其他配对同理。[Cross189.lean](Cross189.lean) 从原始有限图 Gibbs 权推导这个不等式。

令 $O(X,Y)=\frac16\sum_{a\ne b}X_aY_b$。逐三元组的消项为
$$
\frac{M_{xijl} M_{yijl}-\sum_a X_aY_a}{6}
 = O(X-J_x,Y-J_y)-\frac13J_xJ_y .
$$
右侧的减法对三个坐标同时进行。因为 $0\le J_xJ_y\le O(X,Y)$，左侧在 $[-O(X,Y)/3,O(X,Y)]$ 内。对三元组求和，三个相同配对正好给 $F$ 的减项，六种交叉配对的均值给矩阵乘积 $G^4$。[Feedback189.lean](Feedback189.lean) 与 [Kernel189.lean](Kernel189.lean) 的 `winding_bound` 已从真实有限均匀铁磁图的 Gibbs 和证明这个逐项夹界。再乘非负的 $G^{H-2}$ 并取迹，便有
$$-\tfrac13\operatorname{tr}G^{H+2}\le d_{H,1}\le\operatorname{tr}G^{H+2}.$$
单独一柱时 $G=1$，$F=-1/3$，下界取等。若改用 $s=\tanh k$，因为 $k=s+s^3/3+\cdots$，$[s^{H+2}]$ 还要加 $\operatorname{tr}G^H/3$。

## 五　直接读出最近邻

令 $U_o$ 为水平坐标 $o$ 的纵向最近邻。用第 1 节的带标记公式，设 $J_{oijl}=(G_{oi}G_{jl}+G_{oj}G_{il}+G_{ol}G_{ij}-M_{oijl})/2$，得
$$
\begin{aligned}
[k]U_o &= (G^2)_{oo},\\
[k^3]U_o &=3(G^4)_{oo}
 -4\sum_{i,j,l}J_{oijl}G_{oi}G_{jl}
 +\tfrac23\sum_{i,j,l}J_{oijl}^2 .
\end{aligned}
$$
对活动度 $s$ 的三阶再加 $(G^2)_{oo}/3$。四个指标可重合，已包含归一化。与[第 146 轮单层表达](PlaneFourth146.md)相对照，这里的连通量把随平面面积平方增长的部分在求和之前消掉。单柱代入给出 $U_o=\tanh k$ 的三阶项。全温度函数仍需任意多的平面连通输入。

运行 `python -B -X utf8 Winding189.py` 和 `python -B -X utf8 Trace189.py`。后者从独立的有限平面自旋权计算主根、周期迹、分划收缩，比较了 5 种平面、4 种周期和至多十二阶的若干不同系数。含一组混合符号的代数测试，铁磁不等式仅用于非负耦合。记录见 [Trace189.json](Trace189.json) 和 [Winding189.json](Winding189.json)。
