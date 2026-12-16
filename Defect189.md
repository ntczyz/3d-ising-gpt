# 第 189 轮　每一阶的平面自旋输入来自同一个核

[绕圈公式](Winding189.md)的困难是更高阶会要求平面的更多点函数。对简单方格层，可以从一个只有四个方向指标的平移不变核生成全部平面输入。所取子矩阵大小随端点和连线路径增加。这个结论没有把三维模型化成固定维的传递矩阵。

## 一　同时插入多条平面键

对平面图的有向边 $e$ 记方向 $d(e)\in\{0,1,2,3\}$，依次为东、北、西、南。$B_{ef}$ 非零当且仅当 $e$ 终点为 $f$ 起点且 $f\ne\bar e$。其值在 $\{d(e),d(f)\}=\{0,3\}$ 时为 $-1$，其余为 $+1$。这是把半角相位按边方向作对角共轭后的实形式。令 $T$ 对每条边的两个朝向放同一活动度 $t_e$。

采用 [Chelkak、Cimasoni 与 Kassel 的平面 Kac–Ward 公式，式 (1.4)–(1.5)](https://arxiv.org/pdf/1507.08242#page=6)，约化无源和的平方是 $\det(I-BT)$。将两侧平方根活动度移到右侧不改行列式。零或负边权可由多项式恒等延拓处理。这个平面定理是外部输入。

令 $\epsilon_e=\sigma_u\sigma_v$，在任意无向边集 $D$ 上插入 $\prod_{e\in D}(1+z\epsilon_e)$。单边乘积化为 $1+t_e z+(t_e+z)\epsilon_e$。令 $U$ 在 $D$ 的两个朝向取 $z$，其他位置为零。逐列清分母得到
$$
\left\langle\prod_{e\in D}(1+z\epsilon_e)\right\rangle^2
=\frac{\det(I+TU-B(T+U))}{\det(I-BT)}
=\det(I+z\,\mathcal K_{\vec D,\vec D}),
\qquad \mathcal K=(I-BT)^{-1}(T-B).
$$
这里 $\vec D$ 包含 $D$ 的全部有向边。一般 $t_e$ 可以互异。把 $U$ 分解为挑选列和挑选行的矩形矩阵之积，再用 $\det(1+UV)=\det(1+VU)$ 降维。[Defect189.lean](Defect189.lean) 从单边恒等式、分块三角消元开始，核验了矩形行列式恒等式、有限秩更新、消去真空平方以及形式平方根的逐项提取。

对偶数个平面端点 $S$，任选 $\partial D=S$。左侧平方前多项式的 $z^{|D|}$ 系数就是 $\langle\sigma_S\rangle$。平方根在 $z=0$ 的常数项固定为 1，故不需要对终值猜符号。若右侧第 $m$ 项为 $d_m$，平方前第 $m$ 项为 $c_m$，则
$$2c_m=d_m-\sum_{i=1}^{m-1}c_i c_{m-i},\qquad c_0=1.$$
也可对行列式取对数再求导，
$$2m c_m=\sum_{j=1}^m(-1)^{j-1}\operatorname{tr}(\mathcal K_{\vec D,\vec D}^{\,j})c_{m-j}.$$
[Planar189.py](Planar189.py) 用后一式。换一套连接不会改变最后的自旋函数，因为平面图上 $\prod_{e\in D}\epsilon_e=\sigma_{\partial D}$。

## 二　无限方格与 Pfaffian

所有平面边取相同活动度 $b$，$|b|<1/3$。由每行至多三个非零元，
$$
\mathcal K=bI-(1-b^2)\sum_{j\ge1} b^{j-1} B^j.
$$
任意有限组矩阵元是有限图极限，截至 $j=N$ 的单元误差当 $0\le b<1/3$ 时至多 $3(3b)^N/(1-3b)$。用有向边的起点作平移坐标，在傅里叶空间只需将 $B$ 换成 $4\times4$ 的矩阵 $B(p)_{df}=e^{\mathrm i p\cdot v_d}\varepsilon_{df}$，$\varepsilon$ 是上述转角符号并在逆向时为零。于 $[-\pi,\pi]^2$ 取 Fourier 系数即给同一核。

把每条无向边按东或北为正向，然后排反向。令 $J$ 是每个朝向对上的 $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ 直和。查四个方向得 $B^\top J=JB$。所以均匀情形 $J\mathcal K$ 反对称，且
$$
\langle\sigma_{\partial D}\rangle=\operatorname{pf}((J\mathcal K)_{\vec D,\vec D}).
$$
理由是 $\operatorname{pf}(J_D+z(J\mathcal K)_D)$ 平方为上述行列式，常数为 1，比较最高次项即可。

**非均匀边权的细节。** 一般 $\mathcal K$ 本身不再满足同一关系。写 $S=I-T^2$，$L=(I-BT)^{-1}B=B(I-TB)^{-1}$。则 $L^\top J=JL$，$\mathcal K=T-LS$，故 $JS\mathcal K$ 反对称。其主 Pfaffian 必须除以 $\prod_{e\in D}(1-t_e^2)$，这里先取 $|t_e|<1$。直接套用均匀反对称式在非均匀小图上失败，原因是 $T$ 和 $B$ 不交换。行列式公式对两种情形都成立。


## 三　任意纵向键重数的直接公式

最近邻观测记 $O=\sigma_{o,0}\sigma_{o,1}$。先在所有层相互独立的背景中计算。给纵向边 $e$ 独立权 $s_e$。对有限边集 $B$，记 $S_j(B)$ 为高度 $j$ 的所有奇度端点。定义
$$
D_B=\prod_j g_b(S_j(B)),\qquad N_B=\prod_j g_b(S_j(B)\triangle S_j(\{e_o\})),
$$
其中 $g_b$ 是上节同一个核生成的平面自旋相关，奇数点为零，空点为 1。对任意有限重数向量 $\alpha$，$B(\alpha)$ 是正次数的键集。把分子除以分母即可得
$$
c_\alpha=
 \mathbf1_{\alpha\ \mathrm{无重边}} N_{B(\alpha)}
 -\sum_{\emptyset\ne B\subseteq B(\alpha)}D_B\,c_{\alpha-\mathbf1_B}.
$$
此处将 $c_0=N_\emptyset=0$ 包括在内。所有边的活动度是独立的，求和项没有排列阶乘。右侧严格降低总次数。每一高度割必须与观测的穿越次数同奇偶；断了一层后，远处归一化权消去，因而被用到的高度割为包含观测割的连续区间。这也是 [Lines189.py](Lines189.py) 的筛选条件。

对 $0\le b=|t|<r$，在均匀铁磁线上
$$U_1(t)=\sum_{\alpha} c_\alpha(t)t^{|\alpha|}.$$
负 $t$ 用二分格的单侧反转。由[绝对收敛估计](Radius189.md)，在均匀线的正支上 $\sum_\alpha |c_\alpha(t)| r^{|\alpha|}\le M$。证明先在大有限盒保留每条边的独立变量，对每个固定纵向重数向量求完水平和。平面核的绝对级数给每个固定 $D_B,N_B$ 的极限。取任意有限批 $\alpha$ 再取上确界即得界。固定纵向次数但允许无限远水平位置时，需排除质量逃到无穷远。归一化消去与观测无关的分量，远到格距 $R$ 的项总次数至少为 $R$，用 $M(|t|/r)^R$ 一致控制，因此可以恢复真正的无限体积和。对固定 $s$ 展开，截到纵边奇数阶 $d$ 的误差至多 $M(|t|/r)^{d+2}$。

[CheckPlanar189.py](CheckPlanar189.py) 对 4 组真实小截面直接枚举全部 608 个自旋子集（其中 304 个偶数子集），另测 239 组路径插入的整份多项式。对两组 $2\times2$ 各自计算全部位置的纵向键标记至五阶，与整层传递核对。对 $2\times3$ 增加一次含零权的检验，完整传递到八阶。详见 [Planar189.json](Planar189.json)。另有 [CheckTree189.py](CheckTree189.py) 中 812 例 Pfaffian 主子式验证。

## 四　把无限多个位置的求和改成有限输入

在铁磁线上，有限横截面 $A$ 的平面自旋联合权可以只选一棵生成树 $\mathcal T$。用 $D\subseteq\mathcal T$ 的奇端点 $S=\partial D$ 枚举全部偶数点集，二者一一对应。全体 $2^{|A|-1}$ 个矩由一个 $2(|A|-1)$ 阶矩阵的成对主子式给出。由自旋特征函数的正交性，边缘分布为
$$
\mu_{b,A}(\sigma)=2^{-|A|}\sum_{D\subseteq\mathcal T}
 g_b(\partial D)\prod_{e=(i,j)\in D}\sigma_i\sigma_j .
$$
当 $A$ 连通且不含环的树边连接均在平方格上，这一式直接适用。一般有限点集可添入连接点，最后对其边缘化。

下一步见[无限平面背景与上下夹界](Cylinder189.md)。那里不再把纵向按小 $s$ 展开。


[Skew189.lean](Skew189.lean) 另核验四个方向的符号、非对易矩阵的 $L^\top J=JL$、$K=T-LS$ 满足的方程及 $(JSK)^\top=-JSK$。这里用到了两个朝向的活动度相同。
