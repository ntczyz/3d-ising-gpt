# 有限温度下的严格对分公式

取任意含边的连通有限正方格截面，边可有不同的正耦合。$u=\tanh^2K_\perp\in(0,1)$，$t_e=\tanh K_e$。状态 $S$ 是所有偶数顶点子集，$X_e$ 翻转边的两个端点，$D(u)_{SS}=u^{|S|/2}$。定义归一化有限管长主根 $\lambda(u,\mathbf t)=\rho(D(u)\prod_e(I+t_eX_e))$。所有关系保留真实温度，均匀模型可直接取 $K_\perp=K_e=K$。

## 一步和两个半步的严格差

置 $p=\sqrt u$、$\tau_e=\tanh(K_e/2)$、$t_e=2\tau_e/(1+\tau_e^2)$、$P=D(p)$、$Q=\prod_e(I+\tau_eX_e)$、$L=\prod_e(1+\tau_e)$，并令 $M=QP$。各翻转交换且为对合，故 $Q^2=(\prod_e(1+\tau_e^2))\prod_e(I+t_eX_e)$。这一恒等式已由 Lean 对任意有限边列表验证。由于 $P$ 正定，$M$ 与对称正定矩阵 $P^{1/2}QP^{1/2}$ 相似。连通性与正耦合使 $Q$ 在所有偶源之间的矩阵元均正。

$$\mu=\rho(M)=\lambda(p,\boldsymbol\tau),\qquad
\Lambda=\|M\|_2^2=\left(\prod_e(1+\tau_e^2)\right)\lambda(u,\mathbf t).$$

令 $\ell>0$ 为半步的左 Perron 向量，$M^\mathsf T\ell=\mu\ell$。由正交性 $\langle\ell,(M-\mu)\ell\rangle=0$，

$$\Lambda-\mu^2\ \ge\
\frac{\|(M-M^\mathsf T)\ell\|_2^2}{\|\ell\|_2^2}.$$

真空坐标给出 $\langle\varnothing|(M^\mathsf T-M)\ell\rangle=\sum_S(1-P_S)Q_{\varnothing S}\ell_S>0$。因此任意正实温度及任意含边连通截面都有 $\Lambda>\mu^2$。

## 一个只由格边给出的误差下界

任选截面生成树 $F$，记 $\eta=\prod_{e\in F}\tau_e$，$B=p(1-p)\sum_e\tau_e^2$。有

$$\boxed{\quad\Lambda-\mu^2\ge \left(\frac{\eta B}{L}\right)^2>0.\quad}$$

每个偶源集合在 $F$ 上有一个边子集作为其模二边界，所以 $Q_{\varnothing S}\ge\eta$。每行和为 $L$，因而 $\mu\le L$。真空本征方程给出 $\ell_{\varnothing}\ge(\eta/L)\sum_S\ell_S\ge(\eta/L)\|\ell\|_2$。

对实际键 $e$ 记 $\partial e$ 为两个端点。把选边子集按是否选 $e$ 两两匹配，得 $Q_{\partial e,S}\ge\tau_e Q_{\varnothing S}$，因在这一对上只需 $\tau_e(a+\tau_e b)\le b+\tau_e a$。用 $P_{\partial e}=p$ 代入半步本征方程，有 $\ell_{\partial e}\ge p\tau_e\ell_{\varnothing}$，且 $Q_{\varnothing,\partial e}\ge\tau_e$。在真空坐标和中单取各不同的 $\partial e$，得到至少 $B\ell_{\varnothing}$。代入平方界即得。该界在固定截面上严格为正，生成树乘积可随截面增大而衰减，尚不能推出临界体极限的严格间隙。

## 任意分辨率的递推

令 $A=\log D(u)$、$H_x=\sum_eK_eX_e$，令 $\sigma_j$ 为 $e^{A/2^{j+1}}e^{H_x/2^j}e^{A/2^{j+1}}$ 的主根。$\sigma_j$ 已恢复各个 $\cosh$ 标量。有限维指数的线性展开与自伴变分原理给出

$$2^j\log\sigma_j\ \downarrow\ E_{\max}(A+H_x),\qquad
\log\sigma_0-E_{\max}(A+H_x)
=\sum_{j=0}^{\infty}2^j\log\frac{\sigma_j}{\sigma_{j+1}^2}.$$

在任何固定正温度截面，每个尺度上的求和项均为正。以温度 $K_e/2^j$ 和轴向变量 $u^{1/2^j}$ 重新计算上节的 $\eta_j,B_j,L_j$，由 $\mu_j\le L_j$ 得

$$\log\sigma_0 \ge E_{\max}(A+H_x)
 +\sum_{j=0}^{m-1}2^j\log\left(1+\frac{\eta_j^2 B_j^2}{L_j^4}\right)$$

对任意 $m$ 成立。这一对分的横向边集固定，但新参数通常各向异性；原始等温物理点只在最外层代入。主根的全尺度递推仍包含半步信息，最后式从下侧消去了所有中间本征向量。

## 检验

在只有一条真实横键时，设指数归一化的 $c=\cosh(K_e/2)$、$s=\sinh(K_e/2)$，改用 $Q=\bigl(\begin{smallmatrix}c&s\\s&c\end{smallmatrix}\bigr)$。令 $\mu_\pm$ 为 $QP$ 的两根，$\Lambda$ 是 $PQ^2P$ 的最大根。有 $(\Lambda-\mu_+^2)(\Lambda-\mu_-^2)=(1-p)^2s^2\Lambda$。这项标量恒等式也已 Lean 编译验证。

Quantum144.py 直接枚举单键、正方形、$2\times3$ 和双分叉上的所有物理偶源，以逐边不同的有理 $\tau_e$ 和 $p=2/3$ 作检验。每个主根都由整数矩阵乘法和 Collatz 上下界夹住；四个间隙区间的下端均严格大于各自显式下界。精确下界与向外舍入的间隙区间记录在 Quantum144.json。

Lean 4.8 验证了任意有限边列表的加倍、范数残差、真空严格性、邻键权重比较及去除未知向量的标量不等式。Perron 定理的应用、物理生成树的配对与全尺度量子极限在这里是纸笔推导。第 135 轮已验证 BCH 三次项，本轮的有限真实温度不等式不依赖截断 BCH 展开。完整均匀三维模型的解析解仍待求得。
