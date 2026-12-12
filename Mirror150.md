# 正的多标记交替和与逐点首返消元

取 [Mirror149](Mirror149.md) 的有限横图和对称传递矩阵 $T=H V H$。横边因子 $q=e^K$，竖向参数 $t=\tanh K$，$K>0$。$V$ 已除以每个位置的 $2\cosh K$。涉及双侧传递时也可换成 $\widehat T=q^{-|E|}T$，总权相应乘正的标量。

## 1　单个层距的二阶差分会变号

令 $D_a$ 是自旋乘积 $\chi_a$ 的对角矩阵，在周期 $m$ 上记

$$
F(d)=\operatorname{tr}(D_b T^d D_a T^{m-d}).
$$

[OrbitGap149.lean](OrbitGap149.lean) 给出的一阶比较不能直接迭代为对不同标记的凸性。取横向开链 $P_n$，站点从 0 编号，$K=(\log 3)/2$。以下三例都满足

$$
F(d)>F(d+2)>F(d+4)>0,\qquad F(d)-2F(d+2)+F(d+4)<0.
$$

| n | m | a | b | d |
|---|---|---|---|---|
| 3 | 12 | 0 | 2 | 0 |
| 4 | 24 | 0 | 3 | 1 |
| 6 | 14 | 0,1 | 4,5 | 0 |

[Mirror150Gap.lean](Mirror150Gap.lean) 按 $C_{xy}=3^{\#\{i:x_i=y_i\}+\#\{i:y_i=y_{i+1}\}}$ 逐项计算，三个精确整数三元组见 [日志](Mirror150Gap.log)。这里 $C$ 将横边全部放在到达层。它与 $T$ 相差正标量和对角相似变换，所有标记与相似变换交换，所以每个三元组同乘一个正数。第一例的整数二阶差为 $-188073970887964873457664000$。归一配分函数、减去不依赖层距的乘积项均不改变符号。该有限检查使用 Lean 的 native_decide，依赖 Lean.ofReduceBool。

同一标记 $a=b$ 有额外正性。将对称正定矩阵 $T$ 正交对角化后，各项为 $|(D_a)_{ij}|^2\lambda_i^d\lambda_j^{m-d}$，每个偶阶差都含非负的偶次幂因子。不同标记之间的交叉系数没有这一性质。

## 2　交替选择的是多点插入的左右位置

写 $Z_{A,G}=\chi_A P_G$，其中 $P_G$ 翻转 $G$ 中的自旋。在这些矩阵的非负线性组合上，下列操作保持非负系数。

* $X\mapsto T^k X T^k$ 由 [Mirror149](Mirror149.md) 的双侧正传递给出。
* $X\mapsto D_a X$ 切换 A 中的标记。
* $X\mapsto D_a X\pm X D_a$ 在同一次切换上乘 $1\pm\chi_a(G)\in\{0,2\}$。

任意有限次复合后取迹非负，因为只有 $Z_{\varnothing,\varnothing}$ 有非零迹。特别地，令 $X_0=1$，$X_j=[D_{a_j},T^{k_j}X_{j-1}T^{k_j}]$，则

$$
\operatorname{tr}(T^c D_b T^d X_r T^d T^c)\ge0.
$$

展开后是 $2^r$ 项交替和，每个标记按从左或从右插入决定正负。单个交换子复现一阶层距差。多个交换子一般引入多个标记，其展开与上节二阶反例兼容。[Mirror150Mixed.lean](Mirror150Mixed.lean) 对任意列表证明了此式和三种闭包，代码采用 $\widehat T$。

## 3　同一个投影可以在两种基下读取

将 $Z_{A,G}$ 的矩阵元按自旋对 $(x,y)$ 摊平，得到矩阵 $C_{(A,G),(x,y)}$。它在 $G=x\oplus y$ 时等于 $\chi_A(x)$，其余为零。由 Walsh 正交性 $CC^\mathsf{T}=2^N I$。设 $P$ 表示未除横边标量的双侧核，并让 $p$ 是任意布尔函数。则

$$
 P C=C(T\otimes T),\qquad
 \operatorname{diag}(p(G)) C = C\operatorname{diag}(p(x\oplus y)).
$$

特别地，$\Pi_i=(\mathrm{Id}+\operatorname{Ad}_{D_i})/2$ 是筛出 $G_i=0$ 的门，也是筛出两份自旋在 i 同向的门。$Q_i=1-\Pi_i$ 筛出异向。$Q_i X=D_i[D_i,X]/2$。任意这些门和传递的非负和、乘积和首返截断在两种基下均有非负条目。[Mirror150Dual.lean](Mirror150Dual.lean) 直接验证了两条矩阵交织等式及它们在首返和截断下的保持。$CC^\mathsf{T}$ 的正交性只用于解释换基。

**适用范围。** 后文的翻转比较、乘积逐项夹界和条件概率界适用于自旋基，包括双自旋基。换基矩阵含符号，不能靠交织把逐项相对误差搬到 Pauli 基。单份自旋逐点固定为 $+$ 时亦不需任何双副本。

## 4　首返与固定步数截断

以下 $A$ 是任意有限状态非负矩阵。令 $\Pi=\operatorname{diag}(p)$，$Q=1-\Pi$。若只保留门内的状态，首返矩阵和保留两端的传递为

$$
B_j=\Pi(AQ)^j A\Pi,\qquad R_n=\Pi A^n\Pi,\qquad
R_{n+1}=\sum_{j=0}^{n} B_j R_{n-j}.
$$

$j$ 是内部未命中次数，$B_j$ 代表 $j+1$ 步。截断 $F_R(A)=\sum_{j=0}^{R-1} B_j$。矩阵保持原尺寸，门外行列归零，可随时删去。若 $A$ 对称，则每个 $B_j$ 也对称。$R\ge1$ 时，在命中块有 $F_R(A)_{xy}\ge A_{xy}$，所以原支撑内部严格正时，新支撑内部仍严格正。[Mirror150Renew.lean](Mirror150Renew.lean) 和 [Mirror150Support.lean](Mirror150Support.lean) 证明更新式、非负及支撑这些结论。

逐点消元时下一步的 A 可以取上一步的 $F_R(A)$。此后的一步表示先前一段首返，$R$ 限制每一级的嵌入步数。若 $A_0=zT$，消去 $k$ 个点后的条目是 z 的非负系数多项式，次数至多 $R^k$，保留了真实时间。每个保留子路径的旧门只读取已经消去的位置。以下代数论证不需要列举这些时刻。

## 5　单点翻转常数在所有截断中相同

设 f 是翻转某个尚未消去的自旋的对合。给定 $c\ge1$，写出逐项端点比较

$$
 A_{xy}\ge0,\qquad A_{xy}\le cA_{f(x),y},\qquad
 A_{xy}\le cA_{x,f(y)}.                                             \tag{1}
$$

非负倍数和有限和保持 (1)。若 A、B 满足 (1)，$AB$ 仍以同一 c 满足 (1)，因为比较左端点时只动 A，比较右端点时只动 B。若门 p 不读取当前自旋，即 $p(fx)=p(x)$，则 $\Pi A,A\Pi$ 也保持 (1)。由此任意先前各点、任意截断长度的 $F_R$ 复合都保持 (1)。该事实不要求被消去的各点彼此独立。

设下一道门 $p(fx)=1-p(x)$，置 $\epsilon=(1+c^2)^{-1}$，$\delta=1-\epsilon$。将求和中间点 y 与 f(y) 配对，每一项至多改变 $c^2$ 倍，得

$$
 \epsilon A^2\le A\Pi A\le\delta A^2.                              \tag{2}
$$

又若 $h\ge0$ 且 $h(y)\le c h(fy)$，则

$$
 \epsilon Ah\le A\Pi h\le\delta Ah.                                \tag{3}
$$

右端不等式用补门即可。原矩阵的非负特征向量 $Th=\lambda h$，$\lambda>0$，也满足这一比较，因为 $Th$ 自动继承左端点界。送进每一步的 h 可始终取同一个向量，在门外的数值不会参与后续计算。[Mirror150Stable.lean](Mirror150Stable.lean) 证明 (1) 的代数闭包与 (2)，[Mirror150Trunc.lean](Mirror150Trunc.lean) 证明 (3)、特征向量界和截断闭包。

对实际 $T$，设横图各点度数至多 d，翻转一个端点自旋至多改变横边半权 $q^d$ 倍，竖边因子至多改变 $(1+t)/(1-t)=q^2$ 倍，故取

$$
 c=q^{d+2},\qquad \epsilon=(1+e^{2K(d+2)})^{-1}.
$$

[Mirror150Physical.lean](Mirror150Physical.lean) 从实际 $T$ 的条目推到 (1)，度数按单点割边数计。对正方形横截面 $d=4$，有 $\epsilon=(1+e^{12K})^{-1}$。双自旋核翻转第一份自旋即可使用同一常数。

## 6　真时与嵌入时钟

在真实谱根处，$A_0=T/\lambda$ 满足 $A_0h=h$，$h>0$。若 $Ah=h$ 在现有支撑上成立，则 $AQh\le\delta h$，所以未命中块的谱半径至多 $\delta$。对 $\sum_{j\ge0}\Pi(AQ)^j A\Pi$ 用 $A\Pi h=h-AQh$ 逐项相消，所得新核在新支撑上仍固定 h，谱半径仍为一。首返中丢弃多于 R 步的余项作用于 h 后恰为 $\Pi(AQ)^R h\le\delta^R\Pi h$。这是**嵌入步数**的界。旧门保持另一位置的比较 (1)，故可反复使用。

若按真实时间观察多点同时命中，不能直接沿用同一尾界。独立均匀自旋时，同时固定 j 个点的命中概率为 $2^{-j}$。相反，若旧门要求每一层都命中，则逐层的受限传递直接满足 (1)，没有变换时钟。

[ReturnLower150.lean](ReturnLower150.lean) 和 [ReturnChain150.lean](ReturnChain150.lean) 用同一 h 直接在有限截断上递推，使谱根的左右夹界免去逐层求 Perron 向量。以上关于无限和的解释只用来区分两种时钟。有限截断一般仍需处理随横截面增大的矩阵。

