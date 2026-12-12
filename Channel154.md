# 第 154 轮　有接触行的齐次递推及最少保留输出

## 1. 矩阵和问题

固定 $K>0,\ t=\tanh K,\ 0<t<1$。设附加行有 $w=|I|$ 个自旋，状态集合 $X=\{\pm1\}^I$，共有 $2^w$ 种配置。写 $W=V(t)$，即单点矩阵 $\left(\begin{smallmatrix}r&s\\s&r\end{smallmatrix}\right)$ 的张量积，其中 $r=(1+t)/2,\ s=(1-t)/2$。对核心矩阵族 $A_j$，定义

$$M_{(i,x),(j,y)}=W_{ij}(A_j)_{xy},\qquad
 U_i(k)=(M^k b)_{i,\cdot}.$$

实际模型取核心横图 $G$，附加横行边集 $E$，接触映射 $\mathrm{face}:I\to J$。将行、核心配置分开后

$$A_b=\mathrm{forward}(t,G)\,
\operatorname{diag}_y\!\left[\mathrm{plane}(t,E,b)
  \prod_{i\in I}(1+t\,\sigma_i(b)\sigma_{\mathrm{face}(i)}(y))\right].$$

这里 $\mathrm{forward}=V\,\mathrm{diag}(\mathrm{plane})$，$\mathrm{plane}$ 为层内各边因子 $1+t\sigma_i\sigma_j$ 的乘积。由 $e^{K\sigma_i\sigma_j}=\cosh K\,(1+t\sigma_i\sigma_j)$，选择该约定只改变已知的总标量。[Channel154Attach](Channel154Attach.lean) 的 **forward_transfer** 证明其与联合图逐项相等。联合图是在无交并上补每点一条从 $i$ 到 $\mathrm{face}(i)$ 的边。该分块恒等式本身不要求 $\mathrm{face}$ 单射。

要检验的 $n$ 阶关系为

$$U_o(k)=\sum_{s\in S}\sum_{d=1}^{n} C_{s,d}U_s(k-d),\qquad
 C_{s,d}=\sum_{a\in X^d} c_s(a) A_{a_1}\cdots A_{a_d}.$$

每个 $c_s$ 是列表上的任意实函数，长度已区分所有次数。系数可以依赖 $t$、图形、目标和阶数。矩阵字的先后顺序固定。以下下界针对这些齐次系数的精确恒等式，不能外推到任意函数关系、近似递推、只在某个主特征向量上成立的式子，或仅从很晚的步数开始的关系。

## 2. 固定自由端的下界

取 $b_{(i,x)}=v_x$ 与行状态无关。假设所有长度 $n+1$ 的向量字

$$A_{a_1}\cdots A_{a_{n+1}}v$$

线性独立。实际 $v=\boldsymbol 1$ 和 $H+1$ 层矩形核心由 [Seed154](Seed154.lean)、[Basis154](Basis154.lean) 给出 $n\le H$ 时的这一条件。以下只在 $k=n+1$ 检验一次。

将待验等式的右边移到左边。初始下一字母的系数向量为 $b_j=W_{oj}$，本节这个 $b_j$ 是标量残差。若选定的前缀以字母 $j$ 结尾，当前位置残差为 $b_j$，把已处理前缀记为 $p$，则更新为

$$b'_k=b_j W_{jk}-\sum_{s\in S} c_s(p)W_{sk}.$$

更新 $n$ 次后，剩下一次真实转移，最后一个字母对应的残差恰是该向量字的系数。独立性要求每个系数都为零。

令 $D_{ii}=\prod_{a\in I}\sigma_a(i)$，$D$ 为对角符号矩阵。由单点乘法或 [Tile148](Tile148.lean) 的 **V_intertwine**、**V_inverse**，

$$WDW=t^wD.$$

取子空间 $\mathcal K=\{v:v|_S=0,\ (Wv)|_S=0\}$。若 $2|S|<2^w$，由秩上界可知它非零。令 $J_*$ 为其中所有向量支撑的并，$J_*\ne\varnothing$。若 $j\in J_*$，取 $v\in\mathcal K$ 满足 $v_j\ne0$，令 $u=DWv$。因为 $Wu=t^wDv$，故 $u\in\mathcal K$ 且 $(Wu)_j\ne0$。把更新式与 $u$ 配对，

$$\sum_k b'_k u_k=b_j(Wu)_j.$$

于是每当 $b_j\ne0$，总能选下一个 $k\in J_*$ 仍有 $b'_k\ne0$。最初 $W_{oj}$ 处处正。归纳产生一个系数非零的长度 $n+1$ 字，矛盾。因此对任意单个目标行也必须有 $2|S|\ge2^w$。

对应 Lean 模块为 [Channel154Free](Channel154Free.lean) 的 **VectorFree**、[Channel154Hidden](Channel154Hidden.lean) 的 **some_active**、**duality**、**escape**、[Channel154Multi](Channel154Multi.lean) 的 **choose_next**、**expanded_multi**，以及 [Channel154Failure](Channel154Failure.lean) 的 **multi_failure**。真正矩形的接口见 [Half154](Half154.lean)。这里是 $n$ 阶在 $n+1$ 步比较，所有次数 $1,\ldots,n$ 都保留。

## 3. 半数输出足够，固定坐标集的判据

更一般地，只要存在实系数 $R_{is}$ 使

$$B_{ij}=W_{ij}-\sum_{s\in S}R_{is}W_{sj}=0\qquad(j\notin S),$$

就有任意向量初态和任意 $k\ge0$ 的恒等式

$$U_o(k+2)=\sum_{s\in S}\left[
  \left(\sum_i W_{oi}R_{is}A_i\right)U_s(k+1)+
  \left(\sum_i W_{oi}B_{is}A_i A_s\right)U_s(k)\right].$$

这是先计算 $U_i(k+1)-\sum_sR_{is}U_s(k+1)$，再从左乘 $W_{oi}A_i$ 求和。次序 $A_i A_s$ 必须保留。条件等价于 $W_{S,X\setminus S}$ 满列秩。因为 $W$ 可逆，所有行限制到 $X\setminus S$ 张成整个该坐标空间。若不满列秩，就有非零 $\mathcal K$，直接使用第 2 节的证明排除相应自由长度内任意精确递推。这一等价解释使用有限维线性代数，Lean 分别证明非零 $\mathcal K$ 的下界和给定 $R$ 的构造。

当 $w\ge1$ 时，任选一个行内点 $a$，取 $S=\{i:i_a=+1\}$，其大小恰是 $2^{w-1}$。令 $i^+$ 为将第 $a$ 位改为正。$R$ 的第 $i$ 行仅在 $i^+$ 一处非零，取值为 $1$ 或 $r/s$，分别对应原来是正或负。对任意 $j\notin S$，乘积矩阵的其余位相同，所以上述条件成立。见 [Channel154Half](Channel154Half.lean) 的 **observed_closed**、**doubled**、**keep_spans**。所以二阶即能达到半数输出，若要同时满足第 2 节的下界假设，可取 $H\ge2$。只保留一行配置时，$w=1$ 给出熟悉的二阶公式，$w\ge2$ 且 $n\le H$ 时则无法精确闭合。

## 4. 混合观测同样受限

允许输出为 $Y$ 中每个 $s$ 对应的任意有符号行组合 $L_s(k)=\sum_i C_{si}U_i(k)$，每个输出仍是核心向量。记 $P=CW,\ Q=DW$，故 $Q^2=t^w I$。改用

$$\mathcal K=\ker P\cap\ker(PQ).$$

若 $2|Y|<2^w$，此空间非零，且 $Q\mathcal K\subseteq\mathcal K$。第 2 节更新式的还原项换成 $\sum_s c_s(p)P_{sk}$，仍被 $u=Qv$ 消去。于是有两个结论。

* 对任意非零非负目标行组合 $a$，其初始系数 $aW$ 处处正，故不能重建。
* 即使 $C$ 可带任意正负号，只要 $C\ne0$，也不可能同时递推所有 $L_s$。若 $P$ 某行在 $J_*$ 非零，就从该处直接选路。否则 $P$ 在 $J_*$ 全零。因 $W$ 可逆，仍有 $P_{si}\ne0$。第一步选 $i$，则对任意 $j\in J_*$ 新残差恰是 $P_{si}W_{ij}\ne0$，以后照常选路。零阶情形直接用 $P\ne0$。

第二个结论不能随意改成重建任意一个有符号目标。取目标行 $a=e_i^\mathsf T W^{-1}$，就有 $\sum_j a_j U_j(k+1)=A_i U_i(k)$，保留 $i$ 这一行即可计算该目标。若把它也列为输出，这只解决该目标自身，仍须另行检查 $U_i$ 能否重建。

[Channel154Kernel](Channel154Kernel.lean) 的 **squared**、**nonempty**、**support** 给出核空间论证，[Channel154Net](Channel154Net.lean) 处理混合系数和实际字，[Channel154Mixed](Channel154Mixed.lean) 的 **target**、**all_targets** 给出上述两个下界。目标和源的系数相互独立，每个目标可自行选择递推多项式。

## 5. 单行、任意初态的另一种检验

若改成任意输入都要成立，单行 $o=+$ 可直接在 $k=L$ 检验 $L$ 阶关系。只需矩阵字长度 $L$ 的独立性。选初态只在某个 $a\ne o$ 处有单位阵，最后一项 $C_L U_o(0)$ 无法提供补偿。对任意 $i\ne o$，$W_{ij}/W_{oj}$ 在 $j\ne o$ 上不恒定。取 $i$ 的负位 $h$ 和另一位 $k$，对比只翻 $k$ 及翻 $k,h$ 两列，比值改变 $(r/s)^2$ 倍。于是非零状态的非零残差总能继续走向非零状态。再把矩阵测试逐列换成向量初态，即得到向量结论。

对应模块为 [Channel154](Channel154.lean)、[Channel154Step](Channel154Step.lean)、[Channel154Residue](Channel154Residue.lean)、[Channel154Physical](Channel154Physical.lean)、[Channel154Vector](Channel154Vector.lean)。该分支和自由端分支检验的步数不同，不能直接互换。
