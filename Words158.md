# 第 158 轮　角行列式的有符号拆分与主子式递推

## 半阶分解

保持 $t=\tanh K$，$K>0$。令
$$\tau(H,F)=\det(I-FH),\qquad R(H,F)=H(I-FH)^{-1}.$$
外部变量 $z$ 可以吸收到 $F$ 中。真实角矩阵为 $C=C_{n+1}$，中心 $c$ 的行列式是 $\tau(C,z\operatorname{diag}(w_c))$。以下分解对任意对角外场都成立。

选择头部配置的一位 $i$。将两端都按该位的正负分组，其余位和尾构型保持相同顺序，记半阶为 $m=\dim C/2$。设
$$r=(1+t)/2,\qquad s=(1-t)/2,\qquad
L=\begin{pmatrix}rI&sI\\sI&rI\end{pmatrix}.$$
[Words158Physical.split_square](Words158Physical.lean) 按内部格点 $(0,0,i)$ 的正负分别求和，去掉连接两边界该位的两个边因子，得到 $m$ 阶的 $P,Q$，满足
$$C=L\operatorname{diag}(P,Q)L.$$
[Words158Corner](Words158Corner.lean) 验证两个子核都对称且逐项正。这里没有假定非主子式的值，$P,Q$ 由物理求和定义。若需要直接从 $C$ 得到它们，$C_{++}=r^2 P+s^2Q$ 和 $C_{--}=s^2P+r^2Q$ 在 $t>0$ 下可以解出两者。全翻转将两者相互重标号。

写真实权为 $\operatorname{diag}(F,G)$，先考虑辅助权 $W_0=\operatorname{diag}(F,-F)$。关键消去式为 $L W_0 L=tW_0$。因此
$$\tau(C,W_0)=p q,\qquad p=\tau(P,tF),\quad q=\tau(Q,-tF).$$
设 $p q\ne0$，$A=R(P,tF),\ B=R(Q,-tF)$。则 $R(C,W_0)=L\operatorname{diag}(A,B)L$。纠正到真实权时只需改变负号块。由行列式更新式
$$\tau(H,F+G)=\tau(H,F)\,\tau(R(H,F),G)$$
得到
$$\boxed{\tau(C,\operatorname{diag}(F,G))=p q\,\tau(s^2 A+r^2 B,F+G).}$$
[Words158](Words158.lean) 和 [Words158Split](Words158Split.lean) 分别验证基本代数和半阶公式，[diagonal_reduce](Words158Physical.lean) 对接真实 $C$。三个行列式均为 $m$ 阶。若只有一个中心负号权乘上标量 $\lambda$，则 $F$ 保持不变，右侧只需将 $F+G$ 换成 $F+\lambda G$。

## 消去非主子式

令 $E_i$ 表示只在第 $i$ 个对角元为 1 的矩阵。对任一子核，简记 $D=\tau(H,F)$，$D_i=\tau(H,F+E_i)$，$D_{ij}=\tau(H,F+E_i+E_j)$。这里 $i,j$ 是完整半边界构型的下标。记
$$J_i=D-D_i,\qquad \Delta_{ij}=D_iD_j-DD_{ij}.$$
[Words158Jacobi](Words158Jacobi.lean) 直接验证
$$J_i=D R_{ii},\qquad \Delta_{ij}=D^2 R_{ij}^2$$
其中 $R=R(H,F)$，$H,F$ 对称。证明用矩形乘积换序将两个坐标的改动缩到二阶行列式。对满核的负号块作改动，记其对应下标为 $i^-,j^-$。写 $x=s^2 q,\ y=r^2 p$，则 [Words158Close](Words158Close.lean) 的 one_closed、two_closed 给出
$$J_{i^-}(C,W_0)=xJ_i(P,tF)+yJ_i(Q,-tF),$$
$$\left[\Delta_{i^-j^-}(C,W_0)-x^2\Delta_{ij}(P,tF)-y^2\Delta_{ij}(Q,-tF)\right]^2
=4x^2 y^2\Delta_{ij}(P,tF)\Delta_{ij}(Q,-tF).$$
两式都只用主行列式。对连续外场 $zF$，靠近 $z=0$ 时 $D>0$ 且 $R_{ij}>0$，所以 $R_{ij}=\sqrt{\Delta_{ij}}/D$，双点式取正交叉项。开方正支只在该邻域使用。[Words158Germ](Words158Germ.lean) 以有限行列式和伴随矩阵的连续性证明这个分支，[corner_tau](Words158Corner.lean) 对任意真实输入权 $w$ 给出邻域内的仅主行列式恢复公式。越过邻域可直接使用无开方的半阶式或对已确定的行列式多项式延拓。若 $p q=0$，有分母的表示需先消除可去奇点。

## 真正向前一半宽递推的特殊外场

令 $\Pi_n=\operatorname{diag}\prod_j\chi(u_j)$，$\chi(x)=\prod_i\sigma_i(x)$。对全体位作奇偶插入，[Words158Parity.parity](Words158Parity.lean) 证明
$$\tau(C_{n+1},z\Pi_{n+1})=
\prod_{x\in X}\tau\left(C_n,z t^{|I|(n+1)}\chi(x)D(x)\Pi_n
\operatorname{diag}(w_x)^2\right).$$
使用 [Flip155Wire.kernel_signed](Flip155Wire.lean) 的 $K\Pi K=t^{|I|(n+1)}\Pi$ 和 [Corner155.grow_square](Corner155.lean)。消去两边核以后按头部配置自然分块，各支的一份 $w_x$ 移到另一边形成平方。此式无分母，对任意实 $t,z$ 成立。下一层增加的 $w_x^2$ 不能丢掉，故这条等式还不能直接迭代成零场物理行列式的标量闭式。

## 三点主子式更新与实场检查

以下是纸笔推导和独立有理计算。令 $T=I-z\sqrt W C\sqrt W$，$W$ 正对角，$0<z<1/\lambda_{\max}(WC)$。$T$ 严格正定且非对角元为负，逐个消元时主元正，非对角仍负。写 $d=\det T[S]$、$a_i=\det T[S+i]$、$b_{ij}=\det T[S+i+j]$、$\delta_{ij}=a_i a_j-d b_{ij}$。消去 $S$ 的 Schur 补对角元为 $a_i/d$，非对角为 $-\sqrt{\delta_{ij}}/d$。所以
$$d^2\det T[S+i+j+k]=a_i a_j a_k-a_i\delta_{jk}-a_j\delta_{ik}-a_k\delta_{ij}
 -2\sqrt{\delta_{ij}\delta_{ik}\delta_{jk}}.$$
这里三项乘积前是负号。将 $i$ 固定为下一步新增坐标，可用 $O(m^2)$ 个缓存和 $O(m^3)$ 次算术更新整张 $m$ 阶行列式，无须枚举所有子集。这个算法不宣称快于一般稠密消元。

[Words158Check.py](Words158Check.py) 在路径横图，$(|I|,n)=(1,3),(2,1),(2,2),(3,1)$、$t=1/4,2/3$，$z=1/1000$ 上逐项用有理数计算。由单增双增主行列式开方重构两个 $R$，只接受分子分母精确平方，再验证逆方程。另独立核查真实半阶分解、三点更新、全奇偶插入以及负场删行。八组都通过，见 [精确记录](Words158Check.json)。例如两点单边、半宽二、$t=1/4$，原矩阵 16 阶，负号块乘 $\lambda=-125/27,-5/3,-3/5$ 时，纠正项剩余阶数依次为 6、4、6。

上述八件 Lean 4.8 源码的主结论均通过检查，公理列表只有标准三项。单增与双增的扰动是完整边界构型的选择，通常不能由一个真实中心位同时实现。公式提供降阶和主子式闭合，其代价是子核与外场族增大。这里没有得到仅用固定个实际中心标量就能迭代到任意半宽的递推。

