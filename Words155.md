# 第 155 轮　真实 Perron 态的严格反射正定性

## 结果与坐标

设 $I$ 是任意有限横截面，$E\subseteq I\times I$，$K>0,\ t=\tanh K$。写 $X=\{\pm1\}^I$，
$$D(x)=\prod_{ij\in E}(1+t\sigma_i(x)\sigma_j(x)),\qquad
V(x,y)=\prod_{i\in I}(1+t\sigma_i(x)\sigma_i(y))/2.$$
上式的 $1/2$ 逐点计入，即 $V=2^{-|I|}\prod_i(1+t\sigma_i(x)\sigma_i(y))$。长度 $m$ 的自由条带实际使用右转移
$$K_m(x,y)=\prod_{i=0}^{m-1}[D(y_i)V(x_i,y_i)]\prod_{i=1}^{m-1}V(y_{i-1},y_i).$$
设 $\alpha>0,\ h>0,\ K_m h=\alpha h$。这是 [Words155Cone](Words155Cone.lean) 的 PF 假设，归一化任意。以下定理给任意正特征对，特征对存在性可另由正矩阵定理取得。

* 当 $m=2n$，矩阵 $H(x,y)=h(x,\operatorname{rev}y)$ 对称严格正定。
* 当 $m=2n+1$，每个 $c\in X$ 对应的 $H_c(x,y)=h(x,c,\operatorname{rev}y)$ 都对称严格正定。

这里 $x,y\in X^n$，左右两侧均从外向中心编号。两定理允许 $n=0$。横图无须二分。相邻行耦合和传递方向同时用 $V$，各行共享 $D$。[Words155Reflection](Words155Reflection.lean) 的 even_spd、odd_spd 分别连接 Flip155.duo 和 Flip155.zip，实编输出见 [日志](Words155Reflection.log)。

## 严格性的证明链

1. [Words155Geometry](Words155Geometry.lean) 将两侧各自倒序，内部编号从中心到外，$K_n$ 在同时反转两指标下不变。记 $P_b$ 为选取第 0 位是 $b$ 的投影。对 $n>0$，记 $T_b=K_n\sum_j V(b,j)P_j$，$B_b=K_n\sum_j G(b,j)P_j$，其中 $G=V_{\sqrt t}$，$V=G^\mathsf T G$。[Words155Physical](Words155Physical.lean) 验证真实权的正性与 $V,G$ 可逆。对 $n=0$，$T_b$ 为一阶单位矩阵。
2. [Words155Action](Words155Action.lean) 分离求和变量，得到内部编号下的固定点式
$$\alpha H=\sum_b B_b H B_b^\mathsf T,\qquad
\alpha H_c=\sum_b D(b)V(c,b)\,T_b H_b T_b^\mathsf T.$$
第一式用于 $n>0$。第二式在半宽零仍成立。相同的正映射对任意输入态也给出一步递推，从全 1 矩阵开始保持半正定。
3. [Words155Cone](Words155Cone.lean) 的 approximate 用相对误差证明正态属于这类迭代的闭包。令 $M=K_m$，固定 $o$，取 $0<r\le1$ 满足 $M(i,o)h(o)\ge r\alpha h(i)$。若 $h\le f\le(1+d)h$，置 $\delta=f(o)/h(o)-1$。则
$$h\le\frac{Mf}{\alpha(1+r\delta)}\le[1+(1-r)d]h.$$
因此只需允许正倍缩放，从常数 $\max h$ 出发即收敛到 $h$。有限矩阵的对称性与每个二次型的非负性逐点取极限，给出所需半正定性。
4. [Words155Form](Words155Form.lean) 用二次扰动证明半正定矩阵的二次型零集就是核，并证明逐项正使核不含非零非负向量。[Words155Maps](Words155Maps.lean) 将正加权和的二次型为零拆成每一项为零。偶数情形 $N=\ker H$ 对所有 $B_b^\mathsf T$ 稳定，使用 $G^{-1}$ 得 $P_j K_n^\mathsf T N\subset N$。奇数情形 $v\in\ker H_c$ 给 $T_b^\mathsf T v\in\ker H_b$ 对所有 $b$ 成立。代回任意 $c'$ 的方程，得到 $\alpha v^\mathsf T H_{c'}v=0$，所以各核相同，对所有 $T_b^\mathsf T$ 稳定。使用 $V^{-1}$ 得同一投影条件。
5. [Words155Strip](Words155Strip.lean) 和 [Words155Invariant](Words155Invariant.lean) 删去首层。令 $N_i$ 是把向量嵌入首位 $i$ 的单一切片后属于 $N$ 的子空间。投影条件给 $T_i'{}^\mathsf T N_j\subset N_i$ 对所有 $i,j$ 成立，$T'_i$ 是短一层的同类算子，省掉的正标量为 $D(i)V(j,i)$。可逆性和有限维给 $T_i'{}^\mathsf T N_i=N_i$。故所有 $N_i$ 相同，且共同子空间对每个短算子稳定、仍无非零非负向量。归纳到长度零，此时一维空间的非零子空间必含正向量。逆向逐层使用 $K_n^\mathsf T$ 的可逆性恢复 $N=0$。最后重新标号回到原来从外向内的次序。

[Words155](Words155.lean) 定义二次型和正定性。以上十个 Lean 4.8 文件均独立编译通过，主结论公理列表只有 propext、Quot.sound、Classical.choice。

## 角矩阵对偶的独立检验

以下迹界为纸笔推论。沿用 [Flip155](Flip155.md) 的二分横图和 $C=C_n$，$d=2^{|I|n}$，$\rho=t^{|I|n(n+1)}(1-t^2)^{|E|n^2}((1-t^2)/4)^{|I|n(n-1)}$。对偶给 $C$ 与 $\rho C^{-1}$ 正交相似。$C$ 严格正定时，本征值按 $\lambda,\rho/\lambda$ 配对。若 $d$ 为偶数，恰在 $\sqrt\rho$ 的重数也为偶数。令
$$\kappa(\lambda)=\lambda^2+\rho^2/\lambda^2-2\rho,\quad
u=\operatorname{tr}C^2-d\rho,\qquad v=\operatorname{tr}C^4-4\rho\operatorname{tr}C^2+3d\rho^2.$$
每对贡献 $\kappa$ 和 $\kappa^2$。若 $u>0$，则 $v/u\le \kappa(\lambda_{\max})\le\sqrt v$，而
$$\lambda_{\max}=\sqrt{(\kappa+2\rho+\sqrt{\kappa(\kappa+4\rho)})/2}.$$
若 $u=0$，则全部等于 $\sqrt\rho$。全局翻转与对偶变换交换的符号为 $(-1)^{|I|n}$，故偶数时在各自的全局奇偶扇区内配对，奇数时跨扇区配对。

[Words155Check.py](Words155Check.py) 按 [Bridge155](Bridge155.lean) 的 rect_cons 逐行计算，每个格点用 $b^{|E|}(2b)^{2|I|}$ 清分母，$t=a/b$。对 $t=1/5,2/3$，路径横图 $(|I|,n)=(1,1),(1,5),(2,3),(3,2)$ 及四环 $(4,1)$ 的十组矩阵，用整数乘法逐项检验 $C S C^g S=\rho I$。精确的 $\kappa$ 下界和上界平方保存在 [Words155Check.json](Words155Check.json)，带 float 字段仅为数值核对。例如 $(2,3),t=1/5$ 得 $0.00025314636\lesssim\lambda_{\max}\lesssim0.00025362536$，直接特征值约 $0.00025362481$。此处只检验有限角矩阵。

