# 第 156 轮　幂迹比较和带中心权的角矩阵

## 一般正矩阵

[Words156](Words156.lean) 使用 [Words155Cone](Words155Cone.lean) 的正特征对定义。若有限非空方阵 $A$ 逐项正，$Ah=\alpha h$，$h>0,\ \alpha>0$，则存在 $r>0$ 使每个 $k\ge1$ 都满足
$$r\alpha^k\le\operatorname{tr}(A^k)\le d\alpha^k,\qquad d=\dim A.$$
上界逐行只保留 $(A^k)_{ii}h_i$。下界固定 $o$，取 $r\le\min_i A_{io}h_o/(\alpha h_i)$，用 $A^{k-1}$ 的第 $o$ 行作非负加权，得 $(A^k)_{oo}h_o\ge r\alpha^k h_o$。

对另一有限非空逐项正矩阵 $B$ 和正特征值 $\beta$，甚至允许维数不同。给定 $a>0$，以下条件等价。

1. $\beta\le a\alpha$。
2. 存在与 $k$ 无关的 $C\ge0$，使每个 $k\ge1$ 都有 $\operatorname{tr} B^k\le C a^k\operatorname{tr} A^k$。
3. 存在这样的 $C$，使该不等式在某条无界正整数子列上成立。

由 1 得 2 取 $C=\dim B/r_A$。由 3 得 1 使用 $r_B(\beta/(a\alpha))^k\le C\dim A$。若存在两组正特征对，相互比较给出正特征值唯一性。主定理为 sparse、compare、trace_iff，见 [实编日志](Words156.log)。

## 保留多个互不相交的反号边

取 $t=\tanh K\in(0,1)$。在 [Corner156](Corner156.lean) 中，半宽为 $n$ 的矩阵为
$$M_c(u,v)=w_c(u)\,C_n(u,v),\qquad
w_c(u)=\prod_{i=0}^{n-1}D(u_i)V(u_{i-1},u_i),\quad u_{-1}=c.$$
$D=\mathrm{plane}(t,F)$，$V$ 是逐点含 $1/2$ 的真实转移，$C_n$ 是自由角矩阵。[Words156Physical](Words156Physical.lean) 的 dressed_pair 对所有 $n\ge0$、所有中心 $c$ 构造正特征对。证明用 $R=\operatorname{diag}(\sqrt{w_c})$，$RC_nR$ 逐项正且对称，调用 Perron150.positive_pair 得 $v$，再取 $Rv$。dressed_compare 在全正整数幂迹比较下还从 $k=1$ 推出 $a>0$。

记 $+$ 为全 false。若 $F$ 含 $m$ 条顶点互不相交的边，每条的两端 $c_i\ne c_j$，则对每个 $n\ge1$，
$$\boxed{\frac{\lambda_{\max}(M_c)}{\lambda_{\max}(M_+)}
 \le\left(\frac{1-t^3}{1+t^3}\right)^m.}$$
[Words156Pack](Words156Pack.lean) 的 pack_traces 直接调用 [Flip156Trace](Flip156Trace.lean) 的 trace_pack，先去掉绝对值再除正因子。pack_pf 接上一般比较，strict_pf 在 $m>0$ 给出严格性，extreme 一并保证两组正特征对存在。见 [实编日志](Words156Pack.log)。此处用 $n+1$ 表示正半宽，不能将严格不等式外推到空半宽。

## 对全谱比较的限制

以下为纸笔论证。对二分染色 $b$，取 $A=M_+$，$B=M_b$。[Corner156Cross](Corner156Cross.lean) 和 [Corner156Det](Corner156Det.lean) 给相同的行列式和交叉倒数配对。除去共同几何均值，将 $A$ 的谱按对数降序记为 $x_1\ge\cdots\ge x_d$，则 $\sum x_i=0$，$B$ 的对数谱为 $-x_d,\ldots,-x_1$。前 $r$ 大对数和之差为
$$D_r=\sum_{i\le r}x_i+\sum_{i>d-r}x_i,\qquad D_{d-r}=-D_r.$$
故若要求所有 $D_r\ge0$，就强迫两谱相同。存在反号边且 $n>0$ 时严格 Perron 差已排除这一点。

即使只要求不取对数的前 $r$ 大之和逐项比较，幂迹、交叉配对和逐项正性合在一起仍不足。给出一个抽象矩阵例子。取 $s=11/10$ 和指数列表 $J=(-6,-5,-2,0,1,2,3,7)$。令实对称三对角 $T$ 的谱为 $J\log s$、相邻副对角严格正。这样的矩阵可在八个互异实点上按次数正交归一化多项式，取正首项系数，再写出乘坐标算子的矩阵。对称性与次数给出三对角，正首项系数给出副对角正性。令 $S=\operatorname{diag}((-1)^i)$，$A=e^T,\ B=Se^{-T}S$。两者严格正定且逐项正，因为 $T$ 与 $-STS$ 加足够大的标量单位阵后均非负，任意两个下标之间均有正路径。两者行列式都为 1。

对 $y=s^k,\ k>0$，$y^7(\operatorname{tr} A^k-\operatorname{tr} B^k)=\sum_{j\in J}(y^{7+j}-y^{7-j})$ 在 $z=y-1$ 的升幂系数为
$$0,0,0,10,55,225,600,1052,1267,1077,650,274,77,13,1.$$
所以每个正实幂都有严格迹比较。但前两大之和的差为 $s^7+s^3-s^6-s^5=s^3(s-1)(s^3-s-1)<0$。此例没有真实角矩阵的共同核约束，不能据此排除真实模型特有的弱主序。[Words156Scan.py](Words156Scan.py) 对路径、星形及若干偶环和完全二分横图，在宽度 2 至 8、宽度与半宽之积至多 9 的小样本中扫描；浮点计算没有发现真实 $M_+,M_b$ 前缀和逆序。该扫描只供探索。

