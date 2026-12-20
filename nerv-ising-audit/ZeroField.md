# 零场压强公式怎样回到真实格点

[四库复核](README.md) · [零场目标](evidence/zero.txt) · [空内核记录](evidence/zero.log) · [检查原定理的 Lean 文件](audit/zero/Axioms.lean)

## 定理说了什么

[Physical.lean 第 74 至 102 行](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Physical.lean#L74-L102) 从周期立方格的自旋权重定义配分函数。$K$ 是无量纲铁磁耦合，物理场为零。每个点沿三个正方向计边，边长 $N\ge3$ 时每条无向边计一次。自然对数除以 $N^3$ 给出每自旋的无量纲压强。把 $N=0$ 的值设为零只为在自然数上定义整个序列。物理每自旋自由能等于压强乘以 $-k_BT$。

[Cubic.pressure_formula、two_angle_limit](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic.lean#L13-L30) 的输入只有实参数 $K$ 和 $0\le K$。设 $B_n(K)$ 是两角积分系数，权重与尾量分别为

$$
 w_n=\frac{3}{2(n-1)(n+2)},\qquad
 T_M=\frac12\left(\frac1M+\frac1{M+1}+\frac1{M+2}\right).
$$

那么

$$
 p_3(K)=\lim_{N\to\infty}N^{-3}\log Z_N(K)
 =3K+\sum_{n=2}^\infty w_n(1-B_n(K)).
$$

用 $S_M$ 表示求和到 $M$ 的结果，有 $|p_3-S_M|\le T_M$ 对每个 $M\ge1$ 成立，且 $|N^{-3}\log Z_N-p_3|\le2T_N$ 对每个 $N\ge3$ 成立。代码中 $j=0$ 代表 $n=2$。公式里的辅助立方格边长为 $L=n+1$。[Free.lean](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Free.lean) 还处理了删去周期接缝后的自由边界，其压强和周期压强的差的绝对值不超过 $3K/N$，对于固定 $K$ 两种边界趋于同一极限。

## 需要检查的关键连接

1. [Base.lean](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Base.lean) 给每条键一个二进制频率，两个端点携带相反符号。内角积分只保留各键配对项。[Angle.lean](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Angle.lean#L219-L242) 回到有限格计数。分母是 $2\pi\Phi_N(z)$，$\Phi_N(z)=\sum_D q^{|\partial D|}z^{|D|}$，$q=e^{-2K}$。分子只在原点翻号，插入一个自旋。应先除再取实部。
2. 零点排除来自 [Disk](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Disk.lean) 的收缩论证。外角取 $|z|=1-1/(2n)<1$。在这条路径上，分母非零，核与实部的乘积非负。[angular_sign](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic.lean#L35-L52) 明确包含这两个结论。
3. [Local.lean](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Local.lean) 的 local_moments 比较零点的角矩，要求 $k>0$、两个边长均至少三且均大于 $k$。给定有限格磁化展开后各阶系数精确一致。项目已在 [Finite.lean](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Finite.lean) 提供相应展开。这个界适用于高场角矩，移植到其他归一化前须核对变换。
4. [Pressure.lean](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Pressure.lean) 证明 $0\le B_n\le2$，故绝对项受 $w_n$ 控制。由 [Cesaro.lean](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Cesaro.lean) 的 $w_n=T_{n-1}-T_n$ 得统一尾界。[FirstTerms.lean](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/FirstTerms.lean) 给出 $B_2,B_3,S_3$ 的精确式。$K=0$ 时 $S_3=7/20$，极限为 $\log 2$，与 $T_3=47/120$ 一致。
5. [polynomial_degree](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic.lean#L31-L34) 对 $n\ge2$ 给出 $\mathbb R$ 系数多项式的存在性，变量为 $u=e^{-4K}$，次数不超过 $3(n-1)$。文中列出的低阶多项式本身含有非整数有理系数。

## 和既有算术矩方法的关系

看 [文稿第 9 节](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/docs/CubicPressure.tex#L304-L327)。设 $a_k$ 为每点 $\log\Phi$ 的高场系数，则 $\mu_k=-k a_k$，并且

$$
 B_n=1-2\sum_{k=1}^{n-1} k \frac{(n-k)(n+1-k)}{n(n+1)}a_k,\qquad
 S_M=3K+\sum_{k=1}^{M-1}\frac{\binom{M+2-k}{3}}{\binom{M+2}{3}}a_k .
$$

因此有限和是经典高场压力修正的三阶 Cesàro 均值。此前第 202 轮使用同一高场输入的二阶均值，再用割线估计最近邻相关。两边都借助 Lee–Yang 根角及正核，有限系数权重、推导重点和证明边界有区别。新仓库给出完整的双角积分、级数端点以及从真实自旋和到热力学极限的形式化链条。[第 228 轮](../final-round-228/README.md)采用 $\operatorname{sech}^2h$ 展开和整数投影多项式，允许任意实 $h$，零场通用误差是单侧 $1/\sqrt N$。两套公式在 $h=0$ 求同一个压强。$O(M^{-1})$ 与 $O(N^{-1/2})$ 比较的是截断阶数，不控制同等计算成本下的用时。

## 适用边界

[README](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/README.md) 限定了零物理场，明确没有提出优先权主张。它指出方向依赖耦合、更小的求积方案和自发磁化超出 Lean 范围。文稿 [第 8 节式 (19)](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/docs/CubicPressure.tex#L263-L303) 另有纸笔论证，称对固定 $K$ 有 $B_n\to m_+(K)$ 和 $(p_3-S_M)/T_M\to1-m_+(K)$，并明确未给出这里的速度。这个磁化结论应与正式代码中已经声明的零场压强极限分开。

单条键的最高频率可达 $2^{3(n+1)^3-1}$。两重积分的变量数固定，格点个数与频率依旧随阶数增长。误差证明假定积分精确求值，没有把粗网格近似或浮点求积的误差算入。实轴上一致绝对收敛本身不允许逐项对温度微分，不能以此确定临界温度、求出临界指数或证明解析性穿越相变。
