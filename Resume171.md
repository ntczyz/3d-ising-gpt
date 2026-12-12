# 第 171 轮　全传递的混合模式与可对角化的一组截面

沿[第 170 轮](Resume170.md)的符号相消路线，目标仍为均匀零场最近邻三维 Ising 模型的解析解。

## 1　整格传递

沿 x 方向传递，横截面是 $2n\times2p$ 周期方格，$N=4np$。取左下角坐标和为奇数的一半方格。每条面内键归入唯一选中方格。四角自旋按环序为 $a,b,c,d\in\{\pm1\}$，则
$$ab+bc+cd+da=\begin{cases}0&abcd=-1,\\2(ab+ad)&abcd=1.\end{cases}$$
因此每个正乘积方格带来两个可能混合模式的因子 $\cosh(2K)(1+ab\tanh(2K))$ 和 $\cosh(2K)(1+ad\tanh(2K))$。

以所选方格为顶点，每个物理位点为连接其两个所选方格的边，得到旋转的二维方格图 G。坐标可写为两类顶点 $A_{ij},B_{ij}$，每个 A 连接 $B_{i+r,j+t}$，$r,t\in\{0,1\}$，坐标按 $n,p$ 取模。G 连通，偶边集 H 的维数为 $N/2+1$。选中方格的乘积给出的可行标志有 $2^{N/2-1}$ 组。全为负的一组有显式代表 $(-1)^{(y\bmod2)(z\bmod2)}$。H 包括绕行项，不只由小面边界生成。

每组取代表位串 $q_r$，实际层状态是 $q_r+h$，$h\in H$。记 $D_r(h)$ 为该层面内玻尔兹曼权，$V_{rs}(h)=\exp(K\sum_i(-1)^{q_{r,i}+q_{s,i}+h_i})$。取未归一化 Walsh 变换，得到
$$|H|\widehat{(Tf)}_r(k)=
 \sum_l\widehat D_r(k+l)\sum_s \widehat V_{rs}(l)\widehat f_s(l).$$
[Modes171Walsh](Modes171Walsh.lean)、[Modes171Layer.full](Modes171Layer.lean) 已验证任意有限标志集、任意独立二值坐标下的变换。每层的几何分解仍为纸笔步骤。此等式不减少总维数，但分离了同模式传播和由面内能量引起的混合。

## 2　全负标志的精确谱

只允许每一层处于全负标志组时，$D=1$，传递是 H 上的卷积。长度 L 的纵向周期和为 $\sum_{t\in H^*}\lambda_t^L$。取 $S=H^\perp$ 即 G 的割空间，$t$ 是边位串模 S。
$$\lambda_t=e^{NK}\sum_{h\in H}(-1)^{t\cdot h}y^{|h|}
=\frac{1}{|S|}\sum_{s\in S}\prod_e
\begin{cases}2\cosh K&t_e=s_e,\\2\sinh K&t_e\ne s_e,\end{cases}
\qquad y=e^{-2K}.$$
第一式正是二维零场带符号 Ising 的偶图多项式。第二式把绕行计入求和。[Modes171Layer.restricted](Modes171Layer.lean)、[Modes171Dual](Modes171Dual.lean) 和 [Modes171Face](Modes171Face.lean) 分别验证卷积迹、对偶投影和方格消项。这个子块不是完整传递的不变子空间，其他组的层间矩阵元始终为正。

[Modes171.py](Modes171.py) 用整数和两种算法核对全传递在指定向量上的作用，$4\times4$ 时逐一比较 65536 个分量，另核验受限子块的每个特征值以及 L 为 1 至 10 的迹。取每个同号键权 a、异号键权 b，去除每键公因子 $\sqrt{ab}$ 即回到 $K=\log(a/b)/2$。这是测试向量核对，不等同于枚举整个矩阵。

[Modes171Spectrum.py](Modes171Spectrum.py) 将所有特征值按整数多项式精确分类。特征值多项式的种数在 $4\times4,4\times6,4\times8,6\times6$ 依次为 9、52、176、1814。$4\times4$ 中 $x=e^{-4K}$，序号从 0 起，第 6、7 种之差为 $2x^2(x-1)^3(x+1)(x^2+2x-1)$。它们在 $K=\log(1+\sqrt2)/4$ 相交。这是受限块的次级谱交叉，不能用它确定三维临界点。另两对正温区交叉见 [JSON](Modes171Spectrum.json)。

## 3　固定 K 的线性下界

在 $2n\times4$，令 G 的 $A_{ij}$ 邻接 $B_{i,j},B_{i,j+1},B_{i+1,j},B_{i+1,j+1}$。选连续 k 列 A，给每个选中的 A 与第二下标为 0 的 B 之间的所有边标负。展开
$$2^{-4n}\sum_{\sigma}\prod_{e=ab}(1+y(-1)^{t_e}\sigma_a\sigma_b)$$
恰得 $\lambda_t/e^{8nK}$，适用于任何实 K。正常的一列半步矩阵 $C_{\alpha,\beta}=\prod_{j,l=0}^1(1+y\alpha_j\beta_l)$，标负的一列把两个相邻半步的 B 第一自旋都翻转。按两自旋同时翻转的偶奇基，令 $h=1+6y^2+y^4$，$g=(1-y^2)^2$。偶块为 $2\left(\begin{smallmatrix}h&g\\g&g\end{smallmatrix}\right)$，奇块为 $2\,\mathrm{diag}(4y(1+y^2),0)$。标负将两基互换，可能的基符号在平方中消失。
$$T=\begin{pmatrix}h^2+g^2&hg+g^2\\hg+g^2&2g^2\end{pmatrix},\qquad
U=\begin{pmatrix}0&1\\1&0\end{pmatrix}.$$
对于 $0\le k\le\lfloor n/2\rfloor$，
$$\lambda_k=e^{8nK}4^{-n}\left[
 \operatorname{tr}(T^{n-k}UT^kU)
 +[k=0](4y(1+y^2))^{2n}\right].$$
若 $k<\lfloor n/2\rfloor$，相邻迹之差为
$$(T_{11}-T_{22})\det(T)^k
 \big((T^{n-2k-1})_{11}-(T^{n-2k-1})_{22}\big)>0$$
对一切实 $K\ne0$ 成立，因为 $h>g>0$，$\det T=g^2(h-g)^2$。故该受限块有至少 $\lfloor n/2\rfloor+1$ 个不同特征值。[Modes171Strip](Modes171Strip.lean)、[Modes171Physical](Modes171Physical.lean) 证明矩阵递推中该差式及正性、半步条目恒等式与上面的两多项式交叉条件。图到偶奇矩阵的识别为书面推导。[Modes171Check.py](Modes171Check.py) 直接从选中面掩码构造标负边，$n=2$ 至 5 时用 $8n+1$ 个整数点逐个核对次数至多 $8n$ 的多项式。该下界没有排除只求主根的其他方法。

Lean 4.8.0 复验 6 个目标、16 份源码、41 条公理报告，零警告，无 native_decide。日志 SHA256 60a4ae362deec9acd1f426817d2f0cf701b365e1fc73a3ec6437b0b24c0603ed。下一步考察全模型 Perron 向量在正乘积标志组的模式支持。

---

[上一轮](Resume170.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked171.json) · [验证日志](Verified171.log) · [下一轮](Resume172.md)
