# 两行角的 Bell 标号与重数

取 [Flip158](Flip158.lean) 的 $A(a)=a_1a_2$ 与从头向尾定义的 $Q_b(n)$。一个标签为 $n$ 对符号 $(x_i,y_i)$。记 $r_i=-x_i y_i$，$t_i=\prod_{j>i}r_j$。在第 $i$ 行物理符号 $(p,q)$ 上放置局部列向量

$$
 f_i(p,q)=\mathbf 1_{pq=t_i x_i}
 \begin{cases}1&p=+1,\\r_i&p=-1.\end{cases}
$$

整列为各行局部列的乘积。翻转一整行会带来因子 $r_i$。给定尾部标号，首行四个局部列两两正交，范数平方为 $2$。由尾部开始归纳，完整矩阵 $B$ 满足 $B^\top B=2^n I$。这是非归一化的实 Bell 基。

[Bridge158](Bridge158.lean)、[Bridge158Eigen](Bridge158Eigen.lean)、[Bridge158Orthogonal](Bridge158Orthogonal.lean) 从原递推证明
$$
 2^{-n}B^\top Q_b(n)B=\operatorname{diag} E_b,\qquad
 E_b=b\prod_i r_i+\sum_i(x_i+y_i).
$$
首行局部支持给出 $A(a)t_1=x_1$，故递推中的额外部分为 $x_1(1-r_1)=x_1+y_1$。这个本征方程对任意实 $b$ 成立。

## 重数与特征多项式

若 $b=\pm1$，补上一位 $z=b\prod_i r_i$。全部 $2n+1$ 位之积为 $b(-1)^n$，其和为 $E_b$。任意满足此积约束的符号集合都唯一还原标签。因此 $2n+1-2k$ 的重数在 $(-1)^k=b(-1)^n$ 时为 $\binom{2n+1}k$，否则为零。特别地，$E_b=b$ 的重数对两种 $b$ 均为 $\binom{2n+1}n$。

[Bridge158Bits](Bridge158Bits.lean) 和 [Bridge158Count](Bridge158Count.lean) 证明集合双射与计数。[Bridge158Poly](Bridge158Poly.lean) 证明任意实 $x$ 下 $\det(xI-Q_b)$ 等于按重数分组的线性因子乘积。这里用行列式函数表达特征多项式。

[Bridge158Check.py](Bridge158Check.py) 对 $0\le n\le4$ 和两个边界符号共 10 个实例，按所有后缀翻转直接建立整矩阵，逐项核对正交、本征等式与二项重数。[数据](Bridge158Check.json) 均通过。此计算只检验两行情形。
