# 一条四键接缝、任意长的两键侧链及面积抵消

有限自由截面上的零外场、最近邻三维立方 Ising 模型。给每个面相同的真实面内 Gibbs 权，各接缝使用独立的变量 \(u_j=\tanh^2 K_{\perp,j}\)，最后可取 \(K_\perp=K_\parallel=K\)。面内温度始终保留。

## 通过边界磁矩消去中间层

记 \(C_a\) 为单面点集 \(a\) 的自旋乘积期望，\(P,Q\) 为无序二点、四点子集。令 \(c_p=C_p,\ d_q=C_q,\ \Gamma_{ap}=C_{a\triangle p}-C_aC_p\)。下文矩阵 \(\Gamma\) 表示 \(P,P\) 块，\(T\) 表示 \(Q,P\) 块。

切断指定中缝，两半归一化边界磁矩记作 \(M_L(a),M_R(a)\)。除去中缝 cosh 因子，利用两半独立及各自的翻转对称性，

\[
 W/(W_LW_R)=1+uF+u^2H+O(u^3),\quad
 F=\sum_{p\in P}M_L(p)M_R(p),\quad H=\sum_{q\in Q}M_L(q)M_R(q).
\]

真实 log 的中心二次系数是 \(H-F^2/2\)。若在边界外再加一面，有

\[
 M_{\rm new}(a)=
 \frac{C_a+v\sum_p C_{a\triangle p}M_{\rm old}(p)+O(v^2)}
      {1+v\sum_p C_p M_{\rm old}(p)+O(v^2)}.
\]

新缝变量 \(v\) 的常数项等于 \(C_a\)，更远的所有非空标记均失去联系。一次项恰为 \(\sum_p\Gamma_{ap}M_{\rm old}(p)\)。归纳得平方自由的标记须构成贴中心的连续侧链。对长 \(n\) 的标记侧链，二点、四点磁矩的对应系数为

\[
 f_0=c,\quad f_n=\Gamma^n c,\qquad h_0=d,\quad h_n=T\Gamma^{n-1}c\quad(n\ge1).
\]

置 \(F_{nm}=f_n^Tf_m,\ H_{nm}=h_n^Th_m,\ S=F_{00}\)。在左右分别有 \(n,m\) 条单标缝时，记中心缝标两次、左右每条标一次的 log 系数为 \(D_{nm}\)。则

* \(D_{00}=H_{00}-S^2/2\)。
* 恰一侧非空时 \(D_{nm}=H_{nm}-SF_{nm}\)。
* 两侧均非空时 \(D_{nm}=H_{nm}-SF_{nm}-F_{n0}F_{0m}\)。

在 \(F^2\) 取侧链的平方自由系数时，每侧标记分派给两个因子。两个都贴边的非空区间必共享最近的接缝；所以一整侧只能归入同一因子。两侧均非空时，归入同一个因子或归入不同因子各有两种次序。一侧非空时只有两种，左右皆空只有一种。

令 \(X(s)=(I-s\Gamma)^{-1}c,\ Y(s)=d+sTX(s)\)，按形式幂级数展开有

\[
 \sum_{n,m\ge0}s^nt^m D_{nm}
 =Y(s)^T Y(t)-S X(s)^T X(t)+S^2/2
   -(c^TX(s)-S)(c^TX(t)-S).
\]

最深单面输入 \(C_{q\triangle p}\) 至多含六个自旋。对给定截面，所有侧链长度复用同样的矩阵。此族以中缝的单个双标记识别；全模型还会出现多个双标缝或一条缝三标等情况。

## 独立于截面积的中心二次插入界

在任意两个真实有限铁磁零场半盒上，以 \(L_{ij},R_{ij},L_A,R_A\) 记两侧边界的二点、四点相关。两侧的内部层数和耦合可以不同。对四个互异点 \(A\) 取三种完美配对 \(\pi=(ij)(km)\)，写 \(a_\pi=L_{ij}L_{km}, b_\pi=R_{ij}R_{km}\)。GKS 和 Lebowitz 给出

\[
 0\le a_\pi\le L_A\le\sum_\rho a_\rho,\qquad
 0\le b_\pi\le R_A\le\sum_\rho b_\rho.
\]

在 \(F^2/2\) 中，互不相交的两个点对按相同完美配对出现，恰产生 \(\sum_\pi a_\pi b_\pi\)。于是

\[
 \left|L_A R_A-\sum_\pi a_\pi b_\pi\right|\le
     \sum_{\pi\ne\rho}a_\pi b_\rho .
\]

上界直接相乘。下界取 \(a_k=\max a_\pi\)；有 \(L_A R_A\ge a_k b_k\)，其余对角项 \(\sum_{i\ne k}a_i b_i\le a_k\sum_{i\ne k}b_i\)，已在交叉和中。不同配对合起来是贯穿四点的连通交错环。因此可以在单个四点集合上抵消之后再求和。

设截面积 \(N\)，令 \(\ell=\max_i\sum_{j\ne i}L_{ij}, r=\max_i\sum_{j\ne i}R_{ij}, q=\max_i\sum_{j\ne i}w_{ij}\)，其中 \(w_{ij}=L_{ij}R_{ij}\)。所有四点集合的交叉和等于

\[
 \tfrac14\sum_{i,j,k,m\ {\rm distinct}} L_{ij}R_{jk}L_{km}R_{mi}.
\]

每个指定颜色的交错环可以选择四个起点；选定起点后，第一条边的颜色确定方向。将 \(L,R\) 的对角元置零以保留非对角行和，用 \(R_{mi}\le1\) 再放开互异要求，得到上界 \(N\ell^2r/4\)；交换颜色得到 \(Nr^2\ell/4\)。

记 \(w_p=w_{ij}, s_i=\sum_{j\ne i}w_{ij}\)。公共端点或相等的两对在 \(F^2/2\) 中贡献

\[
 B=\sum_{p<r:|p\cap r|=1}w_pw_r+\tfrac12\sum_p w_p^2
   =\tfrac12\sum_i s_i^2-\tfrac12\sum_p w_p^2\le N q^2/2.
\]

故中心二次系数满足

\[
 |[u^2]\log W|/N\le \tfrac14\min(\ell^2 r,r^2\ell)+q^2/2 .
\]

对独立的左右单层方格，在 \(0\le t=\tanh K_\parallel<1/3\) 时，自回避路界给 \(\ell,r,q\le4t/(1-3t)\)，区间包含三维数值临界温度对应的 \(K_\parallel\)。对于已经耦合的半盒，可使用其真实边界行和；三维临界处对半盒深度一致的界还需控制表面磁化率。正实耦合上的估计也不能单独控制左右所有变量的高阶导数。

## 验证范围

MixedSeam135.lean 在 Lean 4.8.0 验证连续标记的互斥性、有限配对族的局部交叉不等式及交错四环的逐行上界。Lebowitz 到本地 Gibbs 模型的形式化对接尚待完成；完整生成式、四点集合的四重计数是上述纸笔推导。MixedSeam135.py 独立在真实自旋基中逐缝累积垂直键多项式，再用多变量关系 \(W\,\partial_i\log W=\partial_i W\) 精确提取系数。分数运算核验了 2×2 的 \(t=1/4\)，及 3×2 的 \(t=1/5,1/3\)，共 27 个 \(0\le n,m\le2\) 的 log 系数；并在三个左右不同的有限半盒实例上检验了面积界。
MixedLog135.lean 另用 mathlib 的形式幂级数导数及乘积系数公式证明：由 \(W(0)=1\) 及 \(W L'=W'\)，严格推出 \([u^2]L=[u^2]W-([u]W)^2/2\)。这覆盖了中心缝二次减项。
