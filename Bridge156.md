# 固定中心行的四角公式与任意格点标记

## 格点和常数

取任意有限横图 $F\subseteq I\times I$。每个坐标 $(i,j)\in[-n,n]^2$ 上放一条横行 $x_{ij}\in X=\{\pm1\}^I$。横图内边按 $F$ 计数。另两个方向都取自由边界最近邻边，按从中心向外的顺序各计一次。Lean 中坐标用 $\mathrm{none}=0,\ (\mathrm{false},i)=-(i+1),\ (\mathrm{true},i)=i+1$ 表示。

令 $t=\tanh K$，$D(x)=\prod_{ab\in F}(1+t x_a x_b)$，
$V(x,y)=2^{-|I|}\prod_{a\in I}(1+t x_a y_a)$。横向格内边 $|F|(2n+1)^2$ 条，另两方向共有 $4n(2n+1)|I|$ 条边。将每条边的 $e^{Kss'}$ 换成上述权后，恢复物理配分函数的公共因子为

$$
 C_K=(\cosh K)^{|F|(2n+1)^2}(2\cosh K)^{4n(2n+1)|I|}.
$$

[Bridge156Scale](Bridge156Scale.lean) 的 `lattice_K` 给出逐配置等式。允许任意实 $K$，无需反铁磁或铁磁假设。

## 四个角

中心固定为 $c=x_{00}$。横轴负向射线记 $u$，纵轴负向射线记 $l$，横轴正向射线记 $b$，纵轴正向射线记 $r$，字母均由中心向外读取。取
$$
 W_c(u)=\prod_{i=1}^n D(u_i)V(u_{i-1},u_i),\quad u_0=c,\quad
 M_c(u,v)=W_c(u)H_n(u,v),
$$
其中 $H_n$ 是 [Bridge155](Bridge155.lean) 的自由方格核。四个象限按自然坐标产生
$H_n(u,l),H_n(b,l),H_n(b,r),H_n(u,r)$。第二、四象限用格点转置换序，四条射线权各取一次，中心不包含在 $W_c$ 中。按循环顺序求和得到

$$
 Z_K(c)=C_K D(c)\operatorname{tr}(M_c^4),\qquad
 Z_K=C_K\sum_c D(c)\operatorname{tr}(M_c^4).
$$

[Bridge156](Bridge156.lean) 的 `parts` 是全格配置与中心、四条射线和四个内部方格的双射。`lattice_join` 证明逐配置分解。[Bridge156Trace](Bridge156Trace.lean) 的 `physical` 对归一化权证明迹公式。[Bridge156Read](Bridge156Read.lean) 的 `physical_K, partition, read_center` 分别给出物理固定中心配分、总配分和任意中心读数。$n=0$ 时各射线为空，公式仍成立。

## 任意标记

每个角允许一个依赖相邻两条完整射线及内部配置的实函数 $g(u,v,a)$。第 1、3 角使用核
$W_c(u)\sum_a G(u,v;a)g(u,v,a)$，第 2、4 角使用
$W_c(u)\sum_a G(v,u;a)g(u,v,a)$。这里 $G$ 为方格配置的原顺序物理归一化权。标记始终接收循环顺序的射线和原坐标的内部配置。带标记的四角矩阵依序相乘后取迹，乘以 $D(c)$ 即得归一化固定中心带标记和。[Bridge156Marks](Bridge156Marks.lean) 的 `marked_trace` 证明此式。

[Bridge156Points](Bridge156Points.lean) 的 `read_points` 将任意逐格横行函数乘积分入四角。中心在迹外计入，各射线只分配给以它为第一输入的角。[Bridge156Spin](Bridge156Spin.lean) 的 `read_local, moments, cylinders` 给出任意有限格点集合的单自旋函数乘积期望、自旋相关和指定配置概率。分母均为上面的归一化总质量，严格为正。

## 精确核对

[Bridge156Check.py](Bridge156Check.py) 以 $t=a/b$ 时的整数边权 $b+a ss'$ 清分母，完整 Cartesian 平面传递与四角法逐个中心配置比较。[记录](Bridge156Check.json) 的 26 个实例涉及 116 个中心配置，另有 10 个小例穷举全体自旋。包括二维 $9\times9$、三维 $2\times7\times7$ 和 $3\times5\times5$ 自由盒，也包括横向三角形。[Bridge156Marks.py](Bridge156Marks.py) 的 [28 个例子](Bridge156Marks.json) 用不对称的跨象限格点集合核对偶数、奇数自旋乘积和指定配置指示函数。全部为精确整数相等。

这些结论是有限体积等式，未假定热力学极限存在，也未宣称矩阵维数与横行长度或半径无关。
