# 第 226 轮　均匀外场的高斯上界

## 有质量的结论

在偶边长的三维周期立方格上，$N$ 个点，每条无向边耦合为 $K$。令 $L$ 为图 Laplace 算子，$\langle u,Lu\rangle=\sum_{\{i,j\}}(u_i-u_j)^2$。边长 2 时保留周期重边。给定 $h>0$，磁化 $m=N^{-1}\langle\sum\sigma_i\rangle_h>0$，令
$$
 a=h/m,\qquad A=KL+aI .
$$
磁化为正由删边后的独立自旋下界 $\tanh h$ 给出。对任意实向量 $u$，有
$$
 \boxed{\quad
 \mathbb E_h\exp\langle u,\sigma-m\boldsymbol 1\rangle
 \le\exp\left(\tfrac12\langle u,A^{-1}u\rangle\right),\qquad
 \operatorname{Cov}_h(\sigma)\preceq A^{-1}.
 \quad}\tag{1}
$$
取傅里叶模式即得 $c_h(p)\le1/(K\lambda(p)+h/m)$。包括常量模。$u=-2h\boldsymbol 1$ 时由自旋翻转，第一式取等。因此若要求所有实方向的同一指数矩结论，不能普遍增大这里的常数质量 $h/m$。这并不声称每个波矢的方差上界都取等。

经典反射正性与无场红外界参见 [Biskup 定理 3.3 和第 5 节](https://arxiv.org/pdf/math-ph/0610025#page=18)、[Aizenman、Duminil-Copin、Sidoravicius 命题 1.3](https://www.unige.ch/~duminil/publi/Ising3d.pdf#page=8)。为避免单计和双计边的系数歧义，下文从权重直接算。本轮的作用是把[第 223 轮](../proof223/Field.md)已经验证的有限场方差序用在反射后的常方向上，给[低频容量](Capacity.md)提供正场输入。这里不主张文献首创。

## 1　为什么最大值可以取在恒定变形上

记 $Z(b)$ 为场向量 $b$ 下的配分函数，定义
$$
 F(t)=Z(A t)\,e^{-\langle t,A t\rangle/2}.
$$
把背景常数 $e^{K|E|}$ 提出，余下是对所有自旋求和，指数为
$$
 -\frac K2\sum_{\{i,j\}}[(\sigma_i-t_i)-(\sigma_j-t_j)]^2
   +a\sum_i(t_i\sigma_i-t_i^2/2).
$$
横穿反射面的每条边贡献 $\exp[-K(x-y)^2/2]$，是正半定核。一个直接证明是提取两个正对角因子，剩下 $\exp(Kxy)$ 可由 $(1+Kxy/n)^n$ 逐点极限得到。乘入一因子 $1+Kxy/n$ 后的二次型是旧二次型加上自变量乘坐标以后的非负倍数，故任意多条跨面键都允许。若把两半给定的变形分别镜像填满全格，得到 $t_L,t_R$。两半的权重在这个核下作内积，由差向量的二次型非负得
$$
 2F(t)\le F(t_L)+F(t_R).
$$

固定变形 $t$，只考虑其有限取值集构成的所有赋值，挑最大 $F$，平局挑最少非恒定边。若还有非恒定边，沿该边的垂直平分面和周期对面的平行面切开，任一镜像复制仍为最大值。两份结果的非恒定边总数严格小于原来的两倍，因为所有切边都成为相等的两端，而各半内部被复制。矛盾。故 $F(t)$ 不超过某个常量变形的值。

## 2　为什么恒定变形的最佳值在 $m$

设 $P(z)=\log Z(z\boldsymbol 1)$。有限求和给 $P'(z)=N m(z)$，$P''$ 是总磁化的方差。由 223，$P''$ 在非负半轴不增；$P'(0)=0$，故 $P'(z)/z$ 在正半轴不增。对任意实数 $x$ 有
$$
 P(x)-P(h)\le\frac{P'(h)}{2h}(x^2-h^2).
$$
这一步甚至允许把常场射线换为任意非负向量的射线。代 $x=a s$，并用 $P'(h)=Nm,\ am=h$，得到 $F(s\boldsymbol 1)\le F(m\boldsymbol 1)$。于是在第一节取 $t=m\boldsymbol 1+A^{-1}u$ 就得到 (1) 的指数矩式。把 $u$ 乘实参数、正负合并，读出二次项得到方差式。无需对无限体的自由能作二次求导。

## 3　小耦合时也能统一使用 $5/\lambda$

令 $t=\tanh K$。在任何删边子图，恢复一条边 $\{i,j\}$ 后有
$$
 m_i'=\frac{m_i+t m_j}{1+tG_{ij}}\le m_i+t m_j.
$$
各项非负由铁磁关联不等式。反过来依次删去 $i$ 所有相邻边，保留每次删边后在另一端读到的磁化。每个被读点至少少了一条边。令 $b$ 为所有这些子图中度数至多 5 的点的最大磁化。孤立点为 $\tanh h\le h$，故 $b\le h+5tb,\ m\le h+6tb$。若 $t<1/5$ 则 $(1-5t)m\le(1+t)h$。用 $t\le K$，得到
$$
 a\ge 4(1/5-K) .
$$
确实 $K<1/5$ 时 $(1-5t)/(1+t)\ge 4(1/5-t)$，其余情形右侧不正。对 $0<\lambda\le4$，因此 $K\lambda+a\ge\lambda/5$。这就是低频界的全温常数来源。

## 4　哪些步骤已经在 Lean 中实现

* [Ray](Ray226.lean)、[Uniform](Uniform226.lean)、[Even](Even226.lean) 对 223 的有限图 Gibbs 权重直接求两次导，使用方差序、自旋翻转和两次中值定理，证明正射线的全局切线上界。
* [Euler](Euler226.lean)、[Gram](Gram226.lean)、[Reflect](Reflect226.lean) 从二项式极限构建跨面高斯正核和有限最大化规则。[Sew](Sew226.lean) 将两侧自旋求和作显式双射，[Mirror](Mirror226.lean) 只在原来赋值的有限重排中反射，允许重复。
* [Board](Board226.lean)、[Tilt](Tilt226.lean)、[Moment](Moment226.lean)、[Spectrum](Spectrum226.lean) 验证常向量的最优性与所有实本征方向的方差式。二次矩只用正负扰动的有限不等式即可读出。
* [Action](Action226.lean)、[Plane](Plane226.lean)、[Defect](Defect226.lean)、[Full](Full226.lean) 把二次型、半格拼接和跳变边数从真实的矩阵 $J$ 定义出来。按 223 的定义，有向矩阵 $J$ 给无向边总权 $J_{ij}+J_{ji}$。图拉普拉斯用同一总权。
* [Arc](Arc226.lean)、[Cycle](Cycle226.lean)、[Product](Product226.lean)、[Torus](Torus226.lean) 把任意 $n>0$ 的 $({\mathbb Z}/2n\mathbb Z)^3$ 接入。单环切在 $(x,x+1)$，左右半格的第 $j$ 个位置分别是 $x-j,x+1+j$。跨边只连同位置。三次笛卡尔积沿任意一因子切开。`Infra226.torusIR` 直接对原自旋权重的方差给出
  $(h/m+\omega)\operatorname{Var}(\textstyle\sum_i u_i\sigma_i)\le\sum_i u_i^2$
  其中 $K,h,m>0$，$m$ 用有限体磁化定义指定，$u$ 任意实本征向量，本征值 $\omega\ge0$。没有把反射正性、谱上界或矩阵序作为公理。三维余弦与正弦波的具体本征值代入、复傅里叶归一和热力学极限仍有书面步骤。
* [Heat](Heat226.lean) 给出五方向、六方向不等式的消元与小耦合常数。见[低频容量](Capacity.md)的适用范围。

[独立核对](Check226.py) 直接遍历双周期格的 256 项。对数用反双曲正切幂级数的有理上下界。覆盖 25 对参数和 200 个频率的正场谱上界，含零频。所有比较通过。对 $e^{2K}=3,e^{2g}=1001/1000,e^{2h}=2$，若将[无限体 (1)](Capacity.md)直接用于这张小图，$2\Delta^3/(5d)\simeq91.2965$。零频所占的质量为 $0.97675$，总质量为 $0.98082$。该反例同时使用两个严格正场，表明低频积分替换不能在有限小环面上照搬。[完整记录](Check226.log)。
