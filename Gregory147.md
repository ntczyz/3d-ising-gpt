# 单个对数倒数就能通过真实谱边的尺度检验

下面的正谱矩序列是一项显式反例，说明全亚临界非 D-finite 与谱边逆对数的必要条件完全可以和初等闭式共存。它没有被识别为 Ising 的格边协方差。

取 $A(z)=1+z/\log(1-z)=\sum_{n\ge1} a_n z^n$，$a_1=1/2$。定义 $b_n=a_{n+1}-a_{n+2}$，则直接移位给出

$$
B(z)=\sum_{n\ge0} b_n z^n
=\frac{(z-1)[1+z/\log(1-z)]+z/2}{z^2},\quad B(0)=5/12.
$$

由 $-z/\log(1-z)=\int_0^1(1-z)^u\,du$ 和二项式展开，第 $n\ge1$ 项为
$a_n=\int_0^1 u\,\Gamma(n-u)/[\Gamma(1-u)\Gamma(n+1)]\,du$。写出 Beta 积分并用反射公式得到

$$
a_{n+1}=\int_0^1 x^n\frac1\pi
  \int_0^1\!\left(\frac{1-x}{x}\right)^u\sin(\pi u)\,du\,dx.
$$

令 $s=\log((1-x)/x)$。内层除以 $\pi$ 等于 $(1+e^s)/(s^2+\pi^2)=1/[x(s^2+\pi^2)]$。故 $b_n$ 具有正的 Hausdorff 谱密度

$$
d\mu(x)=\frac{1-x}{x\{\log^2[(1-x)/x]+\pi^2\}}\,dx,\qquad 0<x<1.
$$

在零端密度为 $O(1/[x\log^2(1/x)])$，可积。在上端 $x=1-y$，密度渐近 $y/\log^2(1/y)$，所以 $\mu([1-\epsilon,1])\sim\epsilon^2/[2\log^2(1/\epsilon)]$，且 $b_n\sim1/[n^2(\log n)^2]$。最后一式也可直接令 $v=n(1-x)$。在 $0<v\le\sqrt n$，归一化后的积分被 $Cve^{-v}$ 控制且趋于 $ve^{-v}$；在更远部分使用总质量乘 $(1-n^{-1/2})^n$。由 Dirichlet147 的证明，$B$ 关于 $z$ 非 D-finite。乘指定尺度 $\rho^n$ 后只需以 $B(\rho z)$ 代替 $B(z)$，其指数率可取真实的 $e^{-2\xi_K}$。这里不从任何一条必要渐近条件推断两条序列逐项相同。

郭氏/Gregory 系数的名称仅作识别。以上母函数、符号、谱密度和首项均由本页计算给出。Gregory147.lean 机证移位的代数式；积分和尖锐渐近为书面推导。
