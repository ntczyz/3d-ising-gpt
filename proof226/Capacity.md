# 第 226 轮　从低频容量到撤场磁化

简单立方格，最近邻无向键每条记一次，权重 $\exp(K\sigma_i\sigma_j)$，$K\ge0$。均匀场 $0\le g\le h$。零场单点始终取正相。设
$$
 M_t=\langle\sigma_0\rangle_t,\quad G_t(x)=\langle\sigma_0\sigma_x\rangle_t,\quad
 \Delta=M_h^2-M_g^2,\qquad d=G_h(e_1)-G_g(e_1).
$$
则在无限晶格有
$$
 \boxed{\displaystyle 2(M_h-M_g)^6\le 2\Delta^3\le \frac{12}{4-5/\pi}\,d\le 5d.}\tag{1}
$$
[224](../proof224/Bridge.md) 的 $243$ 被换为 $5$，并允许基准场 $g$ 为正。没有输入 $K_c$ 的数值或临界指数。

## 1　守住零频，按频率扣除

令 $C_t(x)=G_t(x)-M_t^2$。由 [223 的方差序](../proof223/Field.md)，$0\preceq C_h\preceq C_g$。先在正场周期格逐项取极限，再令较小的场趋于所需的 $g$。若 $g=0$，这一步在正相取极限避免把对称态中 $m_*^2$ 那个原点原子误当作与晶格体积相消的涨落。

在 $p\in[-\pi,\pi]^3$ 使用归一测度 $dp/(2\pi)^3$，记
$$
 \lambda(p)=2\sum_{i=1}^3(1-\cos p_i)=4\sum_i\sin^2(p_i/2).
$$
[正场反射论证](Mass.md)给出在 $t>0$ 时协方差谱的密度界
$$
 0\le c_t(p)\le(K\lambda(p)+t/M_t)^{-1},\qquad
 c_t(p)\le5/\lambda(p)\quad(0<\lambda\le4).
$$
有限格的离散谱在固定正场对连续测试收敛，这由傅里叶系数的逐点收敛和三角多项式稠密得到。对所有正场，在有界离零区域可用上述上界。固定 $K>0$ 时还有统一的可积上界 $1/(K\lambda)$，$K=0$ 则是独立自旋。故 $g\downarrow0$ 后仍有绝对连续性和 $5/\lambda$ 的上界。不需要预设临界磁化为零。

记 $d\mu=(c_g-c_h)\,dp/(2\pi)^3\ge0$。由 $C_t(0)=1-M_t^2$ 和三个坐标轴等价，
$$
 \int d\mu=\Delta,\qquad \int \lambda\,d\mu=6d .
$$
取任意阈值 $0<s\le4$。若 $B$ 是 $c_g$ 的可用上界，则
$$
 s\Delta\le 6d+\int(s-\lambda)_+\,(B-c_h)\,\frac{dp}{(2\pi)^3} .\tag{2}
$$
这是逐点不等式 $s\mu\le\lambda\mu+(s-\lambda)_+(B-c_h)$。这里的 $B$ 可用 $5/\lambda$，也可用 $1/(K\lambda)$ 或带质量的界，并可进一步扣除已知大场的截断谱。只有第一种用于证明 (1)。

## 2　三维的低频容量

若 $\Delta=0$ 直接成立。否则取 $s=4\Delta^2$，利用 $0<\Delta\le1$，有
$$
 I(s)=\int_{\lambda<s}(s/\lambda-1)\frac{dp}{(2\pi)^3}\le\Delta^3/\pi .
$$
令 $q_i=2\sin(p_i/2)$，再写 $q=2\Delta u\,\omega$，$0<u<1$，$\omega$ 为单位球面方向。于是 $\lambda=|q|^2$，换元的分母
$$
 J=\prod_{i=1}^3\sqrt{1-q_i^2/4}\ \ge\ \sqrt{1-\Delta^2u^2}\ \ge\ \sqrt{1-u^2}.
$$
第二步只用 $\prod(1-x_i)\ge1-\sum x_i$。因此球面平均后
$$
 I(4\Delta^2)
 =\frac{4\Delta^3}{\pi^2}\int_0^1(1-u^2)\,\mathbb E_{\omega} J^{-1}\,du
 \le \frac{4\Delta^3}{\pi^2}\int_0^1\sqrt{1-u^2}\,du=\Delta^3/\pi .
$$
端点不计，奇性有上式可积控制。由 (2) 得 $(4-5/\pi)\Delta^3\le6d$，用 $\pi>25/8$ 得 (1)。这也解释了幂次来自哪一步。若只给非负谱和 $1/\lambda$ 的上界，取接近零的球形截断 $\lambda\le s$，总质量量级 $\sqrt{s}$，一阶矩量级 $s^{3/2}$，故针对这一谱类不能用更小的幂次替换 $\Delta^3$。实际自旋系统可能还有其他限制。

## 3　代回晶格求值

[225](../proof225/Certificate.md) 的 $D$ 保持不变，把定阶式中的 $243D$ 换为 $5D$ 即可，连同 $m_{\rm lo}$ 的根号内误差一起改。若 $K>0$，还可把 $5$ 改为 $12/(4-\min(5,1/K)/\pi)$。单凭这一改善，磁化的六次根误差约乘 $(5/243)^{1/6}$，平方磁化的三次根约乘 $(5/243)^{1/3}$。低阶检验仍可能很松。

[224 的外场压强割线求和](../proof224/Integrated.md)直接给
$$
 \int_0^\infty(M_h-M_g)^6\,dK
 \le \int_0^\infty \Delta^3\,dK
 \le \frac{5}{6}\big(h-g-\log\cosh h+\log\cosh g\big).
$$
正场间的压强差至多 $h-g$，在 $K=0$ 时等于 $\log\cosh h-\log\cosh g$。于是 [225 式 (5)](../proof225/Certificate.md) 的 $81h_k/2$ 可直接换成 $5(h_k-\log\cosh h_k)/6$。这些积分仍不能指定 $K_c$ 处的场指数。

[Cut226](Cut226.lean) 检验保留大场下界的有限谱不等式、三维雅可比因子的点态界和最终有理数比较。三维换元、球积分、$\pi$ 的数值下界及无限测度传递使用书面证明。[Mass](Mass.md) 说明带质量的谱输入和相关 Lean 模块。
