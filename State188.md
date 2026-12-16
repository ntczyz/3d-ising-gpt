# 第 188 轮　四点带外圈的全部温度阶与任意距离

本页把[跨阶外圈公式](Cross188.md)化成解析式，再将它变成只需固定数量的变量、沿距离向前更新的递推。保持 $t=\tanh K$。记
$$
x=t^2,\qquad y=t^4 z,\qquad
B_n(x)=24+\sum_{k\ge1}J_k(n)x^k,\qquad
\mathcal B(x,y)=\sum_{n\ge0} B_n(x)y^n .
$$
此处 $B_n$ 表示外圈温度函数，以下把中心二项式改记为 $b_k=\binom{2k}k$。$B_n$ 所指的是四点带首项加上**每一阶第一次触及最外圈的增量**。精确的分账为
$$
c_n^{(4)}
=t^{4n+8}\left(B_n(x)+\sum_{k\ge1}x^k Q_{2,k}^{\mathcal D_k}(n)\right).
$$
例如 $B_0(x)=24+528x+4016x^2+\cdots$，内圈另有 $248x+12968x^2+\cdots$。两者相加才得到 $24+776x+16984x^2+\cdots$，而 $c_n$ 还含其他谱带。

## 1　温度与距离的两变量解析式

设 $\mathcal H(x,y)=\sum_{R\ge1,n\ge0}H_R(n)x^Ry^n$，$d=1-y$，$a=\sqrt{1-4x}$。平方根均取原点常数为 1 的分支。由[普通矩首达外圈](Shell188.md)可写
$$
\begin{aligned}
\mathcal H&=\frac4d\left(\frac{a-y}{\sqrt{d^2-4x}}-1\right)
      -\frac{2xy}{d(d^2-x)},\\
E(x)&=[y^1]\mathcal H=4\left(\frac1{1-4x}-\frac1a\right)-\frac{2x}{1-x},\\
A(x,y)&=\frac{x}{d(d^2-x)}-\frac{x}{1-x}.
\end{aligned}
$$
这里 $\mathcal H$ 的距离变量是辅助变量。在四点带的最终答案里它取 $y=t^4z$。

由于 $H_1(n)=3n(n+1)$，所以 $4\Delta^2 H_1(n)=24$。这样首项可以和 $k\ge1$ 的第一部分放在一起求和。$H_R(0)=0$，二次差分对 $n$ 求和后乘 $y^2$，只须减去 $yH_R(1)$。轴向补计的高度级数则给出 $A(x,y)$。所得等式为
$$
\boxed{
xy^2\mathcal B=
4(d^2+2x)\mathcal H
-4y(1+2x)E(x)+8xy\,A(x,y).
}
$$
形式级数里没有把 $x$ 或 $y$ 当作可逆元。右端 $[x^{k+1}y^{n+2}]$ 就是所求系数，$k=0$ 给 24，$k>0$ 给 $J_k(n)$。特别地，取 $[y^2]$ 就能回到[零距离公式](Cross188.md)。在 $G(K,z)=\sum_n c_nz^n$ 里，这一族合计为 $t^8\mathcal B(t^2,t^4z)$。

[Joint188.lean](Joint188.lean) 的 `initial_diff`、`joint`、`closed`、`recover` 分别证明首项、两变量恒等式、代入根式和逐项读出。[Scale188.lean](Scale188.lean) 中的 `swap` 将 $\mathbb Q[[y]][[x]]$ 与 $\mathbb Q[[x]][[y]]$ 的两个下标交换。乘法保持性只用两次有限卷积及交换有限求和，无需分析收敛假设。

## 2　不逐阶保存的距离递推

记 $\ell_n,g_n,p_n,h_n$ 分别为下列四个函数的 $[y^n]$，各自是 $x$ 的整条形式级数。
$$
\ell=\frac1{\sqrt{d^2-4x}},\qquad
g=\frac{x}{d^2-x},\qquad p=\frac{g}{d},\qquad
h=\mathcal H.
$$
令 $r_n=a\ell_n$，则 $r_n$ 与 $g_n,p_n$ 都是 $x$ 的有理函数。初值与更新为
$$
\begin{aligned}
r_0&=1,\qquad r_1=(1-4x)^{-1},\\
(1-4x)(n+2)r_{n+2}&=(2n+3)r_{n+1}-(n+1)r_n,\\
g_0&=\frac{x}{1-x},\qquad g_1=\frac{2x}{(1-x)^2},\\
(1-x)g_{n+2}&=2g_{n+1}-g_n,\\
p_0&=g_0,\qquad p_{n+1}=p_n+g_{n+1},\\
h_0&=0,\qquad h_{n+1}=h_n+4(r_{n+1}-r_n/a)-2g_n.
\end{aligned}
$$
首个递推由 $(d^2-4x)\partial_y\ell=d\ell$ 取系数而得，其余三式只须乘清分母。最后读出
$$
\boxed{x B_n=4(h_{n+2}-2h_{n+1}+h_n)+8x(h_{n+2}+p_{n+1}).}
$$
这一步相当于把外圈递推对 $k$ 求和。等号右侧常数为零，$x$ 乘法是单射，故唯一确定 $B_n$。$x=0$ 时直接读 $B_n(0)=24$。运算过程中只需相邻两项和几个累加量。对给定有理 $x$，变量个数固定，分子分母的位数仍会随距离增长。保留 $x$ 为符号时，有理函数的次数也会增长。

[March188.lean](March188.lean) 的 `spinODE` 由平方根的平方关系形式求导，`legendre`、`geom_step`、`tails_step`、`shell_step` 给出任意距离递推以及相应初值，`output`、`output_read` 和 `unique_read` 核对读出和唯一性。`legendre` 对 $\ell_n$ 写出，[Degree188.lean](Degree188.lean) 的 `r_step` 将其变为上述 $r_n$ 的等式。

## 3　每个距离都需要这个根号

写 $h_n=u_n+v_n/a$，其中 $u_0=v_0=0$，并令
$$u_{n+1}=u_n+4r_{n+1}-2g_n,\qquad v_{n+1}=v_n-4r_n.$$
相应地有 $xB_n=T_n+W_n/a$，其中
$$
\begin{aligned}
T_n&=4\Delta^2u_n+8x(u_{n+2}+p_{n+1}),\\
W_n&=4\Delta^2v_n+8xv_{n+2}
=-16(r_{n+1}-r_n)+8xv_{n+2}.
\end{aligned}
$$
$T_n,W_n$ 都在 $\mathbb Q(x)$ 中。由 $[x^k]\ell_n=b_k\binom{2k+n}{2k}$ 和 $a(0)=1$，有 $r_n(0)=1$ 和 $[x](r_{n+1}-r_n)=2(n+2)$。于是
$$
v_n(0)=-4n,\qquad W_n(0)=0,\qquad [x]W_n=-64(n+2)\ne0.
$$
因此若直接写 $B_n=R_n+S_n/a$，则 $R_n=T_n/x$，$S_n=W_n/x$，在原点的可去项约去后 $S_n(0)=-64(n+2)$。这里的非零判断覆盖**所有** $n\ge0$。

假设 $1/a=P/Q$，其中 $P,Q$ 为非零有理系数多项式，则 $(1-4x)P^2=Q^2$。左边为奇数次，右边为偶数次，矛盾。若 $B_n$ 有理，则 $1/a=(xB_n-T_n)/W_n$ 也有理，仍矛盾。另一方面，
$$
\boxed{(1-4x)(x B_n-T_n)^2=W_n^2 .}
$$
所以对每个非负整数距离，$B_n$ 在 $\mathbb Q(x)$ 上的代数次数恰好为 2。[Degree188.lean](Degree188.lean) 由多项式到形式级数的嵌入定义有理性，证明 `irrational`、`both`、`quadratic`、`radical_first`、`not_rational`。这一结论只属于所定义的外圈级数。其他项可带同一个根号，因而不能据此判定完整 $c_n$、配分函数或压力的代数性质。

## 4　不用逐步递推的复核公式

另有直接的有限和
$$
r_n=\frac{\sum_{i=0}^{\lfloor n/2\rfloor}\binom n{2i}\binom{2i}{i}x^i}{(1-4x)^n},
\qquad
g_n=\frac{x\sum_{i=0}^{\lfloor n/2\rfloor}\binom{n+1}{2i+1}x^i}{(1-x)^{n+1}} .
$$
第一式令 $w=y/(1-4x)$，先用 $\sum_{n\ge 2i}\binom n{2i}w^n=w^{2i}/(1-w)^{2i+1}$，再用中心二项式级数，可得 $1/\sqrt{(1-w)^2-4xw^2}=a\ell$。第二式由 $x/(d^2-x)$ 在 $d\pm\sqrt{x}$ 上作部分分式，再取奇次幂得到。这里额外的两个有限和由纸笔求和与程序核对。

[State188.py](State188.py) 用有理数对输出 $R_n,S_n$。命令 `python -X utf8 State188.py 2 --x 3/16 --test` 得 $R_2=2783689096/28561$，$S_2=-14944$，要乘上 $x^{2n+4}$ 才是这一族对 $c_n$ 的贡献。该接口对实高温分支取 $0\le x<1/4$，没有据此规定完整物理模型的收敛范围。自检以不同取值途径完成以下比对。

* 有限和给出的 $k=1,\ldots,32$、$n=0,\ldots,40$ 共 1312 项，与直接路径计数的跨阶公式一致，另核对 $k=0$ 及 $S_n(0)$。
* 5 个有理 $x$ 各取 10 个距离，有限和与逐步递推的有理数对完全一致。$n=0$ 另核对零距离根式。
* 45 项与[二维协方差矩阵实算](Cross188.json)一致。以上不同计算复核了给定外圈分解的系数，格点到外圈计数的证明范围见[推导](Cross188.md)。
