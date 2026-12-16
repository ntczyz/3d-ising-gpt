# 第 211 轮　只用一个格林函数读取随温度次数增多的二进位

2026-12-16，研究稿。零场等耦合简单立方格。变量 $z=\tanh K$，$G=\exp F$ 是约化的每点配分函数，$\theta=z\partial_z$，$H=F'$。下文讨论 $b=\theta G/G=zH$。实际最近邻相关由 $C=z+(1-z^2)H/3$ 恢复。

[检索记录](../research/routes/211-ghost.scan.json)覆盖 790 个快照。此前空间距离的缩半、有限图的带符号配对和第 209–210 轮的固定精度公式不直接给出这里的递增精度。以下升位的一般背景是 [Witt 坐标和鬼分量](https://math.mit.edu/~larsh/papers/s03/wittsurvey.pdf)与[高斯同余](https://arxiv.org/abs/1710.00423)。这里具体比较两个整数单位，用平方递推避免形式积分的分母。

## 1　单核公式

记 $L=\sum_{i=1}^3(X_i+X_i^{-1})$，$W(t)=\operatorname{CT}(1-tL)^{-1}$ 为立方格返回母函数，$\Phi(t)=\exp\operatorname{CT}\log(1-tL)$。置
$$
 A=(1+z)^3\Phi(\sqrt z/(1+z)),\qquad
 B=\frac{\theta A}{A}
 =\frac{3z}{1+z}-\frac{1-z}{2(1+z)}
 \left[ W\left(\frac{\sqrt z}{1+z}\right)-1\right].
$$
方根在偶次返回中消失。$G,\Phi$ 的整性和
$\bar G^2=(1+z^2)^3\bar\Phi(z/(1+z^2))$
见 [Li 等 v1 引理 C.1、命题 4.2](https://arxiv.org/html/2612.02396v1#S4.SS3)。右侧正是 $\bar A^2$，故 $G/A=1+2U$，$U\in z\mathbb Z[[z]]$。这里先在特征二开平方，再对整数提升求导。

对所有 $a,m\ge0$，令 $n=2^a m$。得到
$$
 \boxed{\quad [z^n]b\equiv [z^n]B\pmod{2^{a+1}}.\quad}
 \tag{1}
$$
若 $m$ 为奇数，再多一位的精确差为
$$
 \frac{[z^n](b-B)}{2^{a+1}}\equiv [z^n](U+U^2)\pmod 2. \tag{2}
$$
下轮将研究 $U$。单核对任意 $n\ge1$ 可用下列整数式算出
$$
 [z^n]B=3(-1)^{n-1}-
 \sum_{k=1}^n\frac{R_{2k}}2 (-1)^{n-k}
 \left(\binom{n+k}{2k}+\binom{n+k-1}{2k}\right),
\quad R_{2k}=\binom{2k}k
 \sum_{i+j+l=k}\binom{k}{i,j,l}^2.
$$
第一式展开 $(1-z)/(1+z)^{2k+1}$ 即得。第二式把每一方向的正负步配平。

## 2　升位和逆向

一般地，令 $Q=1+2dU$，$X=\theta Q/Q$，$d\in\mathbb Z$。若 $X(1+2eV)=2d\theta V$，把两边乘 $1+2eV$，由求导乘法则得到
$$
 V'=V+eV^2,\qquad X(1+4eV')=2d\theta V'.
$$
从 $(e,V)=(d,U)$ 起做 $a+1$ 次。新的 $V\equiv U+dU^2\bmod 2$，且 $e=2^{a+1}d$。比较 $z^n$ 项得
$$
 [z^n]X\equiv 2^{a+1}d m\,[z^n](U+dU^2)\pmod {2^{a+2}d}.
$$
这也适用于 $d=2$。取 $Q=G/A$ 即证上节两式。

还可倒推。设 $P(0)=1$，$X=\theta P/P$，系数都为整数。则
$$
 P\equiv1\pmod2 \quad\Longleftrightarrow\quad
 2^{a+1}\mid [z^{2^a m}]X \quad\text{对所有 }a,m .
$$
对逆向，把 $P-1$ 各系数向下取最近的偶数，常数仍取 1，得到 $R$。若首次不符在 $n>0$，则 $[z^n](X-\theta R/R)=n[z^n](P-R)$。左边被 $2^{1+\nu_2(n)}$ 整除，右边除以 $n$ 后是奇数，矛盾。将两个候选取比，说明 (1) 的整组数据与 $\bar G$ 可互相确定。固定 $m$ 时 $[z^{2^a m}]b$ 也有二进极限，由 $B$ 给出。事实上任一整数单位可逐次消掉最低项而写成 $\prod_{j\ge1}(1-z^j)^{-e_j}$，其对数导数第 $n$ 项为 $\sum_{j\mid n}j e_j$。相邻两次之差被 $2^{a+1}$ 整除。这个极限没有给出任一固定非零次数的全部整数值。

## 3　独立检验与形式化边界

[Test211.py](Test211.py) 仅读入 [Arisue–Fujiwara 表 I](https://arxiv.org/pdf/hep-lat/0209002#page=3) 的 23 个文献系数，独立数格点返回，并由 $\theta P=bP$ 反求 $G,A,G/A$。至 $z^{46}$，式 (1)(2) 全过。下表给出部分 $[z^n]b$ 的余数。

| $n$ | 4 | 8 | 16 | 24 | 32 | 40 |
|---|---:|---:|---:|---:|---:|---:|
| 模数 | 8 | 16 | 32 | 16 | 64 | 16 |
| 余数 | 4 | 12 | 28 | 0 | 28 | 4 |

不作修正多取一位，最早在 $n=2$ 失败，实际为 0，$B_2=-36$。到表末失败次数恰为 $n\equiv2\bmod4$。恢复的 $U$ 模二到此为 $z^2+z^4+\cdots+z^{46}$，指向统一修正 $(1+z^2)/(1-z^2)$。全阶论证见后续第 212 轮。

在 Mathlib 的整数形式幂级数上，[Euler211](Euler211.lean)和[Tower211](Tower211.lean)验证比值、单步、任意次迭代及含 $d$ 的整除和缺位公式。[Lead211](Lead211.lean) 和 [Inverse211](Inverse211.lean) 证明逆向，包括从任意正整数中消去二幂后的奇因子。物理输入、格林函数代换及最后的二进极限是外部或纸笔论证。[清单](Checked211.json)及[日志](Verified211.log)经两次清洁重放，4 目标、12 条公理报告，零警告。复核命令为 `python -B -X utf8 proof195/replay.py --round 211`。
