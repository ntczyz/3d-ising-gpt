# 第 152 轮　部分截断的两条误差界

## 结论与范围

沿用 [Prefix151](Prefix151.md) 的对称正传递矩阵 $T$。令 $q=e^K$, $t=\tanh K$, $K>0$，层内最大度至多 $D$。顺序 $l$ 恰列出 $N$ 个点各一次，截断深度 $R=n+2\ge2$。从 $zT$ 出发逐点令

$$B\gets P\sum_{k=0}^{R-1}(BQ)^k BP,$$

其中 $P$ 要求当前位为正，$Q=1-P$。记前 $j$ 次后的矩阵为 $A_j(z)$，已丢弃的行、列补零。$z_j$ 是使存活子矩阵 Perron 根为 1 的正根，其中 $z_0=1/\alpha$，$\alpha=\rho(T)$，$z_N$ 是完整标量根。部分根的存在唯一性见 [PrefixRoot152](PrefixRoot152.lean)。

定义

$$c=q^{D+2},\quad p=(1+c^2)^{-1},\quad \delta=1-p,\quad
 L=(1-\delta^{R-1})^{-1},\quad a=1+(2c^2)^{-1},$$
$$C=\log(2aL),\quad \theta=1-\frac{\log a}{C},\quad
 J=-\log(1-p^R),\quad \tau=\frac{\log L}{\log L+J}.$$

两个速率都在 $(0,1)$。对所有截面、顺序和 $0\le j\le N$ 有

$$0\le d_j:=\log(z_N/z_j)\le\min\{C\theta^j,(\log L)\tau^j\}.$$

还有逐级估计 $d_{j+1}\le\tau d_j$ 及 [Strict152](Strict152.lean) 的 $d_j-d_{j+1}\ge J/R^{j+1}$。取 $y=z_N\exp(-C\theta^j)$ 后存在处处正向量 $r$ 使

$$A_j(y)r\le a^{-1}r.$$

于是用 $\operatorname{diag}(r)$ 共轭后行和至多 $1/a$，给出 $\rho(A_j(y))\le1/a$，且 $\sum_{m\ge M}A_j(y)^m r\le a^{-M}r/(1-a^{-1})$。这里控制的是缩小变量 $z$ 后距临界值 1 的裕量，对 $A_j(z_j)$ 的次特征值没有作估计。

[Words152.lean](Words152.lean) 的 `ratio_bound`、`ratio_range`、`uniform_gap` 以及 [Words152One.lean](Words152One.lean) 的 `next_step`、`tau_spec`、`tau_bound` 是对应的 Lean 接口。编译记录见两个同名 log。以下证明说明如何处理真实层数与存活集合。

## 1. 原始层计费与凸性

固定目标前缀 $P_j$ 和非负基矩阵 $M$。若从 $M\operatorname{diag}(e^f)$ 出发做完这 $j$ 步后所得矩阵满足 $B e^v\le e^v$，称 $f$ 可行。由 [Words151](Words151.md) 的有限词展开，这等价于每个起点 $x$ 满足

$$\sum_y\sum_{\gamma:x\to y} w_M(\gamma)\,
  \exp\left(\sum_{k=1}^{|\gamma|} f(x_k)+v(y)-v(x)\right)\le1.$$

真实路径长度等于内部层数加一。起点不计，终点 $y$ 计一次，每个中间层都计。对两套 $(f,v)$ 同时取凸组合，再用指数函数的凸性，逐项可见可行费用集合下闭且凸。此步见 `physical_word`、`as_rows`、`convex`。

若比较向量 $h$ 在存活集合严格正，在集合外可改为 1，因为相应的列及行全零。于是能在整个状态空间取实数对数。所用 Perron 向量在存活集合的正性来自 $(A h)(x)\ge A(x,+)h(+)>0$。见 `cert_of_major`、`strictly_live`。

## 2. 用首个违背位置建立统一裕量

固定 $M=z_N T$，分解 $l=u\,v\,w$，目标前缀为 $uv=P_j$，令 $r=|u|$。$H_s$ 表示前 $s$ 位全部通过的指示量。令 $\operatorname{rank}_v$ 为在 $v$ 中首个失败位的序号，全通过时为 $|v|+1$。有

$$S_r=H_r\operatorname{rank}_v=\sum_{s=r}^j H_s.$$

这里的尾段只包括目标之内的 $v$。由 `prefix_upper` 知 $A_r(z_N)$ 的 Perron 根 $\beta\le L$。对其正行权 $A_r(x,y)h(y)$，翻转尚未处理的单点使权重比至多 $c^2$，故给定较早若干位后，下一位通过概率至多 $\delta$。于是 $\Pr(\operatorname{rank}_v>k)\le\delta^k$，从而

$$\mathbb E a^{\operatorname{rank}_v}\le\frac{a(1-\delta)}{1-a\delta}=2a.$$

取 $f_r=(\log a)S_r-C H_r$。在第 $r$ 级每个首返词中，只有末层满足 $H_r=1$。因此 $f_r$ 将该级行权总量上界乘以 $2a e^{-C}$，有 $\beta\cdot2a e^{-C}\le1$。继续做其余 $v$ 的消元保留这个比较向量不等式。故所有 $f_r$ 对同一目标 $j$ 都可行。这里用到 `Fold151RankGeneral.general_row`、`Restart151.transport`、`pass_major`，汇合为 `partial_cert`。

设 $G_r=(\log a)S_r-C\theta^r$。因 $H_0=1$ 有 $G_0=f_0$，而 $S_{r+1}=S_r-H_r$ 及 $(1-\theta)C=\log a$ 给出

$$G_{r+1}=\theta G_r+(1-\theta)f_r.$$

归纳到 $j$，得 $G_j=(\log a)H_j-C\theta^j$ 可行。常数负项每一真实层都扣，正项仅在目标词末层计一次，故得到 $a A_j(y)r\le r$。见 `iteration`、`final_cost`、`uniform_gap`。用 $A_j(z_j)$ 的左 Perron 向量与此不等式配对，即知 $y\le z_j$。反向 $z_j\le z_N$ 来自在 $z_j$ 后继续做剩余消元仍保留比较向量不等式，见 `lower_ratio`。

还有两点可直接推得，未单独写 Lean 命题。

* 每个第 $j$ 级词长度不超过 $R^j$。用 $A_j(z_j)\le (z_j/y)^{R^j} A_j(y)$ 与左 Perron 向量配对，得 $d_j\le C\theta^j-(\log a)/R^j$。
* 将 $a$ 改取 $1+b/c^2$，$0<b<1$，对应的矩母函数上界为 $a/(1-b)$，故 $C=\log(a L/(1-b))$。若只优化渐近速率，$\theta'(b)$ 与 $(1+c^2)\log a/(1-b)-C$ 同号。后者导数为 $(1+c^2)\log a/(1-b)^2$，从 $-\log L$ 增至正无穷，故有唯一最优点，满足 $\theta_*=\delta a$。有限 $j$ 还须考虑前因子 $C$。

## 3. 用下一位的截断损失直接收缩

改取 $M=T$，目标为第 $j+1$ 级。对任意 $z,d>0$，取 $f=(\log z)-(\log d)H_{j+1}$。首返性质表明输出恰是 $A_{j+1}(z)/d$，见 `end_scaled`。在 $z_j$ 处，由下一位连续 $R$ 次失败的质量至少 $p^R$，上一级 Perron 向量满足 $A_{j+1}(z_j)h\le (1-p^R)h$，见 [Miss152](Miss152.lean) 的 `local_loss`。在 $z_N$ 处则有根上界 $L$。于是 $(z_j,1-p^R)$ 和 $(z_N,L)$ 都给出可行费用。

按 $\tau,1-\tau$ 混合两费用。由于 $\tau\log(1-p^R)+(1-\tau)\log L=0$，只剩常数 $\tau\log z_j+(1-\tau)\log z_N$。与目标正根比较得到 $z_{j+1}\ge z_j^\tau z_N^{1-\tau}$，再从 $d_0\le\log L$ 归纳即得结论。此论证始终允许两套不同的比较向量。两条界可分别使用，$K$ 很小时 $R=2$ 的 $\tau$ 有优势，$K$ 较大时通常 $\theta$ 更小。

## 4. 实际截面复核

用 `python Words152.py` 可生成 [Words152.json](Words152.json)，需要同目录 [Fold150Return.py](Fold150Return.py)、NumPy 和 SciPy。按 $x+y$ 递增再按 $x$ 排序，取单点、单键、$2\times2$、$2\times3$ 四种自由边界截面，$q=5/4,3/2$，$R=2,3$。这 16 组共 68 个部分根含端点，均用下列有理证书复核。

1. 从有理 $q$ 直接造出整数矩阵和公共分母，每次乘法用 $2^{-190}$ 定向舍入。浮点特征向量取整后作为正向量提案。下端点取向上舍入矩阵验证 $Bv<v$，上端点取向下舍入矩阵验证 $Bv>v$，给出根区间。全部不等式在整数上检查。
2. 逐级用相邻根区间及 $1-p^R$ 验证严格下界，并在 $z_j$ 的上端点验证第 $j+1$ 级比较系数 $1-p^R$。对数先分离 2 的幂，再对 $x\in[1,2]$ 取 $r=(x-1)/(x+1)$，用 $2\operatorname{atanh}r$ 前 18 项及尾界 $2r^{37}/(37(1-r^2))$。用 $\tau$ 下界验证逐级收缩。
3. 用 $C\theta^j$ 的有理下界和指数函数的 30 阶正 Taylor 和得到 $y$ 上界，直接验证该处 $A_j(y)v<v/a$。JSON 的 `brackets` 保存各有理端点，向量可由脚本重新求取。

另有 $3\times3$ 共 16 组 160 个根只作浮点探索。下表为沿顺序的 $\max_{j<N}d_{j+1}/d_j$，表中 $K=0$ 是独立极限，Lean 物理接口取 $K>0$。

| $K$ | $R$ | 对角扫描 | 中心优先 |
|---:|---:|---:|---:|
| 0 | 2 | 0.684984 | 0.684984 |
| 0.12 | 3 | 0.660404 | 0.597189 |
| 0.221654626 | 2 | 0.794435 | 0.716685 |
| 0.221654626 | 3 | 0.786476 | 0.627612 |
| 0.45 | 2 | 0.985249 | 0.919005 |
| 0.45 | 3 | 0.996371 | 0.930087 |

这些样本显示顺序会影响实际收缩速度，尚不能据此断言某种顺序总最优。

