# 第 195 轮　从自旋结构因子的方程直接得到三路边界方程

保留 $t=\tanh K$。沿用[第 194 轮](../Direct194.md)的体对角线结构因子 $S(t,W)$ 和[投影](../proof194/Chart.md)。本轮只补一个推论，去掉“已知 $H$ 有线性微分方程”这个前提。[开题记录](../research/plans/195-euler.plan.json)。

## 结论

在 $t=xu,\ W=u^{-3}$ 的坐标中，固定 $W$ 的欧拉导数是 $\theta=x\partial_x$。令 $B$ 为特征零整环，$F$ 为接纳 $B[[u]]$ 的域，嵌入要求单射。设
$$
 R\in B[[u]][[x]],\quad S\in F[[x]],\quad
 \alpha=-3x/u^2,\qquad (\alpha+R)S=1.
$$
若 $S$ 满足已合并同类项的方程
$$
 \sum_{(k,j)\in E} t^kW^j P_{k,j}(\theta)S=0,
 \quad P_{k,j}\in B[Y], \qquad \deg P_{k,j}\le d,
$$
其中 $E$ 有限且至少一个 $P_{k,j}\ne0$，则 $R(x,0)$ 满足阶数至多 $d+|\{k:(k,j)\in E\}|$ 的非零多项式系数齐次线性方程。**结论是上界**，投影时仍允许降阶。对应 [Structure195.structure_descent 及其逆否式](Structure195.lean)。

## 消去有理首项

令 $T$ 为 $E$ 中出现的不同温度次数，置
$$
Q(Y)=\prod_{\ell\in T}(Y-\ell-1),\qquad
\widetilde P_{k,j}(Y)=Q(Y+k)P_{k,j}(Y-2),\qquad
H=\alpha-\alpha^2S .
$$
因为 $\alpha$ 为 $x$ 的一次单项式，而 $\alpha^2$ 为二次单项式，
$$
 P(\theta-2)(\alpha^2S)=\alpha^2P(\theta)S,
 \qquad \widetilde P_{k,j}(\theta)\alpha
   =Q(k+1)P_{k,j}(-1)\alpha=0.
$$
把 $Q(\theta)$ 跨过 $t^kW^j$ 时自变量偏移 $k$。合起来得到对任意 $S$ 成立的算符恒等式
$$
 \sum_E t^kW^j\widetilde P_{k,j}(\theta)H
 =-Q(\theta)\left[\alpha^2\sum_Et^kW^j P_{k,j}(\theta)S\right].
$$
每一个非零块仍非零。多项式平移可逆，且有限个首一线性因子的积非零。若两项使用同一个 $k$ 而 $j$ 不同，$Q$ 只需一个因子。把新方程各项标记成 $(i,k,j)$，其中 $i$ 是导数阶，再直接调用 [Apply194.transfer](../proof194/Apply194.lean)。全程没有假设对取倒数的封闭性。

## Lean 覆盖

| 源文件 | 内容 |
|---|---|
| [Euler195](Euler195.lean) | 把[第 136 轮的一阶有理系数公式](../TraceEquation136.lean)推广到任意系数嵌入和多项式算符。按第 $n$ 项乘以 $P(n)$ 与欧拉导数幂的有限和等价。 |
| [Sweep195](Sweep195.lean) | 证明有理首项消失、非零性、阶数上界。 |
| [Clean195](Clean195.lean) | 任意有限支撑的算符恒等式。 |
| [Assemble195](Assemble195.lean) | 生成第 194 轮的系数表，证明原式等价并保留非零标签。 |
| [Structure195](Structure195.lean) | 合成并给出逆否命题，逆否形式无需预先指定 $d$。 |

[编译清单](Checked195.json) · [公理日志](Verified195.log) · [复验程序](replay.py)。项目目录下 `python -B -X utf8 proof195/replay.py` 从干净目录复验，复用原版编译器和审计，原记录不改。

**范围**　Lean 从已代换的 $S$ 方程及代数输入开始。原 $t,W$ 展开到这里的单项式换元、真实无限格支撑识别、$R(x,0)$ 的非 D 有限性仍有书面步骤。第 194 轮已把普通线性方程清分母改写为欧拉形式。此处没有给出 $W=1$ 的排除定理，也没有把对 $t$ 的结论换成对 $K$ 的结论。
