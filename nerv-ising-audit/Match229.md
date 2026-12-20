# 不预设指数的临界首达场

[符号与上游](README.md) · [中心估计](Center229.md) · [本地 Lean 补证与重放](packages/center.zip) · [原库的标度公式](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Critical/Scaling.lean)

## 精确选择

仍取 $W(K,h)=p(K,h)-p(K,0)$、$A(K,h)=\partial_K^+p(K,h)-\partial_K^+p(K,0)$。以下固定 $K=K_c$ 并省略这一自变量。定义
$$
 R(h)=\frac{W(h)}{A(h)},\qquad
 H(t)=\inf\{h>0\mid tA(h)\le W(h)\}.
$$
对于每个 $0<t\le R(1)$，最小正场 $H(t)$ 存在，$0<H(t)\le1$，并且
$$
 W(H(t))=t A(H(t)).
$$
$H$ 在这段区间上严格递增，$H(t)\to0$ 当 $t\downarrow0$。这些结论都不需要预先假定临界指数存在。定义域以外给下确界的任何约定都不影响结论。

## 为什么能精确达到

1. [能量严格单调](Energy.md)和压强的正增量给出 $A(h),W(h)>0$。由 $h^6\le CA^7$ 和 $W^7\le Ch^8$ 得 $R(h)^7\le C^2 h^2$，故 $R(h)\to0$。因此首达集合含有 1，且离 0 有正距离。
2. 设 $x=H(t)$。对 $0<y<x$，有 $W(y)<tA(y)\le tA(x)$。由场凸性，$W$ 连续。令 $y\uparrow x$ 得 $W(x)\le tA(x)$。
3. 对首达集合中的每个 $y$ 都有 $y\ge x$，从而 $W(y)\ge tA(y)\ge tA(x)$。闭集 $\{y:W(y)\ge tA(x)\}$ 含该集合和其下确界，给出反向不等式。这里没有假设 $A$ 连续，也没有假设 $R$ 单调。
4. 对 $s<t$ 用 $y=H(t)$ 即得 $H(s)\le H(t)$。若相等，精确匹配与 $A(y)>0$ 导出 $s=t$。最后，对每个 $\varepsilon>0$ 取 $0<y<\varepsilon$，只要 $0<t<R(y)$ 就有 $H(t)\le y$。

对应源文件为 `PrefixRev229Cross.lean` 和 `PrefixRev229First.lean`，关键引理为 `Rev229.balanceEq`、`Rev229.balancedLimit`。实际无外部前提的总陈述为 `Rev229.actualMatch`，使用的函数名为 `Rev229.balanced`。证明选择了最小的解，没有断言此方程只有一个解。

## 可以从原公式删掉什么

由于 $\log W(H(t))=\log t+\log A(H(t))$，原库 `ThermalMatch` 中的差在小正 $t$ 上恒等于 0。若 $W,A$ 的对数幂次 $u,b$ 存在，则 $u-b>0$ 由[响应界](Center229.md)保证，且 $\log t/\log H(t)\to u-b$。因此对这个具体的 $H$ 不再需要外加首达函数、匹配误差或 $b<u$ 的假设。

`Rev229.actualTranslation` 保留物理量各自的 `Matches` 假设。只有验证了相应假设，才有以下对数幂次。

| 沿温度距离 $t$ 的量 | 要比较的表达式，在对数尺度上 | 条件结论 $\lim\log g(t)/\log t$ |
|---|---|---|
| 相关长度 $\xi$ | $W(H)^{-1/3}$ | $-u/[3(u-b)]$ |
| 有序侧自发磁化 | $W(H)/H$ | $(u-1)/(u-b)$ |
| 无序侧磁化率 | $W(H)/H^2$ | $-(2-u)/(u-b)$ |
| 比热 $C$ | $t^2C$ 与 $W(H)$ | $u/(u-b)-2$ |

例如，验证了 $W=tA$ 并不能单独推出 $t^2C$ 和 $W$ 有相同的对数阶。这个差别正是评价专栏公式时需要保留的物理条件。有序侧 $\beta$ 在上游另有独立推导，不依赖本表的假设。
