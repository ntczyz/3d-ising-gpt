# 真正的临界点与固定正边界中心

[核验范围](README.md) · [ABF 与能量](Abf229.md) · [温标](Match229.md) · [Lean 源码和复验凭证](packages/center.zip)

## 从哪一步开始有真正的三维空间信息

取 $K_c=\texttt{Cubic.onset}$，在 $[-r,r]^3$ 的边界外固定所有自旋为 $+1$，令 $c_r(K,h)$ 为立方体中心自旋的期望。没有给 $K_c$ 代入小数。本节结论的起点是
$$
\exists D>0,\quad (r+1)c_r(K_c,0)^2\le D\quad(r=0,1,2,\ldots).
$$

这条估计用到了其他团队已经完成的大量工作。[NERV-WMY 的临界库](https://github.com/NERV-WMY/ising-cubic-critical-lean/tree/74685f88775d08567d51a38a58a4c99a93553831)和 [beta-v1 证明流](https://github.com/NERV-WMY/ising-cubic-critical-lean/releases/tag/beta-v1)提供了由真实临界态出发的传递证明，依赖 [CLMX 项目](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/f339630163792719524599b8a05268244be3bf3a)。核验时沿用了已导出的数学证明。上游的构造给 $m(r+1)$、$C$、$H$ 和 $j\ge r+1$，使
$$
 c_r(K_c,0)\le C m(r+1),\qquad j\,m(r+1)^2\le H.
$$
这里 $m(r+1)$ 是零场空间剖面，不能改读成均匀场磁化 $M(K_c,h)$。取 $D=|C^2H|+1$ 即可。平方前用中心期望非负。

## 为什么不同版本之间要重新证明一个等式

上游原始项目的实数、有序域和平均在导出时改了命名空间。两端的同名对象不能直接混用。`PrefixRev229Port.lean` 在导出侧把中心写为 `F.average r F.critical true (fun σ => F.spin true σ origin)`。`PrefixRev229Static.lean` 调用 `criticalState_nonempty`、`Collar.transmission`、`Static.actual` 和 `Static.fast`，再用 `Window.plus_mean` 对齐半径偏移。`PrefixRev229Offer.lean` 给出这一有序域和证据的实际见证 `sendCenter`。

`PrefixRev229Receive.lean` 通过原库 `IsingPort.Reading` 重新读出相同的有限自旋平均，核对临界耦合、常数、乘法、自然数和不等式。`actualBox` 的结论已经没有给定中心上界的外部前提。这个接口只传递所需的有限量，未把 另一套 Lean 4.8 证明中的 `AxialData` 的全部内容视为已知。

## 一条不要求场指数存在的推导

有限盒均匀加场，中心期望的导数是中心自旋与总自旋的协方差。中心自旋的绝对值为 1，总自旋的绝对值至多 $(2r+1)^3$，故
$$
 c_r(K,h)\le c_r(K,0)+2(2r+1)^3h.
$$
体压强的凸性与正边界比较给
$$
 M(K,h)\le 2\frac{W(K,2h)}{2h}\le2c_r(K,2h).
$$
取 $0<h=t^7\le1$ 与 $r=\lfloor1/t^2\rfloor$，则 $(r+1)t^2\ge1$ 且 $(2r+1)t^2\le3$。代入得 $M(K_c,t^7)\le2(D+109)t$。`actualSeventh` 给出同一正数 $C$，对所有 $0<h\le1$，
$$
 M^7\le Ch,\quad h^6\le CA^7,\quad W^7\le Ch^8.
$$
后两式用 [ABF](Abf229.md) 的 $h\le T_{K_c}AM$ 和 $W\le hM$。这个推导只用盒体积来控制协方差，便于与[按距离逐层求和](Patch229.md)的结果比较。

对于任意正场序列 $h_i\to0$，如果 $\log M/\log h$ 与 $\log A/\log h$ 沿该序列分别趋于 $q,b$，则
$$
1/7\le q\le1/3,\qquad 2q\le b\le1-q,\qquad 1+q-b\ge2/7.
$$
这正是 `actualJoint`。`actualColumn` 处理作者的指数网格。若 $W,A$ 的完整对数幂次 $u,b$ 都存在，则 `actualIndex` 给 $8/7\le u\le4/3$、$2u-2\le b\le2-u$、$u-b\ge2/7$。上游公式需要的严格间隔是这些界的推论。

## 实际核验方式

15 个普通 Lean 4.33.1 模块分别编译，含 44 个直接查看公理依赖的目标。另有 7 个把上游真实见证送入下游证明的应用式。受本机可用内存限制，没有在同一前端进程中重新载入两个大工程。`Final229.lean` 列出这 7 个应用，`Application229.lean` 只输出相同的类型和应用表达式作为待检数据，未调用新的数学公理。原有独立驱动从空内核重放 51 个目标和全部可达依赖，检查了 259,274 个声明，根的类型和证明值均匹配。只允许 `propext`、`Classical.choice` 和 `Quot.sound`。详见压缩包内 `Readme.md` 与 `Split.RevReplay.log`。
