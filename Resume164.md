# 第164轮　从真实温参的计数到局部权重合并

目标仍为均匀零场三维 Ising 模型解析解。接续第 163 轮的 [分支一致性](Resume163.md)。各轮使用 $t=\tanh K$。负 $K$ 经 [棋盘格变换](Fold162Gauge.lean) 化为正值。

## 跨层抵消的终式

合并方向后，令 $W$ 为所有系数均非零的槽集合（每个选入的槽的两个系数都非零）。$C(W)$ 是其中全部偶子集组成的空间，点场视为通向共同固定点的边。只跟踪具有严格正子配分函数的分支。一次对折时，记 $d$ 为两侧单点场和穿面边三个槽都属于 $W$ 的位置数，$B$ 为正贡献孩子个数，$W'$ 为下一层的可变槽。则
$$|C(W)|=B\,2^d |C(W')|.$$
[Fold164Canonical](Fold164Canonical.lean) 证明统一定向自动保持。[Fold164Volume](Fold164Volume.lean) 逐槽计算 $2^{|W|}=2^j 2^{|W'|} 2^d$，$j$ 延用上轮。[Fold164Ledger.account](Fold164Ledger.lean) 消去两层间的自由分量数，得到上式。

由 [Fold164Path](Fold164Path.lean) 的按层均匀性与 [Fold164Ledger.telescope](Fold164Ledger.lean)，沿任何一条保留下来的路径记录 $d_i$，则
$$\#\{\text{正贡献叶路径}\}\cdot 2^{\sum_i d_i}=|C(W_0)|.$$
形式化中的 saved 与 trace 直接以逐点因子 $1,2$ 的乘积表述。首步没有点场，所以 $d_1=0$。之后即使每个位置都节省一位，总节省也不超过初始超立方体顶点数的一半减一。[Fold164Cap](Fold164Cap.lean) 证明此界，[Fold164Route](Fold164Route.lean) 证明统一方向不会错误合并不同真实格边。[Fold164Lower.boxes_lower](Fold164Lower.lean) 对 $K\ne0$ 验证
$$2^{|E|+2}\le\#\{\text{叶路径}\}\,2^{3\cdot2^{n}},\qquad 2^{n+1}=\text{含补点的顶点数}.$$
在无补点 $L^3$ 盒子上，代入 $|E|=3L^2(L-1)$ 得叶路径数至少 $2^{3L^3/2-3L^2+2}$。只计本递推中逐条选择的数量，不约束同权合并或其他解析表示。

## 更强的具体结构

* [Profile164](Profile164.md) 从格雷码和轴选择得出最优叶数指数 $13L^3/8-3L^2+1$ 的纸笔推导，并在 $L=2,4,8,16$ 上以支撑状态动态规划复核。普遍性论证与每个 Lean 模块所覆盖的部分应分开看。
* [Weight164Cube](Weight164Cube.lean) 把局部八项和归入 21 个多项式。[Weight164Bound](Weight164Bound.lean) 对这类因子乘积证明多项式数量上界。重数仍携带跨块的信息。
* [Contrast164](Contrast164.lean) 从保留两层自旋乘积后的周界项出发研究固定阶作用量的限制。这类结论只涉及指定的条件权重表示。

详见 [Gray164](Gray164.md)、[Weight164](Weight164.md)、[Contrast164](Contrast164.md)。其中立方体内的三自由位和 21 类局部多项式、乘积类数界、四类合并的两个碰撞、长条和方格局部条件权重、互相分离的片秩障碍有 Lean 验证。整体几何重编号、路径陪集对应以及从三轴计数到真实递推的全部对接保留纸笔论证。转用不同编码时需重新核验。Lean 4.8.0 统一回放 28 个目标、105 个含依赖源码、371 份公理输出，零警告，无 native_decide。python Replay164.py 和 python Audit164.py 可复核。

下一步回到旧的 [体心立方分割](PartitionDesign.md)，结合局部多项式压缩，寻求跨块奇偶约束的整体求和。以上不构成无限晶格的解析解或一般不存在性证明。

---

[上一轮](Resume163.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked164.json) · [验证日志](Verified164.log) · [下一轮](Resume165.md)
