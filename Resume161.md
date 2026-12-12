# 第 161 轮　消掉点场选择和反向冗余，逐层按圈空间递推

目标是三维零场均匀 Ising 模型的解析解。接续上轮的 [逐位对折](Resume160.md)。设 $K$ 为任意实数，$t=\tanh K$。沿用 [第160轮](Corner160Box.lean) 的真实格边、格雷码嵌入和补点归一化。

## 不再独立枚举点场

[Fold161Parity](Fold161Parity.lean) 和 [Fold161Source](Fold161Source.lean) 证明，对 $N$ 个子顶点，仅需检验逐个翻转单一自旋的 $N$ 个配置。给定已选双点槽集合 $S$，可行的单点选择唯一，恰为 $S$ 的奇度端点。用 complete 恢复这些点。初态没有点场，故第一步必须选偶边集。以后点场由前一折的穿面键和原有点场共同决定。

同一条边两个方向读取同一个量。把两方向系数对卷积进由 0 指向 1 的槽，另一槽换成 $(1,0)$，对每个自旋配置的权重都不变，见 [direction、ordered](Fold161Orient.lean)。[branch](Fold161Reduce.lean) 只对可能活跃的边作选择。[edge_all 和 boxes](Fold161Iter.lean) 把这种缩减逐层迭代，证明任意 $a\le2^p,b\le2^q,c\le2^r$，$d=p+q+r$ 时
$$\operatorname{solveEdge}(d,P_K)=2^{2^d-abc}Z_{a,b,c}(K).$$

## 强制项和可选项

对折中第 $e$ 个槽的新参数只看本槽选否和穿面边。定义 choices 为满足奇偶检验且没有 $(0,0)$ 新参数的掩码集。令 $W$ 为选和不选都不产生 $(0,0)$ 的槽集，允许含单点槽。若 choices 空则总权为零。否则任选一个可行掩码 $S_0$，所有其他选择与 $S_0$ 之对称差恰遍历 $W$ 中的偶子集。记这些偶子集为 $\mathcal C(W)$，则
$$Z(P)=2^N\sum_{T\in\mathcal C(W)} Z(P_{S_0\triangle T}).$$
见 [Fold161Affine](Fold161Affine.lean)、[cycles 和 none_left](Fold161Cycles.lean)。令 $F(W)$ 为使 $W$ 中全部自旋单项式都等于 $+1$ 的配置集。通过对字符和的两种求和顺序，[count 和 cycle_count](Fold161Count.lean) 以及 [affine_count](Fold161Cycles.lean) 验证
$$|\mathrm{choices}|\,2^N=|F(W)|\,2^{|W|}$$
（这里要求已有可行掩码）。当 $W$ 只有边且连通时 $|F|=2$，分支数 $2^{|W|-N+1}$。单点槽可视为通向固定正自旋的边。该计数只排除了局部零因子，尚未保证子配分函数非零，也没有假定不同分支等权。

## 独立整数复核

[原测试说明](TestFold161.md) 和 [合并后完整数据](TestMerge161.json)。运行 python TestFold161.py 后运行 python TestMerge161.py。每种算法分别检验 162 个盒子、位序、温参组合。小盒子逐自旋枚举与折叠结果逐整数相等。两个非零 $t$ 取 $1/3,-2/5$，并检验了 $K=0$。在 $2\times2\times4$ 上，长轴高位先折、再折低位，最后两短轴，有向版各层子调用数 512、8192、4096、4096，合并后为 32、512、1024、1024。两短轴先折、然后长轴高低位时，合并后为 8、64、128、128。第一步同为 8 点，三种投影依次有 16、12、10 条边，圈维数依次为 9、5、3。整数试算与普遍性证明分开。

Lean 4.8.0。8 个目标，含依赖 64 个本地源码，255 份公理输出，零警告，无 native_decide。核对用 python Replay161.py、python Audit161.py。仍需控制不断增长的独立圈及其不同权重，尚未得到三维无限晶格的闭式或排除所有解法。

---

[上一轮](Resume160.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked161.json) · [验证日志](Verified161.log) · [下一轮](Resume162.md)
