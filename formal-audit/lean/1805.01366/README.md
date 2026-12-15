# 1805.01366 — Rong Qiang Wei, "An exact solution to the partition function of the finite-size Ising Model"

- 原文：`..\..\tierA_claimed_solutions\pdf\1805.01366v3.pdf`
- 分类：甲（声称给出任意维有限尺寸 Ising 模型配分函数的 $2^N$ 项精确解）
- 状态：**已形式化（核心有限恒等式机证 + 复杂度本质揭示，零 `sorry`）**

## Lean 4 形式化结果（`Audit.lean`）
1. **`wei_eq5_trace_zero_invariance`**：机证 Wei 式 (5) 零迹对角平移不变性——只要 $\sum_i d_i = 0$，将相互作用矩阵对角元 $J_{ii} \mapsto J_{ii} + d_i$ 对任意自旋构型 $s_i^2 = 1$ 严格保持哈密顿量不变。
2. **`wei_eq8_prod_sum_expansion`**：机证 Wei 式 (8) 的乘积展开恒等式 $\prod_{i=1}^N (a_i + b_i) = \sum_{s \in \{0,1\}^N} \prod_{i=1}^N f_i(s_i)$。
3. **`config_space_card_eq_two_pow`**：机证 $|\{\pm 1\}^N| = 2^N$。论文最终得到的 $2^N$ 项指数和在项数上与配分函数原始定义完全同阶，未在热力学极限下给出闭式约化。
