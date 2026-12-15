# 1510.07327 — Vitaly V. Kocharovsky & Vladimir V. Kocharovsky, "Exact general solution to the three-dimensional Ising model and a self-consistency equation for the nearest-neighbors' correlations"

- 原文：`..\..\tierA_claimed_solutions\pdf\1510.07327v3.pdf`
- 分类：甲（声称通过 Holstein–Primakoff 受限自旋玻色子自洽方程给出 3D Ising 精确通解）
- 状态：**已形式化（核心代数恒等式机证 + 未闭合缺口定位，零 `sorry`）**

## Lean 4 形式化结果（`Audit.lean`）
1. **`hp_constrained_iff_ising` / `hp_left_inv` / `hp_right_inv`**：机证受限玻色子占据数 $n^2 = n$ 与 Ising 自旋 $s^2 = 1$ 之间的精确双射 $s = 1 - 2n$。
2. **`bond_in_occupation_vars` / `z2_symmetric_nn_correlation`**：机证最近邻关联恒等式 $s_i s_j = 1 - 2n_i - 2n_j + 4n_i n_j$，并在 $\mathbb{Z}_2$ 对称下化简为 $\langle s_i s_j \rangle = 4\langle n_i n_j \rangle - 1$。
3. **`unclosed_self_consistency_underdetermined`**：定位核心缺口——依赖未显式闭合求值的不可约自能泛函 $\Sigma$ 的自洽方程仅为精确重述，尚未给出 3D Ising 临界点或临界指数的显式解析闭式。
