# 2612.02396 — Jinzheng Li, Yuqi Li, Yidi Qi, & Hao-Yu Sun, "Differential Transcendence and Non-Holonomicity of the Three-Dimensional Ising Model"

- 原文：`..\..\tierB_rigorous_results\pdf\2612.02396v1.pdf`
- 分类：乙（严格结果 — 通过分圆极点与极值液滴证明三维简立方 Ising 热力学函数的微分超越性与非完整/非 D-有限性）
- 状态：**已形式化并机证多项式奇点集有限性与无穷极点非完整障碍定理（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`LinearDiffOp` 与 `singularLocus_card_le_degree`**：形式化 $K[X]$ 上任意非零线性微分算子及其有限奇点集（首项多项式根集），机证奇点个数不超过首项多项式次数 $\deg(p_r)$。
2. **`infinite_poles_obstruct_holonomicity`**：机证无穷极点非完整障碍定理——若函数存在无穷多个互异极点（如论文中的无穷分圆极点序列），则不存在任何非零多项式系数线性微分算子可将其湮灭。
3. **`no_nonzero_poly_vanishes_on_infinite_seq`**：推论：非零多项式不可能在无穷互异序列上全为零。
