# 2611.11850 — Yoav Feigenbaum, Lev Barash, & Itay Hen, "Computing Classical Partition Functions via Cycle-Space Sampling"

- 原文：`..\..\tierC_numerical_methods\pdf\2611.11850v1.pdf`
- 分类：丙（直接在高温展开 $\mathbb{F}_2$ 圈空间 $\ker(\partial)$ 中作温度无关 Wang–Landau 采样的通用算法，覆盖 3D/4D Ising 与 3-自旋 Baxter–Wu 超图）
- 状态：**已完整机证任意超图 $\mathbb{F}_2$ 圈空间对称差封闭定理与 3D 立方晶格圈空间维数公式（零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
1. **`card_symmDiff_add_two_inter`**：机证有限集对称差基数恒等式 $|A \triangle B| + 2|A\cap B| = |A| + |B|$。
2. **`empty_is_hyperCycle` 与 `symmDiff_is_hyperCycle`**：对**任意二元关联矩阵超图**（统一涵盖两体 Ising 与三体 Baxter–Wu 超图）完整机证圈空间 $\ker(\partial)$ 在对称差 $\triangle$ 下严格封闭。
3. **`cubic_3d_cycle_space_dim`**：机证周期三维立方晶格 $(\mathbb{Z}/L\mathbb{Z})^3$ 的圈空间维数为 $2L^3 + 1$。
