# 2609.35960 — Zheng Zhou & Yin-Chen He, "Advancing Fuzzy-Sphere CFTs: SO(3)-Rotation-Resolving Exact Diagonalization, 3D Ising Heavy Primaries, and Quasi-Hole-Space Projection"

- 原文：`..\..\tierC_numerical_methods\pdf\2609.35960v1.pdf`
- 分类：丙（模糊球 $\mathrm{SO}(3)$ 旋转分辨精确对角化与约 100 个 3D Ising CFT 重主算符提取）
- 状态：**已形式化并机证 $\mathrm{SO}(3)$ 多重态维度求和、Casimir 算符严格单调性与最高权约化因子（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`so3_multiplet_dim_sum`**：机证 $\sum_{\ell=0}^L (2\ell+1) = (L+1)^2$。
2. **`so3Casimir_strictMono`**：机证 Casimir 特征值 $\ell(\ell+1)$ 严格递增（从而唯一识别每个 3D Ising 主算符的自旋 $\ell$）。
3. **`so3_highest_weight_reduction`**：机证最高权约化对所有自旋态 $\ell \ge 1$ 至少压缩 $3\times$（应力张量 $\ell=2$ 为 $5\times$）。
