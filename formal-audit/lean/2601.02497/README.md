# 2601.02497 — I. Vallejo-Fabila, F. Borgonovi, F. M. Izrailev, & L. F. Santos, "Thermalization in the mixed-field Ising model: An occupation number perspective"

- 原文：`..\..\tierB_rigorous_results\pdf\2601.02497v1.pdf`
- 分类：乙（rule — 混合场自旋-1 Ising 链的热化占据数分析与三维 Bloch 球经典遍历性判据）
- 状态：**已形式化并机证自旋-1 占据数守恒、磁化差表示与 Bloch 球进动范数守恒（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`spin1_occupation_sum`**：机证任意长度 $L$ 链上自旋-1 三能级占据数精确守恒 $n_{+1} + n_0 + n_{-1} = L$。
2. **`spin1_magnetization_eq_occ_diff`**：机证总 $z$-磁化精确等于 $n_{+1} - n_{-1}$。
3. **`bloch_precession_orthogonal`**：机证经典三维 Bloch 球进动方程 $\dot{\mathbf{S}} = \mathbf{B}\times\mathbf{S}$ 恒满足 $\mathbf{S}\cdot(\mathbf{B}\times\mathbf{S}) = 0$（球面范数守恒）。
