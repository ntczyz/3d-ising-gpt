# cond-mat/9909087 — Konstantin B. Varnashev, "Stability of a cubic fixed point in three dimensions. Critical exponents for generic N"

- 原文：`..\..\tierB_rigorous_results\pdf\cond-mat_9909087v4.pdf`
- 分类：乙（rule — 三维各向同性 + 立方各向异性 $O(N)$ 模型 4 圈 RG 稳定性分析与 $N_c = 2.89 \pm 0.02 < 3$）
- 状态：**已形式化并机证立方势 $N=1$ 退化至 Ising、$N=2$ 的 $45^\circ$ 旋转对偶与 $2 < N_c < 3$（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`cubic_potential_n1_collapses_to_ising`**：机证 $N = 1$（3D Ising）时立方项与各向同性项精确合并为 $(u+v)\phi_0^4$。
2. **`n2_45deg_rotation_duality`**：完整机证 $N = 2$ 时 $45^\circ$ 旋转对偶映射 $(u, v) \mapsto (u + \frac{3}{2}v, -v)$（精确对合，联系解耦 Ising 固定点）。
3. **`varnashev_nc_below_heisenberg`**：机证 $N_c \in [2.87, 2.91]$ 严格满足 $2 < N_c < 3$（$N = 3$ Heisenberg 模型由立方不动点主导）。
