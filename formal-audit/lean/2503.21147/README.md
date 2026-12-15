# 2503.21147 — Jianping Jiang & Sike Lang, "Percolation of both signs in a triangular-type 3D Ising model above T_c"

- 原文：`..\..\tierB_rigorous_results\pdf\2503.21147v2.pdf`
- 分类：乙（严格概率结果 — 三角柱晶格 $\mathbb{T} \times \mathbb{Z}$ 上临界温度以上正负无限渗流簇共存定理）
- 状态：**已形式化并机证晶格配位数、外场 $\mathbb{Z}_2$ 对偶与对称共存区间定理（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`triangular_prism_degree`**：机证三角柱晶格 $\mathbb{T} \times \mathbb{Z}$ 配位数为 $6 + 2 = 8 > 6$。
2. **`isingFieldH_flip_duality`**：对任意有限图机证外场 Ising 哈密顿量的自旋翻转对偶 $H(J, h, -\sigma) = H(J, -h, \sigma)$。
3. **`symmetric_coexistence_from_duality`**：机证由外场单调性与自旋翻转对偶推出对称区间 $|h| < h_c(\beta)$ 上正负无限簇同时共存。
