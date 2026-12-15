# 1601.06851 — Yu Nakayama, "Bootstrapping critical Ising model on three-dimensional real projective space"

- 原文：`..\..\tierC_numerical_methods\pdf\1601.06851v2.pdf`
- 分类：丙（三维实射影空间 $\mathbb{R}P^3 = S^3/\mathbb{Z}_2$ 上临界 Ising 模型的交叉帽共形 bootstrap）
- 状态：**已形式化并机证 $S^3$ 无不动点对径对合、交叉帽交比和恒等式与 $\mathbb{Z}_2$ 奇一点函数消去律（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`s3_antipode_free_involution`**：机证 $S^3 \subset \mathbb{R}^4$ 上对径映射为无不动点等距对合。
2. **`rp3_crosscap_cross_ratio_sum`**：机证 $S^3$ 上两点弦距与对径弦距满足 $\|x_1-x_2\|^2 + \|x_1+x_2\|^2 = 4$，故交叉帽交比满足 $\eta_{\mathrm{cc}} + \eta'_{\mathrm{cc}} = 1$。
3. **`z2_odd_one_point_vanishes`**：机证 $\mathbb{Z}_2$ 奇标量一点函数系数恒为零。
