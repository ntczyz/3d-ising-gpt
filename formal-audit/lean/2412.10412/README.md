# 2412.10412 — Zhidong Zhang, "Exact solution of the three-dimensional (3D) Z2 lattice gauge theory"

- 原文：`..\..\tierA_claimed_solutions\pdf\2412.10412v4.pdf`
- 分类：甲（由 `0705.1045` 通过 Wegner 对偶导出 3D $\mathbb{Z}_2$ 格点规范场精确解）
- 状态：**已证伪（Lean 4 机证，零 `sorry`）**

## Lean 4 形式化与证伪结果（`Audit.lean`）
1. **`wegner_sinh_iff_dual` / `wegnerDual_involutive` / `wegnerDual_strictAnti`**：机证 Wegner 对偶关系 $\sinh(2K)\sinh(2K^*) = 1 \iff u^* = \frac{u+1}{u-1}$（其中 $u = e^{2K} > 1$）是 $(1,\infty)$ 上的严格单调递减对合。
2. **`rigorous_z2_lgt_critical_bounds`**：将 Zhongpu Qiu (`2611.31872`) 的 3D Ising 严格临界区间通过 Wegner 对偶机证推演为 3D $\mathbb{Z}_2$ 格点规范场的严格双侧有理界：$4.4355 < e^{2K_c^*} < 4.6963$。
3. **`wegnerDual_phi` 与 `falsify_z2_lgt_critical_point`**：机证 Zhidong Zhang 的对偶临界点为 $D(\varphi) = 2 + \sqrt{5} < 4.24 < 4.4355$，严格落于合法区间之外，直接证伪。
