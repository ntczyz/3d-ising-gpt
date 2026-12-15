# 2610.32291 — Manaka Okuyama & Masayuki Ohzeki, "Existence and Absence of Spin-Glass Phases on Migdal–Kadanoff Hierarchical Lattices: A Complete Classification"

- 原文：`..\..\tierB_rigorous_results\pdf\2610.32291v1.pdf`
- 分类：乙（严格结果 — Migdal–Kadanoff 分层晶格上 Ising 自旋玻璃相存在性的完整分类）
- 状态：**已完整机证 3D 自旋玻璃存在判据（对所有 $b \ge 2$，零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
1. **`poly_3d_ineq`**：对任意 $b \ge 2$，机证核心多项式不等式 $b^4(b^2 - 1) < (b^3 - 1)^2$。
2. **`mk_3d_ratio_lt_one`**：对任意整数 $b \ge 2$ 与 $s = b^2$，机证内部比值 $\frac{b\sqrt{s(s-1)}}{bs-1} \in (0, 1)$。
3. **`mk_3d_spin_glass_criterion_holds`**：完整机证论文 3D 推论——对**所有**三维 MK 分层晶格（$d = 3 \iff s = b^2, \forall b \ge 2$），有限温自旋玻璃存在判据
   $$\frac{b}{\sqrt{s}}\left(\frac{b\sqrt{s(s-1)}}{bs - 1}\right)^{s-1} < 1$$
   恒成立！
4. **`mk_2d_criterion_b2_gt_one`**：作为二维对照，机证 $d=2, b=s=2$ 时该判据值为 $4/3 > 1$。
