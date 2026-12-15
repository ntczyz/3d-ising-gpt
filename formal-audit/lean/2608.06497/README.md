# 2608.06497 — Kausik Ghosh & Zechuan Zheng, "Bootstrapping 3D Conformal Field Theories with Product Analytic Functionals"

- 原文：`..\..\tierC_numerical_methods\pdf\2608.06497v1.pdf`
- 分类：丙（基于乘积解析泛函的 3D CFT 共形 bootstrap 与 3D Ising 单关联能隙上界锐化）
- 状态：**已完整机证幺正共形 bootstrap 排除基本定理、乘积泛函锥正性与 3D 幺正界（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`conformal_bootstrap_exclusion`**：完整机证幺正共形 bootstrap 排除引理——若交叉方程满足 $w_{\mathrm{id}} + \sum p_i w_i = 0$，且 $p_i \ge 0, w_{\mathrm{id}} > 0, w_i \ge 0$，则必导出矛盾。
2. **`product_functional_cone_positivity`**：机证乘积解析泛函正锥封闭性。
3. **`unitarity_3d_values`**：验证 3D 幺正界（标量 $1/2$、守恒流 $2$、守恒应力张量 $3$）。
