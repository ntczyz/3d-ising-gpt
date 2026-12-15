# cond-mat/9503157 — R. Hilfer & N. B. Wilding, "Are critical finite-size scaling functions calculable from knowledge of an appropriate critical exponent?"

- 原文：`..\..\tierB_rigorous_results\pdf\cond-mat_9503157v1.pdf`
- 分类：乙（rule — 由物态方程指数 $\delta$ 刻画 2D/3D Ising 序参量有限尺寸标度分布函数）
- 状态：**已形式化并机证有限尺寸标度指数恒等式 $\beta/\nu = d/(\delta+1)$ 与概率密度缩放雅可比不变性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`beta_over_nu_eq_d_over_delta_plus_one`**：由 Rushbrooke、Widom 与 Josephson 标度律机证 $\beta / \nu = d / (\delta + 1)$（并验证 2D Ising $\delta=15 \Rightarrow \beta/\nu=1/8$ 与平均场 $\delta=3 \Rightarrow \beta/\nu=1$）。
2. **`fss_pdf_jacobian_invariance`**：机证有限尺寸标度变换 $p_L(\psi) = s \tilde{p}(s\psi)$ 下的测度归一化不变性。
