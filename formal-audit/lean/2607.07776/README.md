# 2607.07776 — D. Shapoval, Yu. Honchar, B. Delamotte, M. Dudka, & Yu. Holovatch, "Seven- and eight-loop critical exponents of the three-dimensional Ising model"

- 原文：`..\..\tierC_numerical_methods\pdf\2607.07776v2.pdf`
- 分类：丙（7–8 圈 $\varepsilon$-展开共形-分式线性重求和与 3D Ising 临界指数高精度估值）
- 状态：**已形式化并机证共形 Borel 映射、分式线性变换与 8 圈 $\eta$ 张力核验（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`conformalMap_in_unit_interval`**：机证共形 Borel 映射将 $[0,\infty)$ 严格映入单位圆盘 $[0,1)$。
2. **`homographic_inverse`**：机证分式线性重求和变换 $h_q(\varepsilon) = \varepsilon / (1 + q\varepsilon)$ 的精确逆公式。
3. **`eight_loop_eta_benchmark_audit`**：机证 8 圈加权均值 $\eta_{\varepsilon^8} = 0.03617(6)$ 严格落入 Reehorst 认证区间 $(0.011, 0.080)$，同时与 Kos et al. 2016 bootstrap 区间存在 $>1\sigma$ 分离（吻合摘要结论）。
