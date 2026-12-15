# 2501.18711 — Johan Henriksson, "The tricritical Ising CFT and conformal bootstrap"

- 原文：`..\..\tierC_numerical_methods\pdf\2501.18711v3.pdf`
- 分类：丙（三临界 Ising $\lambda\phi^6$ CFT 的混合关联共形 bootstrap 与 $d=3$ 上临界维数分析）
- 状态：**已形式化并机证 $\lambda\phi^{2m}$ 上临界维数公式与二维三临界极小模型 $M(5,4)$ 精确 Kac 谱（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`upper_critical_dim_phi2m` 与 `tricritical_d3_upper_critical_and_spectrum`**：机证 $d_u(m) = \frac{2m}{m-1}$，得出 Ising $\phi^4$ 为 $d_u = 4$、三临界 $\phi^6$ 为 $d_u = 3$ 及其自由场标度维数。
2. **`tricritical_2d_exact_kac_spectrum`**：机证二维三临界极小模型 $M(5,4)$ 的中心荷 $c = 7/10$ 与全部主标量维数 $\Delta_\sigma = 3/40, \Delta_\epsilon = 1/5, \Delta_{\sigma'} = 7/8, \Delta_{\epsilon'} = 6/5, \Delta_{\epsilon''} = 3$。
