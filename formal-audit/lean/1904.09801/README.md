# 1904.09801 — Anton de la Fuente, "Bootstrapping mixed correlators in the 2D Ising model"

- 原文：`..\..\tierC_numerical_methods\pdf\1904.09801v1.pdf`
- 分类：丙（二维 Ising 模型混合关联共形 bootstrap 封闭岛基准）
- 状态：**已完整机证二维 Ising 极小模型 $M(4,3)$ 精确 CFT 谱、全部六个精确临界指数与四条标度律（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`ising_2d_exact_cft_data`**：机证 $c = 1/2$ 与精确标量维数 $(0, 1/8, 1)$。
2. **`ising_2d_exponents_and_scaling_laws`**：由 $(\Delta_\sigma = 1/8, \Delta_\epsilon = 1)$ 在 $d=2$ 机证导出全部六个 Onsager 精确临界指数 $(\eta=1/4, \nu=1, \alpha=0, \beta=1/8, \gamma=7/4, \delta=15)$ 及四条标度律。
