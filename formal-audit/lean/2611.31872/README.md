# 2611.31872 — Zhongpu Qiu, "Upper and lower bounds for the critical point of the three-dimensional Ising model"

- 原文：`..\..\tierB_rigorous_results\pdf\2611.31872v1.pdf`
- 分类：乙（严格结果 — 目前最锋利的 3D Ising 临界点 $K_c$ 严格上下界）
- 状态：**已形式化（Theorem 1.1 陈述 + 精确有理界推论机证，零 `sorry`）**

## Lean 4 形式化与机证定理（`Audit.lean`）
1. **`QiuTheorem1_1`**：完整陈述 Theorem 1.1 的精确有理端点 $r_- < e^{2K_c} < r_+$。
2. **`eq1_5_decimal_bounds`**：精确核验论文式 (1.5) 的 15 位小数界。
3. **`improves_classical_bounds_and_contains_mc`**：机证该区间严格优于 Fisher (1967) 与 Fröhlich–Simon–Spencer (1976)（区间收窄倍数 $> 3.46$）且包含高精度 Monte Carlo 估值 $1.557854$。
4. **`rigorous_tanh_Kc_bounds`**：机证推导出 $\tanh(K_c) \in (0.213103, 0.225451)$ 的严格有理区间。
5. **`excludes_tierA_claimed_critical_points`**：直接排除 Zhidong Zhang (`0705.1045`) 的黄金分割 $\varphi$ 与 Degang Zhang (`2110.11233`) 的 $u > 1.839$。
