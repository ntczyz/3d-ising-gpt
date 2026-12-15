# 2606.19030 — Jinhong Zhu, Yihao Xu, Abbas Ali Saberi, & Youjin Deng, "Large-deviation tails of critical order-parameter distributions"

- 原文：`..\..\tierC_numerical_methods\pdf\2606.19030v1.pdf`
- 分类：丙（2D/3D 与完全图临界渗流及 FK-Ising 序参量分布的大偏差拉伸指数尾部）
- 状态：**已形式化并机证大偏差尾指数恒等式 $\delta+1 = \frac{2d}{d-2+\eta}$ 与 3D 严格界（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`large_deviation_tail_exponent` 与 `tail_exponent_2d_and_complete_graph`**：机证 $\delta+1 = \frac{d\nu}{\beta} = \frac{2d}{d-2+\eta}$，得出 2D Ising 尾指数 $16$、完全图/平均场尾指数 $4$。
2. **`tail_exponent_3d_rigorous_bounds`**：由 Reehorst (`2610.20701`) 认证界机证 3D Ising 尾指数严格满足 $5.555 < \delta+1 < 5.935$。
