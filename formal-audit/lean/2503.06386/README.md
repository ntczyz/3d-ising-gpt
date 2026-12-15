# 2503.06386 — Yusuke Terasawa & Yukiyasu Ozeki, "Dynamical scaling study for the estimation of dynamical exponent z of three-dimensional XY spin glass model"

- 原文：`..\..\tierC_numerical_methods\pdf\2503.06386v6.pdf`
- 分类：丙（非平衡弛豫动力学标度法估计 3D 铁磁 Ising、$\pm J$ Ising 与 XY 自旋玻璃动力学指数 $z$）
- 状态：**已形式化并机证临界慢化倍增标度比与自旋-手性解耦相区存在性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`critical_slowing_down_doubling`**：机证临界慢化标度 $\tau(2L)/\tau(L) = 2^k$。
2. **`spin_chirality_decoupling_window`**：机证 $T_{\mathrm{SG}} < T_{\mathrm{CG}}$ 时存在严格非空纯手性玻璃中间相区间。
