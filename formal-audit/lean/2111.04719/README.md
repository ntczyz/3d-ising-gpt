# 2111.04719 — L. Ts. Adzhemyan et al., "The dynamic critical exponent z for 2d and 3d Ising models from five-loop ε expansion"

- 原文：`..\..\tierC_numerical_methods\pdf\2111.04719v2.pdf`
- 分类：丙（Model A 五圈 $\varepsilon$-展开计算 2D/3D Ising 动力学临界指数 $z_{2\mathrm{D}}=2.14(2)$、$z_{3\mathrm{D}}=2.0235(8)$）
- 状态：**已形式化并机证 Model A $z > 2$ 关系、五圈基准严格排序与首阶系数正性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`modelA_z_gt_two`**：机证 $c > 0, \eta > 0 \Rightarrow z = 2 + c\eta > 2$。
2. **`five_loop_z_hierarchy`**：机证五圈估值严格满足 $2 < z_{3\mathrm{D}} < z_{2\mathrm{D}}$。
3. **`halperin_hohenberg_c0_pos`**：机证首阶 Halperin–Hohenberg 系数 $c_0 = 6\ln(4/3) - 1 > 0$。
