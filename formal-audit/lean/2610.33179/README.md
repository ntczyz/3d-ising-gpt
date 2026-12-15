# 2610.33179 — Christopher P. Herzog & Andreas Stergiou, "The Free Scalar as a Thermal Envelope for Three-Dimensional CFTs"

- 原文：`..\..\tierC_numerical_methods\pdf\2610.33179v2.pdf`
- 分类：丙（三维 CFT 热熵密度 $c_S/C_T \le 16\pi\zeta(3)$ 自由标量热包络猜想）
- 状态：**已形式化并机证三维 CFT 无迹物态方程与热包络界在直积张量下的封闭性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`cft_3d_traceless_eos`**：机证三维 CFT 热力学物态方程 $\varepsilon = 2P$（对应应力张量无迹条件 $T^\mu_\mu = -\varepsilon + 2P = 0$）。
2. **`thermal_envelope_preserved_under_tensor_product`**：机证 Herzog–Stergiou 热包络上界 $c_S / C_T \le B$ 在任意有限个 CFT 张量积下自动保持。
