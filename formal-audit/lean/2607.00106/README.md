# 2607.00106 — José Matos, "Monte Carlo reconstruction of symmetry-twisted partition function ratios: the critical 3D Ising model"

- 原文：`..\..\tierC_numerical_methods\pdf\2607.00106v2.pdf`
- 分类：丙（临界 3D Ising 模型 $\mathbb{R}^2 \times S^1_{L_z}$ 平板 $\mathbb{Z}_2$ 扭转配分函数比与 Casimir 振幅差蒙特卡洛重构）
- 状态：**已形式化并机证插值配分函数比望远镜乘积恒等式与 Casimir 振幅符号核验（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`interpolating_partition_ratio_telescope`**：机证任意 $M$ 步插值系综的配分函数比望远镜乘积 $\prod_{k=0}^{M-1} \frac{Z_{k+1}}{Z_k} = \frac{Z_M}{Z_0}$。
2. **`matos_casimir_signs`**：由 $\Delta_{\mathbb{Z}_2} = 0.328(2)$ 与 $C_{\mathrm{AP}} = 0.175(2)$ 机证反周期斥力 $C_{\mathrm{AP}} > 0$ 与周期引力 $C_P \in [-0.157, -0.149] < 0$。
