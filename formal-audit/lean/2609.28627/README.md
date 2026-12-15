# 2609.28627 — Yongwei Guo, Zhijin Li, & Tinghong Shen, "Thermal Polyakov bootstrap"

- 原文：`..\..\tierC_numerical_methods\pdf\2609.28627v1.pdf`
- 分类：丙（$S^1_\beta \times \mathbb{R}^{d-1}$ 热 CFT 两点函数热 Polyakov bootstrap 与 KMS 协变性）
- 状态：**已形式化并机证玻色/费米 KMS 对称性定理与经典双扭转谱单调性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`bosonic_kms_midpoint_symmetry`**：机证玻色 KMS 周期性与偶性必然推出关于中点 $\tau = \beta/2$ 的精确反射对称 $g(\beta/2+\delta)=g(\beta/2-\delta)$。
2. **`fermionic_kms_two_beta_periodic`**：机证费米反周期 KMS 条件推出精确 $2\beta$ 周期性。
3. **`doubleTwist_strict_growth`**：机证经典双扭转算符维数 $\Delta_{n,\ell} = 2\Delta_\phi + 2n + \ell$ 的严格递增性。
