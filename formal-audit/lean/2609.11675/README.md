# 2609.11675 — Virgil V. Baran, "Certified reduced-basis emulation of conformal field theories on the fuzzy sphere"

- 原文：`..\..\tierB_rigorous_results\pdf\2609.11675v1.pdf`
- 分类：乙（rule — 模糊球 3D Ising / O(2) CFT 的认证约化基仿真器与误差界）
- 状态：**已形式化并机证 Rayleigh–Ritz 变分上界与 Krylov–Bogoliubov 残差特征值认证定理（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`rayleigh_ritz_upper_bound`**：机证任意约化基试探态对基态能量 $E_0$ 的严格变分上界。
2. **`residual_certifies_eigenvalue_proximity`**：完整机证残差认证定理——对任意归一化态 $\sum c_i^2 = 1$ 与 Ritz 值 $\mu$，必存在精确特征值 $E_k$ 满足 $(E_k - \mu)^2 \le \sum_i (E_i - \mu)^2 c_i^2$。
3. **`affine_expectation_linearity`**：验证仿射参数分解 $H(\lambda) = H_0 + \lambda H_1$ 的期望值线性性。
