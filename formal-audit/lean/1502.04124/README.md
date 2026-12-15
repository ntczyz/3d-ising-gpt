# 1502.04124 — N. Bobev, S. El-Showk, D. Mazac, & M. F. Paulos, "Bootstrapping the Three-Dimensional Supersymmetric Ising Model"

- 原文：`..\..\tierC_numerical_methods\pdf\1502.04124v2.pdf`
- 分类：丙（三维 $\mathcal{N}=2$ 超共形 Ising / Wess–Zumino $W = \Phi^3$ 模型的共形 bootstrap）
- 状态：**已形式化并机证手征主算符精确维数 $\Delta_\Phi = 2/3$、反常维数 $\eta = 1/3$ 与 $W=\Phi^n$ 幺正分类（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`n2_susy_ising_exact_dimensions`**：由 BPS 关系 $\Delta_\Phi = R_\Phi$ 与超势边际条件 $3 R_\Phi = 2$ 机证 $\Delta_\Phi = 2/3, \eta = 1/3$。
2. **`n2_superpotential_unitarity_bound` 与 `n2_cubic_vs_quartic`**：机证 $W = \Phi^n$ 满足 $2/n > 1/2 \iff n < 4$，故 $W=\Phi^3$ 是唯一严格高于自由场幺正界的单手征场模型。
