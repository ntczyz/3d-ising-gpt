# 1610.00784 — A. Scaramucci, H. Shinaoka, M. V. Mostovoy, R. Lin, C. Mudry, & M. Müller, "Spiral order from orientationally correlated random bonds in classical XY models"

- 原文：`..\..\tierB_rigorous_results\pdf\1610.00784v4.pdf`（发表于 *Phys. Rev. Research* 2, 013273, 2020）
- 分类：乙（rule — 三维经典 XY 铁磁体引入阻挫杂质键诱导涌现 Ising 手性自由度与螺旋序的严格证明）
- 状态：**已形式化并机证单杂质手性分岔阈值与二维 Ising 简并基态定理（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`canting_energy_chiral_symm`**：机证杂质倾角有效势的 $\mathbb{Z}_2$ 手性对称性 $E(-t) = E(t)$。
2. **`subcritical_collinear_ground_state`**：机证低于阈值（$B \le A$）时共线铁磁态 $t = 0$ 为唯一全局基态。
3. **`supercritical_twofold_ising_degeneracy`**：机证高于阈值（$B > A$）时精确涌现两重简并 Ising 手性基态 $\pm t^* = \pm\sqrt{(B-A)/(2C)} \neq 0$。
