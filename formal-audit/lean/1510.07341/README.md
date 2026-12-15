# 1510.07341 — Vitaly V. Kocharovsky & Vladimir V. Kocharovsky, "Microscopic theory of phase transitions in a critical region"

- 原文：`..\..\tierA_claimed_solutions\pdf\1510.07341v2.pdf`（发表于 *Physica Scripta* 90, 108002, 2015）
- 分类：甲（`1510.07327` 的姊妹篇，概述受限玻色子临界区微观理论及 3D Ising 精确解纲要）
- 状态：**已形式化（核心算符代数与涨落恒等式机证，零 `sorry`）**

## Lean 4 形式化结果（`Audit.lean`）
1. **`constrained_boson_projector_algebra`**：在 $2 \times 2$ 矩阵上机证受限玻色子占据投影算符 $P_0, P_1$ 的完备正交性与 $\hat{s} = I - 2P_1$、$\hat{s}^2 = I$。
2. **`constrained_boson_variance_bound` / `magnetization_iff_half_filling`**：机证单格点受限玻色子涨落方差上界 $p(1-p) \le 1/4$ 及其在零磁化点 $p = 1/2$ 取等。
3. **审计结论**：作为形式框架，受限玻色子投影映射本身精确成立，但未在热力学极限下给出可独立核验的 3D Ising 闭式临界指数。
