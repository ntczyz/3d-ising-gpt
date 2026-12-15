# 0705.1045 — Zhi-dong Zhang, "Conjectures on exact solution of three-dimensional (3D) simple orthorhombic Ising lattices"

- 原文：`..\..\tierA_claimed_solutions\pdf\0705.1045v1.pdf`（发表于 *Phil. Mag.* 87, 5309, 2007）
- 分类：甲（声称精确解，历史最著名的 3D Ising 猜想解系列起点）
- 状态：**已证伪（Lean 4 机证，零 `sorry`）**

## 论文核心声称
1. 简立方 3D Ising 临界点满足 $\sinh(2K_c)\sinh(6K_c) = 1$，精确解为黄金分割 $x_c = e^{-2K_c} = \frac{\sqrt{5}-1}{2}$（即 $e^{2K_c} = \varphi = \frac{1+\sqrt{5}}{2}$）。
2. 声称精确临界指数：$\alpha = 0, \beta = 3/8, \gamma = 5/4, \delta = 13/3, \eta = 1/8, \nu = 2/3$。

## Lean 4 形式化与证伪结果（`Audit.lean`）
1. **`phi_solves_zhidong_critical_eq`**：精确机证 $u = \varphi = \frac{1+\sqrt{5}}{2}$ 确实是 $\sinh(2K)\sinh(6K)=1$ 的精确根。
2. **`zhidong_exponents_satisfy_scaling_laws`**：精确验证声称的六个临界指数满足全部四条经典标度律（Rushbrooke、Widom、Fisher、$d=3$ Josephson）。
3. **严格证伪一（`falsify_golden_ratio_by_qiu` / `falsify_xc_by_qiu`）**：机证 $\varphi > r_+ = \frac{18874999999514449}{11930000000000000}$，直接与 Zhongpu Qiu (`2611.31872` Theorem 1.1) 严格上界 $e^{2K_c} < r_+$ 矛盾。
4. **严格证伪二（`falsify_eta_by_reehorst`）**：机证 $\eta = 1/8 = 0.125 > 0.080$，直接与 Marten Reehorst (`2610.20701` Theorem 2) 认证的 3D Ising CFT 严格区间 $\eta \in (0.011, 0.080)$ 矛盾。
