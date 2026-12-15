# 2110.11233 — Degang Zhang, "Exact Solution for Three-Dimensional Ising Model"

- 原文：`..\..\tierA_claimed_solutions\pdf\2110.11233v1.pdf`（发表于 *Symmetry* 2021, 13, 1837）
- 分类：甲（声称精确解）
- 状态：**已证伪（Lean 4 机证，零 `sorry`）**

## 论文核心声称
1. 声称通过对二维传输矩阵平面施加周期 + 螺旋边界条件，用 Onsager 代数严格求解了 3D 简立方 Ising 模型。
2. 式 (32) 给出临界温度方程：$\sinh(2H)\sinh(2H_1 + 2H_2) = 1$；各向同性时 $H_c \approx 0.30468893$。
3. 给出类似 2D Ising 的比热对数发散（$\alpha = 0$）等结论。

## Lean 4 形式化与证伪结果（`Audit.lean`）
1. **`sinh_product_iff_poly`**：将式 (32) 精确转化为代数方程 $(u^2-1)(u^4-1) = 4u^3$（其中 $u = e^{2H_c}$）。
2. **`eq32_falsified_by_qiu_upper_bound`**：证明对所有 $1 < u \le r_+ = \frac{18874999999514449}{11930000000000000}$（Qiu `2611.31872` Theorem 1.1 的严格上界），恒有 $(u^2-1)(u^4-1) < 4u^3$；且 **`eq32_root_gt_1839`** 证明其根满足 $u > 1.839$，与严格临界区间矛盾。
3. **`lattice_rotation_contradiction`**：机证 Perk (`2202.03136`) 提出的晶格旋转自相矛盾：对各向异性耦合 $(1/2, 1, 3/2)$ 的三种轴向排列，对任意 $\beta > 0$（$w = e^\beta > 1$），三个 $\sinh$ 乘积严格单调排序，导致同一晶体得出三个不同临界温度。
4. 算子代数致命错误的形式化反例见配对评论 `lean/2202.03136/Audit.lean`。
