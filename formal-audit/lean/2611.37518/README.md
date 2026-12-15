# 2611.37518 — Z. C. Tu, "Cyclotomic Resonances and Generic Non-D-finiteness of the Three-Dimensional Ising Model"

- 原文：`..\..\tierB_rigorous_results\pdf\2611.37518v1.pdf`
- 分类：乙（严格结果 — 全阶分圆共振极点机制与三维 Ising 模型的泛型非 D-有限性）
- 状态：**已形式化并机证分圆极点度数律、射影 Lorentz–Möbius 群同态与非 D-有限性障碍（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`firstPoleDegree_values` / `firstPoleDegree_strictMono_ge2` / `firstPoleDegree_even`**：机证全阶首极点横向次数序列 $d(j) = 4j - 2$（$j \ge 2$）的取值（6, 10, 14, ...）、严格单调性与偶性。
2. **`det_2x2_mul` 与 `mobius_mul`**：机证射影 Lorentz–Möbius $2\times 2$ 矩阵行列式乘法性与分式线性复合律 $M(AB, z) = M(A, M(B, z))$。
3. **`cyclotomic_poles_exclude_fixed_denominator`**：机证对任意非零多项式 $Q$ 必存在 $j \ge 2$ 使 $Q(z_j) \neq 0$，从而无穷分圆共振极点排除固定有限维有理 Fourier 符号与 D-有限线性微分方程。
