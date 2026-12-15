# 2202.03136 — Jacques H. H. Perk, "Comment on 'Exact Solution for Three-Dimensional Ising Model' by Degang Zhang"

- 原文：`..\..\tierA_claimed_solutions\pdf\2202.03136v6.pdf`（发表于 *Symmetry* 2023, 15, 374）
- 分类：甲-meta（对 `2110.11233` 与 `2302.10139` 的严格反证）
- 状态：**已形式化（Lean 4 机证，零 `sorry`）**

## Lean 4 形式化与机证定理（`Audit.lean`）
1. **`perk_2x2_counterexample`**：机证 $2 \times 2$ 反例：$\sigma_z$ 与 $-\sigma_z$ 对易、平方为单位阵、迹相同（同谱同特征向量），但 $\sigma_z \neq -\sigma_z$。
2. **`perk_eq2_m2_refutation`**：机证 Perk 式 (2)（$m=2$，8×8 三量子比特矩阵）：$A = \sigma_z \otimes I_2 \otimes \sigma_z$ 与 $B = \sigma_z \otimes \sigma_x \otimes \sigma_z$ 对易且均为对合阵（特征值 $\pm 1$），但 $A \neq B$。
3. **`perk_eq6_iff_id` 与 `perk_eq6_sigma_x_ne_zero`**：机证 Perk 式 (6)–(7) 的完整 16×16 Kronecker 积定理：对任意 $2 \times 2$ 实矩阵 $X$，
   $$(\sigma_z \otimes X \otimes \sigma_z \otimes I_2 + I_2 \otimes \sigma_z \otimes X \otimes \sigma_z) - (\sigma_z \otimes I_2 \otimes \sigma_z \otimes I_2 + I_2 \otimes \sigma_z \otimes I_2 \otimes \sigma_z) = 0 \iff X = I_2$$
   从而 $X = \sigma_x$ 时差矩阵严格非零，直接证伪 Degang Zhang 的 $H_y = A_m$。
4. **`perk_eq1_per_site_bound`**：由 Peierls–Bogolyubov 不等式证明单格点自由能差不超过 $2|J_1|/m$，热力学极限下与周期/螺旋边界条件无关。
