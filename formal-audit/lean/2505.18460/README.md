# 2505.18460 — Zhidong Zhang, "Mapping between Spin-Glass Three-Dimensional (3D) Ising Model and Boolean Satisfiability Problem"

- 原文：`..\..\tierB_rigorous_results\pdf\2505.18460v1.pdf`（发表于 *Mathematics* 11, 237, 2023）
- 分类：乙（rule 初筛命中 — 3D 自旋玻璃 Ising 模型与 K-SAT 布尔可满足性映射）
- 状态：**已形式化并机证 3-SAT / 4-SAT 子句与 Ising 多自旋惩罚能量精确等价定理（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`clause3_iff_zero_energy`**：机证 3-SAT 子句 $(b_1 \vee b_2 \vee b_3)$ 满足当且仅当 Ising 惩罚能量 $\frac{1}{8}(1-s_1)(1-s_2)(1-s_3) = 0$（否则恰为 $1$）。
2. **`clause4_iff_zero_energy`**：机证 4-SAT 子句与四自旋面元惩罚能量 $\frac{1}{16}\prod_{i=1}^4 (1-s_i)$ 的精确等价性。
3. **审计备注**：3-SAT 与 3D 自旋玻璃的 NP-难归约为经典结果（Barahona 1982），但文中附加的无条件算法下界声称仍缺少 $\mathsf{P}\neq\mathsf{NP}$ / ETH 前提。
