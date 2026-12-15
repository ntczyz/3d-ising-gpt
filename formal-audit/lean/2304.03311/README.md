# 2304.03311 — Andrea Bulgarelli & Marco Panero, "Entanglement entropy from non-equilibrium Monte Carlo simulations"

- 原文：`..\..\tierB_rigorous_results\pdf\2304.03311v2.pdf`（发表于 *JHEP* 06 (2023) 030）
- 分类：乙（rule — 基于 Jarzynski 定理的 2D/3D Ising 复本 Rényi 纠缠熵非平衡蒙特卡洛模拟）
- 状态：**已形式化并机证 Rényi-2 纯度严格双侧界 $1/d \le \mathrm{Tr}(\rho^2) \le 1$（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`purity_le_one`**：机证任意有限维密度矩阵谱分布满足 $\sum p_i^2 \le 1$（对应 Rényi-2 熵 $S_2 \ge 0$）。
2. **`purity_ge_inv_dim`**：机证 $1/d \le \sum p_i^2$（对应最大混合态上界 $S_2 \le \log d$）。
