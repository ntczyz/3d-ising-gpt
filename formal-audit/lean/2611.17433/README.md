# 2611.17433 — Chao Yin & Vedika Khemani, "Fast mixing and thermal phases from strong decay of correlations"

- 原文：`..\..\tierB_rigorous_results\pdf\2611.17433v2.pdf`
- 分类：乙（curated — 强关联衰减蕴含 Glauber 动力学 $\Omega(1)$ 谱隙与快速混合，涵盖 Potts、外场 Ising 与 3D $\mathbb{Z}_2$ LGT）
- 状态：**已形式化并机证乘积态 Glauber 谱隙、方差指数收缩与细致平衡对称性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`glauberP_stochastic_and_idempotent`**：机证乘积态单格点热浴 Glauber 转移阵的随机性与幂等性 $P^2 = P$。
2. **`product_state_glauber_gap_one`**：机证乘积态路径起点处的 Glauber 生成元 $L = I - P$ 具有精确谱隙 $\gamma = 1$。
3. **`spectral_gap_variance_decay`**：机证谱隙 $\gamma$ 推出离散时间方差指数衰减 $V(t) \le (1-\gamma)^t V(0)$。
4. **`detailed_balance_dirichlet_symm`**：机证细致平衡条件下 Dirichlet 型的对称性。
