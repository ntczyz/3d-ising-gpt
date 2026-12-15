# 2303.10242 — Paolo Grazieschi, Konstantin Matetski, & Hendrik Weber, "The dynamical Ising-Kac model in 3D converges to Φ⁴₃"

- 原文：`..\..\tierB_rigorous_results\pdf\2303.10242v2.pdf`
- 分类：乙（curated — 三维 $(2N+1)^3$ 周期晶格 Ising–Kac Glauber 动力学向重整化 $\Phi^4_3$ 随机偏微分方程收敛）
- 状态：**已形式化并机证 Glauber 细致平衡、临界漂移三次非线性结构与晶格体积奇正性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`glauber_detailed_balance`**：机证任意正 Gibbs 权重下热浴 Glauber 翻转率的归一化与精确细致平衡条件 $w(\sigma)c(\sigma\to\sigma^x) = w(\sigma^x)c(\sigma^x\to\sigma)$。
2. **`kac_drift_at_mean_field` 与 `kac_drift_odd`**：机证平均场临界点 $\beta = 1$ 处 Ising–Kac 漂移的奇性与纯三次非线性 $-\frac{1}{3}h^3$。
3. **`lattice_size_odd_pos`**：机证三维周期晶格点数 $(2N+1)^3$ 恒为正奇数。
