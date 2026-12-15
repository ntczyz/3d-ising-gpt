# 1707.00520 — Hugo Duminil-Copin, "Lectures on the Ising and Potts models on the hypercubic lattice"

- 原文：`..\..\tierB_rigorous_results\pdf\1707.00520v1.pdf`
- 分类：乙（严格结果讲义：随机流表示、切换引理与 3D Ising 临界点磁化连续性）
- 状态：**已形式化并机证有限图 $\mathbb{Z}_2$ 对称性与随机流切换对合核心定理（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`zeroFieldH_flip_inv`**：任意有限加权图上零外场 Ising 哈密顿量的全局自旋翻转不变性 $H(-\sigma) = H(\sigma)$。
2. **`zero_field_magnetization_vanishes`**：任意有限图上零外场单点磁化期望严格为零 $\sum_\sigma W(\sigma)\sigma_x = 0$。
3. **`two_point_flip_inv`**：两点关联函数 $\sigma_x\sigma_y$ 的 $\mathbb{Z}_2$ 不变性。
4. **`symmDiff_switch_involutive` / `double_current_sum_preserved` / `switching_involution_pair`**：机证随机流切换引理的组合对合核心——在双随机流 $(S_1, S_2)$ 上沿子图 $K$ 作对称差切换 $(S_1, S_2) \mapsto (S_1 \triangle K, S_2 \triangle K)$ 为严格对合且保持总流 $S_1 \triangle S_2$ 不变。
