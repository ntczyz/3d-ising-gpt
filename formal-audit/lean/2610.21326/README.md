# 2610.21326 — Shenglan Yuan, "Critical Ising Model on the Periodic Cubic Lattice (Z/LZ)³"

- 原文：`..\..\tierB_rigorous_results\pdf\2610.21326v1.pdf`
- 分类：乙（周期立方晶格 $(\mathbb{Z}/L\mathbb{Z})^3$ 临界 Ising 模型、标度律与 Binder 累积量）
- 状态：**已形式化并机证周期晶格模型、Binder 累积量普适上界与 3D 标度律等价性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`torus3D_card` 与 `cubicTorusH_flip_inv`**：形式化定义三维周期立方环面 $(\mathbb{Z}/L\mathbb{Z})^3$ 上的最近邻 Ising 哈密顿量，机证格点数为 $L^3$ 且具有全局 $\mathbb{Z}_2$ 自旋翻转不变性。
2. **`fourth_moment_ge_sq_second_moment` 与 `binder_cumulant_le_two_thirds`**：对任意有限概率分布机证 $\langle M^4 \rangle \ge \langle M^2 \rangle^2$ 与 Binder 累积量普适上界 $U_4 = 1 - \frac{\langle M^4 \rangle}{3\langle M^2 \rangle^2} \le \frac{2}{3}$。
3. **`scaling_relations_3d_universal`**：机证由 $(\nu, \eta)$ 参数化的四条 3D 标度律（Rushbrooke、Widom、Fisher、Josephson）恒等成立。
