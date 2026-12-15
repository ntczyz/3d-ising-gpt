# 2309.15480 — Andrea Bulgarelli & Marco Panero, "Entanglement entropy from non-equilibrium lattice simulations"

- 原文：`..\..\tierB_rigorous_results\pdf\2309.15480v1.pdf`
- 分类：乙（rule — 基于非平衡统计力学 Jarzynski 等式计算 2D/3D Ising 纠缠熵的格点算法）
- 状态：**已完整机证有限态单步与两步 Markov 链 Jarzynski 精确等式（零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
1. **`jarzynski_equality_quench`**：对任意有限构型空间与正玻尔兹曼权重，机证瞬时淬火 Jarzynski 等式 $\langle e^{-\beta W}\rangle_0 = Z_1 / Z_0$。
2. **`jarzynski_equality_two_step`**：在中间步满足细致平衡与归一化条件下，完整机证两步非平衡协议路径平均 Jarzynski 等式 $\langle e^{-\beta W_{\text{path}}}\rangle = Z_2 / Z_0$。
