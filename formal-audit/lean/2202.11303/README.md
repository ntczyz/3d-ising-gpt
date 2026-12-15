# 2202.11303 — Zhiyuan Wang & Kaden R. A. Hazzard, "Topological correlations in three dimensional classical Ising models: an exact solution with a continuous phase transition"

- 原文：`..\..\tierA_claimed_solutions\pdf\2202.11303v1.pdf`
- 分类：甲（特殊虚耦合点上的精确可解三维经典 Ising 模型，属于合法特例而非标准实耦合 3D Ising 解）
- 状态：**已形式化（核心虚耦合玻尔兹曼因子代数与适用边界机证，零 `sorry`）**

## Lean 4 形式化结果（`Audit.lean`）
1. **`imag_weight_sq`**：机证虚耦合 $K = i\pi/4$ 处的复玻尔兹曼权重 $w(s) = \frac{1 + i s}{\sqrt{2}}$（$s^2 = 1$）满足精确 Clifford/辫子平方恒等式 $w(s)^2 = i s$。
2. **`imag_weight_normSq`**：机证幺正性 $|w(s)|^2 = 1$（使其配分函数可解释为量子动力学跃迁振幅）。
3. **`imag_weight_not_real`**：机证 $\operatorname{Im} w(s) = s / \sqrt{2} \neq 0$，明确该精确解与标准实耦合铁磁 3D Ising 模型的适用域边界。
