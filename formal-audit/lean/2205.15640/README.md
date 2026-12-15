# 2205.15640 — Pavel Khrapov & Veronika Nikishina, "Exact solution Ising-like 2×2×∞ models with multispin interactions"

- 原文：`..\..\tierA_claimed_solutions\pdf\2205.15640v1.pdf`
- 分类：甲（规则命中的边界条目：准一维 $2\times 2\times \infty$ 条带模型的严格转移矩阵解）
- 状态：**已形式化（核心对称性约化定理机证，零 `sorry`）**

## Lean 4 形式化结果（`Audit.lean`）
1. **`transfer_matrix_dim`**：机证 $2\times 2$ 截面的构型数为 $|\{\pm 1\}^4| = 16$（对应 $16\times 16$ 转移矩阵）。
2. **`orbitClass_invariant` 与 `orbit_sizes`**：显式构造截面在 $C_4$（绕中心轴旋转 $\pi/2$）与 $\mathbb{Z}_2$（全局自旋翻转）作用下的 4 个不变轨道，机证其轨道不变性与轨道大小分解 $2 + 8 + 4 + 2 = 16$——精确解释论文为何可将 $16\times 16$ 转移矩阵最大特征值约化为 4 次方程（Ferrari 求根公式）。
3. **适用边界**：固定 $2\times 2$ 截面的有限维转移矩阵属于准一维系统，并非三维无限晶格 $\mathbb{Z}^3$ Ising 模型的精确解。
