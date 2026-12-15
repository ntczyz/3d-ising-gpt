# hep-th/0104214 — Zohar Nussinov, "An Exact Solution to a Three Dimensional Ising Model and Dimensional Reductions"

- 原文：`..\..\tierA_claimed_solutions\pdf\hep-th_0104214v3.pdf`
- 分类：甲（复非厄米/长程各向异性 3D Ising 的维数约化精确解 + 最近邻 3D Ising 的形式递推展开）
- 状态：**已形式化（高温展开核心恒等式与维数因子分解机证，零 `sorry`）**

## Lean 4 形式化结果（`Audit.lean`）
1. **`high_T_bond_affine`**：机证 Ising 自旋键权重的精确仿射表示（对应 $e^{Ks} = \cosh K(1 + \tanh K \cdot s)$）。
2. **`spin_power_sum`**：机证自旋幂次求和的奇偶消去律（$k$ 为偶得 2、为奇得 0），由此高温展开仅保留偶度闭圈子图。
3. **`decoupled_partition_factorization`**：机证退耦/无相位干涉情形下的配分函数降维因子分解恒等式。
4. **适用边界**：论文的可解闭式针对复非厄米与代数长程各向异性模型；对标准实耦合最近邻 3D Ising 模型仅给出形式代数递推级数，未给出闭式自由能或精确临界指数。
