# 1607.02361 — Ali Al-Bashabsheh & Pascal O. Vontobel, "A Factor-Graph Approach to Algebraic Topology, With Applications to Kramers–Wannier Duality"

- 原文：`..\..\tierB_rigorous_results\pdf\1607.02361v3.pdf`
- 分类：乙（严格结果 — 因子图代数拓扑与 Ising 模型 Kramers–Wannier 对偶）
- 状态：**已完整机证任意有限图上的高温展开定理（零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
对**任意有限图** $G = (\mathrm{Fin}\,n, E : \mathrm{Fin}\,m \to V\times V)$（涵盖任意 2D 方格与 3D 立方晶格）：
1. **`edge_prod_eq_vertex_prod`**：机证边自旋乘积与顶点度数幂次乘积的精确转换。
2. **`z2_spin_character_sum`**：机证 $\mathbb{Z}_2$ 特征标正交和定理——边子集 $S$ 上的自旋乘积之和等于 $2^n$ 当且仅当 $\partial S = 0$（所有顶点度数为偶数，即闭圈/欧拉子图），否则为 $0$。
3. **`ising_high_T_expansion_theorem`**：完整机证 Ising 高温展开主定理：
   $$\sum_{\sigma \in \{\pm 1\}^n} \prod_{e \in E} \big(1 + t \, \sigma_{u_e}\sigma_{v_e}\big) = 2^n \sum_{S \subseteq E,\; \partial S = 0} t^{|S|}$$
4. **`cube_each_edge_in_two_faces`**：验证 3D 单位立方体上 $\mathbb{Z}_2$ 链复形每条边恰好属于 2 个面（$\partial_1 \circ \partial_2 = 0$）。
