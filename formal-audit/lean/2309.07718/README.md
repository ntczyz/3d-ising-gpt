# 2309.07718 — Wojciech Niedziółka & Jacek Wojtkiewicz, "On the non-integrability of three dimensional Ising model"

- 原文：`..\..\tierB_rigorous_results\pdf\2309.07718v1.pdf`
- 分类：乙（严格不可能定理：3D Ising 配分函数不能表示为任意平移不变双线性 Grassmann 作用量积分）
- 状态：**已完整形式化并机证主定理（零 `sorry`！）**

## Lean 4 完整机证结果（`Audit.lean`）
对任意满足 Grassmann 群交换律的单格点积分函数 $F_3(X, Y)$，完整机证论文第 3 节的两套严格证明：
1. **`cube_2x2x2_case1` 与 `cube_2x2x2_case2`**：完整机证 $2\times 2\times 2$ 最小三维晶格上的实系数不可能定理（无论单位正方形权重为正或为负，总存在边数完全相同的多边形构型给出相反符号 $\alpha_1 \neq \alpha_2$）。
2. **`ten_site_polygons_opposite_weights` 与 `no_bilinear_grassmann_3d_ising_complex`**：完整机证论文第 9 页的 10 格点非平面多边形证明，对**任意特征 $\neq 2$ 的域（含复数域 $\mathbb{C}$）**恒有 $\alpha_1 = -\alpha_2$，故只要多边形权重非零则必有 $\alpha_1 \neq \alpha_2$。
