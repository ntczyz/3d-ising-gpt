# 2506.02067 — Zhidong Zhang, "Computational complexity of spin-glass three-dimensional (3D) Ising model"

- 原文：`..\..\tierB_rigorous_results\pdf\2506.02067v1.pdf`（发表于 *J. Mater. Sci. Technol.* 44, 116, 2020）
- 分类：乙（rule 初筛命中 — 声称无条件证明 3D 自旋玻璃 Ising 模型的算法复杂度下界为 $O(2^{mn})$；复核发现论证存在复杂度下界逻辑缺口）
- 状态：**已形式化并定位复杂度论证缺口（零 `sorry`）**

## Lean 4 形式化与审计结果（`Audit.lean`）
1. **`amc_plane_state_count` 与 `cubic_transfer_width_lt_bruteforce`**：机证二维 $m\times n$ 平面转移阵维度为 $2^{mn}$，且在 $L\times L\times L$ 立方体（$L\ge 2$）上严格满足 $2^{L^2} < 2^{L^3}$。
2. **`state_space_size_does_not_imply_algo_lower_bound` 与 `poly_cube_lt_two_pow`**：机证对一切 $k \ge 10$ 有 $k^3 < 2^k$；单靠某一转移阵表示的状态空间尺寸 $2^{mn}$ 不能推出对所有算法的无条件超多项式下界（否则将直接解决开放难题 $\mathsf{P}\neq\mathsf{NP}$）。
