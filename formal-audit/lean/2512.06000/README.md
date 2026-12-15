# 2512.06000 — Zhidong Zhang, "Exact solution of three-dimensional (3D) spinless fermions"

- 原文：`..\..\tierA_claimed_solutions\pdf\2512.06000v2.pdf`
- 分类：甲（通过 Jordan–Wigner 变换将 3D Ising 映射到 3D 无自旋费米子模型并沿用 `0705.1045` 方法）
- 状态：**已证伪（Lean 4 机证，零 `sorry`）**

## Lean 4 形式化与审计结果（`Audit.lean`）
1. **`jw_canonical_anticommutation`**：在 $4 \times 4$ 矩阵上机证两格点 Jordan–Wigner 费米子产生/湮灭算符满足全部正则反对易关系（CAR）。
2. **`square_plaquette_jw_nonlocality`**：机证 2D/3D 晶格上任意四边面元（4-圈）的组合非局域性障碍——对顶点的任意线性编号 $f : \mathrm{Fin}\,4 \hookrightarrow \mathrm{Fin}\,4$，必存在至少一条最近邻边满足 $|f(u) - f(v)| \ge 2$，因此 3D Jordan–Wigner 变换必然引入非平凡弦算符。
3. **`inherited_eta_falsified`**：所继承的临界指数 $\eta = 1/8$ 与 Reehorst (`2610.20701`) 认证界矛盾。
