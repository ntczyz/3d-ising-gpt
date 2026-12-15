# 1305.2956 — Zhi-dong Zhang, "Mathematical structure of three-dimensional (3D) Ising model"

- 原文：`..\..\tierA_claimed_solutions\pdf\1305.2956v1.pdf`（发表于 *Chin. Phys. B* 22, 030513, 2013）
- 分类：甲（对 `0705.1045` 猜想解的数学结构综述与辩护）
- 状态：**已证伪（Lean 4 机证，零 `sorry`）**

## Lean 4 形式化与审计结果（`Audit.lean`）
1. **`quaternion_algebra_relations` / `quaternion_noncommutative`**：在 $4 \times 4$ 实矩阵中构造并机证论文所讨论的四元数代数基 $(1, i, j, k)$ 及其非对易性。
2. **`inherited_solution_falsified`**：形式化证明该文所继承的黄金分割临界点 $e^{2K_c} = \frac{1+\sqrt{5}}{2}$ 与临界指数 $\eta = 1/8$ 仍同时违背 Qiu (`2611.31872`) 严格临界点上界与 Reehorst (`2610.20701`) 认证 bootstrap 界。
