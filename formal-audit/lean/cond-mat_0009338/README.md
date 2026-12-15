# cond-mat/0009338 — J. J. Arenzon, F. Ricci-Tersenghi, & D. A. Stariolo, "Dynamics of the frustrated Ising lattice gas"

- 原文：`..\..\tierB_rigorous_results\pdf\cond-mat_0009338v1.pdf`
- 分类：乙（rule 初筛命中 — 三维阻挫 Ising 晶格气体 FILG 的老化动力学与 FDT 破缺数值研究）
- 状态：**已形式化并机证 FILG 阻挫键能、Toulouse 面元阻挫不可能定理与 FDT 有效温度升高（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`filg_bond_energy_cases`**：机证 FILG 键能恒非负且仅取 $0$ 或 $2J$。
2. **`frustrated_plaquette_impossible`**：完整机证 Toulouse 阻挫判据——当四边面元耦合符号乘积 $\varepsilon_1\varepsilon_2\varepsilon_3\varepsilon_4 = -1$ 时，不存在同时满足四条键的 Ising 自旋构型。
3. **`fdt_aging_effective_temp_higher`**：机证老化区 $0 < X < 1$ 内有效温度 $T_{\text{eff}} = T/X > T$。
