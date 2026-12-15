# math-ph/9804008 — Nilanjana Datta, Alain Messager, & Bruno Nachtergaele, "Rigidity of interfaces in the Falicov-Kimball model"

- 原文：`..\..\tierB_rigorous_results\pdf\math-ph_9804008v2.pdf`
- 分类：乙（curated — 三维 Falicov–Kimball 模型 (100) 与 (111) 界面的低温刚性证明，与纯 3D Ising (111) 界面粗糙化对比）
- 状态：**已完整机证 (100) 刚性翻转能垒与纯 3D Ising (111) 零能基态简并定理（零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
1. **`interface_100_energy_cost`**：机证纯 3D Ising (100) Dobrushin 界面上任意格点局域场恒为 $+4$，单自旋翻转代价 $\Delta E = +8 > 0$。
2. **`interface_111_zero_energy_flip`**：机证纯 3D Ising (111) 平面 $x+y+z=0$ 上任意格点有 3 个 $+1$ 近邻与 3 个 $-1$ 近邻，局域场恒为 $0$，单自旋翻转代价 $\Delta E = 0$（宏观零能简并）。
3. **`falicov_kimball_lifts_111_degeneracy`**：机证任意严格正次级有效费米子场 $\varepsilon > 0$ 即可破除 3 对 3 简并并恢复正翻转能垒 $2\varepsilon > 0$。
