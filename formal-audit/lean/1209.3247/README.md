# 1209.3247 — Z. D. Zhang & N. H. March, "Response to arXiv:1209.0731 by Perk"

- 原文：`..\..\tierA_claimed_solutions\pdf\1209.3247v4.pdf`
- 分类：甲-meta（针对 Perk `1209.0731` 的答辩）
- 状态：**已证伪（Lean 4 机证，零 `sorry`）**

## 核心逻辑漏洞与 Lean 4 机证（`Audit.lean`）
论文核心论点称：物理自由能 $f(\beta) = -\psi(\beta)/\beta$ 在 $\beta = 0$ 处奇异，因此 Perk 对约化自由能 $\psi(\beta) = -\beta f(\beta)$ 的解析性证明“失去数学基础”，高温展开不能作为检验精确解的标准。
我们在 Lean 4 中直接证伪该逻辑推论：
1. **`free_energy_pole_is_universal`**：只要无穷高温熵 $\psi(0) = c_0 > 0$（对 1D、2D、3D Ising 模型普遍成立），$f(\beta) = -\psi(\beta)/\beta$ 在 $\beta \to 0^+$ 处必然发散；
2. **`free_energy_eq_implies_reduced_eq`**：尽管存在 $1/\beta$ 极点，物理自由能 $f_1(\beta) = f_2(\beta)$ 在任意 $(0, \delta)$ 上相等必然推出约化自由能 $\psi_1(\beta) = \psi_2(\beta)$ 严格相等；
3. **`pole_does_not_save_wrong_high_T_series`**：若高温展开系数不一致，则 $f_1$ 与 $f_2$ 在 $(0, \delta)$ 上必存在严格差异点，$\beta = 0$ 处的极点无法挽救错误的高温展开系数。
