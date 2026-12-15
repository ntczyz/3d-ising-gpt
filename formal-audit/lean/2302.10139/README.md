# 2302.10139 — Degang Zhang, "Reply to comment on 'Exact Solution for Three-Dimensional Ising Model'"

- 原文：`..\..\tierA_claimed_solutions\pdf\2302.10139v3.pdf`（发表于 *Symmetry* 2023, 15, 375）
- 分类：甲-meta（对 Perk `2202.03136` 的答辩）
- 状态：**已证伪（Lean 4 机证，零 `sorry`）**

## 形式化与证伪结果（`Audit.lean`）
论文在答辩中定义带有中间 $\sigma^x$ 链的修饰算符 $\sigma'^z_{p+am} = \sigma^x_{p+(a-1)m+1}\cdots\sigma^x_{p+am-1}\sigma^z_{p+am}$，并声称可替代原 Ising 键算符。
我们在 $m=2$（三格点 $\mathbb{R}^8$）上直接机证：
- **`reply_observable_discrepancy`**：在全上铁磁基态 $|\uparrow\uparrow\uparrow\rangle$ 上，真实 Ising 键期望值为 $+1$，而修饰键期望值为 $0$；
- **`dressed_bond_flips_middle_spin`**：修饰键存在非零非对角矩阵元（翻转中间自旋），与对角的 Ising 键算符物理不等价。
