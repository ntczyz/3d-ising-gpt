# 2208.11136 — Guo-Yi Zhu, Nathanan Tantivasadakarn, Ashvin Vishwanath, Simon Trebst, & Ruben Verresen, "Nishimori's cat: stable long-range entanglement from finite-depth unitaries and weak measurements"

- 原文：`..\..\tierB_rigorous_results\pdf\2208.11136v2.pdf`（发表于 *Phys. Rev. Lett.* 131, 200201, 2023）
- 分类：乙（rule 命中的真正严格 PRL 结果 — 弱测量制备 2D GHZ 与 3D toric code 精确映射到随机键 Ising 模型的 Nishimori 线）
- 状态：**已形式化并机证 Nishimori 线精确代数关系与铁磁/Edwards–Anderson 关联相等唯一性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`nishimori_line_tanh_eq` 与 `nishimori_ferromagnetic_regime`**：机证 Nishimori 线条件 $e^{2K} = \frac{1-p}{p} \iff \tanh K = 1 - 2p \in (0, 1)$。
2. **`nishimori_single_bond_ferro_eq_ea`**：机证 Nishimori 线上铁磁无序平均与 Edwards–Anderson 平方平均恒等：$\overline{\langle\sigma_1\sigma_2\rangle} = \overline{\langle\sigma_1\sigma_2\rangle^2} = (1-2p)^2$。
3. **`off_nishimori_ferro_ne_ea`**：机证偏离 Nishimori 线时二者严格不等。
