# 2101.05139 — Piet Lammers & Sébastien Ott, "Delocalisation and absolute-value-FKG in the solid-on-solid model"

- 原文：`..\..\tierB_rigorous_results\pdf\2101.05139v2.pdf`（发表于 *Probab. Theory Relat. Fields* 2023）
- 分类：乙（curated — 对应三维 Ising 界面的平面 SOS 模型任意斜率去局域化与绝对值 FKG 不等式）
- 状态：**已完整机证 SOS、离散高斯与绝对值高度边能量的次模性 / FKG 格条件（零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
1. **`sos_edge_submodular`**：对任意 $a, a', b, b' \in \mathbb{R}$ 完整机证 SOS 边能量次模性 $|\max(a,a') - \max(b,b')| + |\min(a,a') - \min(b,b')| \le |a - b| + |a' - b'|$。
2. **`discrete_gaussian_edge_submodular`**：对任意 $a, a', b, b' \in \mathbb{R}$ 完整机证离散高斯边能量次模性 $(\max(a,a') - \max(b,b'))^2 + (\min(a,a') - \min(b,b'))^2 \le (a - b)^2 + (a' - b')^2$。
3. **`abs_value_sos_and_dg_submodular`**：机证绝对值高度 $|h|$ 的 SOS 与离散高斯边级 FKG 格条件。
