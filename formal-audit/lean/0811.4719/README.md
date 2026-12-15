# 0811.4719 — X. Illa, J. M. Huguet, & E. Vives, "Work distributions in the T=0 Random Field Ising Model"

- 原文：`..\..\tierB_rigorous_results\pdf\0811.4719v1.pdf`
- 分类：乙（rule 初筛命中 — 零温 3D 随机场 Ising 模型功分布与 Crooks 涨落定理检验的数值研究；复核属数值类）
- 状态：**已形式化并机证 RFIM 联合反演对称与 Crooks 交点唯一性定理（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`rfim_joint_inversion_symmetry`**：机证随机场 Ising 哈密顿量的联合反演对称性 $H(-\sigma, -h, -H_{\text{ext}}) = H(\sigma, h, H_{\text{ext}})$。
2. **`crooks_crossing_iff_deltaF`**：机证 Crooks 涨落关系下正反功分布交点唯一落在 $W = \Delta F$ 处。
