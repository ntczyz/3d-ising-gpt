# 2407.12603 — Sankarshan Sahu, Bertrand Delamotte, & Adam Rançon, "Generalization of the Central Limit Theorem to Critical Systems: Revisiting Perturbation Theory"

- 原文：`..\..\tierB_rigorous_results\pdf\2407.12603v2.pdf`（发表于 *Phys. Rev. E* 111, 034128, 2025）
- 分类：乙（curated — 临界系统磁化分布普适率函数族与非高斯中心极限定理推广）
- 状态：**已形式化并机证非高斯中心极限定理判据与四次率函数单峰/双峰相变结构（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`gaussian_clt_iff_binder_zero`**：机证对称分布满足高斯 CLT 四阶矩关系 $m_4 = 3m_2^2$ 当且仅当 Binder 累积量 $U_4 = 0$。
2. **`rateFunc_even` / `rateFunc_unimodal_min` / `rateFunc_bimodal_min`**：机证 $\mathbb{Z}_2$ 对称四次率函数 $I(s) = a s^2 + b s^4$ 的偶性、无序单峰唯一极小值（$a \ge 0$）以及双峰精确配方极小值 $-a^2/(4b)$（在 $s^2 = -a/(2b)$ 处取得）。
