# 2503.05002 — S. Khaireddine et al., "Magnetic Phase Transitions and Mixed Spin in Double Perovskite Sr₂FeMoO₆"

- 原文：`..\..\tierB_rigorous_results\pdf\2503.05002v1.pdf`
- 分类：乙（rule 初筛命中 — 3D 混合自旋 $(1/2, 5/2)$ Ising 模型的平均场 Bogoliubov 近似与 MC 研究；复核属材料物理研究）
- 状态：**已形式化并机证亚铁磁基态磁矩、补偿温度判据与晶体场能级排序（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`sr2femoo6_antiparallel_ground_state`**：机证反铁磁耦合 $J < 0$ 下反平行构型 $(5/2, -1/2)$ 能量严格低于平行构型，且净饱和磁矩恰为 $2\,\mu_B$。
2. **`compensation_point_criterion`**：机证非平凡磁化补偿点充要条件 $m_B = -m_A \neq 0$。
3. **`spin_5_2_crystal_field_levels`**：机证自旋 $5/2$ 晶体场平方能级严格排序 $(1/2)^2 < (3/2)^2 < (5/2)^2$。
