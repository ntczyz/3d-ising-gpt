# 2606.17842 — C. Tang et al., "The bixbyite framework as a platform for frustrated noncollinear magnetism: resolving the magnetic ground state of β-Fe₂O₃"

- 原文：`..\..\tierB_rigorous_results\pdf\2606.17842v2.pdf`
- 分类：乙（rule 初筛命中 — 实验/材料中子衍射确定 $\beta$-$\mathrm{Fe}_2\mathrm{O}_3$ 非共线 IV 型反铁磁基态；复核属材料实验类，仍形式化其磁群对称核心）
- 状态：**已形式化并机证 IV 型反平移磁群对称与零净磁矩抵消定理（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`antiTrans_twice`**：机证反平移 $(1'|\frac{1}{2},\frac{1}{2},\frac{1}{2})$ 作用两次退化为纯体心平移 $(1,1,1)$ 并恢复原磁矩。
2. **`antitrans_zero_net_moment`**：机证每对反平移子格磁矩之和恒为零（无净磁矩非极性反铁磁）。
3. **`bixbyite_strong_frustration`**：验证强阻挫指标 $f = 7.56 > 5$。
