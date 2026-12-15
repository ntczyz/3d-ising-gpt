# 2611.06795 — H. D. Rosales, E. M. Bizot, F. A. Gómez Albarracín, & P. Pujol, "Hidden entropic order of emergent charges in a classical Ampère spin liquid"

- 原文：`..\..\tierB_rigorous_results\pdf\2611.06795v1.pdf`
- 分类：乙（rule — 八氯晶格 Ising Ampère 自旋液体中涌现极大电荷的时间反演偶隐藏熵序与 3D Ising 相变）
- 状态：**已形式化并机证 6 配位顶点电荷精确计数与时间反演偶隐藏序对称性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`vertex_charge_enumeration`**：机证 6 箭顶点全部 $2^6 = 64$ 构型的电荷分布：$|Q|=6$ 恰 2 态、$|Q|=4$ 恰 12 态、$|Q|=2$ 恰 30 态、$Q=0$ 恰 20 态。
2. **`hidden_charge_time_reversal_symmetry`**：机证时间反演下电荷 $Q$ 为奇，而极大电荷指示量 $|Q|=6$ 与 $Q^2$ 为严格偶性（无磁 Bragg 峰的隐藏熵序）。
