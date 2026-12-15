# 1209.0731 — Jacques H. H. Perk, "Erroneous solution of three-dimensional (3D) simple orthorhombic Ising lattices"

- 原文：`..\..\tierA_claimed_solutions\pdf\1209.0731v4.pdf`
- 分类：甲-meta（对 Zhidong Zhang 2007 及后续系列的系统反证）
- 状态：**已形式化（Lean 4 机证，零 `sorry`）**

## Lean 4 形式化与机证定理（`Audit.lean`）
1. **`plaquettes_2d_and_3d`**：验证每格点基本四边面元数 $C(d,2)$ 在 2D 为 1、在 3D 简立方为 3（对应高温展开首项 $3 t^4$）。
2. **`perk_geometric_majorant`**：机证 Perk 式 (17) 几何级数控制界 $\sum_{j=0}^{N-1} C r^j \le \frac{C}{1-r}$。
3. **`high_T_t4_coeff_unique`**：机证高温展开 $t^4$ 系数唯一性定理：若两个自由能函数在 $(0, \delta)$ 上一致，则其 $t^4$ 系数必然相等；从而高温展开系数不符直接证伪猜想解。
