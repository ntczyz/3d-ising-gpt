# 2611.16943 — Benoît Laslier & Eyal Lubetzky, "GFF for 3D Ising interfaces in three moves of Tetris"

- 原文：`..\..\tierB_rigorous_results\pdf\2611.16943v1.pdf`
- 分类：乙（严格结果 — 通过三步 Tetris 映射将三维低温斜坡 Ising 界面归约至单调曲面/二聚体并证明 GFF 标度极限）
- 状态：**已形式化并机证 Tetris 重力下落映射的 SOS 性、体积守恒与幂等性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`tetrisDrop_is_sos`**：机证单轴 Tetris 重力下落映射消除一切悬垂（输出满足 SOS 列条件）。
2. **`tetrisDrop_preserves_volume`**：机证下落前后每列方块体积精确守恒。
3. **`tetrisDrop_idempotent`**：机证 Tetris 映射的幂等性 `tetrisDrop (tetrisDrop col) = tetrisDrop col`。
4. **`monotone_implies_hmsos` 与 `positive_slope_strictly_monotone`**：形式化单调曲面 $\subset$ 半单调 SOS 层级与正斜率参考界面性质。
