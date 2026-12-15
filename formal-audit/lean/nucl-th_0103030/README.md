# nucl-th/0103030 — C. M. Mader et al., "The three-dimensional Ising model: A paradigm of liquid-vapor coexistence in nuclear multifragmentation"

- 原文：`..\..\tierB_rigorous_results\pdf\nucl-th_0103030v1.pdf`
- 分类：乙（rule 初筛命中 — 3D Ising 团簇 Arrhenius 标度与 Fisher 液滴模型的唯象/数值研究）
- 状态：**已形式化并机证 Fisher 液滴指数恒等式与热标度坍缩（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`geomSigma_2d_3d`**：机证几何表面体积指数在 2D 为 $1/2$、在 3D 为 $2/3$。
2. **`fisher_droplet_exponent_identities`**：机证 Fisher 液滴指数恒等式 $(\tau - 2)/\sigma = \beta$ 与 $(3 - \tau)/\sigma = \beta(\delta - 1) = \gamma$。
3. **`arrhenius_scaling_collapse`**：机证 Arrhenius 约化温度标度坍缩不变性。
