# 2401.17362 — Liangdong Hu, W. Zhu, & Yin-Chen He, "Entropic F-function of 3D Ising conformal field theory via the fuzzy sphere regularization"

- 原文：`..\..\tierB_rigorous_results\pdf\2401.17362v1.pdf`
- 分类：乙（rule — 模糊球正则化数值计算 3D Ising CFT 熵 $F$-函数并与 $F$-定理严格比对；注：本质偏数值/丙类参照）
- 状态：**已形式化并机证 $F$-定理区间一致性与重整化群流传递性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`fuzzy_sphere_F_theorem_consistent`**：机证模糊球 $1\sigma$ 区间 $[0.0607, 0.0617]$ 内任意值均严格满足 $0 < F_{\mathrm{Ising}} < F_{\mathrm{free}} \approx 0.0638$（与 $F$-定理一致）。
2. **`fuzzy_sphere_overlaps_eps_expansion`**：机证该区间与 $4-\varepsilon$ 展开区间 $[0.0610, 0.0623]$ 非空相交。
3. **`f_theorem_rg_transitivity`**：形式化多步 RG 流的 $F$-函数严格单调传递性。
