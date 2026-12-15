# hep-ph/0105143 — Zohar Nussinov, "O(n) Spin Systems- Some General Properties: A Generalized Mermin-Wagner-Coleman Theorem, Ground States, Peierls Bounds, and Dynamics"

- 原文：`..\..\tierB_rigorous_results\pdf\hep-ph_0105143v2.pdf`
- 分类：乙（rule — `hep-th/0105147` 的 hep-ph 版本：广义 Mermin–Wagner–Coleman 定理与 Peierls 轮廓界）
- 状态：**已形式化并机证 Peierls 畴壁能量律与三维低温自发磁化 Peierls 级数上界（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`peierls_energy_proportional_to_boundary`**：机证畴壁翻转能量代价 $\Delta E = 2Jb$。
2. **`peierls_contour_series_bound`**：机证 Peierls 轮廓级数上界 $\sum_{k<N} q^{A_0+k} \le \frac{q^{A_0}}{1-q}$。
3. **`peierls_3d_spontaneous_magnetization_threshold`**：机证 3D 最小畴壁面积 $A_0 = 6$、$q = 1/2$ 时 Peierls 翻转概率上界 $1/32 < 1/2$。
