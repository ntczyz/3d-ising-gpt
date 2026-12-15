# cond-mat/9910145 — H. W. J. Blöte, J. R. Heringa, & M. M. Tsypin, "Three-dimensional Ising model in the fixed-magnetization ensemble: a Monte Carlo study"

- 原文：`..\..\tierB_rigorous_results\pdf\cond-mat_9910145v1.pdf`
- 分类：乙（rule — 固定磁化系综中 3D 临界 Ising 模型的微观有效磁场与正则磁化分布关系）
- 状态：**已形式化并机证固定磁化扇区比值与正则有效场驻点恒等式（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`canonical_magnetization_sector_ratio`**：机证相邻磁化扇区正则概率比 $P_h(M+2)/P_h(M) = (Z_0(M+2)/Z_0(M)) e^{2\beta h}$。
2. **`single_spin_flip_magnetization_step`**：机证单自旋翻转磁化步长 $\Delta M = \pm 2$。
3. **`effective_field_stationarity`**：机证有效场 $e^{2\beta h_{\text{eff}}} = Z_0(M)/Z_0(M+2)$ 对应正则磁化分布的驻点条件。
