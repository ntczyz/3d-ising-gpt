# 2601.02681 — S. Akiyama, R. G. Jha, J. Maeda, Y. Tanizaki, & J. Unmuth-Yockey, "Tensor renormalization group approach to critical phenomena via symmetry-twisted partition functions"

- 原文：`..\..\tierC_numerical_methods\pdf\2601.02681v2.pdf`
- 分类：丙（利用对称扭转配分函数的张量重整化群 TRG 临界相变探测）
- 状态：**已完整机证 TRG 相似规范不变性、扭转迹不变性与对称破缺序参量比值范围（零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
1. **`mat_conj_pow` 与 `trg_partition_gauge_invariant`**：机证任意可逆规范变换 $G$ 下转移矩阵配分函数 $\mathrm{Tr}((GTG^{-1})^L) = \mathrm{Tr}(T^L)$ 精确不变。
2. **`trg_twisted_partition_gauge_invariant`**：机证对称扭转配分函数 $\mathrm{Tr}(U' (GTG^{-1})^L) = \mathrm{Tr}(U T^L)$ 规范不变。
3. **`twisted_ratio_order_parameter`**：机证领头奇偶特征值 $\lambda_+ \ge \lambda_- > 0$ 下扭转比 $(\lambda_+^L - \lambda_-^L)/(\lambda_+^L + \lambda_-^L) \in [0, 1)$（对称破缺简并点归零）。
