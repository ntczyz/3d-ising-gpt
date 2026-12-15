# hep-th/0105147 — Zohar Nussinov, "O(n) Spin Systems- Some General Properties: A Generalized Mermin-Wagner-Coleman Theorem, Ground States, Peierls Bounds, and Dynamics"

- 原文：`..\..\tierB_rigorous_results\pdf\hep-th_0105147v4.pdf`
- 分类：乙（rule — 任意两体相互作用经典 $O(n)$ 自旋系统的一般性质、基态、Peierls 界与广义 Mermin–Wagner–Coleman 定理）
- 状态：**已完整机证经典 $O(n)$ 自旋系统 Luttinger–Tisza 基态下界与全局基态证书定理（零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
1. **`luttinger_tisza_lower_bound`**：对任意 $N$ 格点单位长度经典 $O(n)$ 自旋构型（$\sum_\alpha S_{i\alpha}^2 = 1$）与谱下界为 $\lambda_{\min}$ 的任意相互作用矩阵 $J$，完整机证 $H(J, S) \ge \lambda_{\min} N$。
2. **`luttinger_tisza_ground_state_certificate`**：机证任意饱和 $H(J, S^*) = \lambda_{\min} N$ 的单位自旋构型必为全局基态。
