# cond-mat/0211035 — Yutaka Okabe, Yusuke Tomita, & Chiaki Yamaguchi, "Novel Monte Carlo algorithms and their applications"

- 原文：`..\..\tierB_rigorous_results\pdf\cond-mat_0211035v1.pdf`
- 分类：乙（rule — 推导键数广义直方图精确关系并应用于 3D Ising 与 3 态 Potts 模型）
- 状态：**已完整机证任意有限对称转移图上的广义直方图精确方程（零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
- **`broad_histogram_equation`**：对任意有限态空间 $S$、可观测量 $E : S \to \mathbb{N}$ 与微观可逆对称转移关系 `adj x y = adj y x`，完整机证精确双计数恒等式：
  $$\sum_{x \in \Omega(k)} N_{\mathrm{up}}(x) = \sum_{y \in \Omega(k + \Delta)} N_{\mathrm{down}}(y)$$
  即 $g(k)\langle N_{\mathrm{up}}\rangle_k = g(k+\Delta)\langle N_{\mathrm{down}}\rangle_{k+\Delta}$。
