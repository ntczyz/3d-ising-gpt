# 2611.15845 — M. D. Burke, M. U. Farooqi, K. T. K. Chung, & M. J. P. Gingras, "Potts Order Preempts Emergence of 2-Form U(1) Spin Liquidity in Three-Dimensional Spin Vorticity Models"

- 原文：`..\..\tierB_rigorous_results\pdf\2611.15845v2.pdf`
- 分类：乙（rule — 三维自旋涡度模型零旋度基态约束与 3 态 Potts / 3D Ising 锁定相变）
- 状态：**已形式化并机证零旋度面元基态计数与 3 态 Potts 配对分解（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`zero_curl_plaquette_count`**：机证 4 边面元 16 个构型中恰好 6 个满足零旋度约束。
2. **`zero_curl_symmetries`**：机证零旋度基态流形在全局自旋翻转与循环旋转下的严格不变性。
3. **`pottsColor_flip_invariant_and_balanced`**：机证 6 个零旋度基态精确分解为 3 个自旋翻转不变的 3 态 Potts 轨道（每轨道恰含 2 构型）。
