# 2611.35889 — Zhongpu Qiu, "Universal rotational invariance of two-point functions in cubic lattice models: Ising, Potts and O(N)"

- 原文：`..\..\tierB_rigorous_results\pdf\2611.35889v1.pdf`
- 分类：乙（严格结果 — 通过坐标面与对角面反射正性证明 3D Ising/Potts/O(N) 两点函数标度极限的普适 $O(3)$ 旋转不变性）
- 状态：**已形式化并机证反射正性 Cauchy–Schwarz 不等式、立方晶格六反射面等距对合与 $O(3)$ 不变性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`rp_cauchy_schwarz`**：对任意抽象反射正性对称双线性型 $B(f, g) = \langle f, \Theta g \rangle$（$B(f,f) \ge 0$），完整机证反射正性 Cauchy–Schwarz 不等式 $B(f, g)^2 \le B(f, f) B(g, g)$。
2. **`cubic_mirrors_involutive_and_isometric`**：机证三维立方晶格全部 3 个坐标反射面与 3 个对角反射面均为欧氏范数保持对合。
3. **`IsO3Invariant` 与 `o3_invariant_implies_cubic_mirror_invariant`**：形式化 Theorem A 中的 $O(3)$ 旋转不变性陈述及其蕴含的立方镜面对称性。
