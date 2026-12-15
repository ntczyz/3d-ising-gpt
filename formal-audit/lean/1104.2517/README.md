# 1104.2517 — G. De las Cuevas, W. Dür, M. Van den Nest, & M. A. Martin-Delgado, "Quantum algorithms for classical lattice models"

- 原文：`..\..\tierB_rigorous_results\pdf\1104.2517v1.pdf`
- 分类：乙（rule 命中的真正严格量子复杂性定理 — 证明 3D $\mathbb{Z}_2$ 格点规范场等复参数配分函数估值为 BQP-完全）
- 状态：**已形式化并机证量子态重叠与经典配分函数精确映射恒等式及 Hadamard 门幺正性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`plus_state_normalized`**：机证 $n$-比特均匀叠加态 $|+^{\otimes n}\rangle$ 的精确归一化。
2. **`quantum_overlap_eq_partition_function`**：机证对任意经典玻尔兹曼权重 $w : \{0,1\}^n \to \mathbb{R}$（含 3D $\mathbb{Z}_2$ LGT），精确成立 $\langle +^{\otimes n}|\operatorname{diag}(w)|+^{\otimes n}\rangle = Z(w)/2^n$。
3. **`hadamard_sq_eq_one`**：机证 $2\times 2$ Hadamard 门对合性 $H^2 = I_2$。
