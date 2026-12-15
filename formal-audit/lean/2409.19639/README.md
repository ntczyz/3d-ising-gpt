# 2409.19639 — Marcin Lis, "Zeros of planar Ising models via flat SU(2) connections"

- 原文：`..\..\tierB_rigorous_results\pdf\2409.19639v1.pdf`
- 分类：乙（rule 命中的真正严格数学物理定理 — 通过三维欧氏空间浸入对应的平坦 $SU(2)$ 联络构造 Kac–Ward 零特征向量，严格证明 Livine–Bonzom 复零点公式）
- 状态：**已形式化并机证 $SU(2)$ 幺正/行列式结构与 Kac–Ward 零特征向量推出配分函数零点定理（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`su2Mat_det` 与 `su2Mat_unitary`**：机证复矩阵 $U(\alpha,\beta) = \begin{pmatrix}\alpha & -\bar\beta \\ \beta & \bar\alpha\end{pmatrix}$ 在 $|\alpha|^2+|\beta|^2=1$ 上满足 $\det U = 1$ 与 $U^\dagger U = I_2$。
2. **`kac_ward_null_vec_implies_zero`**：对任意 $n\times n$ 复 Kac–Ward 矩阵 $K$（满足 $Z^2 = \det K$），机证存在非零零特征向量 $v \neq 0, Kv = 0$ 必然推出 $Z = 0$。
