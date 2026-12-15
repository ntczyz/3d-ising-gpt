# 2409.08257 — Ruihua Fan, "Note on explicit construction of conformal generators on the fuzzy sphere"

- 原文：`..\..\tierC_numerical_methods\pdf\2409.08257v1.pdf`
- 分类：丙（在模糊球上由微观哈密顿量显式构造平移 $P_\mu$ 与特殊共形生成元 $K_\mu$ 以精准分离 3D Ising 主算符）
- 状态：**已完整机证共形阶梯代数升/降维定理与 $n$ 阶后代塔特征值公式（零 `sorry`！）**

## Lean 4 完整机证定理（`Audit.lean`）
1. **`conformal_P_raises_dim`**：机证 $[D, P] = P$ 严格推出 $D(Pv) = (\Delta + 1)(Pv)$。
2. **`conformal_K_lowers_dim`**：机证 $[D, K] = -K$ 严格推出 $D(Kv) = (\Delta - 1)(Kv)$。
3. **`conformal_descendant_level_n`**：归纳机证 $n$ 阶后代态 $P^n v$ 精确具有标度维数 $\Delta + n$。
