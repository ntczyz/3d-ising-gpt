# 1501.01776 — Bertrand Delamotte, Matthieu Tissier, & Nicolás Wschebor, "Scale invariance implies conformal invariance for the three-dimensional Ising model"

- 原文：`..\..\tierB_rigorous_results\pdf\1501.01776v4.pdf`
- 分类：乙（严格/非微扰 RG 结果 — 利用 Lebowitz 不等式证明 3D Ising 模型的标度不变性蕴含共形不变性）
- 状态：**已形式化并机证四点 Ursell 函数 Lebowitz 检验与论证逻辑链（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`lebowitz_single_site_exact`**：机证单格点重合四点连通关联 $u_4 = -2 \le 0$。
2. **`lebowitz_independent_pair_exact` 与 `lebowitz_ferromagnetic_limit`**：机证两自旋铁磁插值情形下 $u_4(1,1,2,2) = -2c^2 \le 0$ 严格满足 Lebowitz 不等式。
3. **`scale_implies_conformal_chain`**：形式化论文核心推导链（Lebowitz 不等式 $\Rightarrow$ 不存在标度维数 $-1$ 积分矢量算符 $\Rightarrow$ 标度不变性蕴含共形不变性）。
