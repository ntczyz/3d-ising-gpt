# 2109.13583 — Seonwoo Kim & Insuk Seo, "Metastability of Ising and Potts models without external fields in large volumes at low temperatures"

- 原文：`..\..\tierB_rigorous_results\pdf\2109.13583v1.pdf`
- 分类：乙（curated — 零外场大体积低温 Ising/Potts 模型亚稳态、鞍点能垒与 Eyring–Kramers 公式）
- 状态：**已形式化并机证 Potts 基态简并、$q=2$ Ising 等价性与 Eyring–Kramers 对称缩放公式（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`monochromatic_is_ground_state` 与 `monochromatic_states_injective`**：机证任意有限图上 $q$-态零外场 Potts 模型的 $q$ 个单色构型均为精确零能基态且两两互异。
2. **`potts_q2_eq_ising_disagreement`**：机证 $q = 2$ 时 Potts 异色键能与 Ising 键能 $\frac{1 - s_u s_v}{2}$ 精确一致。
3. **`eyring_kramers_symmetric_ground_states`**：机证 $S_q$ 基态对称性下的 Eyring–Kramers 期望击中时间关系。
