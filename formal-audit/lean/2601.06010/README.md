# 2601.06010 — Charles Stahl, Benedikt Placke, Vedika Khemani, & Yaodong Li, "Slow mixing and emergent one-form symmetries in three-dimensional Z₂ gauge theory"

- 原文：`..\..\tierB_rigorous_results\pdf\2601.06010v1.pdf`（发表于 *Phys. Rev. E* 114, 034126, 2026）
- 分类：乙（严格结果 — 3D 经典 $\mathbb{Z}_2$ 格点规范场解禁闭相中的指数慢混合 $t_{\text{mix}} = \exp[\Omega(L)]$ 与涌现 1-形式对称性）
- 状态：**已形式化并机证局域规范不变性、1-形式对偶膜作用与 Cheeger 瓶颈混合时间下界（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`plaquette_local_gauge_invariant`**：机证 3D $\mathbb{Z}_2$ 格点规范场任意四边面元在顶点局域规范翻转下的严格不变性。
2. **`one_form_membrane_action` 与 `topological_ground_state_degeneracy`**：机证对偶膜 1-形式对称操作保持全部面元能量不变但翻转不可缩 Wilson 圈符号，给出拓扑简并基态。
3. **`conductance_mixing_time_lower_bound`**：机证由指数小电导瓶颈 $\Phi \le C / B$ 推出的混合时间下界 $t_{\text{mix}} \ge B / (2C)$。
