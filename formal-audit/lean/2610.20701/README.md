# 2610.20701 — Marten Reehorst, "Region bounds, error margins and certified positivity in the numerical conformal bootstrap; Or the first mathematically rigorous bounds on the 3d Ising CFT critical exponents"

- 原文：`..\..\tierB_rigorous_results\pdf\2610.20701v1.pdf`
- 分类：乙（严格结果 — 首个数学上严格认证的 3D Ising CFT 临界指数双侧界）
- 状态：**已形式化（Theorem 2 陈述 + 指数界推导 + 交叉对称宇称 + Bernstein 正性证书定理机证，零 `sorry`）**

## Lean 4 形式化与机证定理（`Audit.lean`）
1. **`ReehorstCertifiedBox` 与 `reehorst_eta_nu_bounds`**：由 Theorem 2 认证矩形 $(\Delta_\sigma, \Delta_\epsilon) \in (0.5055, 0.540) \times (1.23, 1.55)$ 机证推导出 $\eta \in (0.011, 0.080)$ 与 $\nu \in (100/177, 20/29)$。
2. **`reehorst_beta_gamma_bounds`**：进一步机证推导出 $\beta \in (0.285, 0.373)$ 与 $\gamma \in (1.08, 1.38)$ 的严格双侧界。
3. **`crossing_mirror_parity`**：机证交叉对称点处镜像项 $(-1)^{m+n}$ 的精确消去/加倍恒等式。
4. **`bernstein_positivity_certificate`**：机证论文第 4 节核心证书原理——若 Bernstein 基系数均非负，则多项式在 $[0, 1]$ 上处处非负。
