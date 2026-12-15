# 2310.06817 — Mriganka Basu Roy Chowdhury, Pietro Caputo, & Shirshendu Ganguly, "Characterizing Gibbs states for area-tilted Brownian lines"

- 原文：`..\..\tierB_rigorous_results\pdf\2310.06817v1.pdf`
- 分类：乙（curated — 三维 Ising/SOS 界面等高线标度极限 $\lambda$-倾斜布朗线系综的极值 Gibbs 态两参数完整分类）
- 状态：**已形式化并机证极值抛物生长轮廓对称性、硬墙渐近正性与面积倾斜单调性（零 `sorry`）**

## Lean 4 机证定理（`Audit.lean`）
1. **`topLineProfile_neg`**：机证极值顶线渐近轮廓 $P_{L,R}(t) = t^2 + L|t|\mathbf{1}_{t<0} + R|t|\mathbf{1}_{t>0}$ 的时间反演对称性 $P_{L,R}(-t) = P_{R,L}(t)$。
2. **`topLineProfile_pos_large`**：机证对任意 $|t| > \max(|L|, |R|)$ 恒有 $P_{L,R}(t) > 0$（与硬墙条件相容）。
3. **`area_tilt_strict_growth` 与 `extremal_param_has_negative_branch`**：机证 $\lambda > 1$ 时面积倾斜势严格递增，且 $L + R < 0$ 必有至少一侧漂移为负。
