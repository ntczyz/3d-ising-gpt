# TierC_Benchmarks — 丙类（859 篇数值 / CFT Bootstrap / Monte Carlo / 材料文献）参照基准登记

按 `TIERS.md` 约定，丙类（859 篇）不做逐篇证明形式化，而是登记其高精度数值/CFT 参照区间作为甲/乙类交叉核验的外部锚点：

1. **Conformal Bootstrap（Kos–Poland–Simmons-Duffin–Vichi 2016）**：$\Delta_\sigma = 0.5181489(10)$，$\Delta_\epsilon = 1.412625(10)$，$\eta = 0.0362978(20)$，$\nu = 0.629971(4)$。
2. **Monte Carlo（Ferrenberg–Xu–Landau 2018）**：$K_c = 0.221654626(5)$，$e^{2K_c} \approx 1.557854$。
3. **`Audit.lean` 机证核验**：验证上述丙类基准严格落入乙类严格界（Reehorst `2610.20701` 与 Qiu `2611.31872`）内部，并与甲类声称的临界指数严格分离。
