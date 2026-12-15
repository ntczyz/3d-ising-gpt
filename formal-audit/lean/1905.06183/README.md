# Lean 4 Formalization Audit: arXiv:1905.06183v3

- **Paper**: Rong Qiang Wei, *An empirical partition function for the simple cubic Ising Model with a zero external magnetic field* (arXiv:1905.06183v3, Oct 2020)
- **Tier**: 丙 (Empirical 3D simple-cubic Ising partition function ansatz)
- **Lean File**: [Audit.lean](Audit.lean)

## Verified Results (Zero `sorry`)

1. **`wei_epf_criticality_factorization`**: Exact algebraic derivation showing Wei's $\alpha = \sqrt{2}$ zero-mode criticality equation factors as $(2c^3 + 3(c^2-1) + 2) - 18(c^2 - 1) = (c + 1)(2c^2 - 17c + 17)$.
2. **`c_Wei_is_exact_root_and_gt_115`**: Proves $c_{\mathrm{Wei}} = \frac{17 - 3\sqrt{17}}{4} \approx 1.15767$ is the exact physical root of $2c^2 - 17c + 17 = 0$ and satisfies $c_{\mathrm{Wei}} > 1.15$.
3. **`wei_epf_excluded_by_qiu_bound`**: Using Qiu's (`2611.31872`, Theorem 1.1) rigorous upper bound $e^{2K_c} < r_+ = 18874999999514449 / 11930000000000000$, proves that $\cosh(2K_c) = \frac{r + r^{-1}}{2} < 1.11 < 1.15 < c_{\mathrm{Wei}}$, rigorously excluding Wei's empirical ansatz as an exact 3D Ising partition function.
