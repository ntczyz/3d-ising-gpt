# Lean 4 Formalization Audit: arXiv:1512.02491v1

- **Paper**: Martin Hasenbusch, *A variance reduced estimator of the connected two-point function in the presence of a broken $Z_2$ symmetry* (arXiv:1512.02491v1, Dec 2015)
- **Tier**: 丙 (High-precision Monte Carlo cluster estimator for 3D improved Blume–Capel model)
- **Lean File**: [Audit.lean](Audit.lean)

## Verified Results (Zero `sorry`)

1. **`cluster_estimator_unbiased`**: Exact finite-state Law of Total Expectation proving Hasenbusch's cluster-averaged estimator $\bar{Y}(C) = \mathbb{E}[Y \mid C]$ has zero bias.
2. **`block_variance_pythagoras` & `rao_blackwell_variance_reduction`**: Exact Law of Total Variance $\operatorname{Var}(Y) = \operatorname{Var}(\mathbb{E}[Y\mid C]) + \mathbb{E}[\operatorname{Var}(Y\mid C)]$ and guaranteed variance reduction $\operatorname{Var}(\bar{Y}) \le \operatorname{Var}(Y)$ for any non-negative Boltzmann weights $p(\omega) \ge 0$.
