# Lean 4 Formalization Audit: arXiv:1711.10946v2

- **Paper**: Martin Hasenbusch, *Two- and three-point functions at criticality: Monte Carlo simulations of the improved three-dimensional Blume-Capel model* (arXiv:1711.10946v2, Jan 2018)
- **Tier**: 丙 (High-precision Monte Carlo CFT 3-point OPE benchmarks on lattices up to $L = 1600$)
- **Lean File**: [Audit.lean](Audit.lean)

## Verified Results (Zero `sorry`)

1. **`ope_ratio_normalization_independent`**: Exact algebraic cancellation of all three non-universal lattice operator normalizations $N_1, N_2, N_3$ in $G_{123}^2 / (G_1 G_2 G_3) = f_{123}^2$.
2. **`equilateral_triangle_distance_cancellation`**: Exact cancellation of scaling factors $r^{-\Delta_i}$ on equilateral triangles in the 3-point/2-point OPE estimator.
3. **`hasenbusch_ope_bootstrap_consistency`**: Verifies both Kos et al. (2016) 3D Ising bootstrap OPE benchmarks ($f_{\sigma\sigma\varepsilon} = 1.0518537$, $f_{\varepsilon\varepsilon\varepsilon} = 1.532435$) lie strictly inside Hasenbusch's $1\sigma$ Monte Carlo intervals ($1.051(1)$ and $1.533(5)$).
