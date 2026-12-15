# Lean 4 Formalization Audit: arXiv:1004.4983v2

- **Paper**: Martin Hasenbusch, *Universal amplitude ratios in the 3D Ising Universality Class* (arXiv:1004.4983v2, Jun 2010)
- **Tier**: 丙 (High-precision Monte Carlo universal amplitude ratios in 3D Ising)
- **Lean File**: [Audit.lean](Audit.lean)

## Verified Results (Zero `sorry`)

1. **`specific_heat_ratio_universal` & `susceptibility_ratio_universal`**: Exact algebraic cancellation of non-universal thermal ($a_t$) and magnetic ($a_h$) metric factors in $A_+/A_-$ and $C_+/C_-$.
2. **`stauffer_ferer_wortis_RC_universal`**: Proves that under Rushbrooke scaling ($\alpha + 2\beta + \gamma = 2$), both $a_t$ and $a_h$ cancel identically from $R_C = \alpha A_+ C_+ / B^2$.
3. **`hasenbusch_amplitude_ratio_benchmarks`**: Verifies $A_+/A_- = 0.536(2) \in (0, 1)$ and $C_+/C_- = 4.713(7) \in (2, 37)$, strictly separated from mean-field and 2D Ising values.
