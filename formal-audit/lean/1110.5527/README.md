# Lean 4 Formalization Audit: arXiv:1110.5527v1

- **Paper**: Zhidong Zhang & Norman H. March, *Conformal invariance in the three dimensional (3D) Ising model and quaternionic geometric phase in quaternionic Hilbert space* (arXiv:1110.5527v1, Oct 2011)
- **Tier**: 丙 (3D CFT claim inheriting Zhang's 2007 `0705.1045` exponents)
- **Lean File**: [Audit.lean](Audit.lean)

## Verified Results (Zero `sorry`)

1. **`conformal_group_dimension_decomposition` & `conformal_group_dim_d3`**: Exact decomposition of $\dim SO(d+1, 1) = \frac{(d+1)(d+2)}{2} = d + \frac{d(d-1)}{2} + 1 + d = 10$ for $d = 3$.
2. **`zhang_cft_dimensions`**: Proves Zhang's `0705.1045` exponents ($\eta = 1/8, \nu = 2/3$) imply $\Delta_\sigma = 9/16 = 0.5625$ and $\Delta_\varepsilon = 3/2$.
3. **`zhang_march_3d_cft_falsified_by_reehorst`**: Machine-checked falsification against Reehorst (`2610.20701`, Theorem 2): since the true 3D Ising CFT satisfies $\Delta_\sigma \in (0.5055, 0.540)$, Zhang's $\Delta_\sigma = 9/16$ ($\eta = 1/8$) is strictly excluded!
