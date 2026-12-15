# Lean 4 Formalization Audit: arXiv:cond-mat/0201180v3

- **Paper**: Massimo Campostrini, Andrea Pelissetto, Paolo Rossi, & Ettore Vicari, *25th-order high-temperature expansion results for three-dimensional Ising-like systems on the simple cubic lattice* (arXiv:cond-mat/0201180v3, 2002)
- **Tier**: 丙 (25th-order high-temperature series benchmark for 3D Ising critical exponents)
- **Lean File**: [Audit.lean](Audit.lean)

## Verified Results (Zero `sorry`)

1. **`cprv_strictly_inside_reehorst_certified_island`**: Proves the full 25th-order high-$T$ expansion error box ($\eta = 0.03639(15)$, $\nu = 0.63012(16)$, $\Delta_\sigma$, $\Delta_\varepsilon$) lies strictly inside Reehorst's (`2610.20701`, Theorem 2) computer-assisted rigorous 3D Ising bootstrap bounds.
2. **`cprv_all_six_scaling_laws_consistent`**: Verifies Josephson, Rushbrooke, Fisher, and Widom scaling consistency across all six reported exponents ($\alpha, \beta, \gamma, \delta, \eta, \nu$).
3. **`six_exponents_from_two_cft_dimensions`**: Proves all four scaling laws identically from the two 3D CFT scaling dimensions $(\Delta_\sigma, \Delta_\varepsilon)$.
