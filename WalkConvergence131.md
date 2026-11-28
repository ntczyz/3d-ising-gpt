# Round 131 · Real-temperature convergence of the positive-coordinate path sector

Fix cubic-lattice bonds of equal coupling K, normalize aligned bonds to one, and put w=exp(−2K). For the n-site rod Rₙ with plus exterior, define qₙ(w)=Σₛ⊆Rₙ w^{per(s)}. Here per counts actual nearest-neighbor boundary edges in the full cubic lattice. The empty configuration gives qₙ≥1 for every w≥0.

The two endpoint states give q₀=1, q₁=1+w⁶ and qₙ₊₂=(1+w⁴)qₙ₊₁−b qₙ, where b=w⁴(1−w²). The normalized connected factor for a positive-coordinate path with j≥1 edges is fⱼ₋₁=qⱼ₊₁ qⱼ₋₁/qⱼ². Cassini's identity for this recurrence gives the exact equality

    fⱼ₋₁−1 = w⁶ bʲ / qⱼ².

The determinant factor obeys 0≤b≤4/27 for all 0≤w≤1. With u=w², the difference is exactly (u−2/3)²(u+1/3). The number of inequivalent fixed-origin paths from j positive coordinate steps is 3ʲ. Therefore every weighted logarithm satisfies 0≤3ʲ log fⱼ₋₁≤w⁶(4/9)ʲ. For every N≥0 the omitted tail satisfies

    0 ≤ sum_{j>N} 3^j log(f_{j−1}) ≤ (9/5) w^6 (4/9)^(N+1).

Equivalently, the multiplicative tail Π_{j>N} fⱼ₋₁^(3ʲ) exists and lies between 1 and the exponential of that upper bound. The proof includes w=0 and w=1 and thus covers all finite ferromagnetic temperatures, including the critical one. This is a uniform bound for the specified directed-path family. Other connected spin geometries enter the complete cubic partition function separately.

`WalkRealRod131.lean` proves the physical partition recurrence, determinant identity, and denominator bound. `WalkConvergence131.lean` proves `tail`, `product_tail`, and `product_bounds`. These arguments use the finite rod partition sum directly and require no evaluation of a formal infinite power series at a critical point.
