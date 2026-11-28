# Round 131 · A cubic Ising cell, a ternary auxiliary spin, and an external return

For the zero-field homogeneous nearest-neighbor Ising Hamiltonian, divide each bond weight by its aligned-spin value. With `w=exp(-2K)`, the two weights are 1 and w. All four cube ports are free. They are the alternating corners 000, 011, 101, 110. Each of the other four spins couples to exactly three ports. This is the actual twelve-bond unit cube. The geometric checks are `TetraPort131.vertices` and `cube_edges`.

Write A=1+w³ and B=w+w². Summing each hidden spin independently gives A when its three neighbors agree and B otherwise. Consequently the boundary tensor at a configuration with k positive ports has entries

    k = 0, 1, 2, 3, 4
    F = A⁴, AB³, B⁴, AB³, A⁴.

This tensor is symmetric under every port permutation. In any adjacent 2|2 flattening its determinant vanishes, while a 3-by-3 minor is (A⁴−B⁴) B⁴ (A²−B²)². It has rank exactly three at every real 0<w<1.

An ordered pure four-leg even or odd fermionic Gaussian (equivalently here a parity-pure matchgate signature satisfying the four-leg identity) can only have ranks 0, 1, 2, 4 across its adjacent 2|2 split. After an allowed bit flip on one port, its flattening consists of two 2-by-2 parity blocks. The Pfaffian identity makes the squared determinants of those blocks equal. If one block is singular, both are singular. Independent complex changes of basis on the four physical ports multiply the flattening on each side by an invertible matrix and preserve this obstruction. Every port ordering is covered by the cube's permutation symmetry. These statements use the ordinary order-dependent matchgate identity. No conclusion follows here about sums of Gaussians, nonlocal encodings, or methods that recover only the dominant eigenvalue. See `TetraGauge131.physical_no_gauge` and the definitions of the parity identities in Cai and Gorenstein, [Matchgates Revisited](https://arxiv.org/abs/1303.6729). For contractions on surfaces with higher genus see Bravyi, [Contraction of matchgate tensor networks on non-planar graphs](https://arxiv.org/abs/0801.2989).

There is a constructive positive factorization. Normalize by B⁴, let x=A/B, and set

    U = (x³+x²+x−1)/2,
    r = U+√(U²−1),
    a = (x+1)²/(x²+2x+3),
    c = 1/[(x²+2x+3) r²].

For 0<w<1 one has a,c>0 and r>1. The exact tensor is F(k)=B⁴[a+c rᵏ+c r⁽⁴⁻ᵏ⁾]. Each term factors into four single-port functions. Thus a single three-state hidden variable gives an exact positive star, and even complex coefficients cannot reduce the cube to two product states. Lean theorems `TetraHidden131.physical_mixture` and `no_two` verify the construction and the lower bound.

Now attach a six-bond return path from hidden site 111 to hidden site 010 through 121, 131, 031, 030, 020, where 131 denotes (1,3,1). Coordinate checks certify that the 13 spins induce exactly the selected lattice edges. Tracing the five new spins gives a common factor p=1+15w²+15w⁴+w⁶ and an added effective edge weight z=(6w+20w³+6w⁵)/p. Since p(1−z)=(1−w)⁶, 0<z<1 throughout the temperature interval. For the same flattening the exact determinant becomes strictly positive. The proof factors it as p⁴ C(w)²(1−z) E(w,z) O(w,z) with C=w⁴(1−w)⁴(1+w)⁴(1+w²) and E,O having positive coefficients. This shows concretely why a fixed three-product-state representation does not survive this admissible piece of environment. `TetraReturn131.induced`, `replace_path`, `true_entries`, `feedback`, and `full_rank` contain the complete calculation.

All polynomial identities are symbolic in w. Positivity and absence of rank collapse use 0<w<1. The check covers every strictly positive finite ferromagnetic K, including the critical value. It is a local structural result, not a full solution of the infinite three-dimensional model.
