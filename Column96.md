# Exact rank of the alternating-spin cut of a periodic column

Consider n≥2 spins on each half of a cycle of length 2n. Define M(x,y)=exp(K Σ_i y_i(x_i+x_{i+1})), with cyclic indices. This is the physical *column* kernel; it omits all in-plane couplings between columns.

| Condition over complex K | Rank |
|---|---:|
| sinh(2K)cosh(2K) ≠ 0 | 3·2^(n−2) |
| cosh(2K) = 0 | 2^(n−1) |
| sinh(2K) = 0 | 1 |

**Local Walsh reduction.** Write χ_S(y)=∏_{i∈S}y_i. The sum over y factors, giving

    Mχ_S(x)=D(x)c^|S| ∏_{i∈S}(x_i+x_{i+1}),
    D(x)=∏_i 2 cosh(K(x_i+x_{i+1})),   c=tanh(2K)/2.

Thus away from both exceptional sets the rank is the same as for any fixed positive real K. The two changes of diagonal scale and the Walsh transform preserve spin-flip sectors. The homogenized local polynomial identity is formally verified in Mode96.lean.

**Exact count.** Fix positive real K. Set T=D^(-1)M. Translation commutes with both factors. Because the transpose of M is a cyclic shift of M, the adjoint of T for the D-weighted scalar product is ST, with S the appropriate one-site shift. Thus T is normal. In particular the geometric multiplicity of zero equals its algebraic multiplicity.

In the filtration of Walsh monomials by degree, T preserves degree or lowers it by even numbers, since x_i²=1. The degree-k diagonal block (k≥1) is the compound matrix of I+U_k, times c^k. Here U_k shifts i to i+1 with boundary sign (−1)^(k−1). Indeed the terms of exact degree k correspond to injections j↦j or j+1 from the k-element set into the ring. An injection that does not wrap preserves linear order; an injection that wraps moves its last element to the front. Its permutation sign is (−1)^(k−1), canceled by the twisted boundary sign. This proof counts both matchings of the full ring separately. The degree-zero block is the identity.

U_k has distinct eigenvalues, all nth roots of (−1)^(k−1). Hence I+U_k has a zero eigenvalue exactly when (−1)^n=(−1)^(k−1); in that case precisely one. The eigenvalues of its kth compound are products over distinct k-element subsets. Exactly C(n−1,k−1) of those products vanish in that case. Taking the sum over k of the selected parity gives 2^(n−2) by binomial parity balance for n−1≥1. All lost dimensions have spin-flip eigenvalue (−1)^(n−1). This counts algebraic multiplicities for the triangular T, and normality turns that count into its nullity. The unnormalized M shares its rank, but its nonzero eigenvalues do require the factor D.

**Exceptional couplings.** When K=iπ/4 modulo iπ/2, write x_i=1−2a_i, y_i=1−2b_i. Each edge contributes scalar and single-endpoint phases times (−1)^(a_i b_j). Thus M is diagonally equivalent to the character table with entries (−1)^(Σ_i b_i(a_i+a_{i+1})). The binary incidence map a↦(a_i+a_{i+1}) has exactly the two constant configurations in its kernel. Distinct characters are orthogonal, proving rank 2^(n−1). The shifts by iπ/2 multiply every edge weight by a scalar times its endpoint-spin product, which cancels on the cycle. When sinh(2K)=0 the same shift reduces to K=0 and gives rank one.

**Contact with the planar literature.** Substitute W(a,b,c,d)=exp[K b(a+d)] in Iorgov and Lisovyy, equations (1)–(3). The three nonzero pair coefficients are a12=t, a24=t, a14=t² with t=tanh K when defined. They obey the free-fermion constraint identically. Formulae that use an inverse transfer operator require a limiting argument at singular couplings or singular parametrizations. [Iorgov and Lisovyy, 2011](https://arxiv.org/pdf/1102.2145). A 45°-rotated square lattice at criticality with a specific defect is treated in [Poghosyan, Izmailian and Kenna, Fig. 1](https://arxiv.org/pdf/1610.07855).

Mode96.lean verifies the local Walsh polynomial identity, the algebraic commutation step, and direct rational row-elimination outputs 3, 6, 12, 24 for n=2,…,5 at exp(2K)=2. The general rank count and the interpretation of the explicit elimination as rational rank are mathematical proofs.
