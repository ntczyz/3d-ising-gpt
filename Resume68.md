# Round 68. Physical Perron equation from correlated planes; extensive dimer trial

Let G be the actual finite transverse graph, N its number of sites. Write
c_A for its isolated zero-field plane correlations at arbitrary K_parallel.
For u=tanh K_vertical in (0,1) define the real symmetric matrix on EVEN
subsets by T_AB = u^((|A|+|B|)/2) c_(A xor B). It is a Gram matrix under
the planar Gibbs measure of the weighted spin monomials. The normalized
free-end n-layer partition is (T^n)_(empty,empty) after removing
Z_G^n cosh(K_vertical)^(N(n-1)). This follows by selecting the subset of
bonds at each interface; spin flip forces every such subset even. Thus
lambda=rho(T)=rho_physical/(Z_G cosh(K_vertical)^N) for connected
ferromagnetic sections at positive K, since every even correlation is
strictly positive (use a source subgraph and the high-temperature formula).

## Sum arbitrary lengths before expanding

Let a_A=u^(|A|/2)c_A, Q=T-aa^T, a weighted covariance matrix, PSD with
zero empty row and column. The Perron eigenvalue exceeds lambda_max(Q).
Indeed T-Q is PSD; equality would yield a maximizing vector of Q orthogonal
to a, also a top eigenvector of T, contradicting simplicity and positivity.
Consequently the rank-one secular equation is 1=a^T(lambda I-Q)^(-1)a.
It sums arbitrarily many intermediate layers at finite section and every
positive finite K. Put a' for a without its empty component. Then

    lambda=1+||a'||²+sum_{j>=1} a'^T Q^j a'/lambda^j .

No assertion that Q has bounded rank or uniformly small spectral ratio.
At fixed G near u=0, ||Q||=O(u²) and ||a'||²=O(u²).

Put Gamma_AB=c_(A xor B)-c_A c_B, v=(c_p) for pairs, w=(c_b) for
four-element sets, S=||v||², B=||w||², H=sum_(|A|=6) c_A²,
P=v^T Gamma_22 v, R=v^T Gamma_24 w, J=||Gamma_22 v||² (indices
refer to source cardinalities). With x=u², the squared norm is
Sx+Bx²+Hx³ to the stated order. The first two covariance powers
give Px²+2Rx³ and Jx³ before their lambda denominators. Therefore

    log lambda = Sx+(B+P-S²/2)x²
      +(H+2R+J-2SP-SB+S³/3)x³+O(x⁴).

For order x^m in this formula's general expansion the highest-cardinality
correlation c_U with |U|=2m enters as c_U² plus a linear term with
coefficient sum c_A c_(U minus A) over even nonempty proper A subset U.
Indeed the first covariance power permits adjacent disjoint A,B with
union U. Any additional nonempty source incurs extra degree. Lower-order
log corrections and denominators cannot contain c_U. This statement is
about the formal expression, not independence of moments in an Ising
Gibbs family. An exact planar oracle can determine high moments indirectly.

## A width obstruction and what it suggests for the trial

For a matching of m disjoint actual edges restrict T to their endpoint
unions. T entrywise dominates the m-fold tensor power of [[1,ut],[ut,u²]]
where t=tanh K_parallel. To see this, toggle the chosen matching edges in
every even planar subgraph: its ratio of weights is >=t^k if k edges
were toggled, so c_(boundary of k matching edges)>=t^k. Let L denote
the larger eigenvalue of this 2x2 matrix; L>1. Then lambda>=L^m.
For normalized Perron vector psi, PSD implies lambda psi_A² <= T_AA =
u^|A|. Thus for ANY collection F of individual source coordinates

    sum_(A in F) psi_A² <= L^(-m) sum_(A in F) u^|A|.

For rectangles with a positive density of matching edges, even optimizing
which subexponentially many subsets to keep loses all but exponentially
small squared Perron mass at any fixed positive couplings. A compression
using collective linear combinations of exponentially many sources is
not ruled out. In particular a compressed principal submatrix has root
at most its trace and cannot recover the extensive enhancement above
the isolated plane from only subexponentially many retained coordinates.

## A collective trial exactly evaluated by zero-field planar partition functions

On a nearest-neighbor perfect matching M choose a vector v_M with amplitude
r^k on the endpoint union of any k matching edges, zero otherwise.
Its norm squared is (1+r²)^m. The numerator v_M^T T v_M is the plane
expectation of prod_(ij in M)(1+ru sigma_i sigma_j)^2. For 0<=ru<1,
this is (1-r²u²)^m times the ratio of planar partition functions with
2 atanh(ru) added on the matching bonds to the ordinary planar one.
Every matched edge is independent in the *source selection*; its Gibbs
weight remains fully coupled to all in-plane bonds.

For two perfect matchings M,D their cross numerator instead adds
atanh(ru) once per traversed edge of each matching, including repetitions;
the same prefactor applies. Their overlap is prod_C(1+r^|C|), C the
alternating cycles of their union including doubled edges (length two),
because a common source must occupy each such cycle wholly or not at all.
Thus arbitrary superpositions can be treated by a generalized Rayleigh
quotient with planar partition functions and loop lengths as its entries.
This construction retains K and the true transfer and gives a rigorous
lower bound without fitting simulated data. On a bipartite section all
these vectors support balanced black/white subsets only, so even their
span misses same-color pairs with positive true Perron weight.

At the exact isotropic point q=exp(-2K)=1/2, u=1/3, trial r=1/6, on
open 2x3 the normalized lower bound from one vertical matching is
661393841/627742629; equal superposition of all three nearest-neighbor
perfect matchings gives 7232251931/6622707663. These are reduced roots;
multiply by the normalization specified above. No optimized parameters
or infinite-section extrapolation are claimed.

## Verification and continuity

Layer68.lean checks the dimer product expansion for any list, the bond-shift
polynomial, secular algebra through the second covariance power, the sixth
log coefficient substitution, and an independent direct 64-spin-configuration
transfer jet: the fifth-layer minus fourth-layer log jet at order u^6 is
353626395110647183/93518691639082083 for q_parallel=1/2. This difference
is the longitudinal coefficient because at sixth order each linked term
spans at most three consecutive nonempty interfaces. Empty interfaces
factorize the independent-plane expansion. Layer68.py independently
computes the covariance formula, checks physical transfer jets at 2x2 and
2x3 and checks the matching numerators by two contractions. General spectral,
high-temperature toggling and planar trial arguments above are written
proofs. First Lean errors were an overcleared denominator in a tactic
attempt and a nested let layout issue; a direct multiplication identity and
unambiguous indexing fixed them with no mathematical change. Next allow
same-color pair channels in the collective trial while preserving planar
computability, or study concentration by displacement in the covariance
resolvent. The uniform 3D model has not been solved.
