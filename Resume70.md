# Round 70. Aggregating all source sectors in a few physical slab moments

Use the physical normalized transfer T, empty source e, a=T e, Q=T-aa^T
from round 68. The quantity bounded is lambda=rho(T); multiply by
Z_plane cosh(K_vertical)^N for the ordinary transfer eigenvalue. The
previous matched-background Ritz trials treated quartets partly individually.
Here a itself has amplitude u^(|A|/2)c_A on EVERY even source, including
four sites on different dimers. Its entries need not be enumerated.

## All lengths in the exact eigenvector; first missed coefficient

Write a'=a-e, u=tanh K_vertical. With the true eigenvector scaled to have
empty entry one, psi=e+sum_{j>=0} Q^j a'/lambda^j (round 68).
The m+1 direction space spanned by e,T e,...,T^m e equals the span of
e,a',Qa',...,Q^(m-1)a', by T=Q+aa^T and Qe=0. This identity holds at
each finite section, not just at small u. It automatically includes
the response on all source sizes.

For the coefficient of the first Ritz error, use planar pair vector
v=(c_p) and covariance Gamma_pq=c_(p xor q)-c_p c_q. Write lambda_m for
the largest Ritz value in the m+1 directions. If v,...,Gamma^(m-1)v are
independent, then at fixed plane coupling

    lambda - lambda_m = u^(4m+2) g_m + O(u^(4m+4)),
    g_m = dist(Gamma^m v, span{v,...,Gamma^(m-1)v})².

For m=0 the comparison subspace for the distance is zero. Indeed the
pair component of Q^j a' starts with u^(2j+1) Gamma^j v and the
other components are O(u^(2j+2)). At the next step only the pair-to-
pair block u² Gamma can contribute that early. Subtract the first m
terms of the resolvent series from psi. The residual starts with
u^(2m+1) Gamma^m v on pairs. Divide each preceding column by its
leading power: the resulting basis has an independent limit, so its
orthogonal projection is analytic at zero. The squared distance of the
unit eigenvector thus has the coefficient claimed. The Ritz error lies
between this distance squared times the top-to-second and top-to-last
eigenvalue gaps, both tending to 1. The Ritz eigenvalue is analytic
using the rescaled basis and simple isolated top value at zero. Flipping
u conjugates T by diag((-1)^(|A|/2)), so the error has even powers only.
This is an asymptotic at fixed section and fixed m.

## Can a fixed number of directions do this exactly for every width?

As t=tanh K_parallel tends to zero, v=t b+O(t²) where b marks adjacent
pairs. Gamma=I+t H+O(t²): H moves one of two distinct endpoints one
edge without a collision (round 38). Use Gamma-I instead of Gamma
in the residual distance, since they generate the same monic orthogonal
residual. The jth column starts at t^(j+1) H^j b. On a connected section
of diameter >=m+1, H^j b is supported on separations <=j+1, and has a
positive entry at separation exactly j+1 by following a geodesic. Thus
these columns through j=m are independent and g_m is strictly positive
for sufficiently small positive t. In particular this specific fixed-m
Ritz rule is not an identity in the two couplings on all widths. This
two-parameter argument alone does not exclude exactness confined to an
isotropic specialization.

There is a cross-width coefficient for a periodic square plane with both
periods >2(m+1), >=5. Project onto translation-invariant pair profiles.
The relative operator is 2 times the punctured square-lattice adjacency
and b indicates the four neighbors of zero. The pair inner product is
N/2 times the relative-coordinate sum. For B=2 times the full adjacency,
B delta_0=2b; B^(m+1) delta_0 equals 2 H^m b plus lower Krylov columns
and a delta_0 term. Consequently

    lim_{t->0} g_m/(N t^(2m+2)) = h_(m+1)/8,

where h_j is the squared norm of the monic orthogonal polynomial of
degree j for B at the origin. Its moments of odd order vanish; at order
2k they are 4^k choose(2k,k)^2 (in rotated axes each closed walk
independently chooses k plus steps in each coordinate). No such walk
wraps under the period condition. The determinant ratio of these scalar
moments gives the result at every m. Values for m=0,1,2,3 are
2,40,608,52352/5. These are iterated leading coefficients, first in u,
then t; they are not asserted to be the first isotropic Taylor terms.

## Rigorous two-sided certificates from slab data at fixed K

Let mu_j=e^T T^j e, the normalized j-plane free slab partition. The
Rayleigh norm, numerator and squared residual of a polynomial p(T)e use
only mu up to 2 deg(p)+2. Rank-one interlacing gives lambda_2(T)<=||Q||,
and ||Q||²<=tr Q²=tr T²-2 mu_3+mu_2². The trace is accessible with
two independent physical planar spin configurations: average the square of
  (prod_i(1+u s_i t_i) + prod_i(1-u s_i t_i))/2 .
This projects the source parity correctly. For rational q=exp(-2K) all
these ratios are rational. Take b greater than the Frobenius bound.
If a trial's Rayleigh value theta>b and variance is V, the upper bound
is theta+V/(theta-b), lower theta. Indeed (lambda-X)(b-X) has nonnegative
spectral expectation and it equals V-(lambda-theta)(theta-b). The check
theta>b is essential: the trace bound may become useless on wider sections.

Five directions (degree four, moments only through thickness ten) give
the following exact outward intervals for the reduced root with open
transverse edges:

| section | q=exp(-2K) | lower | upper |
|---|---|---|---|
| 2x3 | 1/2 | 1.190379261238 | 1.190379261242 |
| 2x4 | 1/2 | 1.318743034798 | 1.318743034902 |
| 3x3 | 1/2 | 1.477008687417 | 1.477008687608 |
| 3x3 | 9/14 | 1.03944974008368 | 1.03944974008370 |

Collective70.lean constructs true slab moments via vertical spin transfer,
computes the parity-projected trace, and checks the rational variance,
separation and endpoint inequalities on every listed example; it also
verifies the scalar Temple implication and arbitrary-order noncommuting
feedback remainder. Numerical eigenvectors merely suggested integer
polynomials. The spectral correspondence and general leading-coefficient
arguments are written proofs, not end-to-end Lean formalizations.
Collective70.py independently builds moments, computes the bounds, checks
the leading formula via high-precision eigenvalues for m=1,2 on 2x3 and
compares the two calculations of h_j/8 through m=6. An initial Lean error
inferred rational arrays where natural-number arrays were intended;
explicit types repaired it without changing any bounds. All four
certificates compile. Wider slabs still cost exponentially in their
smaller cut; no uniform-in-width error at criticality or full 3D solution.
Next try removing the Frobenius bound's large disconnected contributions
or resumming the pair-covariance spectrum in the secular equation without
losing the feedback from the remaining source sizes.
