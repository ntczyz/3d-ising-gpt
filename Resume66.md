# Round 66. Two replica seams: all-temperature ordering and a Catalan interaction

Use the white checkerboard torus of round 65. W faces around x, H around y.
In columns 0 and d put r(i,j)=1+epsilon_i*(-1)^j; other faces retain one
black center. H is even, so the transverse graph is 4-regular with 2WH
sites. For the leading coefficient take W>2d, W,H>=4 and H>2d+2 to avoid
extra lifts. Write rho_same and rho_opp for the physical longitudinal Perron
roots on these two modified sections, with equal/opposite seam phases.
Bond normalizations cancel in the comparison. For t=tanh K,

    log rho_same - log rho_opp =
        2 H Catalan(d-1) t^(4d) + O(t^(4d+2)).

For the log per site divide by 2WH. This isolates the connected interaction
of the seams; their individual free energies cancel by y-translation.
At d=2 even the entire sixth-order term misses the difference.

## Why smaller terms cancel and why the sign is positive

Place up to two labeled black copies on every affected face and delete
the unused copies. Use an independent high-temperature variable on each
edge of this common supergraph. A coefficient of the logarithm of the
even-subgraph polynomial depends only on its edge support: set all other
variables to zero. If the support disconnects or has a cut vertex, the
even polynomial factors over its blocks (parity at the cut vertex within
each incident block follows by the handshake lemma). The mixed log
coefficient vanishes. A bridge alone cannot appear. Surviving terms
depending on only one seam cancel in aggregate upon y-translation, or
directly take half of the ++ plus -- minus +- minus -+ difference.

A remaining support must contain a center on each seam. Across their
x-distance d every path between these centers takes at least 2d physical
steps. Two-connectedness supplies two internally vertex-disjoint paths;
thus the monomial has degree at least 4d, including any edge multiplicities.
At equality the support is a single simple cycle with each edge used once.
Both paths advance in x at every step, so there are no longitudinal steps
and no excitations of a different hidden copy in either extreme column.
Its log coefficient is +1. On an n-layer open tube the count below repeats
n times. For fixed finite transverse size passage to the longitudinal Perron
log is justified near t=0 by the transfer's simple nonzero eigenvalue at
zero and separated zero spectrum: analytic spectral projection gives local
uniform convergence of normalized log partition functions there. Only even
powers occur since these tubes are bipartite.

## Two directed paths

Fix extreme black faces at (0,j),(d,j+h). Each end uses both adjacent white
vertices in the inward column, hence a pair at heights (0,1) at the left
and (h,h+1) at the right, in coordinates relative to j. There are m=2d-2
remaining half-steps of height ±1/2 per walker. Intermediate faces between
the seams have one copy. Put B_h=choose(2k,k+h), k=d-1, with zero
extension. Order-preserving vertex-disjoint pairs count

    L_h = B_h² - B_(h-1) B_(h+1).

Indeed switch the two tails at the first meeting. Intersecting pairs cancel
between the straight and crossed assignments of endpoints; crossed
assignments must meet on this directed lattice. Each surviving unordered
cycle is counted once by ordering its two left white endpoints. The torus
height condition makes the lifted displacements unambiguous.

After summing over j and subtracting opposite from equal phases, the
multiplicity difference at displacement h is 2H(-1)^h. The signed sum of
the L_h equals (-1)^k times the sum of coefficients at 2k and 2k+2 of
(1-X)^(2k)(1+X)^(2k). The first coefficient is the signed convolution
for B_h² by binomial symmetry. In the second use indices k+h+1 and
k+1-h, which introduces the opposite sign for the shifted product.
The product equals (1-X²)^(2k), yielding choose(2k,k)-choose(2k,k+1),
the Catalan number. Its ordinary generating function satisfies C=1+x C²:
this closure sums the leading interaction across all separations, without
incorporating excursions above the minimal length at a given separation.

## A comparison valid at any K

For finite longitudinal depth use white column histories at fixed x as
transfer states. The slab kernel from white state u to v factors through
the black histories h in that slab. With g(u,h) their left incidence
weight and w(h) the internal longitudinal weight, its entries before
symmetric white normalization are sum_h w(h) g(u,h) g(v,h). The same g
occurs on the two sides because a face sees the same adjacent y pair at
both ends. Thus ordinary A and both seam kernels B+ and B- are real
symmetric positive semidefinite, including the half white longitudinal
weights on each side. Translating in y exchanges phases. Subtracting
the four periodic traces gives

    Z_same - Z_opp = 2 tr(C A^(d-1) C A^(W-d-1)),  C=(B+ - B-)/2.

In the eigenbasis of A this is twice a sum of squared entries of C with
nonnegative spectral weights. Taking longitudinal nth roots proves
rho_same >= rho_opp at every finite ferromagnetic K. This argument alone
does not give strictness after taking the root. The positive leading
coefficient establishes strictness for each fixed section at sufficiently
high temperature.

## Verification and limits

Seam66.lean proves the signed polynomial factorization and adjacent-even-
coefficient identity for every k, as well as positivity of the spectral
sum. The first build required marking the polynomial definition
noncomputable under the installed mathlib; the coefficient statement was
unchanged. Seam66.py counts nonintersecting pairs without a determinant
for d through 30, and independently enumerates the actual 6x8 periodic
checkerboard graphs for d=2 at longitudinal depth one and two. The
differences in log coefficients at orders 4,6,8 are (0,0,16) and (0,0,32).
Order eight accounts for square pairs sharing edges and the multiple
decompositions of K2,4. Support factorization, the step from two-connected
graphs to shortest disjoint paths, the path involution and the finite-to-
infinite transfer argument remain written proofs. Next extract the first
nonminimal shell at order 4d+2, where time excursions and extra transverse
steps enter, testing whether the Catalan closure can absorb them.
This is a seam response of two comparison models, not the 3D Ising solution.
