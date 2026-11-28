# Round 64. Keeping two overlapping stars; obstruction for all unwrapped replica patches

The earlier genuine periodic double-cover bounds already appear in
DiamondTube6 and winding-and-pei-audit. Here we retain actual local overlaps
in the checkerboard history integral of round 63, and ask whether modifying
its comparison graph can make it exact. All weights use the same q=exp(-2K).

## A pair of adjacent plaquettes

In checkerboard coordinates, the four white neighbors at a black site form
a unit square. Two consecutive such squares sharing an edge have two common
vertices and six distinct white vertices. Use all translates of this pair,
with no short periodic identifications (e.g. original even square tori of
sides >=6). There are M pairs, M white vertices and M black vertices.
Each black star occurs twice; each white vertex lies in six distinct pairs.
Write f_a for the summed black history given its four white neighbors, and
integrate whites against normalized independent vertical-chain measures mu.
The integrand equals the product of (f_a f_b)^(1/2) over pairs. Six-factor
Hölder at each white variable bounds its integral by the product of the
sixth moment of each pair to power 1/6. Each sixth moment is
J=E_mu[(f_a f_b)^3]. Restoring the white-chain normalizations, J yields
exactly the partition function of a twelve-site section H: three copies of
each black star, six whites, and 24 transverse bonds. Thus

    rho_G^(1/(2M)) <= rho_H^(1/12)

by free longitudinal endpoints and the Perron limit. No restriction to
synchronized histories was made. Unlike a graph cover, H has two whites
of degree six and four of degree three. Its finite transfer is exact.
This extends the star Hölder calculation in Resume63; a unit-square-pair
patch on a torus is different from replacing G by a genuine periodic cover.

At q=9/14 the twelve-site reduced root lies between 4.646312 and 4.646314.
Its square is below the cube of the eight-site root from Envelope63.
The normalized log-root upper envelope drops by approximately 0.00180663
at K=0.2209163761. This compares these two envelopes only. At q=1/3
the ordering reverses (integer Collatz tests in Python). At high T the
four-cycle discrepancy improves from 7/2 to 11/4 per site: H has
2*choose(3,2)*choose(4,2)+3*3*choose(2,2)=45 transverse squares on 12 sites,
versus one per site in a genuine large torus. Vertical plaquettes and the
edge normalizations agree per site.

## An exact expression for what Hölder discarded

For a finite time interval, let P be the actual white-history distribution,
with density prod f_a / I relative to product mu, I=E_mu prod f_a.
Let P_S denote its marginal on the six whites of pair S, and nu_S the local
tilt with density (f_a f_b)^3/J relative to mu on S. With H denoting Shannon
entropy here, straightforward expansion of the logarithms gives

    (M/6) log J - log I =
       (1/6) sum_S D(P_S || nu_S) + (1/6) sum_S H(P_S) - H(P).

The entropy difference is nonnegative: order the whites, expand both
entropies by the chain rule and condition each site's history on all its
predecessors instead of just its predecessors in S. Each site occurs six
times. Thus agreement of the true six-site marginals with the candidate
is only one requirement for equality. The remaining term measures
conditional information from outside the patch. This formula is an exact
remainder; evaluating it still requires the physical distribution.

## Why enlarging finite replica patches alone cannot give an exact solution

Let a finite collection of translated unit faces in the white plane have
nonnegative integer replication counts r_F. Include the four incident
edges of each copy. For the history-Hölder upper bound require that the
number of white vertices in the integration patch equals sum r_F; this is
the normalization giving the right powers. More explicitly, if the patch
has m whites each variable is covered by m translated patches. Raise each
local product to powers r_F/m. Translation then reproduces each original
black f exactly once. The comparison section has m white and m black
sites, all black degrees 4, hence white degrees average 4. Whites in
the integration patch with no incident copies can be included (degree 0).

If every included white has degree four, the zero-extended array satisfies
at EVERY planar vertex: the sum of the four surrounding face counts is
either 0 or 4. Shift the finite support into the positive quadrant. The
boundary row and column of face counts are zero. Inductively the northeast
face of a vertex is its degree minus three already determined faces, so
every face count is divisible by four. Each is at most four, hence is 0
or 4. Two positive faces cannot meet even at a vertex. The entire comparison
section is consequently a disjoint union of K4,4 sections. Its normalized
root is exactly the original one-star envelope, which fails the high-T
square count. The recurrence crucially uses a zero exterior. It does not
rule out genuinely periodic patches, signed sums or inter-patch corrections.

In all other cases a white vertex has degree d<=3. An all-plus to a
single-flip principal submatrix of the reduced transfer is
[[1,q^(d+1)],[q,q^d]]. Its largest eigenvalue L has
(L-1)(L-q^d)=q^(d+2). For d>=1, L tends to 1 and L-1 is asymptotic to
q^(d+2); for d=0 it is exactly q. The full positive transfer dominates
this submatrix. Thus the normalized log root has at least a positive
contribution of order <=5 at low temperature. For a physical 4-regular
square torus with sides >=6, the normalized log root is O(q^6):
round 63 bounds it above by the K4,4 envelope. On K4,4 every nonempty
proper cut has at least four edges (from k(4-l)+l(4-k)), a same-vacuum
excursion costs at least 4+2 and an opposite-vacuum excursion at least
eight. Its even root is analytic at q=0 and equals 1+O(q^6), by the simple
even vacuum argument of round 61. The physical root is >=1. Hence every
finite unwrapped integer-replica patch with a low-degree vertex fails
already at sufficiently low temperature. Taken together these two cases
exclude equality throughout the temperature interval for this entire
specific construction. No uniform gap over growing patches is asserted.

Overlap64.lean verifies the divisibility induction at every array size,
the {0,4} conclusion, the sixfold incidence on a sample torus, and full
transfer Collatz inequalities via 4096-component integer tensor products
at q=9/14. Overlap64.py independently checks the enclosures and the
ordering at three temperatures. General Hölder, entropy, graph geometry,
Perron limits and the low-T argument are written proofs. The Lean module
compiled without diagnostics. Next: keep the six-white marginal entropy
remainder or wrap the patch with compatibility variables rather than
duplicating complete stars. No unrestricted nonexistence claim or exact
three-dimensional solution has been established.
