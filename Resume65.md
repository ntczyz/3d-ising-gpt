# Round 65 — regular periodic replicas and the true finite-section Perron root

Work on the torus of white checkerboard coordinates of size W by H, W,H>=4.
Each black center is one square face with four white corners. Put r_ij
nonnegative integer copies on that face; every white must still have degree
four. There are M=WH faces, sum r=M and 2M physical columns. r=1 gives the
actual rotated periodic simple-cubic tube, using reduced weights q=exp(-2K).
Results compare each modified section with this same unmodified section,
with unlimited longitudinal length.

## Classification and sharp loss of squares

Write s=r-1. Every 2x2 sum of s vanishes. On the universal cover the gauge
z_ij=(-1)^(i+j)s_ij changes this to zero mixed first difference. Hence
z_ij=z_i0+z_0j-z_00. For even-even periods this is precisely the family
z=A_i+B_j with periodic integral profiles, subject to nonnegative r.
If W is odd, 1+shift_x is invertible over the reals (its alternating
finite geometric sum times it equals 2I). Thus s alternates in y and has
arbitrary x profile when H is even. Exchange axes if H alone is odd;
odd-odd periods force s=0. All admissible regular graphs preserve the
degree-four single-spin excursion cost q^6. This need not determine all
low-temperature coefficients or exclude other low-cost excitations.

Two black copies on the same face have six ways to choose a pair of white
corners; copies on adjacent faces have one. Other face pairs give none.
Thus C4=sum 6 choose(r,2)+sum_edges r_i r_j. The unmodified section has
2M transverse squares. For any of the periods above,

    E = C4-2M = sum_i s_i² + (1/2) sum_edges (s_i+s_j)² .

The transverse-edge sum here is on the dual square grid of faces, each edge
once. This is strictly positive for every nonconstant allowed profile.
Vertical squares and bond normalization agree, so the normalized log-root
gap has high-temperature leading term (E/(2M)) tanh(K)^4.

For even W,H the sharp minimum nonzero E is 2 min(W,H). Indeed in the
gauge above the gradient term is (H sum_i (delta A)^2 + W sum_j
(delta B)^2)/2. A nonconstant integer cyclic list has at least one positive
and one negative jump, hence squared jumps sum to at least two. If both
lists vary this alone gives H+W. If only A varies, the value-square term
is at least H in addition to gradient energy >=H. The B case exchanges
axes. A nonzero constant z costs at least WH. The bound is attained with
z the indicator of one line spanning the shorter side, so r alternates
between 0 and 2 on that line and is 1 elsewhere. At fixed K this seam
modification also has a simple upper bound: identify each deleted black
vertex with the added copy on the next face along the seam. Longitudinal
bonds are preserved and at most 4 min(W,H)/2 transverse bonds are redirected
per slice. Comparing reduced configuration weights termwise bounds the
normalized log-root gap by |log q|/max(W,H). The sharp 1/max(W,H) above
is a Taylor coefficient; its extension to a two-sided bound at criticality
has not been established.

## Why the largest eigenvalue is strictly separated at every finite K>0

Take the M translated profiles of r. After summing the black columns,
their geometric average integrand is exactly the unmodified integrand,
since each white history has the same local black response f_F in every
copy and the average face multiplicity is one. With free longitudinal
ends of length n, let P_tau be the normalized white law of a translated
replica. All its partition functions coincide, whence

    Z_1/Z_r = sum_white prod_tau P_tau(white)^(1/M).

For a nonconstant profile select two translates with different counts
at one face F. The right side is bounded by the Hellinger affinity of
these two distributions raised to 2/M, by Hölder grouping the pair.
Finite-volume strictness alone would not prove strictness of the roots;
the following exponential distinguishability argument is needed.

The stationary full-slice process for each finite transfer is the finite
strictly positive Perron Markov chain. Its white marginal distinguishes
the translates. To see this, compare the stationary probabilities of four
long visible cylinder words: all whites plus for L layers on either side
of a central layer, where two diagonally opposite corners of F can each
be chosen plus or minus independently. Take the odds ratio P00 P11/(P01 P10).
Throughout a plus buffer the transfer on the hidden spins, up to endpoints,
is a tensor power of the same positive two-state matrix, since every black
column has four neighbors. Large L projects to its product left and right
Perron vectors. Positive endpoint factors cancel in the odds ratio. At
the middle layer all factors depending on only one chosen corner cancel;
F is the unique face seeing both. For each copy the local three weights
(zero, one, two chosen minuses) are a+bq², q(a+b), aq²+b for fixed a,b>0.
These a,b are the same for every translate: they depend only on the two
buffer messages and the two fixed plus neighbors. The limiting odds ratio
is C^r_F, C=(a+bq²)(aq²+b)/(q²(a+b)²)>1 because the numerator minus
the denominator is ab(1-q²)². Hence at least one finite cylinder event
has different stationary probabilities in the two models.

For completeness, an elementary uniform mixing argument upgrades this
to an exponential affinity gap. Fix the differing cylinder event and
observe just its yes/no outcome on repeated blocks separated by unobserved
buffers of a fixed sufficiently large length. The positive finite Markov
kernels mix uniformly over starting distributions, so after each buffer
the two conditional event probabilities lie in disjoint closed intervals
about their stationary probabilities, for EVERY shared prefix of observed
outcomes. The Bernoulli affinity is at most kappa<1 uniformly over those
intervals. Iterated conditioning gives affinity <=kappa^k for k sampled
blocks. Coarsening observations increases affinity by Cauchy-Schwarz, so
the same upper bound applies to complete stationary visible trajectories.
Free-end and stationary full-path probabilities have density ratios bounded
above and below by finite positive constants independent of n: multiply
the Perron transition ratios along the path and only the boundary factors
remain. Marginalization preserves the bounds. Taking nth roots proves
rho_1 < rho_r for every nonconstant profile and 0<q<1 on this fixed torus.
No uniform-in-width mixing estimate is claimed.

## Checks and continuity

Wrap65.lean proves the mixed-difference classification on the lifted grid,
the full sum-of-squares identity for arbitrary permutations with zero
total deviation, the strict one-face odds determinant, and the scalar
affinity iteration step. Wrap65.py constructs the actual replicated
black-white adjacency and counts four-cycles directly for 1542 profile
tests across 4x4, 4x6, 6x6 checkerboard tori. The sharp integer minimum,
entropy/affinity limit and all-temperature spectral separation are written
arguments; they have not been end-to-end kernel-checked. The first Lean
error selected the finite-set overload of sum_comp; explicit Equiv.sum_comp
fixed the type resolution. A redundant tactic referencing an unavailable
lemma was removed. No mathematical assertion changed. Next pursue a
signed seam correction: matching the localized square excess is necessary
and a positive mixture of these envelopes alone cannot subtract it; examine
whether the differing face odds can provide an exact corrective factor.
Unrestricted 3D solution and unrestricted nonexistence remain unresolved.
