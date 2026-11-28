# Round 67. The first genuinely three-dimensional shell and a physical layer expansion

Let t=tanh K_parallel and u=tanh K_vertical temporarily. Work on the two
replica seams of Resume66 with W>2d+1 and even H>2d+2 (and W,H>=4).
For the same-minus-opposite log Perron difference the coefficient of
t^(4d) u² divided by 2H is exactly

    F_d = (12d+2) choose(2d,d) - 4·4^d.

The plane-only coefficient at t^(4d+2) is separate. At equal K the two add;
no term with more than two verticals can involve both seams at this order.
All Taylor statements concern a fixed section. The mixed coefficient is
per longitudinal layer, not divided by the transverse site count 2WH.

## Counting the two vertical steps

Use the same log-support factorization as round 66. In the alternating
seam difference only supports hitting both seams matter; a surviving
support is vertex-biconnected. A simple cycle through two extreme seam
centers must spend at least 4d transverse steps. At the indicated bidegree
every transverse step belongs to this cycle. If it used no vertical step
it would lie at one height: the two remaining vertical occurrences cannot
belong to a biconnected even log support (a doubled dangling edge cannot
connect two of its vertices). The number of vertical steps on a cycle is
even, so it uses both. The resulting entire contribution consists of
simple cycles with the two verticals on a single adjacent-layer interface.

Label the two forward branches between the extreme faces. Their projected
transverse heights, measured in half-units, each change by ±1 at each of
2d steps. Both start together and end together. Let r be half the second
height minus half the first. The alternating seam weight uses (-1)^h
for end displacement 2h. Whenever both branches step in the same
transverse direction, reversing their common direction at the first such
step translates the remaining two projected paths equally, changes h by
one and leaves every collision and longitudinal decoration unchanged.
These labeled contributions cancel. This is a bijection before quotienting
by the interchange of the two branches. No inter-slice edge intersections
need to be forbidden: simple cycles require distinct physical vertices.
When all remaining steps are opposite, r is an ordinary ±1 bridge of
length 2d. Final displacement is zero, so its sign is positive.

Mark two distinct cyclic indices among 0,...,4d-1 of the projected loop;
replace each marked vertex by its vertical edge. Arcs on either side live
on different layers. There are two assignments of the upper arc; the two
labelings of the full physical cycle cancel this factor. A zero of r at
internal time s makes projected visits s and 4d-s collide. They must be
unmarked and separated by the two marks. All such arcs (s,4d-s) are nested.
If no internal zero occurs, any two indices work. Otherwise one mark must
be strictly inside the innermost arc and one strictly outside the outermost
arc. With first zero s and last zero v this gives (2s-1)(4d-2v-1) choices.
The extreme faces each use one physical copy even when a vertical edge
occurs precisely there. Restoring seam multiplicities gives factor 2H.

Let D=x d/dx and P=1-sqrt(1-4x), the generating function for primitive
signed-direction bridges (two choices of side, i.e. ordinary positive
counts 2 Cat_(d-1)). A single primitive contributes choose(4d,2) times
its count. With at least two primitives, each end primitive of semilength
j contributes factor 4j-1; unrestricted intermediate primitives give a
geometric series. Thus

    sum F_d x^d = (8D²-2D)P + ((4D-1)P)^2/(1-P)
                = 2 - 4/z - 4/z² + 6/z³,  z=sqrt(1-4x).

The formula follows by binomial expansion. Values at d=1,2,3 are 12,92,504
(at d=3 the expression is 38*20-256=504). For d=2 the actual graph on
6x8 white sites gives a difference of 1472 ten-step cycles on two layers
(16*92) and zero on a single layer. There are no spanning vertical chords
on a flat minimal cycle, so these are already log contributions.

## Same-order flat shell

At degree 4d+2 a surviving flat support contains a spanning simple cycle
of length 4d+2, or a minimal cycle with two extra edge occurrences. Parity
in the exponent multigraph forces the two extras to be the same edge.
Only a chord of the minimal cycle joining two nonconsecutive cycle vertices
can contribute. On that support the doubled chord monomial is produced by
the two complementary shorter cycles sharing the chord, with log coefficient
-1. An edge of the minimal cycle itself cannot give this monomial.
Shell67.py directly counts the flat cycles and subtracts the chords.
Per 2H the planar coefficients found for d=1,...,5 are 4,0,-8,-40,-168.
They fit -4(d-2) Cat_(d-1); this equality for arbitrary d is unproved.
For example d=2 has full isotropic difference 2H(t^8+92 t^10+O(t^12)).
For d=3 it has 2H(2t^12+496t^14+O(t^16)) at the tested geometry
(W=9,H=10). To rerun the larger planar tests, call mixed_shell(W,H,1,d,p)
for p=±1, with (W,H)=(5,6),(6,8),(9,10),(11,12),(13,14).

## Return to the unmodified model: no seams needed

Let G be the *real* finite transverse graph. Its complete zero-field
single-layer correlations with in-plane K retained are c_A=<prod_A spin>.
Put S=sum over unordered pairs p of c_p², B=sum over four-site subsets
A of c_A² and V=sum over ordered pairs of two-site subsets p,r of
c_p c_r c_(p symmetric-difference r) (c_empty=1).
For its physical longitudinal Perron root in the usual exponential bond
normalization, denoting the isolated plane partition function by Z_G,

    log rho = log Z_G + |G| log cosh K_vertical
              + S u² + (B+V-3 S²/2) u⁴ + O(u⁶).

Factor cosh off every vertical bond and use independent, exact planar layer
measures. With free ends each chosen interlayer subset must have even
size: each layer sees the symmetric difference of its two boundary subsets
and has spin-flip symmetry. At fourth order place four bonds on one interface
(weight B), or pairs on two. Adjacent interfaces give V, separated ones S².
With m>=1 interfaces the latter have (m-1)(m-2)/2 placements. Taking log
cancels all far placements; dividing by longitudinal length and taking
the limit gives the displayed coefficients. At u=0 the finite-section
transfer has a simple nonzero root and all other eigenvalues zero; coefficient
extraction commutes with this longitudinal limit as in round 66. At equal
couplings set u=tanh K in the expansion, keeping the plane correlations
unexpanded. This is local in u, without a uniform radius or a remainder
estimate at criticality. LayerJet67.py independently sums actual spin
transfer jets at rational horizontal bond ratio 1/2 on open 2x2 and 2x3
sections and verifies the full finite-length identities in rational arithmetic.

Shell67.lean verifies the rational generating-function reduction, the final
coefficient collection, the finite-depth fourth-order log cancellation,
and the marked-bridge enumeration for d=1 through 8. General graph support
classification, cancellation involution, nested-mark bijection and the full
physical layer expansion are written proofs, not an end-to-end Lean theorem.
All new Lean checks passed. Next resolve the unsigned planar chord/cycle
cancellation for arbitrary d and compare its derivation with the planar
correlation expression; test the next connected vertical interface contribution.
The original isotropic infinite 3D Ising solution is still unresolved.
