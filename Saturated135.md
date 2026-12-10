# A sharp coefficientwise modulus for the quartic local-spin trial

We consider the homogeneous zero-field simple cubic Ising model and
write $z=\tanh K$. Set $D_X=\sum_{F\text{ even}}z^{|F|}$ in a finite free
box or torus and take $G=\lim D_X^{1/|V(X)|}$ coefficientwise. The physical
partition function per site has the elementary factor $2\cosh^3 K$ multiplying $G$.
The motivation is the arithmetic determinant reduction in Li et al.,
[section 4.3](https://arxiv.org/html/2612.02396v1#S4.SS3).

## A specified trial with no fitted parameters

At each site, expand the moments of one symmetric sign into partitions of
labelled incidences. Its second, fourth and sixth cumulants are (1,-2,16).
A selected edge occurs at most once. No vertex can therefore see a higher
moment. At degree four there are three pairings and one four-block. At degree
six there are fifteen pairings, fifteen pair-plus-four partitions and one
six-block. The full local weights at degrees 0,2,4,6 are all 1. Suppress the
six-block and retain every pair and four-block with its actual weight. Now the
four weights are (1,1,1,-15). Define

    D_X(s) = Σ_F s^{N₆(F)} z^{|F|},     G(s) = lim D_X(s)^{1/|V|}.

The sum runs over even subgraphs and N₆ counts vertices of degree six. The
physical unit is G(1), and the quartic trial is G(−15). This is a signed
finite-range vertex model. Its formal coefficients are well defined: in the
logarithm disconnected edge supports vanish by factorization, and every
bounded-degree connected coefficient stabilizes in large boxes. For integer
s the bulk unit has integer coefficients. Indeed take a first backward
difference in each of the three box lengths of log D_X. For any connected
edge monomial of bounded support, this leaves precisely one translate per
shape once all box lengths exceed its diameter. Exponentiating turns the
three differences into a product/quotient of eight constant-one integer
polynomials, hence yields integral stabilized coefficients.

## Eightfold divisibility at a marked site

In the finite centered free cube [-R,R]^3 let M be the enumerator of even edge
sets F containing all six edges at the origin. Then every coefficient of M is
divisible by 8. For a fixed total edge count, apply Burnside's lemma to the
group of eight coordinate sign flips.

* A flip of two coordinates fixes the remaining coordinate axis. At each
  axial site the four transverse incidences occur in pairs, so the incoming
  and outgoing axial edge have the same occupancy. An occupied axial bond
  at the center would propagate out of the box.
* Full inversion pairs all edges; no lattice edge has its midpoint at the
  origin. In the quotient multigraph every vertex away from the origin has
  even degree, whereas the saturated origin has degree three. This violates
  the handshaking lemma.
* For reflection in z=0, a fixed edge set consists of an even planar graph P
  and the reflected double of an upper-half edge set U. U includes vertical
  edges from height zero to one. It has even degree above the plane, with no
  condition at the plane. At plane sites transverse incidences occur in pairs,
  so these two choices are independent. The marking forces the four planar
  edges at the origin into P and the upward edge into U. Reflection in an
  in-plane coordinate axis acts freely on these P by axial propagation.
  Quarter-turn about the vertical axis acts freely on U: its half-turn would
  force the marked vertical edge to continue upwards at each positive height.
  Thus each fixed size pair (|P|,|U|) occurs a multiple of 2·4 times.
  Summing over |P|+2|U|=n gives a multiple of eight. The other two plane
  reflections follow by cubic symmetry.

All seven nonidentity fixed-set counts are divisible by eight. Burnside's
formula gives the same divisibility for the identity fixed set. The quarter
turn uses equal weights for its two transverse directions; the assertion here
is on the isotropic specialization by total edge count.

## Transfer to the bulk unit

For each fixed degree d, take an odd side length L>2d+3 for the cubic torus.
Let M_o/D denote the physical single-site saturation weight, normalized by the
unmarked polynomial at s=1. Its expansion through degree d agrees with that
in the centered free cube of radius greater than d. To see this, first use a
different variable for every edge. To find a monomial with support S, turn off
all edges outside S. If S has a component detached from the origin, its entire
partition factor cancels in the ratio; if the six star edges are missing, the
numerator vanishes. Thus every contributing monomial is supported within
distance d of the origin. This argument is coefficientwise and does not
require control of long-distance correlations. Since the centered numerator
is divisible by 8 and its denominator is an integral series starting at 1,
the torus M_o/D is divisible by 8 through degree d.

On the torus ((-15)^s=1-16s\pmod {256}). Summing and normalizing gives

    D_X(−15)/D_X(1) ≡ 1 − 16 L³ M_o/D_X(1)  (mod 256).

Hence the ratio is 1 modulo 128 through degree d. The constant-one L³-th
root of each polynomial exists over the 2-local rationals because L is odd.
Reduction commutes with the root recursion. Over Z/128, if two such series
have equal L³-th powers to degree d, their difference is divisible by z^(d+1):
the geometric cofactor of the difference of powers has invertible constant
L³. Pass to the stabilized coefficients. The conclusion at every degree is

    G(1) − G(−15) ∈ 128 z¹² Z[[z]].

## First two coefficients, including sharpness

After removing the six star edges, the remaining boundary consists of the
six axial neighbors. They lie in one bipartition class. A finite graph with
this boundary admits an edge-disjoint decomposition into three simple paths
between paired odd sites and even cycles (split closed trails into cycles).
Each path has even length at least two and each cycle has length at least
four. Thus total degree is at least twelve. At twelve all three paths have
length two. Opposite neighbors cannot be paired after deleting the origin;
perpendicular neighbors have precisely one allowed intermediate vertex.
Different allowed pairs have distinct intermediate vertices. A perfect
matching avoiding the three opposite pairs on six directions has 8 choices.
Only the central site has degree six. All eight graphs have directional powers
(4,4,4). Their density is eight per site. The first physical-minus-trial term
is +128 z¹², so replacing 128 with 256 fails. At fourteen the remaining paths
have lengths (2,2,4) in some order. Saturated135.py enumerates and deduplicates
the resulting physical edge sets, giving 216 in the infinite lattice, each
with a unique saturated center. Each permutation of (4,4,6) has count 72.
There is no correction to these two coefficients from the logarithm or
normalization because the first unmarked nonconstant monomial has degree four.
Therefore the z¹⁴ difference is +3456.

With the published Ising unit coefficients 24853 and 329334 at degrees twelve
and fourteen, the quartic unit values predicted by this count are 24725 and
325878. A centered finite cube of side three has fewer fourteen-edge graphs
than the infinite lattice, since some length-four detours leave the box.

## Spin products and the nearest-neighbor energy

For any finite set A of marked sites, the physical numerator has boundary A.
Insert one extra sign at each marked site before taking its local moment.
Every surviving effective degree d_F(v)+1_A(v) is even and at most six. The
quartic table therefore gives every physical spin-product numerator modulo 16
on every finite cubic subgraph, with independent edge activities allowed.
Both unmarked denominators have constant term one, so normalized correlations
agree modulo 16 too.

For a nearest-neighbor pair there is a sharper isotropic energy estimator.
Differentiating the actual finite-volume spin partition sum in K counts
each undirected bond once. In the homogeneous bulk there are three bonds
per site. Thus for the true adjacent-pair correlation C and the estimator C₄
defined by replacing G with the quartic unit in this energy formula,

    C − C₄ = (1−z²)/3 · (G/G₄)'/(G/G₄).

Every sufficiently low-degree coefficient can be evaluated in a bipartite free
box. Both units contain only even powers, as does their ratio. Since G/G₄
starts with 1 and all its nonconstant coefficients are divisible by 128, its
derivative is coefficientwise divisible by 256. Division by three preserves
this congruence over the 2-local integers. Both energy series are integral:
the multivariate unit has integral coefficients by the eight-box argument,
and its isotropic derivative is three times its partial derivative in one
selected axis evaluated on the diagonal. The first difference is
512 z¹¹ + 15616 z¹³. The second coefficient is 256 modulo 512, so 256 is
sharp. This bound applies to the energy estimator. Direct insertion of two
spins into the quartic model defines a different trial observable.

## Restoring the omitted vertices

Expand the bulk unit in a marker h about the quartic model, writing
G(−15+h)=Σ h^m B_m(z). The physical specialization is h=16. This is
coefficientwise finite. A graph with s saturated centers has at least 3s
edges by summing their degrees, so the z^n coefficient of each finite-box
unit polynomial has marker degree at most floor(n/3). Inverting a
constant-one series and taking the mixed product of eight boxes preserve this
support bound. The integer series B_m can thus be used at every fixed
arithmetic precision: the first k terms give the unit modulo 16^k.

For any prescribed set of centers, take the union M of all required incident
edges, counting a shared edge once. Removing M is a weight-preserving
bijection up to the fixed product of its edge activities: the remaining edge
set has source equal to the odd-degree vertices of M. MarkedSource135.lean
proves the exact finite weighted sum identity for any mandatory edge set,
including nonuniform weights.

The first term missed by B₀+16B₁ is 3072 z¹⁸. For two adjacent centers,
the mandatory set contains eleven edges. Its ten odd sites must be paired by
residual paths. Eight side sites come in four vertically adjacent pairs; the
two outer axial sites are separated by three steps in the full lattice and
the three-step path is blocked. If the outer sites are paired to different
sites, each path has length at least two, requiring at least 2+2+3=7 extra
edges. Equality forces them to use the same lateral direction so the
remaining three vertical pairs can be joined by single edges. There are
four directions and a unique allowed path for each end once the direction
is chosen. These graphs each have just two saturated centers.

For separation two the centers have the same sublattice color, twelve
mandatory edges and at least eight odd neighbors, all of the opposite color.
Completion needs at least eight further edges. For separation three there
are twelve odd neighbors, giving a lower bound of six further edges that
cannot be attained: a neighbor pointing away from the other center has no
adjacent odd site. For separations at least four all twelve odd sites are
separated by at least two steps. Hence only adjacent pairs contribute at
eighteen. There are three undirected nearest-neighbor pairs per bulk site,
so [z¹⁸]B₂=3·4=12. Products of two separate single-center graph terms start
at degree 24, and no eighteen-edge graph here has three saturated centers.
This proves the stated difference 16²·12. SaturatedPair135.py independently
checks all relative offsets of length at most three using shortest paths
and minimum-weight perfect matchings in the punctured lattice. A separate
blind check in the user's open DeepSeek Harness desktop dialogue on
2026-12-03 returned eighteen and four without being given those values.

## What is checked

Saturated135.lean uses mathlib's Burnside theorem and formal-power-series
inverse. It certifies local and product weights, the congruence for any
admissible marked count, parity propagation on an axis, the two-by-four
fixed-set count, the Burnside divisibility step, the eight matchings, and
modular root extraction at finite precision. SaturatedReflection135.lean
proves the planar/upper marked bijection on actual cubic bonds, its grade
identity in centered boxes, and the fixed-point exclusions for the two
factors. SaturatedSpin135.lean verifies the derivative gain and the local
source degree bound. The remaining links include the global finite group
action on each grade, the inversion quotient, and the spatial stabilization
argument. The result fixes the
low seven binary digits coefficient by coefficient relative to a specified
quartic model; evaluating that model in closed form and resumming its saturated
defects in characteristic zero are open in this calculation.
