# Round 69. Same-color insertions with planar matrix elements, and the first omitted channel

Use the exact Gram transfer T of round 68, and its reduced Perron value
lambda. Keep K_parallel in the planar correlations, u=tanh K_vertical.
Fix a nearest-neighbor matching M, not necessarily perfect. For any even
set P define J_P|A> = u^|A intersect P| |A xor P>. Under the polynomial
map |A> -> u^(|A|/2) sigma_A this is ordinary multiplication by
u^(|P|/2) sigma_P. Consequently the insertions commute and J_e²=u² I
for a two-site edge. Set D=prod_(e in M)(I+u alpha_e J_e). The subspace
V_m is spanned by D|P> for all even |P|<=2m. Its Rayleigh-Ritz maximum
is a rigorous lower bound at any finite K, with no iterative length
cutoff. Invertibility holds for |u² alpha_e|<1; the natural choice
alpha_e=c_e satisfies it at all positive finite K.

## Keep planarity even for far-apart and same-color sites

The exact transfer form between two columns of this basis is

    u^((|P|+|Q|)/2) E_plane[ sigma_(P xor Q)
                           prod_e (1+u² alpha_e sigma_e)^2 ].

Thus every entry uses correlations in ONE common zero-field planar model
with shifts 2 atanh(u² alpha_e) on the matching. No bond joining the two
distant insertion sites is introduced. Such correlations are even-subgraph
partition functions with sources; toggling a fixed edge set with the
prescribed boundary converts the numerator to an ordinary even sum with
inverted path weights times a known factor when the weights are nonzero.
This manipulation uses polynomial identities even if the inverted weights
exceed one. The Gram form (D^T D)_PQ factors over disjoint matching edges
into four-state local overlaps and identity on unmatched vertices. Hence
both forms are accessible without a 3D correlation oracle.

## Which coefficient does the best state inside this hierarchy miss?

For fixed finite G, let psi_empty=1. At u=0 the top eigenvalue of T is
simple and equal to 1. The eigen-equation gives
psi_A=u^(|A|/2)(c_A+O(u²)). One proof first factors u^(|A|/2) from each
nonempty row of the equation; boundedness of the analytic psi gives
psi_A=O(u^(|A|/2)), then substituting back proves the leading coefficient.
Since D^-1=prod(I-u alpha_e J_e)/(1-u^4 alpha_e²), the leading component
of D^-1 psi on U equals u^(|U|/2) times

    k_U = sum_(L subset M, union(L) subset U) (-1)^|L|
          (prod_(e in L) alpha_e) c_(U minus union(L)).

An edge only partly inside U costs at least two extra powers, and a disjoint
edge costs four extra. For alpha_e=c_e this is a joint moment with every
fully contained matched bond variable replaced by its centered value.
Writing lambda_m for the largest root restricted to V_m,

    lambda-lambda_m =
         u^(2m+2) sum_(|U|=2m+2) k_U² + O(u^(2m+4)).

Justification: D=I+O(u), so Euclidean distance to V_m divided by distance
of D^-1 psi to the coordinate subspace tends to 1 when the latter is nonzero
(upper/lower bounds by the largest and smallest singular values). The
normalized squared distance is sin² of the best angle. The Rayleigh deficit
is bracketed by this times lambda-lambda_2 and lambda-lambda_min. Both
gaps tend to 1. These estimates give the leading coefficient, and if it
vanishes give the improved order from the next coordinate. The analytic
Ritz pencil has a simple top eigenvalue at u=0. Under u -> -u, conjugation
by diag((-1)^(|A|/2)) preserves its spectrum and the true spectrum, so the
next allowed power is even. All constants may depend on G. This is a
perturbative statement about the best Ritz value, without assuming the
true vector belongs to V_m at finite isotropic coupling.

## A cancellation on the square and its explicit obstruction on 2x3

In V_1 all pair amplitudes, including same-color ones, can adjust. On an
open 2x2 square let t=tanh K_parallel. The two vertical dimer means are
c=(t+t³)/(1+t⁴), their joint moment 2t²/(1+t⁴) by enumeration of the
single square cycle. Choose different amplitudes 2t/(1+t⁴), 2t³/(1+t⁴).
Their deviations from c are opposite and cancel the sole quartet k_U
identically in t. Since there are no six-site sets, the remaining omitted
coordinate starts at u^4 instead of u² (graded parity), giving a Ritz
eigenvalue error O(u^8), at fixed K_parallel. At equal couplings u=t the
shifted weights are also admissible. This tuning makes no exact all-u
eigenvector claim.

On the open 2x3 choose the three vertical matched edges e,f,g. For a union
of two matched edges k_(ef)=Cov(sigma_e,sigma_f)+(alpha_e-c_e)(alpha_f-c_f).
The exact common even-subgraph denominator is Z0=1+2t⁴+t⁶. Adjacent dimer
energy covariances have numerator t²(1-t²)^3(1+t²+t⁴), and the two outer
dimers have numerator t⁴(1-t²)^3, both over Z0². For 0<t<1 all three
are strictly positive. Among three real deviations some pair has nonnegative
product. Consequently the quartic eigenvalue error coefficient is at least
the square of the smallest of the three covariances, for any fixed real
amplitudes. Arbitrarily choosing unequal real weights does not reproduce
the square cancellation on this graph. This rules out a particular
single-product leading-order ansatz only.

## Using amplitude branches to restore the missing directions exactly

Include the base branch and a second value of alpha_e separately for each
matched edge, leaving the other parameters fixed. Taking column differences
and using J_e²=u² I shows that their combined span is exactly D applied to
the old coordinates together with all |P xor e>, |P|<=2, e in M, for u>0
and distinct nonsingular choices. Indeed after dividing by D the new
operator is a linear combination of I and J_e with nonzero latter
coefficient. This adds every quartet containing a matching edge. On 2x3
every four sites contain one entire dimer, so 31 of 32 even coordinates
are now included after D. On larger lattices four sites on distinct dimers
are still missing. Transfer matrix elements between two branches remain
planar via their two possibly different products of shifted bonds.

## Independent checks and their scope

At q=exp(-2K)=1/2 isotropic, u=1/3, choose alpha_e=c_e. On 2x3 the
undressed-pair residual sum after applying D is 52765696/1222830961 for
the leading u^4 gap of V_1. Dressed69.py tests the prediction against
direct eigensolutions at small u. The explicit rational trial matching
the leading pair coefficients has reduced Rayleigh quotient
228229141636228516754676824/193375470074326446534617583.
Using all 16 empty/pair columns gives a certified lower bound 1.189067721;
adding the branch-generated quartets gives a certified lower bound
1.190379201. A positive-vector Collatz certificate for the true 32-state
matrix gives lambda < 1.190379263, hence the augmented lower bound is
within 0.000000062. Floating-point eigensolvers only propose the vectors:
all quoted inequalities are recomputed with exact rational arithmetic.
Old round-68 three-matching lower bound was 1.092038529 (rounded).
The high accuracy here involves almost the whole even space.

Dressed69.lean verifies the real-amplitude sign obstruction, exact
edge-subset counts and covariance factorizations on 2x3, the square
tuning identity, and the scalar algebra of the branch operation. It
compiled on the first run. Dressed69.py independently checks all pair
matrix elements by a source sum and a planar spin sum at 2x2 and 2x3.
The general variational expansion, planar representation and absolute
finite-section bounds have the distinct verification scopes above.
Next address quartets spread across four dimers without enumerating
all such subsets, e.g. by a few collective response kernels; the true
3D isotropic model and unrestricted nonexistence remain unresolved.
An additional 55-decimal direct square check for the tuned unequal amplitudes at t=1/3 gives gap ratios 263.67 and 257.90 upon halving u from 1/10 to 1/20 to 1/40, consistent with 2^8=256. This diagnostic is numerical; the O(u^8) conclusion follows from the exact cancellation and grading.
