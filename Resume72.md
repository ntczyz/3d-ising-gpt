# Round 72. Sum the longitudinal span at each excess order in the physical Ising model

Use a finite square-lattice section with N sites. The isolated layer has
t=tanh K_parallel, moments c_A; vertical u=tanh K_vertical and x=u².
Let M_n be the normalized partition of n planes with free ends from
round 70 (M_0=M_1=1). Define D_d=log M_(d+1)-2 log M_d+log M_(d-1)
for d>=1. The sum through d is log(M_(d+1)/M_d), tending to log lambda
for the actual normalized longitudinal Perron root. In a linked expansion
D_d retains exactly clusters with longitudinal support of span d: a shorter
span b has n-b placements in n planes when n>b, eliminated by the second
difference. Write h_(d,e)=[x^(d+e)]D_d. We first sum over d at fixed e.

## Exact interval representation

Select an even source A on each interface with factor x^(|A|/2). Adjacent
planes supply c_(A xor B); the endpoints are empty. Expand each internal
link as c_A c_B + Gamma_AB where Gamma_AB=c_(A xor B)-c_A c_B.
Every term is a family of disjoint intervals of nonempty sites connected
inside each interval by Gamma links; consecutive intervals may be adjacent.
Their weights are products, with endpoint factors c and the indicated site
powers of x. A singleton carries c_A². This is an exact finite hard-rod
partition function (incompatibility is a shared interface). Expansion of
the log has the usual connected overlap-graph weights: for a labeled list
of k rods sum (-1)^|edges| over connected spanning subgraphs of its overlap
graph and divide by k!. This also follows by expanding the pairwise
compatibility indicators and using the exponential formula; repeated rods
are allowed in the log.

## Two explicit length generating functions

For pairs p let v_p=c_p, C_pq=Gamma_pq, S=v^T v. For quadruples b let
w_b=c_b and E_bp=Gamma_bp. For a length marker z define R=(I-z C)^(-1),
y=Rv, F=z v^T y. Then

    sum_(d>=1) h_(d,0) z^d = F,
    sum_(d>=1) h_(d,1) z^d =
      z ||w+z E y||² - (F-z S)²/z - S z (||y||²-S) - z S²/2 .

Squared norms here denote bilinear sums of squares in formal power series.
At minimum weight there is one rod and all its sources are pairs. At one
extra order a single rod can have one four-site source. Summing its two
ends and both possible pair tails gives the first square in the second
formula. Otherwise two pair-only rods overlap at exactly one interface.
If both lengths are >=2 there are two possible relative positions; if
one is a singleton and the other has length b>=2 there are b. Two identical
singletons give the factor 1/2. Combining these with the log minus sign
gives the three subtractions, using z dF/dz = z ||y||². To evaluate their
contributions to log lambda at physical x take F(x) and x times the second
generating function at x.

For every FIXED excess e on a finite section the length series is rational,
with denominator dividing det(I-z C)^(e+1). Indeed a connected cluster
has at most e+1 rods (each rod after the first in overlap order costs one
repeated site). The total interface grade summed over covering rods is
one at all but at most e positions. Removing these exceptional sites
leaves at most e+1 ordinary runs. Within such a run there is just one
rod of pairs; it cannot change identity across two adjacent ordinary
sites since no rod could then span that cut, contradicting connectedness.
Record the exceptional source sizes and incidences, the rod labels,
and which intervening runs have positive length. There are finitely
many skeletons at fixed e and finite section. The overlap graph stays
fixed as the lengths of positive ordinary runs vary, so every such sum
uses one pair resolvent per run. Adjacent source symmetric differences
use moments on at most 2e+4 sites. This is a bound on pole locations and
orders at fixed excess, not a bound on the growth of skeleton counts
as e tends to infinity.

## Width-independent convergence for the pair propagation

The Griffiths and Lebowitz inequalities give
0<=C_{ij,kl}<=c_{ik}c_{jl}+c_{il}c_{jk} for unordered distinct-site pairs.
Shared sites also obey the bound directly using sigma²=1. Thus the row
sum is at most chi², chi=max_i sum_j c_{ij}. By symmetry the spectral
norm is at most chi². References:
https://doi.org/10.1007/BF01646608 and
https://www.unige.ch/~duminil/publi/2016EMS_proceedings.pdf .
For degree at most four, each high-temperature graph with sources i,j
contains a self-avoiding path between them. Remove such a path; the
remaining even subgraph sums to at most the ordinary even partition.
The number of length-n nonbacktracking paths starting at i is at most
4*3^(n-1), so chi <= (1+t)/(1-3t) for t<1/3. Also S/N<=(chi-1)/2.
In the isotropic case t=u this proves convergence of the length sum
of each fixed-excess series throughout 0<=t<sqrt(5)-2, with a pole-free
radius uniform in section size. At q=9/14 one has t=5/23 and the pair
propagation factor x||C||<=(35/46)^2. The leading shell has a width-
uniform geometric tail per site, bounded after length D by
x (chi-1)/2 * (x chi²)^D/(1-x chi²).
The common pole-free disk does NOT bound the per-site amplitudes of higher
excess shells uniformly in width, or justify summing over e to infinity.
In particular this does not prove analyticity of the bulk 3D model there.

## Numerical and formal checks

At isotropic q=9/14 the open 2x3 leading shell sums to
0.02108699085345451; the next shell contributes -0.000125687281246706.
Their sum 0.02096130357220780 differs from the direct normalized log Perron
value 0.02096146620310121 by about 1.63e-7. This is a comparison at one
finite section, not an error bound inferred from the first two corrections.
Span72.py compares with independent true-spin slab expansions in exact
rational arithmetic through span six on 2x2 and span five on 2x3 and
evaluates the two resolvents exactly before decimal display. Initial Python
comparison accidentally promoted an empty sum divided by k to float; using
a rational additive identity restored exact agreement. Span72.lean verifies
the positive row-bound summation, isotropic parameter inequality, sample
propagation factor, overlap cardinality arithmetic and two actual 2x2
planar-covariance coefficients. The general linked-cluster combinatorics,
spectral row bound application and imported correlation inequalities are
written mathematics, not end-to-end Lean proofs. A Lean parser error was
an extra parenthesis, repaired without changing any formula.
Next isolate cancellations in the first-excess per-site amplitude or bound
successive excess orders. The target remains an analytic solution for
uniform cubic Ising; it has not been reached.
