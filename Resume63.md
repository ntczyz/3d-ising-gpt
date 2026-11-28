# Round 63. Checkerboard elimination with both vacua forbidden; a spectral envelope

Use reduced weights 1,q with q=exp(-2K) in (0,1). Keep the white columns of
a bipartite section fixed. Start at a uniform slice and end at a prescribed
uniform slice. At an interior time an excluded *full* vacuum is possible
only if all whites agree; then exactly one hidden configuration is forbidden.
List the possible times j in order, including the endpoint. Define Uij as
the transfer from that specified vacuum at i to the one at j, with unrestricted
interior. It includes visible vertical factors only for steps i+1 through j,
and likewise all spatial factors at arrival, avoiding duplicate endpoint
weights. With no black-black edge Uij is a product of scalar matrix elements
of two-state black-column propagators. For a black vertex with d neighbors,
f of which are minus on arrival, its transfer is

    [[q^f, q^(1+d-f)], [q^(1+f),q^(d-f)]] .

First-hit weights satisfy Fj=U0j-sum_{0<i<j eligible} Fi Uij. Partition every
path by its earliest hit; rank-one pinning splits the interval there. This
identity treats arbitrarily many overhangs, even touching ones, exactly.
All Uij can be extended forward from each eligible i, at most O(r n²)
two-state operations for r hidden columns and n time steps (bounded degree,
precomputed fields). The recurrence costs O(n²). Summing the endpoint Fj
over white histories gives the diagonal or cross first-return coefficient;
its generating function feeds precisely the even-root equation of round 61.
This is still exponential in the remaining white histories. No uniformly
convergent truncation near criticality is inferred.

## A cross-width rule that actually closes on one subfamily

When whites stay plus throughout, r black columns with identical degree d
share a constant transfer M (h=q^d). Its eigenvalues u>v>0 are the roots
of X²-(1+h)X+h(1-q²). Pinned return (M^n)00 = a u^n+b v^n, where a+b=1
and au+bv=1. Both coefficients are positive: the characteristic polynomial
at 1 equals -h q², so v<1<u. With G_r(x)=sum_n ((M^n)00)^r x^n,

    G_0(x)=1/(1-x),    G_{r+1}(x)=a G_r(ux)+b G_r(vx),
    F_r(x)=1-1/G_r(x).

Here F_r is the strictly positive-length first-return generating function in
this fixed background (r>=1). This is a nonlinear cross-width recurrence for F
via a two-dilation *linear* update for G. For r identical columns the poles
of G are the r+1 distinct reciprocals of u^(r-j)v^j, with nonzero binomial
weights. Thus increasing rational degree coexists with a fixed functional
rule. Different constant fields allow adjoining each column with its own
u,v,a,b. The proof is coefficientwise and retains the physical q.

Counting minus white sites alone fails for inhomogeneous backgrounds.
Take a 4x4 periodic square with endpoints all plus and a single mixed
white intermediate slice bearing two minus sites. If j counts their common
black neighbors the weight is q^4 A0^j A1^(8-2j) A2^j with
A0=1+q^6, A1=q+q^5, A2=q²+q⁴. Relative to (0,0), a second site at
(2,0) has two common neighbors, at (2,2) it has none. A0 A2-A1² =
q⁴(1-q²)²>0. The endpoint weight already distinguishes the placements for
every finite positive K. A rule using richer joint fields is still possible.

## All histories and a fixed algebraic upper envelope for the actual root

For a simple 4-regular bipartite transverse graph G (in particular open-time
square tori of even side lengths >=4), view an entire longitudinal history
as one spin with positive vertex weight m(h) for its vertical bonds. An edge
contributes q to the power of the number of time mismatches. Sum the black
histories first. Normalize each white history independently by m/M, where
M=sum_h m(h). The resulting product has one local function f per black
vertex, depending on its four neighboring white histories. Integrate each
white coordinate by four-factor Hölder. Each variable occurs exactly four
times; keep each factor accumulated as a fourth root of its integrated
fourth power. This gives E prod f <= prod (E f^4)^(1/4).
After restoring normalizations each fourth moment closes exactly on four
black replicas sharing the same four white neighbors:

    Z(G x P_n) <= Z(K4,4 x P_n)^(|G|/8).
    rho_G^(1/|G|) <= rho_K4,4^(1/8).

Both Z and rho use reduced bond weights. The second statement follows by
positive free-end Perron asymptotics. This is the weighted bipartite
homomorphism/Hölder principle applied to the spins-as-histories section, not
a new general extremal theorem. See Galvin and Tetali,
https://arxiv.org/abs/1206.3160 . No extremal identification of the genuine
cubic spectrum with K4,4 is implied. The comparison section is algebraic:
compress its true Perron state by the counts of minus spins on both sides,
interchange of colors and simultaneous complement, leaving 9 orbits.
For incoming (i,j) and outgoing (k,l), transverse cost is k(4-l)+l(4-k)
and vertical cost is the Hamming distance. These furnish the exact matrix
over Q[q] by summing an orbit, without any trial-state assumption.

At q=9/14, an illustrative fixed temperature, 2.8249830163<rho_K4,4<
2.8249830165. Envelope63.lean checks both Collatz inequalities on EACH of
the 256 full rows with an explicit positive rational witness; Python
independently obtains it from the 9x9 matrix. Only the upper endpoint
passes through the comparison to the cubic section.

Renew63.lean checks first-hit splitting at any length in a noncommutative
ring, the constant-column transfer recurrence, the two dilations for all
finite coefficient prefixes and the strict mixed-background difference.
Renew63.py checks all 512 white histories for each choice of pinned endpoint
on 2x3 with four steps, using independent full-spin and renewal contractions.
Base-2^20 encoding tests the full polynomial since its positive coefficients
are bounded by 64³. Each endpoint admits 62³ full paths. General Hölder,
the history-to-matrix identification, Perron limits and rational-pole
inference are written proofs. Both Lean modules compiled without diagnostics.
Next: quantify the Hölder loss through differences between the four
conditional neighbor histories, while preserving the two-dilation rule
where equality holds. Full three-dimensional analytic solution remains open.
The comparison first loses information already at high-temperature order four. Write t=tanh K; bond-normalization terms cancel per site by equal degree. The longitudinal plaquettes contribute two per site in both tubes. In the transverse plane K4,4 has 36 squares on eight sites, versus one per site on an even torus of sides >=6 (each length-four loop is a unit square). Thus the difference of the normalized log Perron roots, envelope minus physical, begins with (7/2)t^4 + O(t^6) for each such fixed section. Envelope63.lean independently counts both K4,4 and the 6x6 torus by opposite-corner pairs. This gives an explicit target for any correction intended to make the compression exact.
In the added square count, the first build inferred a comparison on Prop, which has no executable instance here. Explicit decide on the two integer comparisons generated Bool and the same count then compiled.
