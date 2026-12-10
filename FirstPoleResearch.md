# First cyclotomic residues for the open square cross-section

Source conventions are those of [2612.02396v1, Appendix A](https://arxiv.org/html/2612.02396v1#A1). Write q = tanh² K₁ and let y be the common transverse edge activity. The bulk reduced pressure is Σ Tₙ(q)y²ⁿ. The normalized coefficient at a primitive r-th root ζ is the limit of (1−qʳ)T₂ᵣ₋₁(q), not the ordinary complex residue.

## A symbolic transfer calculation

`python -B FirstPoleTransfer.py --order 3` computes the vacuum eigenvalue series with empty-state coordinate one. In each degree the empty row determines the eigenvalue coefficient; nonempty rows are solved by division by 1−q^{|S|/2}. Every edge subset is used and each crossing pattern keeps its full multiplicity. The rational-function computation uses exact arithmetic over QQ(q); the logarithm is computed via Euler differentiation. The four-box difference (A.3) extracts the required directional bulk coefficients. Independent graph directions are counted before symmetrizing.

    R30 = q(q⁴−2q³+10q²+3)/(3(1−q)⁵)
    R21 = (q⁶+54q⁵+293q⁴+472q³+293q²+54q+1)/((1−q)⁵(1+q))
    T3  = 2(R30+R21)

At q=−1, (1−q²)T₃ → 1. The order-four run gives (1−q²)³T₄ → 17. At the original physical isotropic high-temperature point these are expansion coefficients before the substitution q=y².

## Tree counting and interference

In the first-pole formula (A.7–8) only all-odd spanning trees of 2r occupied sites contribute. Trees on the open square lattice have degrees 1 and 3. Starting from a horizontal or vertical edge and attaching two new leaves to a former leaf generates every such tree. For the reverse direction, terminal vertices of the induced tree of degree-three vertices have at least two leaf neighbors. Delete two such leaves to reach the previous grade. Enumeration identifies translations only and deduplicates edge sets before aggregating supports.

At r=2 the unique shape is a three-arm star. The sum over ordered partitions (A.4) equals 1−3+3/2=−1/2. Each star is induced, so its squared contribution is 1/4 with no off-diagonal term. For L,M≥2 the total star count is 2(L−2)(M−1)+2(L−1)(M−2). Its four-box difference, divided by four and taken above the stabilization size, is one. Equivalently the four translated orientations contribute 1/4 each.

| r | Translated trees | Supports | Sum of squared support multiplicities | Normalized bulk coefficient at principal root |
|---:|---:|---:|---:|---:|
|2|4|4|4|1|
|3|18|18|18|32/9|
|4|76|76|76|19|
|5|372|364|388|(360+28φ²)(16/25)²|

Here φ=(1+√5)/2. At r=5, 328 supports have one path-shaped internal tree, 28 have one branched internal tree, and 8 have two path-shaped internal trees. The exact products (A.5) in QQ(ζ₅) yield a=16/25 for the path and φa for the branched tree. The diagonal part is (344+28φ²)a². Interference adds 16a²=4096/625.

`python -B FirstPoleTrees.py` reproduces the integer counts. `python -B FirstPoleFive.py` computes the cyclotomic products and also checks the ten-site support X={0,1,2}² ∪ {(0,3)} by an independent direct transfer. All induced edges and all 512 even port states are included. The two tree amplitudes independently sum to 9 modulo 11 via the ordered-partition dynamic program. The direct transfer at q=14, a lift of the primitive fifth root 3 modulo 11 with v₁₁(1−q⁵)=1, gives the normalized order-18 coefficient 5 modulo 11, agreeing with (9+9)² rather than 2·9² ≡8. For extraction at q=14, the possible transfer denominators 1−q^k with 1≤k≤5 have no other vanishing factors modulo 11. All lower-order eigenvalue coefficients were observed integral at this lift, so passing to log at the first pole does not alter the normalized test in characteristic zero. The mod-11 test is a check at this lift, with no claim that a single numerical lift proves local rational regularity.

## Evidence boundaries

The same interference persists for every r≥5. Fix the two-tree support X above. Starting with terminal (0,3), at each step j=3,4,... add (0,j+1) and ((−1)^j,j) to the current tip (0,j). FirstPoleTail.lean verifies, at arbitrary indices, all possible spine/tooth adjacencies and their contacts with the original square. Consequently all added edges are bridges; restriction to the original support and adjoining the forced edges are inverses on all-odd spanning trees. Every old tip gains two edges, all remaining old degrees are unchanged, and new terminal degrees are one. The two original trees persist at every r. Formula (A.6) at the principal root then gives two strictly positive ordered cross contributions. Since each trivalent factor has absolute value at least sin(π/r)/2 and each tree has r−1 trivalent vertices, their sum on this support is at least 2(sin(π/r)/2)^(2r−2). This bound is on a cyclotomic coefficient, not on a physical critical-point observable.

FirstPoleAlgebra.lean checks the numerator and normalized-rational algebra of T₃, the star-amplitude arithmetic, the rectangle mixed difference, and the double-support correction arithmetic (nine theorems). Lean 4.8.0, standard imported axioms only. Python computed the tree classification, finite transfers and rational coefficients. The inference from trees to an arbitrary-section/bulk residue invokes the v1 paper. A full Lean derivation of that inference or the 512-state computation remains open. The physical full-temperature isotropic solution remains open here.

## Exponential support multiplicity

For m≥1, place the ten-site gadgets X_i=X+i(−2,4), 0≤i<m. The north tip (0,3) and the east corner (2,0) of the unshifted gadget are leaves in both certified finite trees printed by FirstPoleFive.py. Join the north tip of block i to that east corner of block i+1; in block-i coordinates the latter is (0,4). Add pendant sites (1,3) and (1,4) with one horizontal edge each to these two bridge endpoints. Distinct copies have disjoint four-row bands. Within any band the upper pendant occupies a vacant site (1,3) and the lower pendant (from the previous join) occupies (3,0). Thus no sites are identified. The selected graph is a tree: each step joins two disjoint trees by one edge and adds two leaves. Both attachment vertices gain two edges; all degrees stay odd. Although some unused edges of the ambient square grid may connect pendant sites to other sites, a spanning tree need not include them. The support is independent of the m local binary choices. Its cardinality is 10m+2(m−1)=12m−2. Distinct choices differ on an internal edge of at least one block.

For general r≥5 take m=floor((r+1)/6), append r−(6m−1) pairs of leaves above the last north tip, and obtain a 2r-site support with at least 2^m all-odd spanning trees. Formula (A.8) implies at least 4^m−2^m positive ordered cross terms on this one support at the principal root, each at least (sin(π/r)/2)^(2r−2) by (A.6). This counts tree histories and does not bound the dimension of any algorithm that sums them symbolically. The general block construction is a mathematical deduction; no end-to-end Lean count is claimed.

FirstPoleTail.doubleGadget verifies the two explicit base edge sets directly by kernel reduction (no axioms): each edge adds a fresh site from a previously reached site, every edge is a square-grid nearest-neighbor edge, both trees cover all ten sites with only odd degrees, both attachment sites have degree one, and the trees differ on the first vertical edge. Its disjointBands and blockSize theorems check the disjoint row ranges and the site count for arbitrary r.
