# Symbolic fifth- and sixth-order transverse jets

These files use the same conventions as FirstPoleResearch.md. For total transverse squared degree n=j+k≤6, the JSON gives the exact QQ(q) rational functions R[j,k] from the four-box difference in Lemma A.2 of arXiv:2612.02396v1. Every numerator or denominator array runs from the constant coefficient upward. Normalization satisfies F(q,y1,y2)=Σ R[j,k](q)y1^(2j)y2^(2k). Rectangular axis symmetry gives R[k,j]=R[j,k].

## Computation

For each rectangular box, fix the empty coordinate of the eigenvector v to one. The diagonal transfer entries are q^k with k=|S|/2. Put D=lcm(1−q^k, 1≤k≤floor(LM/2)), up to sign. For a bidegree with total **edge** degree d, the vector coefficient can be carried with common denominator D^d and the eigenvalue coefficient with denominator D^(d−1). This follows inductively from the empty row and the scalar division by 1−q^k in every other row; the product of an old eigenvalue coefficient of degree i and an old vector coefficient of degree d−i already has denominator D^(d−1). Each transverse edge toggles its endpoints for the corresponding activity. The program multiplies these transfers one edge at a time as a bivariate jet, retaining only states that can be reached with the expended edge budget and can return to the vacuum with the remaining edge budget. Logarithmic coefficients follow from lambda E(log lambda)=E(lambda) for the bivariate Euler derivative E.

No symbolic interpolation or fitted poles are used. The degree-three output matches FirstPoleTransfer.py, which computes directly with rational-function coefficients. A separate reflection-symmetric edge-orbit implementation produced byte-identical JSON through n=5 as an internal check. The n=7 optional run was stopped to limit memory use and produced no dataset.

If using the local Windows installation, set PYTHONPATH=E:/Temp/ising-flint-134 and run from the ising3d directory:

    python -B CyclotomicJet134.py --order 6 --json CyclotomicJet134-order6.json

Required libraries: python-flint 0.9.0 and SymPy; no additional C-drive library installation was used.

## Checks and conclusions

At r=2, pole orders of T3,T4,T5,T6 at q=−1 are 1,3,5,7 with respective coefficients 1,17,802,58983 after multiplication by the corresponding power of (1−q²). At r=3 the first two T5,T6 pole orders are 1,3 with coefficients 32/9 and 1984/27 after multiplication by the corresponding power of (1−q³), viewed modulo q²+q+1. The ratio of those coefficients is 62/3.

CyclotomicAlgebra134.lean verifies the evaluations of the denominator-cleared n=5,6 numerator identities at q=−1 and at q²+q+1=0. All four theorems were compiled in Lean 4.8.0 with only standard axioms. The Lean checks do not independently reconstruct the finite-box transfer operation or the four-box stabilization theorem. These outputs are finite transverse-order information, kept exact in the longitudinal q.
