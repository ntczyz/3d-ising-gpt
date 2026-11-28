# Round 74 — two layers, one shared interface

With free edges and zero field let c_A denote the correlation on one plane. For independent planes the normalized interface factor is M(u)=sum_A u^|A| c_A². Put x=u². If all coupled sites lie on one face, the boundary Pfaffian theorem and the principal-minor expansion give M(u)=det(I+uK), with K the skew matrix of cyclically ordered pair correlations.

On the open 3×3 square the leading scaled polynomial is 1+12y+52y²+96y³+68y⁴=(1+6y+8y²)²+4y⁴, y=t²u². The eight-site ring around the center contributes the extra four. This is a restriction on a candidate independent-mode reduction of one interface. The original three-dimensional analytic solution remains open in this project.

## Exact finite-temperature counterexample

At t=tanh(K_parallel)=5/23, Interface74.lean enumerates the 4096 edge subsets of the 3×3 grid, accumulating by odd-degree vertex set. For each group the integer weight numerator is the sum of 5^k 23^(12-k). Squaring and summing according to source cardinality gives the coefficients of M in x=u², divided by the constant coefficient. Interface74.py independently sums actual spin weights. For any real four-mode product the quartic invariant 4I³−J² equals 27 times the squared Vandermonde after normalizing the constant coefficient to one. Its true sign is strictly negative here. A real skew-matrix determinant det(I+uK) would yield precisely such a product, with parameters independent of u. Even allowing arbitrary real parameters fails. Finite temperature single-point enumeration and the invariant sign identity have been run through Lean 4.8. No obstruction is asserted for an ansatz restricted to the diagonal u=t, or one with extra sectors.

Temperature74.py enumerates the source polynomials symbolically, retains t, and obtains a degree-128 invariant. Substituting t=(10+11v)/(50+50v) and clearing its positive denominator gives strictly negative coefficients, including both endpoint coefficients. This certifies negativity throughout [1/5,11/50] using Python exact integer arithmetic. The interval calculation has not been ported to Lean.

## Connected correction to the next interface

Let S and B be the sums of squared two- and four-spin correlations on a plane; D is the six-spin analogue. The x³ coefficient of log M is D−SB+S³/3. For two successive interfaces, let F be the conditional one-interface factor given the middle plane. Independence of the outer planes gives M3=E F² and M2=E F. For i,j in {1,2,3} put Cij=sum c_A c_B (c_(A xor B)−c_A c_B) over |A|=2i, |B|=2j. The x⁴ coefficient of log M3−2log M2 is C22+2C13−4S C12+(3S²−2B)C11−C11²/2. Interface74.py checks this on the true open 2×3 three-plane slab at t=5/23. The same script also checks the cofacial determinant on 2×3 and 2×5 using the spin sum.

The published common-face Pfaffian identity supplies the planar input. Its sum over principal minors gives the cofacial determinant for every open 2×W section and every finite coupling on the plane; this general planar theorem was not re-formalized. The present computation tests a single physical interface, not the spectrum of arbitrarily many coupled layers. A promising candidate is to retain a disorder-path sector when inserting the central spin. See HistoricalAudit74.md for literature and assumptions.

## Reproduction and first diagnostic

Run Verify34.ps1 with module list Connected73,Interface74 using the existing Span72 dependency; also run python Interface74.py and python Temperature74.py. On the initial build, importing the umbrella Mathlib module failed because this local cache lacks Mathlib.olean. Importing the already compiled Connected73 dependency fixed the first error and the resulting parser diagnostics disappeared without altering the theorem statements.
