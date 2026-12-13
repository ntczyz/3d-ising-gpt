# Failed approaches and corrections in the search for an exact 3D Ising solution

[简体中文](FAILURES.md) · **English** · [Home](../README.en.md) · [Research plan](next-187.md)

Compiled 13 December 2026, covering rounds 1–187. This review selects documented attempts that changed the direction of the project. The archive cannot reconstruct every discarded computation or compiler error.

**A recurring mistake was to assume that the quantities explaining the current step also determine the next one.** Two configurations can have the same energy and acquire different weights after transfer. A cancellation on a small cross section can leave a residual of definite sign on a wider one. Comparing only final numerical values can hide the information lost along the way.

We study the zero-field ferromagnetic Ising model on the simple cubic lattice with uniform nearest-neighbor coupling. Write $K=\beta J$, $t=\tanh K$ and $w=e^{-2K}$. Four kinds of outcomes matter here.

| Outcome | What the evidence establishes | How to proceed |
| --- | --- | --- |
| Counterexample | A formula fails on an admissible input, or two inputs with the same retained data give different outputs | Retire that formula and record the geometry and assumptions |
| Restricted exclusion | An argument gives a lower bound or an obstruction for a specified class of recurrences, truncations or representations | Keep the hypotheses attached to the claim |
| Still open | An identity holds but needs more unknowns, a larger scale or an additional theorem | Identify the missing input and keep the approach under consideration |
| Corrected | A calculation, implementation or statement contained an identifiable error | Record superseded numbers, the fix and the evidence |

Lean links point to the relevant formal results. Enumerations, physical limits and analytic continuations may require separate programs and written arguments. **An all-temperature solution remains open. The project has no general proof that all exact solutions are impossible.**

## 1. Information lost in spin elimination

### Equal energies on a tilted plane

On a periodic $4\times3$ section, configurations 9 and 10 both have triangular-lattice energy $E=16$ and the same first response $B$. Yet for $a=\tanh K$ and $b=\tanh(3K)$ their conditional variances differ.

$$
V(9)-V(10)=-2(a-b)^2(1-b^2)<0\qquad (K>0).
$$

The difference also appears after two direct transfer steps. Put $x=e^{2K}-1$. After removing a common factor, the weight of configuration 10 minus that of 9 starts at $256x^6$, with all other nonzero coefficients positive. **An exact update cannot depend only on $(E,B)$.** Order six here refers to powers of $x$. Triangular-lattice weights remain useful trial weights if the update retains enough information to distinguish these configurations. [Configurations and expansion](../connected-seam.md) · [Lean difference polynomial](../TiltedConnected.lean)

| Attempt | Evidence | Scope |
| --- | --- | --- |
| Round 11. A single cancellation test for all partitions | Among 70 ways to choose four cube vertices, 10 have no four-spin term in the effective log weight after elimination. Only the 6 square faces allow the proposed Pfaffian reconstruction of the four-point correlation from pairs. | The tests are inequivalent. Retained ports must be tested again when summed out. [Classification](../InverseCancellation.md) · [Lean enumeration](../InverseCancellation.lean) |
| Round 16. Extrapolate the ranking of two chain arrangements | At $K=0.221654626$, enabling all three-chain interfaces changes the per-site log spectral radius difference between $PPQQ$ and $PQPQ$ from about $-2.489123\times10^{-13}$ to $+1.666451\times10^{-13}$. Rational intervals certify the signs. | The ranking depends on shared sites. These values concern the specified modules and subseries. [Comparison](../Trial16Inverse.md) · [Lean local regrouping](../Trial16Inverse.lean) |
| Round 18. Retain only two endpoint correlations $c_x,c_y$ | Two insertion sites on one free $3\times2$ section start at $(0,0)$. After adding a layer, both coordinates differ strictly for every $K>0$. | This rules out a position-independent two-number update. Position, diagonal correlations or four-point terms remain candidates. [Argument](../CausalClosure18.md) · [Lean](../CausalClosure18.lean) |
| Round 75. Propagate planar four-point pairing | On a two-layer $3\times3$ section at in-plane $t=5/23$, the coefficient of the squared interlayer variable in the pairing residual is positive for all 70 boundary quadruples. | The planar formula fails under direct iteration. Auxiliary spins or a separate four-point term remain possible. [Notes](../Resume75.md) · [Lean](../Cut75.lean) |
| Round 111. Use a fixed interaction range for each boundary configuration | Two arbitrarily distant boundary sites can have a cross ratio strictly greater than 1. If no factor touches both sites, it must be 1. | This restricts configuration-wise factorizations of the specified boundary weight. Hidden layers and global summation remain possible. [Derivation and scope](../Resume111.md) |

## 2. What small sections can hide

**A direct counterexample to a uniform quartic.** Round 97 fixed $e^K=5/4$ and two columns with free boundaries, varying the tilted circumference $n$. The table gives the degree over the rationals of the minimal polynomial of the normalized leading eigenvalue.

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Degree | 4 | 7 | 16 | 32 | 84 | 212 |

Circumference 3 already excludes a uniform quartic with rational coefficients valid at this specialization. Six data points alone cannot prove unbounded degree, exclude a different coefficient field or preclude a nonlinear recurrence across widths. [Identification of the leading root](../Resume97.md) · [Polynomials](../Perron97.txt) · [Lean certificates](../Root97.lean) · [Physical section](../Physical97.lean)

| Round and conjecture | Discriminating test | What survives |
| --- | --- | --- |
| 36. The relative $t^4$ correction across two-row bands needs only the denominator $D^3$ | Including the vacuum band adds $8x^W/(1+x)$, giving the width generating function a further denominator factor $1-xz$. Here $x$ marks half the number of sources and $z$ marks width. | The enlarged recurrence survives. The original denominator fails. [Derivation](../Resume36.md) · [Pole](../Pole36.lean) |
| 51. Trees determine the specified pole coefficient of the log leading root | In the longitudinal variable $q$, extract the coefficient of $q^{2m}$ and evaluate the specified pole coefficient. The values agree for $m\le4$. At $m=5$ the prediction is $65/648$ and the full answer is $73/648$. Four rotated T shapes contribute $1/324$ each. | The planar cumulant expansion survives with the missing shapes restored. [Symbolic enumeration](../Bulk51.py) · [Check](../Resume51.md) |
| 87. Collective excitations depend only on the planar energy $s=2\cos p+2\cos q$ | Both $(\pi,0)$ and $(\pi/2,\pi/2)$ have $s=0$, yet the eighth-order coefficients of the normalized odd band differ by $-96$. | This excludes dependence on $s$ alone at each momentum. Equivalent representations after integration remain open. [Argument](../Resume87.md) · [Lean](../Harmonic87.lean) |
| 127–128. Repeat the single-layer checkerboard cancellation | A particular off-diagonal residual on a two-layer $2\times3$ section is strictly negative for $e^{2K}>1$. | Direct iteration fails. A low-rank correction with new states still needs testing. [Review](../Resume128.md) · [Lean theorem fails](../Depth127.lean) |
| 137. Adjacent four-bond interfaces decouple at the self-dual point | At $t=\sqrt2-1$ the contact term vanishes on $2\times2$ but is strictly negative on both $3\times2$ and $3\times3$. | Use the zero only in the established geometry. [Exact enumeration](../SelfDual137.json) · [Signs in Lean](../SquareContact137.lean) |
| 147. Changing temperature only rescales the spectrum and amplitude | If $c_n=A(K)B(K)^n f_n$, then $c_n c_{n+2}/c_{n+1}^2$ is independent of temperature. The actual bond covariance gives $1+6t^2+O_n(t^4)$. | The spectral shape must be allowed to change. [Local bonds](../LocalBond147.lean) · [Ratio test](../SpectralShape147.lean) · [Notes](../Resume147.md) |

## 3. What still obstructs the infinite-volume limit

| Direction | Remaining obstacle | Status |
| --- | --- | --- |
| Rounds 27–29. Error near criticality | A pressure bound at one coupling cannot determine a decay exponent in the radius. The mixed octahedron–tetrahedron $O(R^{-5/3})$ extrapolation needs end-cap bond insertion covariances, geometric counts and correlation inequalities. Strip counts alone are insufficient. | Conditional argument. The full link from the physical assumptions to the result still needs formalization. [Assumptions](../Joined28.md) · [Progress](../Resume29.md) · [Strips](../PhysicalStrips29.lean) |
| Round 83. Truncating a tilted tube | In the stated temperature range the truncation error can decay exponentially with cross-sectional area. The bound on the retained dimension still grows exponentially, and the transverse geometry introduces another error. | Useful approximation. A fixed-size recurrence remains open. [Notes](../Resume83.md) · [Lean](../Area83.lean) |
| Round 121. Positive-moment truncation | Fix $K>0$ and first take the cross-sectional area to infinity. The error in the logarithm per site for this truncation is $\Theta_K(1/n)$ in truncation order $n$. | Matching bounds apply to this method. Ratios or combined extrapolations remain possible. [Argument](../Resume121.md) · [Lean](../WidthRenewal121.lean) |
| Rounds 130–132. Low-temperature slabs and exactly summable families | Inclusion–exclusion over slabs of thickness $r$ in three directions covers $k<12r+6$. The first missing terms at $12r+6$ have the same sign. At $r=1$ the deficit at order 18 is 384. Rods, tripods and loops do not cover all supports. | Fixed thickness fails. Growing the thickness or adding graphs spanning all directions remains possible. [First missing term](../SlabFailure131.lean) · [Counting](../Inscribed131.lean) · [Summable families](../Resume132.md) |
| Rounds 154–158. Compressing the leading eigenvector | For a section of $H+2$ rows and the specified transfer-block polynomials of at most $H$ steps without a constant term, round 155 needs at least half the row configurations even to recover one nonzero nonnegative observable. The two-row invariant block still has dimension $\binom{2n+1}{n}$. | A restricted lower bound. A nonlinear parametrization generating all coordinates remains possible. [Hypotheses](../Principal155.md) · [Two-row block](../Resume158.md) |

### Halving works, but the coarse lattices share information

[Round 169](../Resume169.md) expresses the partition function of a periodic box of sides $2m,2n,2p$ as a sum of products of two half-size partition functions over $2^{6mnp+1}$ shared sign representatives. Could the next step keep the merged couplings on just one side?

On the $4^3$ fine lattice, two double-defect configurations give identical merged couplings on side A. Enumerating the 256 spin configurations on side B gives coefficients 4 and 0 for $e^{44K}$. This rules out **reconstruction from the merged A couplings alone**. The term count of this formula provides no general algorithmic lower bound. [Exact example](../Coarse169.md) · [Enumeration](../Coarse169.py) · [Lean halving identity](../Coarse169Recur.lean)

[Round 170](../Resume170.md) tried keeping the full Gram matrix. [Round 175](../Resume175.md) also showed that averaging conditional covariances alone loses the covariance of the conditional means as the shared signs vary. [Round 172](../Perron172Delete.lean) proves, under its finite connected section and subgroup hypotheses, that deleting a specified even Walsh mode forces a nonzero trial vector’s Rayleigh quotient strictly below the leading eigenvalue. Retaining every mode still permits trying to generate them all from a few parameters.

## 4. The gap between distance and temperature

1. **Congruences can hide differences.** In [round 135](../Saturated135.md), truncating local cumulants at order four matched the reduced partition function per site modulo 128 to all orders. At order twelve the difference was exactly 128, visible modulo 256. This observable differs from the later distance generating function. [Lean](../Saturated135.lean)
2. **Leading poles lose information.** [Round 149](../Tropical149Barrier.md) gives a 135-term identity for the leading inverse powers of five consecutive scalars. These data alone cannot extend the four-term exclusion to five terms. No corresponding identity for the full scalars follows.
3. **Monotonicity does not imply convexity.** [Round 150](../Mirror150.md) takes a transverse chain of three sites, longitudinal period 12 and $K=(\log 3)/2$. With two different marks, $F(0)>F(2)>F(4)>0$ while $F(0)-2F(2)+F(4)<0$. [Finite Lean enumeration using native evaluation](../Mirror150Gap.lean)
4. **Two changes of temperature need not agree.** [Round 185](../Resume185.md) uses $S(t)=t^2+8t^4+88t^6+O(t^8)$ to control the growth of shell coefficients. For the high-temperature small root $h$ of the eighth-power halving relation in [round 186](../Routes186.md), $S(h)-S(t)^8=-96t^{18}-2096t^{20}+O(t^{22})$. Order 18 already excludes this compatibility condition. The shell approach remains viable. [Lean coefficient comparison](../Shell186Change.lean)

### Why differential transcendence of the pressure is still open

Write $c_n$ for the covariance of aligned horizontal bonds separated by $n$ layers and $G(K,z)=\sum_{n\ge0}c_n(K)z^n$. [Round 148](../Isotropic148.md) fixes $K$ and varies $z$. [Round 186](../Temperature186.md) fixes a transcendental number $0<z<1$ and studies the high-temperature germ in $K$. The second argument needs injectivity of polynomial evaluation at a transcendental number. At $z=0$ even the nonzero polynomial $z$ vanishes.

[Round 187](../Match187.md) tested the original positive spectrum in two ways.

- The old nodes all satisfy $\lambda\le t^2$, forcing $c_1^{\ast}\le t^2c_0^{\ast}$. The actual lattice has $c_1-t^2c_0=5t^4+O(t^6)$. The old node choice fails this additional condition.
- With mass on both sides of $t^2$, the written construction allows the leading coefficients of odd and even inverse moments, a prescribed finite relative expansion window and finitely many local tests compatible with large periodic boxes to coexist with a differentially algebraic zero-distance function. **The tests are selected before constructing the spectrum.** An infinite-lattice state satisfying the Gibbs conditions on every scale has yet to be realized by this construction.

The [eighth-order reconstruction](../Recover187.md) remains useful. It predicts a weighted sum of $-1256$ for nine positive-distance terms on the infinite lattice. That number was inferred from zero distance. The $4\times3$ infinite tube gives $-988$ and the infinite cubic lattice gives $-1232$ at zero distance. Confusing the geometries or counting the inferred sum as an independent test would overstate the evidence.

## 5. Numbers and claims that needed correction

### Round 182 omitted part of the denominator

For the empty output on the last layer, the calculation accumulated the numerator but dropped the positive powers in the denominator. Put $q=t^2$. After removing the leading power, write the numerator as $u_0+u_1q+u_2q^2+\cdots$ and the denominator as $1+v_2q^2+\cdots$. The correct quadratic coefficient is $u_2-v_2u_0$.

| Layer | Superseded result | Subtract | Correct result |
| --- | ---: | ---: | ---: |
| 3 | 305 | $16\times19$ | **1** |
| 4 | 10597 | $42\times125$ | **5347** |

[Correction](../Resume182.md) · [Independent full-graph calculation](../Test182.py) · [Results](../Check182.json) · [Normalization in Lean](../Shell182Close.lean). For this review we reran the full-graph check, `cubic()` from the [round 169 enumeration](../Coarse169.py), the [round 186 checks](../Test186.py) and the [round 187 transfer and polygon counts](../TestTransfer187.py) in a temporary directory. All matched the archived results.

### Two claims that need narrower wording

- [Round 119](../Resume119.md) corrected the literature assessment. Nonrationality of the subcritical axial spin-correlation generating function follows from the asymptotic input cited there. [Lean](../MassTail105.lean) checks the implication from that input. Round 148 addresses a different observable and property, differential transcendence of the bond-covariance generating function.
- The [low-temperature table](../BrickLT130.lean) reaches order 48. The [round 131 theorem](../UnionJet131.lean) connects the explicit coefficients to the physical model through order 29, with a zero coefficient at order 29. Checking the table does not establish an end-to-end formal proof through order 48.

## 6. Where did the Lean run fail?

| Symptom | Diagnosis and response |
| --- | --- |
| Repeated reports at line 11 | [Round 40](../Simulation40.md) traced this to a common exception in the [PowerShell wrapper](../Verify34.ps1). The actual first error was at line 5, column 4 of `Improved40.lean`. Adding `noncomputable` and using list recursion fixed it. A deliberate error on line 2 confirmed that the diagnostic now reports the source location. |
| Syntax, tokenization or tactic errors | [Round 83](../Resume83.md) had a reserved name and `calc` indentation issue. In [round 97](../Resume97.md), `length!=` was parsed with `length!`. In [round 128](../Resume128.md), rewriting a negative-product inequality as positivity before calling `positivity` allowed Lean to prove a genuine counterexample to the proposed formula. |
| Cache, concurrency or modified files | [Round 130](../Resume130.md) lacked a compiled object after a download. [Round 131](../Resume131.md) encountered memory pressure and a hash check triggered by editing a file during compilation. The remedies were to check versions and files, reduce concurrency and freeze inputs before recompiling. |
| Successful compilation with a remaining proof gap | [Round 95](../Resume95.md) separates the finite Fourier sum from the integral limit. The [round 39 gap index](../ProofGapIndex39.md) lists assumptions needing separate arguments. Logs should also identify the native evaluation dependency introduced by `native_decide`. |

## How to avoid repeating these mistakes

Specify which quantities a proposed recurrence may read. Find two inputs agreeing on all of them and compare their outputs from the original lattice definition. Save the smallest counterexample found. If the inputs still agree, reserve a size, order or boundary condition that was not used for fitting. Report how the number of states grows with the requested precision.

The most informative next check is to **compute the nine positive-distance inputs to the eighth-order formula without reading zero-distance data**, then test at order ten whether the same rules generate the new four-spin spectral information. [Research plan](next-187.md)
