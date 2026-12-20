# The three-dimensional Ising model and the search for an exact solution

[简体中文](README.md) · **English**　|　[Preprint](paper/ising3d_distance_gf_zenodo.pdf) · [Literature formal audit](formal-audit/FORMALIZATION_SUMMARY.md) · [Failed approaches](docs/FAILURES.en.md) · [Reasoning token guide](docs/TOKEN-USE.en.md) · [Verification](#verify) · [Round index](#round-index) · [Final round 228](final-round-228/README.en.md) · [NERV-WMY audit](nerv-ising-audit/README.en.md)

## Lean audit of NERV-WMY’s three-dimensional Ising results

**20 December 2026.** The [audit](nerv-ising-audit/README.en.md) covers four pinned repositories on zero-field pressure, real external fields, finite partition functions and critical behavior. All four groups of selected declarations passed replay from an empty kernel. The report distinguishes the authors’ ordered-side exponent $\beta$ from our [Round 229 supplement on the critical isotherm exponent $\delta$](nerv-ising-audit/lean/PrefixRev229Sharp.lean). [Reproduction](nerv-ising-audit/Reproduce.md#english) · [简体中文](nerv-ising-audit/README.md)

## Final round 228 · Independent verification of the arithmetic series for the 3D Ising model

**19 December 2026.** This project studies the ferromagnetic Ising model on the simple cubic lattice with uniform nearest-neighbor coupling. Starting from the partition function on periodic cubes, we independently proved the pressure series of Theorems 5.3 and 6.1 of the manuscript by Li et al. in Lean 4. The proof retains $K\ge0$ and any real uniform field $h$. Each coefficient is determined by a finite lattice calculation. Absolute convergence and the uniform truncation bound cover zero field and the critical temperature.

[English report](final-round-228/README.en.md) · [简体中文](final-round-228/README.md) · [Derivation and assumptions](final-round-228/Derivation.en.md) · [Numerical checks](final-round-228/Numerics.en.md) · [Reproduction](final-round-228/Reproduce.en.md)

This exact representation is a convergent series. An Onsager-type finite closed form at zero field and general differential transcendence in the temperature variable remain open. The [pressure theorem](final-round-228/IsingPressure.lean) assumes only real parameters and $K\ge0$. The [critical-temperature convergence theorem](final-round-228/IsingCritical.lean) also requires a positive critical coupling, quantitative sharpness and a subcritical response bound. This project supplies independent proofs. We did not replay all the authors’ reported Lean proofs.

## Rounds 213–227

[Guide to rounds 213–227](docs/2026-12-17.en.md) · [Audit](docs/checks-2026-12-17/rounds-213-227.log) · [Round 227 in Lean](proof227/Endpoint227.lean) · [Axiom reports](proof227/Verified227.log)

**A series in the temperature variable.** [Round 213](proof213/Sparse.md) encodes minus-spin and boundary-bond counts in separately recoverable digits and uses sparse cuts to generate high-field coefficients in $x=e^{-4K}$. [Round 214](proof214/Boundary.md) extracts spontaneous magnetization from the leading pressure error. [Round 225](proof225/Certificate.md) recovers the nearest-neighbor correlation from the same table, with an absolutely convergent series and a test for truncation over the full temperature range. More general conditional laws require additional coefficients. The example ships with eight orders of input.

**A Lean theorem from the lattice bonds.** [Round 223](proof223/Field.md) compares variances in every real direction. [Round 226](proof226/Mass.md) and [round 227](proof227/Bound.md) prove the following bound on every three-dimensional torus of even side length for $K,h>0$, $L_Ku=Kq\,u$ and $0\le q\le4$.

$$
 q\,\operatorname{Var}_{K,h}\!\left(\sum_i u_i\sigma_i\right)\le 5\sum_i u_i^2.
$$

The [infinite-volume field-removal argument](proof226/Capacity.md) still uses written steps for the thermodynamic limit and spectral integration. It improves the constant in round 224 from 243 to 5. A [small-torus counterexample](proof226/Check226.log) illustrates the difference in scope. These results leave critical exponents and an all-temperature closed form open.

### Previous results on arithmetic reduction at high temperature

[Round 212](proof212/Plane.md) reduces the surviving single-cycle contribution modulo four to the square lattice. Let $z=\tanh K$ and $G_3=\exp F_3$, where $F_3$ is the pressure per site after subtracting $\log 2+3\log\cosh K$. The research note derives the following coefficientwise congruence at the high-temperature origin.

$$
G_3(z)\equiv\frac{1+z^2}{1-z^2}(1+z)^3
\Phi_3\!\left(\frac{\sqrt z}{1+z}\right)\pmod4 .
$$

$\Phi_3$ uses only return counts of unrestricted walks on the cubic lattice. The formula fixes some binary digits at every order. Using the same expression modulo eight fails at order three. The first failure at an even order occurs at order four. Parts of the graph correspondence and the thermodynamic limit remain paper arguments. See the [Lean hypotheses](proof212/Bridge212.lean) and [verification scope](docs/2026-12-16.en.md).

- [Round 210](proof210/Contact.md) gives a high-temperature expansion for finite spin products with an explicit tail bound on $|z|\le 1/20$.
- The formulas in [rounds 209](proof209/Return.md) and [212](proof212/Plane.md) agree on their shared binary digits through order 1024. The independent published series ends at order 46. [Code](proof212/Additional212.py) · [Output](docs/checks-209-212.log)
- [Guide to rounds 188–212](docs/2026-12-16.en.md) · [Index of rounds 1–227](research/ROUNDS.md) · [Topics and obstructions](research/TOPICS.md) · [Review of repeated methods](research/METHODS-203.md)

**[Failed approaches and corrections, rounds 1–187](docs/FAILURES.en.md)**　Which conjectures have counterexamples, and which still lack a proof? The review covers the small-section quartic, a ranking reversal caused by shared spins, a missing denominator term in round 182 and the recurring line 11 diagnostic in Lean runs.

**[Lean 4 formal audit of the 924-paper 3D Ising literature corpus (`formal-audit/`)](formal-audit/FORMALIZATION_SUMMARY.md)**　A standalone Lean 4.8.0 audit covering 924 arXiv papers (18 Tier A claimed exact solutions, 47 Tier B rigorous results, and 859 Tier C numerical/CFT papers), with **90 self-contained Lean 4 modules** (18/18 Tier A + 47/47 Tier B + 24 core Tier C CFT/Bootstrap/fuzzy-sphere/Monte Carlo papers + `TierC_Benchmarks`), verified **90/90 passing with zero `sorryAx` and standard axioms only**. See [audit summary](formal-audit/FORMALIZATION_SUMMARY.md), [924-paper status CSV](formal-audit/corpus_audit_status.csv), and [batch verifier](formal-audit/lean/check_all.ps1).

## Why zero distance matters

Consider two aligned horizontal bonds separated by $n$ layers. Let $\varepsilon_n$ be the product of the two spins on the bond in layer $n$, and let $K=\beta J$ be the dimensionless coupling. The generating function collects the bond covariances at all separations.

$$
c_n(K)=\operatorname{Cov}_K(\varepsilon_0,\varepsilon_n),
\qquad G(K,\xi)=\sum_{n\ge0}c_n(K)\,\xi^n .
$$

At $\xi=0$ only the variance of one bond remains. Since $\varepsilon_0^2=1$, we have $G(K,0)=1-u(K)^2$, where $u(K)=\langle\varepsilon_0\rangle_K$ is the nearest-neighbor correlation. Knowing this term would determine $u$ on the high-temperature branch. We could then recover the pressure $p$, the log partition function per site, from $p'(K)=3u(K)$ and $p(0)=\log 2$.

| Held fixed | Variable | Result and scope |
| --- | --- | --- |
| $0<K<\infty$ | Distance weight $\xi$ | The [round 148 preprint](paper/ising3d_distance_gf_zenodo.pdf) gives an argument for differential transcendence of $G$ in $\xi$. The [Lean theorem](DiffTransform148.lean) states the required spectral and path hypotheses. |
| A transcendental number $0<\xi<1$ | Coupling $K$ | [Round 186](Temperature186.md) argues for differential transcendence of $G$ in $K$ near the high-temperature expansion point. [Lean](Shell186Order.lean) checks a key formal step. |
| $\xi=0$ | Coupling $K$ | [Round 187](Resume187.md) gives an order-by-order reconstruction. Differential transcendence of $G(K,0)$ and of $p(K)$ in $K$ remains open. |

A function is **differentially transcendental** over a given field if no nonzero polynomial over that field vanishes on the function and finitely many of its derivatives. Round 186 uses the fact that a transcendental number cannot be a root of a nonzero polynomial with rational coefficients. At $\xi=0$ every term with a factor of $\xi$ disappears, so that argument breaks down.

### The check proposed in round 187

[Round 188](Resume188.md) computed the nine positive-distance coefficients directly on the infinite cubic lattice for the [eighth-order identity](Recover187.md). Their weighted sum at order eight is $-1256$. Adding the four-spin correction $24$ gives $-1232$, in agreement with [direct polygon enumeration](Loop188.md). The order-ten correction is $Q_{2,1}(n)=168n^2+568n+776$. Its constant term follows from two local pair coefficients and the lattice geometry. [Difference table](Distance188.md) · [Lean proof](One188.lean)

The [alternative positive spectrum](Match187.md) still shows why agreement through any fixed order does not identify the infinite-volume Gibbs state. The [round 187 plan](docs/next-187.md) is retained as a historical reference.

## Where to start

| Topic | Results and reading |
| --- | --- |
| Exact finite-lattice decomposition | [Round 169](Resume169.md) expresses the partition function of a periodic box with even side lengths as a sum of products of two models with halved side lengths. The number of shared sign assignments still grows exponentially with volume. [Rounds 172](Resume172.md) and [173](Resume173.md) study the cost of truncating the leading eigenvector. |
| Literature formal audit (924 papers) | [`formal-audit/`](formal-audit/FORMALIZATION_SUMMARY.md) verifies 90 standalone Lean 4.8.0 modules (18/18 Tier A claimed solutions, 47/47 Tier B rigorous results, 24 Tier C CFT/numerical papers, plus `TierC_Benchmarks`) with zero `sorryAx`, indexed in [corpus_audit_status.csv](formal-audit/corpus_audit_status.csv). |
| Inverse transfer and temperature changes | [Inverse moments and spectral tails](ThermoTail148.md) · [Positive-weight series](ScalarCone148.md) · [Finite-lattice checks](ConeCheck148.md) · [Cubic change of variable](Resume185.md). The latter controls the first two relative corrections. |
| Low-temperature branch | With $w=e^{-2K}$, [round 130](Resume130.md) gives a [convergent analytic branch](CubicBranch130.lean) for the nearest-neighbor correlation on $\lvert w\rvert<1/70$. The [table](BrickLT130.lean) runs through order 48. In [round 131](Resume131.md), a [Lean proof](UnionJet131.lean) connects the explicit coefficients to the lattice model through order 29. |
| Bounds at a single coupling | At $K=0.221654626$, the round 27 [lower](Tube27.md) and [upper](Screw27.md) bounds give $0.77749749466378 < p(K) < 0.77904369571431$. This is a test point. The exact critical coupling remains unknown. |
| Past solution attempts | [Proof gaps](SolutionHistory84.md) · [Literature review](LiteratureAudit59.md) · [Further checks](HistoricalAudit74.md) · [Literature notes of 10 December 2026](docs/2026-12-10.md) |

<a id="verify"></a>

## Verification

**Final round.** From the repository root, run `python -B -X utf8 final-round-228/Run228.py --files-only` for the offline check of round 228. To recompile the combined files or the 47 individual modules, follow the [standalone instructions](final-round-228/Reproduce.en.md). The earlier commands below cover work through round 227.

From the repository root, run these two commands with Python 3. They check source hashes, dependencies and archived logs offline. Lean is optional for these audits.

~~~sh
python verify_all.py --audit-only
python verify_rounds.py
~~~

| Scope | What the audit covers |
| --- | --- |
| [Extended round 148 package](verify_all.py) | The [manifest](CheckedAll148.json) and [log](VerifiedAll148.log) cover 31 modules. Of these, 26 avoid native evaluation and 5 report `Lean.ofReduceBool`. |
| [Rounds 149–187](verify_rounds.py) | 651 targets across 39 rounds, or 663 distinct local modules including dependencies. The [rounds 149–173 guide](docs/2026-12-12.md) identifies the two files using native evaluation. The [rounds 174–187 guide](docs/2026-12-13.md) includes a [fresh build log for rounds 186–187](docs/replay-186-187.log). |
| [Rounds 188–212](docs/2026-12-16.en.md) | 25 rounds, 26 manifests, 298 Lean targets and 339 distinct local sources with dependencies. Round 194 has an [original bundle](Checked194.json) and a [supplement](proof194/Checked194.json). [Selected rebuild log](docs/replay-194-210-212.log) |
| [Rounds 213–227](docs/2026-12-17.en.md) | 15 rounds, 15 manifests, 174 targets and 210 distinct local Lean sources with dependencies. [Audit](docs/checks-2026-12-17/rounds-213-227.log) · [Round 227 rebuild](docs/checks-2026-12-17/replay-227.log) |

For a fresh build, use [Lean 4.8.0](lean-toolchain) and [Mathlib 4.8.0](lakefile.lean). The example builds the [round 148 subset without native evaluation](Ising148Pure.lean), then recompiles both round 194 bundles and rounds 210–212 and 227 with their dependencies in a temporary directory.

~~~sh
lake exe cache get
lake build Ising148Pure
lake env python verify_rounds.py --replay 194 210 211 212 227
~~~

Pass any selection of rounds 149–227 to `verify_rounds.py`. With no round arguments it audits all 79 rounds, covering 80 manifests, 1123 targets and 1173 distinct local sources. `--replay` leaves archived records unchanged.

The [full round 148 build](Ising148All.lean) includes modules that use native evaluation. Running `python verify_all.py` rewrites that package’s manifest and log. Each Lean result is only as broad as its stated hypotheses and conclusion. Parts of the spectral representation, thermodynamic limits and lattice counting arguments still rely on written proofs. Independent computations test specific instances.

<a id="round-index"></a>

## Round index

**[Final round 228 · Independent verification of the arithmetic series](final-round-228/README.en.md)** · [Pressure](final-round-228/IsingPressure.lean) · [Magnetization and criticality](final-round-228/IsingCritical.lean) · [Module log](final-round-228/modules/Verified228.log)

[Rounds 1–132 overview](docs/SUMMARY.md) · [Timeline](docs/TIMELINE.md) · [Evidence](docs/EVIDENCE.md) · [Early reproduction guide](docs/REPRODUCE.md) · [Historical statistics](docs/PROVENANCE.md)

Expand any group for the research notes, a representative Lean source and a verification log for each round. Most research notes are in Chinese. Round 132 appears both in the early overview and below.

<details>
<summary>Rounds 132–148 · Low-temperature graphs, poles and the distance generating function</summary>

| Notes | Subject | Lean source | Log |
| --- | --- | --- | --- |
| [132](Resume132.md) | Branching and loops at low temperature | [BranchBulk132](BranchBulk132.lean) | [Verify132.log](Verify132.log) |
| [133](Resume133.md) | Boundary matrices and linear memory for open sections | [PortHankel133](PortHankel133.lean) | [Verify133.log](Verify133.log) |
| [134](Resume134.md) | Axis permutations, sums over sections and returns between faces | [AxisFold134](AxisFold134.lean) | [Verify134.log](Verify134.log) |
| [135](Resume135.md) | Congruence tests for the isotropic series modulo powers of two | [Saturated135](Saturated135.lean) | [Verify135.log](Verify135.log) |
| [136](Resume136.md) | Interlayer propagation across two four-bond interfaces | [DoubleBridge136](DoubleBridge136.lean) | [DoubleBridge136.log](DoubleBridge136.log) |
| [137](Resume137.md) | Contact terms between adjacent four-bond interfaces | [ContactGram137](ContactGram137.lean) | [ContactGram137.log](ContactGram137.log) |
| [138](Resume138.md) | Minimum transverse degree and perfect matchings at arbitrary cylinder length | [MatchingFace138](MatchingFace138.lean) | [MatchingFace138.log](MatchingFace138.log) |
| [139](Resume139.md) | Seam occupancy and the full fourth-order in-plane coefficient | [AllSeams139](AllSeams139.lean) | [AllSeams139.log](AllSeams139.log) |
| [140](Resume140.md) | End-face counts for the sixth- and eighth-order residues | [DirectCap140](DirectCap140.lean) | [DirectCap140.log](DirectCap140.log) |
| [141](Resume141.md) | Resolving complex poles by individual transverse bonds | [BondJets141](BondJets141.lean) | [BondJets141.log](BondJets141.log) |
| [142](Resume142.md) | Three-arm symmetry and higher-order poles | [StarOrbit142](StarOrbit142.lean) | [StarOrbit142.log](StarOrbit142.log) |
| [143](Resume143.md) | Connected contributions from branching trees | [TreeCumul143](TreeCumul143.lean) | [TreeCumul143.log](TreeCumul143.log) |
| [144](Resume144.md) | Planar cuts and a recurrence for strip boundaries | [StripPort144](StripPort144.lean) | [StripPort144.log](StripPort144.log) |
| [145](Resume145.md) | Four-point pairing corrections at internal boundaries | [PortDefect145](PortDefect145.lean) | [PortDefect145.log](PortDefect145.log) |
| [146](Resume146.md) | Four-point corrections on the full lattice and two-line scaling | [PairFlight146](PairFlight146.lean) | [Verified146.log](Verified146.log) |
| [147](Resume147.md) | Distance recurrences for fixed bonds and the transfer spectrum | [SpectralShape147](SpectralShape147.lean) | [Verified147.log](Verified147.log) |
| [148](Resume148.md) | Inverse transfer, inverse spectral moments and differential equations in distance | [NoEquation148](NoEquation148.lean) | [Verified148.log](Verified148.log) |

</details>

<details>
<summary>Rounds 149–160 · Fixed cross sections, leading eigenvectors and corner transfer</summary>

| Notes | Subject | Lean source | Log |
| --- | --- | --- | --- |
| [149](Resume149.md) | Positive sums for connected correlations on infinite tubes | [OrbitPhysical149](OrbitPhysical149.lean) | [Verified149.log](Verified149.log) |
| [150](Resume150.md) | First returns and error bounds for the leading eigenvalue | [ReturnSpectral150](ReturnSpectral150.lean) | [Verified150.log](Verified150.log) |
| [151](Resume151.md) | Exponential tail bounds for prefix hitting probabilities | [Tail151](Tail151.lean) | [Verified151.log](Verified151.log) |
| [152](Resume152.md) | Bounds on the leading root after partial elimination | [PrefixBracket152](PrefixBracket152.lean) | [Verified152.log](Verified152.log) |
| [153](Resume153.md) | Reconstructing multilayer distributions with auxiliary isolated sites | [Solution153](Solution153.lean) | [Verified153.log](Verified153.log) |
| [154](Resume154.md) | Lower bounds on retained row configurations with free initial data | [Half154](Half154.lean) | [Verified154.log](Verified154.log) |
| [155](Resume155.md) | How many observables determine the leading eigenvector? | [Corner155Static](Corner155Static.lean) | [Verified155.log](Verified155.log) |
| [156](Resume156.md) | Corner transfer with a central row and the partition sum | [Corner156Sum](Corner156Sum.lean) | [Verified156.log](Verified156.log) |
| [157](Resume157.md) | Recovering a corner matrix from forward and reverse transfers | [Corner157Recover](Corner157Recover.lean) | [Verified157.log](Verified157.log) |
| [158](Resume158.md) | The invariant sector of the two-row leading state and its dimension | [Corner158Sector](Corner158Sector.lean) | [Verified158.log](Verified158.log) |
| [159](Resume159.md) | A nonnegative recurrence for two-row corner matrices | [Corner159Positive](Corner159Positive.lean) | [Verified159.log](Verified159.log) |
| [160](Resume160.md) | Gray codes and bitwise elimination for boxes with free boundaries | [Corner160Box](Corner160Box.lean) | [Verified160.log](Verified160.log) |

</details>

<details>
<summary>Rounds 161–173 · Cycle spaces, periodic lattice halving and mode truncation</summary>

| Notes | Subject | Lean source | Log |
| --- | --- | --- | --- |
| [161](Resume161.md) | Eliminating site fields and a recurrence on the cycle space | [Fold161Cycles](Fold161Cycles.lean) | [Verified161.log](Verified161.log) |
| [162](Resume162.md) | A positivity criterion for nonnegative coefficients | [Fold162Dual](Fold162Dual.lean) | [Verified162.log](Verified162.log) |
| [163](Resume163.md) | Temperature independence of branch counts at each depth for nonzero coupling | [Fold163Tree](Fold163Tree.lean) | [Verified163.log](Verified163.log) |
| [164](Resume164.md) | Counting across layers in the cycle space and combining local weights | [Fold164Ledger](Fold164Ledger.lean) | [Verified164.log](Verified164.log) |
| [165](Resume165.md) | Blockwise axis choices and a pairing recurrence on a periodic lattice | [Gate165Torus](Gate165Torus.lean) | [Verified165.log](Verified165.log) |
| [166](Resume166.md) | Parity labels on three faces and cancellation by characters | [Gate166Closed](Gate166Closed.lean) | [Verified166.log](Verified166.log) |
| [167](Resume167.md) | From a double sum to strictly positive column weights | [Gate167Column](Gate167Column.lean) | [Verified167.log](Verified167.log) |
| [168](Resume168.md) | Six-plane transfer and traces with fixed labels | [Hex168Trace](Hex168Trace.lean) | [Verified168.log](Verified168.log) |
| [169](Resume169.md) | Halving all side lengths in a periodic partition function | [Coarse169Recur](Coarse169Recur.lean) | [Verified169.log](Verified169.log) |
| [170](Resume170.md) | Ambiguities in coarse sign recovery and a summable one-dimensional family | [Gram170Lines](Gram170Lines.lean) | [Verified170.log](Verified170.log) |
| [171](Resume171.md) | Mixed modes in full-layer transfer and restricted sections | [Modes171Layer](Modes171Layer.lean) | [Verified171.log](Verified171.log) |
| [172](Resume172.md) | Strict decrease of the Rayleigh quotient on deleting an even mode | [Perron172Delete](Perron172Delete.lean) | [Verified172.log](Verified172.log) |
| [173](Resume173.md) | Lower bounds on even-mode coefficients of the positive leading eigenvector | [Ratio173Main](Ratio173Main.lean) | [Verified173.log](Verified173.log) |

</details>

<details>
<summary>Rounds 174–187 · Coupling transformations, inverse moments and zero-distance recovery</summary>

| Notes | Subject | Lean source | Log |
| --- | --- | --- | --- |
| [174](Resume174.md) | Differential algebraic independence of residue classes of distances under spectral hypotheses | [Stride174Main](Stride174Main.lean) | [Verified174.log](Verified174.log) |
| [175](Resume175.md) | Signs and counts for even and odd bond separations after halving | [Marked175Count](Marked175Count.lean) | [Verified175.log](Verified175.log) |
| [176](Resume176.md) | Recovering correlations and nearest-neighbor energy from one full arithmetic subsequence | [Recover176Exact](Recover176Exact.lean) | [Verified176.log](Verified176.log) |
| [177](Resume177.md) | Conditional exclusion of rescaling by one coupling and a constant factor | [Scale177Exclude](Scale177Exclude.lean) | [Verified177.log](Verified177.log) |
| [178](Resume178.md) | A necessary condition on the coarse coupling from differential relations | [Speed178Map](Speed178Map.lean) | [Verified178.log](Verified178.log) |
| [179](Resume179.md) | Limits of multiple high-temperature inputs and a signed-chain construction | [Mixed179Signed](Mixed179Signed.lean) | [Verified179.log](Verified179.log) |
| [180](Resume180.md) | A coupling transformation from lattice bonds and the first omitted graph family | [Corner180Return](Corner180Return.lean) | [Verified180.log](Verified180.log) |
| [181](Resume181.md) | Detours and negative corrections from two loops with a shared chord | [Return181Chord](Return181Chord.lean) | [Verified181.log](Verified181.log) |
| [182](Resume182.md) | Layerwise cancellation and corrected coefficients for the second detour | [Shell182Close](Shell182Close.lean) | [Verified182.log](Verified182.log) |
| [183](Resume183.md) | Obstructions to linear differential equations for layer generating functions | [Shell183Exclude](Shell183Exclude.lean) | [Verified183.log](Verified183.log) |
| [184](Resume184.md) | Cancellation of one backward step and a quadratic change of variable | [Shell184Cancel](Shell184Cancel.lean) | [Verified184.log](Verified184.log) |
| [185](Resume185.md) | A cubic change of variable for four extra lattice bonds | [Shell185Change](Shell185Change.lean) | [Verified185.log](Verified185.log) |
| [186](Resume186.md) | Differential transcendence in the coupling at a fixed transcendental distance weight | [Shell186Order](Shell186Order.lean) | [Verified186.log](Verified186.log) |
| [187](Resume187.md) | Leading inverse moments of both parities, alternative spectra and zero-distance recovery | [Shell187Recover](Shell187Recover.lean) | [Verified187.log](Verified187.log) |

</details>

<details>
<summary>Rounds 188–194 · Four-spin corrections, arbitrary dimensions and complex temperature</summary>

| Round | Result | Lean source | Manifest | Log |
| --- | --- | --- | --- | --- |
| [188](Resume188.md) | Nine positive-distance coefficients and the order-ten correction 776 | [One188](One188.lean) | [JSON](Checked188.json) | [Log](Verified188.log) |
| [189](Resume189.md) | Next four-spin correction and planar defect kernels | [Defect189](Defect189.lean) | [JSON](Checked189.json) | [Log](Verified189.log) |
| [190](Resume190.md) | Dimension-dependent series and specialization to three dimensions | [Dimension190](Dimension190.lean) | [JSON](Checked190.json) | [Log](Verified190.log) |
| [191](Resume191.md) | Pairs of walks with a common endpoint | [Green191](Green191.lean) | [JSON](Checked191.json) | [Log](Verified191.log) |
| [192](Resume192.md) | High-field expansion, occupancy inversion and the zero-field limit | [Bracket192](Bracket192.lean) | [JSON](Checked192.json) | [Log](Verified192.log) |
| [193](Resume193.md) | Arithmetic tensors and eighth-order terms at complex temperature | [Scale193](Scale193.lean) | [JSON](Checked193.json) | [Log](Verified193.log) |
| [194](Resume194.md) | Digital recursion, root selection and the body diagonal | [Wound194](Wound194.lean) | [JSON](Checked194.json) | [Log](Verified194.log) |
| [194 supplement](proof194/Chart.md) | Supplement on nonzero operators after projection | [Apply194](proof194/Apply194.lean) | [JSON](proof194/Checked194.json) | [Log](proof194/Verified194.log) |

</details>

<details>
<summary>Rounds 195–205 · Zero-field correlations, error bounds and mixed derivatives</summary>

| Round | Result | Lean source | Manifest | Log |
| --- | --- | --- | --- | --- |
| [195](proof195/Euler.md) | Eliminating the leading term in an Euler equation | [Assemble195](proof195/Assemble195.lean) | [JSON](proof195/Checked195.json) | [Log](proof195/Verified195.log) |
| [196](proof196/Sech.md) | Temperature polynomials for zero-field spin correlations | [Abel196](proof196/Abel196.lean) | [JSON](proof196/Checked196.json) | [Log](proof196/Verified196.log) |
| [197](proof197/Log.md) | Absolute convergence and tails after a logarithmic change of variable | [Tail197](proof197/Tail197.lean) | [JSON](proof197/Checked197.json) | [Log](proof197/Verified197.log) |
| [198](proof198/Lock.md) | Nonuniform couplings, deletion and forced bonds | [Cut198](proof198/Cut198.lean) | [JSON](proof198/Checked198.json) | [Log](proof198/Verified198.log) |
| [199](proof199/Moments.md) | Counterexamples to a residue criterion and signs on chains | [Obstruction199](proof199/Obstruction199.lean) | [JSON](proof199/Checked199.json) | [Log](proof199/Verified199.log) |
| [200](proof200/Rails.md) | Transfer across loops with correlated endpoints | [Rails200](proof200/Rails200.lean) | [JSON](proof200/Checked200.json) | [Log](proof200/Verified200.log) |
| [201](proof201/Modulus.md) | Error bounds and temperature continuity for local spin laws | [Modulus201](proof201/Modulus201.lean) | [JSON](proof201/Checked201.json) | [Log](proof201/Verified201.log) |
| [202](proof202/Fejer.md) | Fejér summation of high-field coefficients for nearest neighbors | [Kernel202](proof202/Kernel202.lean) | [JSON](proof202/Checked202.json) | [Log](proof202/Verified202.log) |
| [203](proof203/Quenched.md) | Overlapping patterns and errors for local spin correlations | [Quenched203](proof203/Quenched203.lean) | [JSON](proof203/Checked203.json) | [Log](proof203/Verified203.log) |
| [204](proof204/Rim.md) | Mixed derivatives of the two-variable low-temperature pressure | [Mixed204](proof204/Mixed204.lean) | [JSON](proof204/Checked204.json) | [Log](proof204/Verified204.log) |

</details>

<details>
<summary>Rounds 206–212 · Isotropic high-temperature series and arithmetic reduction</summary>

| Round | Result | Lean source | Manifest | Log |
| --- | --- | --- | --- | --- |
| [205](proof205/Stacks.md) | Multilayer remainders at fixed longitudinal weight | [Remainder205](proof205/Remainder205.lean) | [JSON](proof205/Checked205.json) | [Log](proof205/Verified205.log) |
| [206](proof206/Cubic.md) | Cubic growth of a mod-two derivative space | [Cost206](proof206/Cost206.lean) | [JSON](proof206/Checked206.json) | [Log](proof206/Verified206.log) |
| [207](proof207/Joint.md) | Conditional joint independence of five thermodynamic quantities | [Five207](proof207/Five207.lean) | [JSON](proof207/Checked207.json) | [Log](proof207/Verified207.log) |
| [208](proof208/Saturation.md) | Higher binary digits of the energy and a finite-extension criterion | [First208](proof208/First208.lean) | [JSON](proof208/Checked208.json) | [Log](proof208/Verified208.log) |
| [209](proof209/Return.md) | Nearest-neighbor correlations modulo 16 and off-axis returns | [Readout209](proof209/Readout209.lean) | [JSON](proof209/Checked209.json) | [Log](proof209/Verified209.log) |
| [210](proof210/Contact.md) | Constant-term expansion and bounds for finite spin products | [History210](proof210/History210.lean) | [JSON](proof210/Checked210.json) | [Log](proof210/Verified210.log) |
| [211](proof211/Ghost.md) | Increasing precision along subsequences and the converse | [Inverse211](proof211/Inverse211.lean) | [JSON](proof211/Checked211.json) | [Log](proof211/Verified211.log) |
| [212](proof212/Plane.md) | Reduction to planar cycles and the partition function modulo four | [Bridge212](proof212/Bridge212.lean) | [JSON](proof212/Checked212.json) | [Log](proof212/Verified212.log) |

</details>

<details>
<summary>Rounds 213–222 · Series, cumulants and conditional data</summary>

| Round | Result | Lean source | Manifest | Log |
| --- | --- | --- | --- | --- |
| [213](proof213/Sparse.md) | Weighted diagonal values, exact digit recovery and sparse cuts | [Carry213](proof213/Carry213.lean) | [JSON](proof213/Checked213.json) | [Log](proof213/Verified213.log) |
| [214](proof214/Boundary.md) | Spontaneous magnetization from the leading pressure error | [Result214](proof214/Result214.lean) | [JSON](proof214/Checked214.json) | [Log](proof214/Verified214.log) |
| [215](proof215/Pinned.md) | Uniform recovery with positive pins and the effect of turns | [Condition215](proof215/Condition215.lean) | [JSON](proof215/Checked215.json) | [Log](proof215/Verified215.log) |
| [216](proof216/Orders.md) | Spin products of arbitrary order and their leading geometry correction | [Dimer216](proof216/Dimer216.lean) | [JSON](proof216/Checked216.json) | [Log](proof216/Verified216.log) |
| [217](proof217/Squeeze.md) | Free-box bounds and all-temperature rational series | [Certificate217](proof217/Certificate217.lean) | [JSON](proof217/Checked217.json) | [Log](proof217/Verified217.log) |
| [218](proof218/Cumulant.md) | Divisibility of zero-field cumulants and seams modulo powers of two | [Close218](proof218/Close218.lean) | [JSON](proof218/Checked218.json) | [Log](proof218/Verified218.log) |
| [219](proof219/Ports.md) | Information carried by subgraphs with equal couplings | [Capacity219](proof219/Capacity219.lean) | [JSON](proof219/Checked219.json) | [Log](proof219/Verified219.log) |
| [220](proof220/Conditional.md) | Analytic uniqueness for conditional moments on the full lattice | [Germ220](proof220/Germ220.lean) | [JSON](proof220/Checked220.json) | [Log](proof220/Verified220.log) |
| [221](proof221/Interior.md) | Interior of the conditional moment closure and the cost of precision | [Packing221](proof221/Packing221.lean) | [JSON](proof221/Checked221.json) | [Log](proof221/Verified221.log) |
| [222](proof222/Rays.md) | Two conditioned chains fill gaps left by a single chain | [Bridge222](proof222/Bridge222.lean) | [JSON](proof222/Checked222.json) | [Log](proof222/Verified222.log) |

</details>

<details>
<summary>Rounds 223–227 · Fields, coefficient recurrences and variance bounds in 3D</summary>

| Round | Result | Lean source | Manifest | Log |
| --- | --- | --- | --- | --- |
| [223](proof223/Field.md) | Covariance matrix order under external fields | [Fields223](proof223/Fields223.lean) | [JSON](proof223/Checked223.json) | [Log](proof223/Verified223.log) |
| [224](proof224/Bridge.md) | From a single bond to a sixth-moment bound for field removal | [Power224](proof224/Power224.lean) | [JSON](proof224/Checked224.json) | [Log](proof224/Verified224.log) |
| [225](proof225/Certificate.md) | A single coefficient table, a neighbor recurrence and an absolute tail bound | [Stop225](proof225/Stop225.lean) | [JSON](proof225/Checked225.json) | [Log](proof225/Verified225.log) |
| [226](proof226/Capacity.md) | A massive variance bound in 3D and the infinite-volume constant 5 | [Torus226](proof226/Torus226.lean) | [JSON](proof226/Checked226.json) | [Log](proof226/Verified226.log) |
| [227](proof227/Bound.md) | From bond deletion to low-frequency variance on even 3D tori | [Endpoint227](proof227/Endpoint227.lean) | [JSON](proof227/Checked227.json) | [Log](proof227/Verified227.log) |

</details>

<details>
<summary>Early records and supplementary verification logs</summary>

- Rounds 1–132 include [early project notes](RESEARCH-STATE.md), [formalization gaps](ProofGapIndex39.md), [low-temperature coefficients](CubicFirst130.lean), [polynomial exclusions](GermPoly130.lean) and the [round 132 rebuild](Verify132.log).
- Rounds 133–138 have a [verification manifest](ArchiveVerify133-138.json) and a [module log](ArchiveVerify133-138.log). Round 136 also includes [initial](Verify136.log), [supplementary](Verify136-supplemental.log) and [final](Verify136-final-modules.log) logs.
- Round 148 includes the [original argument](Isotropic148.md), [initial manifest](Checked148.json), [original audit](Audit148.py) and [reproduction notes](Resume148.md#复验与接续). Later modules cover [weak convergence](SampleWeak148.lean), [path witnesses](WitnessPoly148.lean), [cylinder limits](CylinderLimit148.lean), [lattice transfer](GridTransfer148.lean) and [differential transformations](DiffTransform148.lean).

</details>

## Papers, citation and licensing

| Manuscript | Files |
| --- | --- |
| Fixed-temperature distance generating function, inverse-transfer spectral tails and forward transfer, with authorship and AI disclosures | [Preprint PDF](paper/ising3d_distance_gf_zenodo.pdf) · [LaTeX](paper/ising3d_distance_gf_zenodo.tex) |
| An alternative typesetting of the same research | [PDF](paper/ising3d_distance_gf_paper.pdf) · [LaTeX](paper/ising3d_distance_gf_paper.tex) |
| Round 148 argument with source and verification references | [Markdown](paper/round148_paper_en.md) · [PDF](paper/round148_paper_en.pdf) · [LaTeX](paper/round148_paper_en.tex) |

See [CITATION.cff](CITATION.cff) for the preprint and accompanying formalization. When citing an individual computation, include its round and commit hash. The code is available under the [MIT License](LICENSE). The first preprint above specifies [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
