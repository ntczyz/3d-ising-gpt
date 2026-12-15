# The three-dimensional Ising model and the search for an exact solution

[简体中文](README.md) · **English**　|　[Preprint](paper/ising3d_distance_gf_zenodo.pdf) · [Literature formal audit](formal-audit/FORMALIZATION_SUMMARY.md) · [Failed approaches](docs/FAILURES.en.md) · [Reasoning token guide](docs/TOKEN-USE.en.md) · [Verification](#verify) · [Round index](#round-index) · [Research plan](docs/next-187.md)

**Updated 13 December 2026 through round 187.** This project studies the zero-field ferromagnetic Ising model on the simple cubic lattice with uniform nearest-neighbor coupling. We seek an exact solution at all temperatures and investigate which classes of functions can represent it. An all-temperature closed form remains open. The exclusions obtained so far apply to specific classes of representations.

**[Failed approaches and corrections, rounds 1–187](docs/FAILURES.en.md)**　Which conjectures have counterexamples, and which still lack a proof? The review covers the small-section quartic, a ranking reversal caused by shared spins, a missing denominator term in round 182 and the recurring line 11 diagnostic in Lean runs.

**[Lean 4 formal audit of the 924-paper 3D Ising literature corpus (`formal-audit/`)](formal-audit/FORMALIZATION_SUMMARY.md)**　A standalone Lean 4.8.0 audit covering 924 arXiv papers (18 Tier A claimed exact solutions, 47 Tier B rigorous results, and 859 Tier C numerical/CFT papers), with **90 self-contained Lean 4 modules** (18/18 Tier A + 47/47 Tier B + 24 core Tier C CFT/Bootstrap/fuzzy-sphere/Monte Carlo papers + `TierC_Benchmarks`), verified **90/90 passing with zero `sorryAx` and standard axioms only**. See [audit summary](formal-audit/FORMALIZATION_SUMMARY.md), [924-paper status CSV](formal-audit/corpus_audit_status.csv), and [batch verifier](formal-audit/lean/check_all.ps1).

## Why zero distance matters

Consider two aligned horizontal bonds separated by $n$ layers. Let $\varepsilon_n$ be the product of the two spins on the bond in layer $n$, and let $K=\beta J$ be the dimensionless coupling. The generating function collects the bond covariances at all separations.

$$
c_n(K)=\operatorname{Cov}_K(\varepsilon_0,\varepsilon_n),
\qquad G(K,z)=\sum_{n\ge0}c_n(K)z^n .
$$

At $z=0$ only the variance of one bond remains. Since $\varepsilon_0^2=1$, we have $G(K,0)=1-u(K)^2$, where $u(K)=\langle\varepsilon_0\rangle_K$ is the nearest-neighbor correlation. Knowing this term would determine $u$ on the high-temperature branch. We could then recover the pressure $p$, the log partition function per site, from $p'(K)=3u(K)$ and $p(0)=\log 2$.

| Held fixed | Variable | Result and scope |
| --- | --- | --- |
| $0<K<\infty$ | Distance weight $z$ | The [round 148 preprint](paper/ising3d_distance_gf_zenodo.pdf) gives an argument for differential transcendence of $G$ in $z$. The [Lean theorem](DiffTransform148.lean) states the required spectral and path hypotheses. |
| A transcendental number $0<z<1$ | Coupling $K$ | [Round 186](Temperature186.md) argues for differential transcendence of $G$ in $K$ near the high-temperature expansion point. [Lean](Shell186Order.lean) checks a key formal step. |
| $z=0$ | Coupling $K$ | [Round 187](Resume187.md) gives an order-by-order reconstruction. Differential transcendence of $G(K,0)$ and of $p(K)$ in $K$ remains open. |

A function is **differentially transcendental** over a given field if no nonzero polynomial over that field vanishes on the function and finitely many of its derivatives. Round 186 uses the fact that a transcendental number cannot be a root of a nonzero polynomial with rational coefficients. At $z=0$ every term with a factor of $z$ disappears, so that argument breaks down.

### The next independent check

Write $t=\tanh K$. The [eighth-order identity](Recover187.md) relates the zero-distance coefficient to nine positive-distance coefficients.

$$
[t^8]c_0=24+\sum_{j=1}^{9}(-1)^{j+1}\binom{9}{j}[t^{8+2j}]c_j .
$$

The correction 24 comes from six final states in the four-spin spectral band, each with leading amplitude 2. [Two calculations](TestTransfer187.log) test different geometries. On an infinite tube with a $4\times3$ cross section, the identity holds with $-988$ on the left. Independent polygon counts on the infinite cubic lattice give $-1232$, which predicts a weighted sum of $-1256$. **The next test is to compute those nine terms directly on the infinite lattice**, then examine the new four-spin correction at order ten.

[An alternative positive spectrum](Match187.md) can match a prescribed finite expansion window and a finite set of compatible local tests while its zero-distance function remains differentially algebraic. The construction does not realize an infinite-volume Gibbs state. The [research plan](docs/next-187.md) therefore prioritizes local identities and coupling derivatives that must hold at all separations in the same state.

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

From the repository root, run these two commands with Python 3. They check source hashes, dependencies and archived logs offline. Lean is optional for these audits.

~~~sh
python verify_all.py --audit-only
python verify_rounds.py
~~~

| Scope | What the audit covers |
| --- | --- |
| [Extended round 148 package](verify_all.py) | The [manifest](CheckedAll148.json) and [log](VerifiedAll148.log) cover 31 modules. Of these, 26 avoid native evaluation and 5 report `Lean.ofReduceBool`. |
| [Rounds 149–187](verify_rounds.py) | 651 targets across 39 rounds, or 663 distinct local modules including dependencies. The [rounds 149–173 guide](docs/2026-12-12.md) identifies the two files using native evaluation. The [rounds 174–187 guide](docs/2026-12-13.md) includes a [fresh build log for rounds 186–187](docs/replay-186-187.log). |

For a fresh build, use [Lean 4.8.0](lean-toolchain) and [Mathlib 4.8.0](lakefile.lean). The example builds the [round 148 subset without native evaluation](Ising148Pure.lean), then recompiles round 187 and its dependencies in a temporary directory.

~~~sh
lake exe cache get
lake build Ising148Pure
lake env python verify_rounds.py --replay 187
~~~

The [full round 148 build](Ising148All.lean) includes modules that use native evaluation. Running `python verify_all.py` rewrites that package’s manifest and log. Each Lean result is only as broad as its stated hypotheses and conclusion. Parts of the spectral representation, thermodynamic limits and lattice counting arguments still rely on written proofs. Independent computations test specific instances.

<a id="round-index"></a>

## Round index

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
