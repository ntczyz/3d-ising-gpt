# Lean audit of NERV-WMY’s three-dimensional Ising results

[简体中文](README.md) · **English** · [Reproduction](Reproduce.md#english) · [Upstream audit bundle](packages/upstream.zip) · [Research repository](../README.en.md)

**20 December 2026.** [NERV-WMY’s zero-field proof](https://github.com/NERV-WMY/ising-cubic-pressure-lean/tree/d38861e450ff514ee01b2e63c94f488a833cd47e) starts with spin configurations on a finite periodic cube and derives an absolutely convergent series of two-angle integrals for the thermodynamic pressure. It gives explicit error bounds for every ferromagnetic coupling $K\ge0$, including the critical coupling. The selected statements in all four pinned projects passed replay from an empty Lean 4.33.1 environment.

## Results by the original authors

The first column links to the original source. The two rightmost columns link to the selected declarations and our replay logs.

| Pinned source | Result checked | Math modules | Selected roots | Reachable declarations |
|---|---|---:|---:|---:|
| [Zero field · d38861e](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic.lean#L13-L30) | Two-angle series, truncation and finite-volume error, [free-boundary limit](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic/Free.lean) | 23 | [64](evidence/zero.txt) | [50,052](evidence/zero.log) |
| [Real field · 93efa9a](https://github.com/NERV-WMY/ising-cubic-field-lean/blob/93efa9a5d6129f183543f23168044723d714f018/Cubic.lean#L63-L88) | Finite partition sum and thermodynamic pressure for any real uniform field | 22 | [61](evidence/field.txt) | [50,109](evidence/field.log) |
| [Finite volume · a16b5de](https://github.com/NERV-WMY/ising-cubic-partition-lean/blob/a16b5decfc4c2ad7edb6daad00eb0220e451475a/Cubic.lean#L11-L32) | One-angle integral and exact discrete quadrature on a periodic cube at zero field | 6 | [13](evidence/partition.txt) | [37,746](evidence/partition.log) |
| [Critical behavior · 74685f8](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Exponent.lean#L15-L33) and [beta-v1](https://github.com/NERV-WMY/ising-cubic-critical-lean/releases/tag/beta-v1) | Threshold, exponent criteria, existence of the ordered-side magnetization exponent $\beta$ | 170 | [410](evidence/critical.txt) | [263,024](evidence/critical.log) |

A root can be a definition or a theorem. The last column includes dependencies from Lean, Mathlib and each project. The rows overlap. The critical set comprises 346 threshold targets and 64 exponent targets. All hypotheses remain part of the checked statements. See the [revision record](audit/ReleaseReview.json) and [file index](checks.json).

## Zero-field pressure

On a periodic cube of side $N\ge3$, spins take the values $\pm1$ with weights $\exp(K\sum_{\langle i,j\rangle}\sigma_i\sigma_j+h\sum_i\sigma_i)$. Count each undirected nearest-neighbor bond once. Write $p_N=N^{-3}\log Z_N$ for dimensionless pressure. The free energy per site is $-k_BT p_N$.

Let $B_n(K)$ be the angular integral in [`two_angle_limit`](https://github.com/NERV-WMY/ising-cubic-pressure-lean/blob/d38861e450ff514ee01b2e63c94f488a833cd47e/Cubic.lean#L23-L29). The auxiliary cube has side $n+1$. At $h=0$,

$$
p(K,0)=\lim_{N\to\infty}p_N(K,0)
=3K+\sum_{n=2}^{\infty}\frac{3(1-B_n(K))}{2(n-1)(n+2)}.
$$

For $S_M$ truncated at $n=M$, $M\ge1$, set $T_M=\tfrac12(1/M+1/(M+1)+1/(M+2))$. The two bounds are

$$
|p-S_M|\le T_M,\qquad |p_N-p|\le2T_N.
$$

The truncation bound assumes exact integrals. An independent finite-volume formula in the partition project has $2^{3N^3}$ grid points. A fixed number of angular variables alone gives no efficiency guarantee. Absolute convergence on the real axis alone does not justify termwise differentiation at criticality. See the [detailed zero-field audit in Chinese](ZeroField.md).

## Two approaches to criticality

**Upstream theorem.** At zero field, approach the critical coupling from the ordered side. Drawing on [CLMX](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/tree/f339630163792719524599b8a05268244be3bf3a), NERV-WMY proves $\lim_{t\downarrow0}\log m_+(K_c+t)/\log t=\beta$ and [`1/4 < β ≤ 1/2`](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Exponent/Formula.lean#L12-L23). The [upstream results table](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/data/results.csv) lists a criterion for $\delta$. The [article comparison](Columns.md) distinguishes the hypotheses of the other exponent formulas.

**Independent Round 229 supplement in this repository.** Fix $K=K_c$ and take the field to zero through positive values. Write $M=\partial_h^+p$. Let $G(r)$ be the critical zero-field axial two-point function in the free-boundary limit. Using the published lattice results, the [supplement](Patch229.md) proves existence of $P=\lim_{r\to\infty}G(2r)/G(r)$ and

$$
\lim_{h\downarrow0}\frac{\log M(K_c,h)}{\log h}
=\frac{-\log P}{2\log8+\log P}=\frac{1}{\delta},
\qquad 3\le\delta<5 .
$$

The scaling relation has precedents, including [Goel, Theorem 1.3](https://hexagonmath.org/pdf/2612.03270v2#page=1) and [Li, Mei and Xia, Corollary 1.2](https://arxiv.org/pdf/2612.27027#page=2). The result concerns a logarithmic exponent. It leaves the value of $P$, the precise value of $\delta$, the amplitude and the specific-heat exponent undetermined. The [statement with all quantifiers](lean/PrefixRev229Sharp.lean), [applications](lean/CriticalField229.lean) and [replay log](evidence/isotherm.log) belong to this supplement. Its targets are counted separately.

## Reproduction

From the repository root with Python 3.10 or later, run

```shell
python -B nerv-ising-audit/verify.py
```

The command checks the files, archive contents, target lists and recorded results offline. [Replaying the mathematics](Reproduce.md#english) requires Lean and external dependencies. See the [kernel replay driver](audit/SplitClosure.lean).

The critical check used the published proof streams. We did not regenerate them from the full CLMX project. Four upstream modules used a reduced Mathlib import list under memory constraints. Replay obtained their reachable dependencies from the full library. We compiled 43 supporting modules of the supplement separately and replayed [five final applications](evidence/IsoApps.log) from an empty kernel. We did not compile the combined application file in one frontend session.
