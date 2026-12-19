# Final round 228 · Independent verification of the arithmetic series for the 3D Ising model

[简体中文](README.md) · **English**　|　**Findings** · [Derivation and assumptions](Derivation.en.md) · [Numerical checks](Numerics.en.md) · [Reproduction](Reproduce.en.md)

We checked the 18 December 2026 manuscript [*An exact solution to the three-dimensional Ising model: the arithmetic construction*](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf) by Jinzheng Li, Yuqi Li, Yidi Qi and Hao-Yu Sun. Page numbers below refer to the PDF. Subtract three for the printed page number.

**Starting from the spin partition function on periodic cubes, we independently proved the pressure series of Theorems 5.3 and 6.1 in Lean 4.** The proof covers all finite ferromagnetic couplings $K\ge0$ and all real uniform fields $h$, including zero field and the critical temperature. Page 4 of the PDF defines an exact solution as a convergent series with a finite formula for each coefficient in terms of local Boltzmann weights. The main formula meets that definition. Our proof also establishes the integer polynomial structure and a uniform remainder bound. It uses neither numerical fits nor the differential Galois argument.

The result leaves open an Onsager-type finite-dimensional closed form at zero field, exact critical exponents and the existence of higher-order linear differential equations for the zero-field pressure as a function of temperature. We make no claim about priority.

[Pressure proof](IsingPressure.lean) · [Magnetization and criticality](IsingCritical.lean) · [47 source modules](modules/) · [Module log](modules/Verified228.log) · [Verification script](Run228.py) · [Checksums](SHA256SUMS)

## Formula and error bound

Consider a periodic simple cubic lattice of side $L\ge3$, with spins $\sigma_i=\pm1$ and each nearest-neighbor bond counted once. Write $K=J/(k_BT)\ge0$ and let $h$ be the dimensionless uniform field. Define

$$
 Z_L=\sum_\sigma \exp\!\left(K\sum_{\langle i,j\rangle}\sigma_i\sigma_j+h\sum_i\sigma_i\right),
 \quad \psi(K,h)=\lim_{L\to\infty}\frac{\log Z_L}{L^3},\qquad y=e^{-4K}.
$$

The free energy per spin is $-k_BT\psi$. The independent formal proof gives

$$
 \psi(K,h)=3K+\log(2\cosh h)-
 \sum_{n=1}^\infty \frac{P_n(y)}{n}
 \left(\frac{1-y}{4\cosh^2 h}\right)^n,\qquad
 P_n(y)=\sum_{k=0}^{2n}a_{n,k}y^k,\quad a_{n,k}\in\mathbb Z.
$$

Here $P_n$ is the manuscript's $\mathrm{Pal}_n$. For example, $P_1=1+y+y^2$ and $P_2=3+6y+9y^2+8y^3+7y^4$. For a fixed order $n$, any one periodic cube with $L>2n$ suffices. A combination of smaller rectangular boxes is useful in numerical work.

For the truncation $\psi_N$ after $N\ge1$ terms,

$$
0\le \psi_N-\psi\le \frac{\operatorname{sech}^{\,2N+2}h}{\sqrt N}.
$$

This implies uniform convergence even at $h=0$ and $K=K_c$. It requires no analyticity at criticality. Computing the coefficients still costs more as the order increases. For instance, $N=10^6$ suffices to certify an absolute error of $10^{-3}$ from this general zero-field bound alone. The actual error can be much smaller.

## Scope of the audit

| Claim | Evidence and limitations |
|---|---|
| Coefficients and pressure in Theorems 4.3, 4.4, 5.3 and 6.1 | See `stableTable`, `palEq`, `palDegree` and `exactSolution` in the [pressure proof](IsingPressure.lean). The main theorem takes real $K,h$ and the hypothesis $K\ge0$. [Transcript](IsingPressure.log) |
| Positive-field magnetization, the right limit at zero, Eq. (8.4) and $m_{\rm sp}^2\le4r\,m_r$ for $r\ge1$ | `pressureDerivative`, `zeroFieldLimit`, `magnetBound` and `magneticSquare` in the [second Lean file](IsingCritical.lean) use the same infinite-volume pressure. |
| Critical temperature in Eq. (8.3) | `criticalRecovery` proves existence and convergence of the least positive roots and monotone improvement of the upper envelope. It assumes $K_c>0$, quantitative sharpness and a subcritical response bound. The [end of the log](IsingCritical.log) gives the precise statements. |
| Equations (8.8)–(8.9) | Under $0<K_c<K$, $r\ge1$ and `sharp Kc`, Lean reaches `fieldFloor`, the pointwise bound before integration. We checked the beta integral, limiting estimates and first three rational values separately. The full integral limit is not formalized here. |
| Kummer trace, cyclotomic norms, oblique planes, magnetization asymptotics and Appendix G | We checked the arguments on paper, with [exact tests and negative controls](Trace228.log) for the trace and norm. We did not replay every original proof in Sections 3–8. |
| Appendix D | The [specific heat reconstruction](Heat228.log) recovers 45/50 and a maximum relative discrepancy of 0.6734529%. It takes the manuscript's $T_c$ and $\alpha$ as inputs. We did not independently generate the full order-34 susceptibility data. |

## Interpreting the result

Each finite truncation is even and smooth in $h$. The infinite sum can develop a cusp in the ordered phase. Differentiating at positive field and then taking $h\downarrow0$ allows spontaneous magnetization. A second distinction concerns the critical temperature. Equation (8.3) gives convergent upper bounds. The number **4.51151873** in Table 2 comes from an extrapolation of the order-34 susceptibility series.

The manuscript also uses oblique planes perpendicular to $(1,1,1)$ on PDF pages 42–46. It keeps boundary interactions indexed by all finite sets of spins, proves contraction for $|t|\le1/32$ and uses uniqueness to identify the pressure. This supports retaining higher-order interactions in our earlier approach. A fixed-dimensional layer recursion remains open.

**The zero-field restriction matters.** Theorem 6.8 fixes a transcendental value of $y$ and varies the field. On the zero-field curve $\xi=(1-y)/4$, both variables move. PDF pages 88–89 explain how the restriction can destroy transcendence. The theorem does not rule out an analytic representation of the three-dimensional zero-field model in general.

## Provenance of the manuscript and proofs

At **09:21 UTC on 19 December 2026**, the [public repository cited in the manuscript](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/tree/7684b6cec54a9375f7e52d24d1ed847e0a1ce588) showed one branch, `main`, and [one commit](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/commit/7684b6cec54a9375f7e52d24d1ed847e0a1ce588). Its tree contained only `Ising-Galois.pdf`. The Git blob matched the PDF we checked. We found no Lean source in the public branches, refs, releases or pull requests at that time. The [snapshot record](Provenance228.json) makes no claim about later uploads.

Page 9 states that one Lean 4 file verifies all theorems in Sections 3–8, excluding numerical work. We could not replay the authors' original file. This directory contains the independent proofs written for this project and their verification logs. The cover label `arXiv:submit/8459785` identifies a submission. The planned posting date in a commit message does not establish publication or peer review.

The same proofs are supplied in two layouts. The [axiom log](IsingCritical.log) contains 160 reports for 159 distinct declarations because `Yang192.unit` was checked twice. Read the hypotheses of each theorem as well, particularly `sharp` and `regularBelow` for the critical temperature.

[From spins to the series](Derivation.en.md) · [Twelve orders and 50 specific heat points](Numerics.en.md) · [Run Lean locally](Reproduce.en.md)
