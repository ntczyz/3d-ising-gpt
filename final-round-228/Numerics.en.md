# Numerical checks and negative controls

[简体中文](Numerics.md) · **English**　|　[Findings](README.en.md) · [Derivation and assumptions](Derivation.en.md) · **Numerical checks** · [Reproduction](Reproduce.en.md)

This page covers Eqs. (3.9), (3.19), (4.26), (4.45), (6.6), (8.2) and (8.8), Section 8.3 and Appendices A–D of the [manuscript by Li et al.](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf). Integer counts test finite coefficients exactly. Reproducing a fit checks consistency with the numerical method described. The [independent proof](Derivation.en.md) addresses all orders.

## 1. Reconstructing the table from the lattice

[Boxes228.py](Boxes228.py) reads neither the authors' coefficients nor the project's earlier high-field table. It adds spins one site at a time in a rectangular box with exterior spins fixed positive. It retains the last $ab$ occupation bits on a cross-section and counts a minus spin as it leaves that section. For each total $j$ of minus spins, it counts internal minus–minus bonds $e$ and assigns the monomial $y^{3j-e}$. The sum rule $\sum_e c_{j,e}=\binom{abc}{j}$ checks the counts.

At $N=12$, take $1\le a\le b\le c$ and $r=N+2-a-b-c\in\{0,1,\dots,5\}$. This gives 67 box shapes. The weight is the number of distinct axis permutations times $(-1)^r\binom5r$. Taking a second difference in each direction of the translation count for the minimal bounding box gives these weights. A connected support of at most $N$ sites has bounding side lengths summing to at most $N+2$. Grouping weights by this sum gives the six layers.

The [full output](BoxResult228.json) lists each row in ascending powers of $y$. The finite calculation uses plus-boundary boxes and the main proof uses periodic cubes. A separate comparison with connected-support data from rounds 192 and 196 agrees through order eight. An invertible change of variables in old data does not count as an independent sample.

The [log](Check228.log) of [Check228.py](Check228.py) records these checks.

* The first three rows match all printed entries in Eqs. (A.20)–(A.21). The first twelve rows contain $\sum_{n=1}^{12}(2n+1)=168$ integers. Each order admits $n$ exact divisions by $1-y$. The forward and inverse moment transforms and the balanced-residue extraction of Appendix B all agree.
* Set $v=\tanh K$. After subtracting $\log 2+3\log\cosh K$, the coefficients of the zero-field pressure at $v^2,v^4,\ldots,v^{12}$ are $0,3,22,375/2,1980,24044$. Odd powers vanish through this order. This agrees with [Arisue and Fujiwara, Table I](https://arxiv.org/pdf/hep-lat/0209002#page=3).
* The zero-field susceptibility $\chi_2$ through $v^{12}$ agrees with [Butera and Comi, page 2](https://arxiv.org/pdf/hep-lat/0006009#page=2), ending at $182265822$. The log also lists $\chi_4$. This check does not extend to order 34.
* In the low-temperature variable $y=e^{-4K}$, the dimensionless energy relative to the ground state, $3-\partial_K\psi$, matches [Bhanot, Creutz and Lacki, Table I](https://arxiv.org/pdf/hep-lat/9206020#page=9) through $y^{16}$, ending at $-13680288$. The table uses $e^{-2K}$, so this is its term of order 32.

## 2. Exact Galois projections

[Trace228.py](Trace228.py) reduces integer polynomials modulo cyclotomic polynomials. This makes exact cancellation distinguishable from a small floating-point residual. On an isolated vertex, a square, a six-arm star and two squares sharing an edge, expand the four choices on each edge and apply the seven-phase projection. Each result agrees with independent spin enumeration. For each graph, take the cyclotomic norm for $m=1,\ldots,12$ and check the first two nonconstant terms,

$$
 [t^m]\mathcal C_m=H_m[Q],\qquad
 2[t^{2m}]\mathcal C_m=H_{2m}[Q]+H_m[Q]^2.
$$

Extracting coefficients from $P_n$ with $2n+1$ phases succeeds in all 168 cases. Two deliberate changes expose errors.

1. Six phases on the six-arm star identify exponent $6$ with exponent $0$. The constant term becomes 2 instead of 1.
2. Using $2n$ phases to extract the order-$n$ row merges the constant and leading terms. All twelve rows fail.

See [Trace228.log](Trace228.log). These finite checks test phase counts and normalization. The all-order Lean proof constructs the coefficients from the occupation polynomial without enumerating the conjugates in each extension field.

## 3. Critical temperature bounds and extrapolation

We located candidate roots of Eq. (8.2) with 42 rational bisection steps. Bisection alone cannot identify the largest root. For the right endpoint $b$, substitute $y=(b+s)/(1+s)$ and compare the coefficients of $(1+s)^dX_N(y)$ with those of $(N+1)^{1/4}(1+s)^d$, where $d=\deg X_N$. For positive coefficients, fourth powers remove the radicals in exact rational arithmetic. This certifies that the whole interval $[b,1]$ lies below threshold.

| $N$ | Largest $y_N$ (approx.) | Temperature upper bound at this order from Eq. (8.3) (approx.) |
|---:|---:|---:|
| 1 | 0.85342826279 | 46.6329704 |
| 2 | 0.81745486607 | 30.5257422 |
| 4 | 0.77414891958 | 21.0163156 |
| 8 | 0.72856998013 | 15.4702207 |
| 12 | 0.70263994237 | 13.3331020 |

These decimals illustrate the rate of convergence. The log gives the rational enclosures. For Eq. (8.8), direct integration and the integer sum give exactly the same $\widehat y_n^{n+2}$ for $n=1,2,3$, namely $36/5,\ 33727/6006,\ 13150747220027/3221552029696$.

The value $k_BT_c/J=4.51151873$ in Table 2 comes from modified-ratio extrapolation in Section 8.3. The constrained fit in [Ferrenberg et al., Table X](https://arxiv.org/pdf/1806.03558#page=12) gives $K_c=0.221654626(5)$, whose reciprocal is $4.51152326(10)$. The manuscript's value is about $4.53\times10^{-6}$ lower, roughly one part per million. This agrees with its description of the discrepancy. The gap exceeds the stated uncertainty of the Monte Carlo estimate alone. The manuscript supplies no rigorous interval of comparable precision for the extrapolation.

## 4. Reconstructing 50 specific heat values from independent series

We used the printed values $k_BT_c/J=4.51151873$, $\alpha=0.11015$ and $\delta=0.52$. None of the Monte Carlo comparison points were used to fit parameters. The high-temperature pressure through $v^{34}$ comes from [Arisue and Fujiwara, Table I](https://arxiv.org/pdf/hep-lat/0209002#page=3). The low-temperature pressure through $y^{32}$ comes from the last column of [Andrén, Table 2](https://arxiv.org/pdf/0706.3116#page=9), at even indices $2n$. These inputs allow an independent check of the step from thermodynamic series to the specific heat curve.

Write $W=\partial_K^2\psi$, so that $c/k_B=K^2W$. Use $z=(v/v_c)^2$ at high temperature and $z=y/y_c$ at low temperature. With $u=1-(1-z)^\delta$, reconstruct a Padé approximant to $(1-z)^{1+\alpha}z^{-j}dW/dz$ as a function of $u$. Take $j=0$, $[7/8]$ on the high-temperature side and $j=2$, $[14/15]$ on the low-temperature side, adding the manuscript's correction on the latter. To avoid subtracting two divergent quantities at criticality, put $s=-\log(1-z)$ and write $dW=e^{\alpha s}A(s)\,ds$. The finite regular part is

$$
 W(0)-\frac{A(\infty)}{\alpha}
 +\int_0^\infty e^{\alpha s}\bigl(A(s)-A(\infty)\bigr)\,ds .
$$

Matching the pressure, its first derivative in $K$ and this regular part on the two sides gives three linear equations. Their solution is $b_0\simeq1.40891202$, $b_1\simeq-12.73775448$, $b_2\simeq26.94962709$. These numbers were fixed before comparing the 50 points. Two choices of precision and quadrature size gave a maximum change below $3.75\times10^{-19}$ across the 50 values. This measures numerical integration stability only. It does not bound the physical extrapolation error.

We compared point by point with [Feng and Blöte, Table III](https://arxiv.org/pdf/0912.1467#page=20). The calculation fell within the quoted uncertainty at 16 of 19 high-temperature points and 29 of 31 low-temperature points. The largest relative discrepancy was **0.6734528797%**, reproducing the reported **45/50** and **0.6735%**. Five points fell outside.

| $K$ | Computed $c/k_B$ | Relative discrepancy | Absolute discrepancy / quoted uncertainty |
|---:|---:|---:|---:|
| 0.190 | 0.21481197 | +0.16879% | 1.034 |
| 0.216 | 0.54605766 | −0.29440% | 1.027 |
| 0.217 | 0.58893970 | +0.67345% | 1.970 |
| 0.232 | 1.76957150 | +0.08889% | 1.048 |
| 0.240 | 1.46886036 | +0.19511% | 1.430 |

See the [full results](Heat228.log) and [calculation](Heat228.py). We reconstructed the central curve. We did not reproduce the full uncertainty bands of Figure 1 or infer $T_c$ and $\alpha$ from scratch from order-34 higher susceptibilities. At the time of the repository snapshot, we could not locate version `652fb329` cited in [105] or the computational manuscripts and sources cited in [107] and [108] there. The paper reports $\alpha=0.11107,0.11015,0.10892$ for $\delta=0.49,0.52,0.55$, respectively. This shows visible sensitivity to the extrapolation method.

[Findings](README.en.md) · [Derivation and assumptions](Derivation.en.md) · [Reproduction](Reproduce.en.md)
