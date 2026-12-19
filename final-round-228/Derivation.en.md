# From spin configurations to the arithmetic series

[简体中文](Derivation.md) · **English**　|　[Findings](README.en.md) · **Derivation and assumptions** · [Numerical checks](Numerics.en.md) · [Reproduction](Reproduce.en.md)

This note follows the [manuscript by Li et al.](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf). The Lean names below can be found in [IsingPressure.lean](IsingPressure.lean) or [IsingCritical.lean](IsingCritical.lean), principally in the namespace `Audit228`. We specify the physical quantity first and then derive the same formula independently.

## 1. Lattice, normalization and sign

Write $T_L=(\mathbb Z/L\mathbb Z)^3$ and $V=L^3$. Each vertex contributes one outgoing bond along each positive axis. Taking $L\ge3$ excludes loops and parallel edges. For a set $S$ of minus spins, let $b(S)$ count bonds with unlike endpoints and $e(S)$ count bonds with both endpoints in $S$. Then

$$
\sum_{\langle i,j\rangle}\sigma_i\sigma_j=3V-2b(S),\qquad
\sum_i\sigma_i=V-2|S|,\qquad b(S)=6|S|-2e(S).
$$

Put $q=e^{-2K}$, $y=q^2$ and $t=e^{-2|h|}$. Define

$$
 Q_L(t,y)=\sum_S t^{|S|}y^{b(S)/2},\quad
 H_L(t,y)=\sum_{S\ni o} t^{|S|}y^{b(S)/2}.
$$

Here $H_L$ is the numerator for a fixed root spin constrained to be negative. We reserve $H_m[Q]$ for the logarithmic derivative coefficients in the paper. A global spin flip allows us to use $|h|$, giving $Z_L=\exp((3K+|h|)V)Q_L$. This fixes all coupling, field and volume factors. See `cubicZ`, `torCount`, `normalizedZ`, `cutEqual` and `cutHalf`.

Translation symmetry gives $V H_L=t\partial_t Q_L$. Since $Q_L(0)=1$, formal division of $H_L$ by $Q_L$ at the origin uses integer polynomial arithmetic. If $r_i$ are the roots counted with multiplicity, then

$$
 G_m=-[t^m]\frac{H_L}{Q_L}
 =-\frac mV[t^m]\log Q_L
 =\frac1V\sum_i r_i^{-m}\qquad(m\ge1).
$$

In particular, $G_1=-y^3$, with the sign in Eq. (3.30). See `pinDeriv` for the conversion between a pinned vertex and the full lattice, and `markThread`, `markValue` and `directCorrect` for identities valid with repeated roots.

## 2. Stabilization at every finite order

The manuscript uses occupation ratios after vertex deletion to localize order $m$ to a neighborhood of radius $m-1$. Our proof uses a swap. For $L,M>2m$, choose minus-spin sets $S,T$ on the two tori with $|S|+|T|=m$. Translate both roots to $(m,m,m)$ and form shells by the maximum coordinate distance in the common region.

1. Among radii $0,1,\ldots,m$ there are $m+1$ shells. The two configurations together meet at most $m$ of them. Take the smallest radius $r$ with both shells empty.
2. Exchange the configurations strictly inside $r$. The set of occupied sites in the common region, taking the union of the two configurations, is unchanged. The same radius will be chosen on a second pass, which undoes the swap.
3. A nearest-neighbor edge cannot jump across an empty shell. Interior edges exchange their contributions in pairs, as do edges meeting the empty shell from inside. Exterior edges remain fixed. Even for side $2m+1$, the endpoints of a wrapping edge lie on the outermost shell or farther out. The total number of minus spins and the sum of the two cut sizes are preserved.
4. For $r>0$ the occupations at the two roots are exchanged. For $r=0$ both roots are unoccupied. Hence $[t^m]\bigl(H_L Q_M\bigr)=[t^m]\bigl(Q_L H_M\bigr)$.

Apply this at each order $j\le m$. Both denominators have constant term one, so the coefficients of the two ratios agree through order $m$. The Lean chain `hole`, `occupiedCross`, `periodicAligned`, `pinCross`, `torNewton` and `stableTable` connects the swap to actual periodic cubes. It proves stabilization directly.

## 3. Integer coefficients with the temperature retained

Fix $n$. One possible side is $L=2n+3$. Write $Q_k=[t^k]Q_L$ and $H_k=[t^k]H_L$. Use

$$
 U_{0,k}=H_{k+1},\qquad
 U_{j+1,k}=U_{j,k+1}-U_{j,0}Q_{k+1},\qquad
 G_{j+1}=-U_{j,0}.
$$

Each step subtracts the row's constant term times $Q_L$ and shifts the remaining coefficients by one. The triangle $j+k<n$ suffices for $G_1,\ldots,G_n$. See `zStep` over $\mathbb Z[y]$. The bound $b(S)/2\le3|S|$ gives $\deg G_j\le3j$ inductively.

Project each root of $Q_L$ to $\lambda_i=(1+\operatorname{Re}r_i)/2$. The finite Lee–Yang circle theorem gives $|r_i|=1$, and the positive point $1$ cannot be a root. Thus $0\le\lambda_i<1$. The pressure file includes the proof of `Yang192.unit` from round 192 and its dependencies. The fundamental theorem of algebra in `torSplit` accounts for all multiplicities. Put $m_{L,n}=V^{-1}\sum_i\lambda_i^n$. Expanding $(2+r_i+r_i^{-1})^n$ and pairing conjugate powers gives Eq. (4.26),

$$
 \frac{4^n}{2}m_{L,n} =
 C_n(y)=\frac12\binom{2n}{n}+
 \sum_{j=1}^n\binom{2n}{n+j}G_j(y)\qquad(L>2n).
$$

The left side stabilizes with $L$. Denote the stable moment by $m_n$. The central binomial coefficient is even for $n\ge1$. See `momentNewton` and `numeratorExact` for the identity, and `numeratorDegree` for the degree bound $3n$.

**A short divisibility argument works at every order.** On this fixed cube, each $\lambda_i\le\sum_j\lambda_j=V m_1$. Consequently

$$
 0\le C_n(y)\le (2V C_1(y))^n,\qquad 0\le y\le1.
$$

At $y=1$ we have $Q_L=(1+t)^V$. All $\lambda_i$ vanish and $C_1(1)=0$. With $n$ fixed, $V$ is a constant, so $C_n(y)=O((1-y)^n)$. Divide successively by the monic factor $y-1$ over the integers. At each step one-sided continuity makes the remainder vanish. Restoring the sign gives

$$
 C_n(y)=(1-y)^nP_n(y),\qquad P_n\in\mathbb Z[y],\quad \deg P_n\le2n.
$$

This agrees with Theorem 4.4 on PDF pages 30–31. The argument requires neither tracking the splitting of individual roots as the temperature changes nor coefficientwise positivity of $P_n$. See `valueBound`, `dividesRate`, `numeratorDiv`, `palEq`, `palDegree` and `intSeries`. For earlier work on this divisibility phenomenon, see [Bessis, Drouffe and Moussa](https://doi.org/10.1088/0305-4470/9/12/015) and [Moussa on the moment problem](https://www.numdam.org/item/AIHPA_1983__38_4_309_0/).

## 4. Reaching zero field and the critical temperature

Let $u=\tanh |h|$ and $w=1-u^2$. On taking the squared modulus, each root contributes one factor,

$$
 \left(\frac{Q_L(t,y)}{(1+t)^V}\right)^2
 =\prod_i(1-w\lambda_i),\qquad
 \psi_L=3K+\log(2\cosh h)-\frac12\sum_{n\ge1}\frac{m_{L,n}w^n}{n}.
$$

The square accounts for the factor $1/2$. An unpaired root at $-1$ in odd volume has $\lambda=0$ and contributes nothing. At zero field $w=1$ and still $w\lambda_i<1$ in each finite volume. Passing to the thermodynamic limit requires an estimate uniform in $L$.

The magnetization per spin is at most one. Monotonicity of $Q_L$ for nonnegative $t$ and logarithmic differentiation give $u V^{-1}\sum_i(1-w\lambda_i)^{-1}\le1$. Choose $u=1/\sqrt{n+1}$ separately at each order. Then

$$
 x^n(1+n(1-x))\le1,\qquad
 1-wx=u^2(1+n(1-x)),\quad 0\le x\le1,
$$

It follows that $0\le m_{L,n}\le1/\sqrt{n+1}$, also valid for the stable moments. For fixed $N$ the first $N$ terms agree whenever $L>2N$. Both tails lie in $[0,w^{N+1}/\sqrt N]$. One may therefore first let $L$ grow and then let $N$ grow. No smoothness at criticality or choice of critical exponent enters.

The main steps are `foldedRoots`, `spinBound`, `momentBound`, `tailEstimate`, `squeezeMoments`, `pressureLimit`, `itemEqual` and `exactSolution`. The index `L+3` ranges over all periodic cubes with side at least three. The definition of `entry n k` uses finite sets, integer polynomials and division. The Lean code contains noncomputable sections. A finite coefficient formula alone gives no efficient complexity bound.

## 5. Spontaneous magnetization and the critical temperature

Fix $K\ge0$. For $h>0$ take $u=\tanh h$, $w=1-u^2$ and $m_0=1$. Since $w<1$, a local geometric majorant permits termwise differentiation,

$$
 \partial_h\psi(K,h)=u\sum_{j\ge0}m_j w^j,\qquad
 m_{\rm sp}(K)=\lim_{h\downarrow0}\partial_h\psi(K,h)=\inf_{h>0}\partial_h\psi(K,h).
$$

Convexity gives the last equality. Normalize each configuration's weight by the partition function, apply convexity to the normalized exponentials and sum over configurations to obtain convexity of $\log Z_L$. Convexity survives the thermodynamic limit. The positive-field derivative is nonnegative and nondecreasing. See `pressureDerivative`, `convexPressure` and `zeroFieldLimit`. These steps make no assumption on the critical behavior of magnetization.

Let $X_N=\sum_{j=0}^N m_j$ and $u_N=1/\sqrt{N+1}$. Direct multiplication gives, for $0\le x\le1$,

$$
 \frac1{1-(1-u_N^2)x}\le\sum_{j=0}^N x^j.
$$

Truncate the geometric series on the left at any $M$, and average over roots in a common sufficiently large cube. Then let $M$ tend to infinity. This proves $m_{\rm sp}\le u_N X_N$. See `compareWindow`, `magCutoff` and `magnetBound`. Monotonicity of $m_j$ also gives $m_{\rm sp}\le ru+m_r/u$. When $m_{\rm sp}>0$, take $u=m_{\rm sp}/(2r)$ to get $m_{\rm sp}^2\le4r m_r$ for $r\ge1$. The zero case follows immediately. See `magneticSquare`.

### External inputs for Eq. (8.3)

* Take $0<K_c<\infty$. In the ordered phase assume $1-(K_c/K)^2\le m_{\rm sp}(K)^2$. This is `sharp`. Its physical basis is [Theorem 2.1 of Duminil-Copin and Tassion](https://arxiv.org/pdf/1502.03050#page=9) and the [erratum](https://doi.org/10.1007/s00220-018-3118-8). Applying it here also uses the identification of plus-phase magnetization with the right derivative at zero field.
* For each $0\le a<K_c$, take $B,\delta$ with $\delta>0$ such that $\partial_h\psi\le B\tanh h$ for $0\le K\le a$ and $0<h<\delta$. This is `regularBelow`. It follows from joint analyticity as in [Ott, Corollary 1.4](https://arxiv.org/pdf/1905.12928#page=5), field-reversal symmetry and compactness. A high-temperature expansion also covers a neighborhood of $K=0$. Only compact subcritical intervals are needed.

[IsingCritical.lean](IsingCritical.lean) proves the deduction of Eq. (8.3) from these hypotheses. They are explicit parameters of `criticalRecovery`. An axiom audit alone does not discharge them.

Where $X_N^4\le N+1$, the magnetization bound gives $m_{\rm sp}^2\le1/\sqrt{N+1}$. Hence

$$
 K\sqrt{1-(N+1)^{-1/2}}\le K_c.
$$

At $K=0$ one has $X_N=1$. For large $K$ the displayed inequality fails, so continuity yields a positive threshold root. Closedness gives a least positive root $K_N$, equivalently the largest $y_N=e^{-4K_N}$. Any sequence of threshold roots has upper limit at most $K_c$. Conversely, for fixed $a<K_c$, `windowBound` bounds $X_N$ by $B$ using finite partial sums of the nonnegative series and the field response bound. No root can remain in $[0,a]$ as $N$ grows. Thus $K_N\to K_c$ and

$$
 U_N=\min_{1\le n\le N}\frac{1}{K_n\sqrt{1-(n+1)^{-1/2}}}
 \quad\text{decreases to}\quad 1/K_c=k_BT_c/J .
$$

No monotonicity of $X_N$ in $K$ is assumed.

### A second limit in Eq. (8.8)

Let $y_c=e^{-4K_c}$. For $K>K_c$, exponential convexity and `sharp` give $y_c-y\le1-(K_c/K)^2\le4r m_r(y)$. See `fieldFloor`. The remaining argument here is on paper. Set $r=n^2$ and $I_n=\int_0^1y^n m_r(y)\,dy$. Termwise beta integration yields

$$
 4(r+1)(n+1)(n+2)I_n
 =\frac{8(n+1)(n+2)}{4^r}\sum_{k=0}^{2r}
 \frac{a_{r,k}}{\binom{r+n+k+1}{r+1}}=\widehat y_n^{\,n+2}.
$$

The factor $r+1$ and the lower index $r+1$ in the binomial denominator must occur together. Integrating the pointwise lower bound against $y^n$ from 0 to $y_c$ gives $y_c^{n+2}\le4r(n+1)(n+2)I_n$. The reverse bound needs stronger subcritical analyticity. For $y\ge y_c+\epsilon$, the generating function in $w$ has a common analytic neighborhood of $1$. Nonnegative coefficients then give $m_r\le C_\epsilon(1+\delta)^{-r}$. Elsewhere use $m_r\le1$. Taking the $(n+2)$-th root removes polynomial factors, and $r=n^2$ suppresses the exponential term. Hence $\widehat y_n\ge y_c$ and $\widehat y_n\to y_c$. Initial values can exceed one.

## 6. Additional arguments checked on paper

**Trace and norm, PDF pages 17–20 and 32.** At a vertex of degree $d\le6$ let $s\in\{0,1\}$ be its choice and $p$ the number of incident edge choices selecting that endpoint. The exponent is $p-ds$. Averaging over seventh roots of unity keeps only multiples of seven, while $|p-ds|\le6$. Thus every edge choice must agree with its incident vertex. An isolated vertex allows both values. Multiply over all rotations of $t$ by $m$-th roots of unity. Only multiples of $m$ survive in the logarithm. At order $t^m$ only the linear term of the exponential contributes, which explains the absence of an extra $m$ in Eq. (3.19). Finally, $2n+1$ phases separate the exponents $0,\ldots,2n$ in $y$. Our formal proof uses the finite partition polynomial and integer long division directly. See the [exact tests](Trace228.log).

**Oblique planes, PDF pages 42–46.** The integer map $(\ell,i,j)\mapsto(-i,-j,\ell+i+j)$ has determinant one. Each site has exactly three neighbors below it, giving the activity $t\prod_{d\in\{0,e_1,e_2\}}[y+(1-y)n_{i+d}]$. In $|t|\le1/32$, the norm estimate $7e^{1/4}/32<1/3$ ensures convergence of the conditional probability expansion. Shifting gives an additional factor $1/2$ in the coefficient norm. Finite-support approximation and bounds for a positive transfer matrix identify the pressure. This contraction applies on a small high-field disk. Zero field needs separate uniqueness and convergence arguments.

**Magnetization asymptotics, PDF pages 58–59.** The positive-field formula implies $\sqrt{1-w}\sum_{j\ge1}m_jw^j\to m_{\rm sp}$. For a positive limit, Karamata's theorem gives convergence of the partial sums divided by $\sqrt n$ to $2m_{\rm sp}/\sqrt\pi$. For a zero limit take $w=e^{-1/n}$ and bound the partial sums directly. Monotonicity of the moments and comparison of averages over adjacent intervals proportional to $n$ yield $\sqrt{\pi n}\,m_n\to m_{\rm sp}$. Substitution in the zero-field tail gives $\sqrt{\pi N}(\psi_N-\psi)\to m_{\rm sp}$. Deducing a little-$o$ improvement at criticality uses [continuity of spontaneous magnetization](https://arxiv.org/pdf/1311.1937).

**Specific heat exponent, PDF pages 61–63.** Equation (8.10) assumes a power-law divergence with positive amplitude. The bounded slope of the pressure forces $0<\alpha<1$. A second difference cancels affine terms. The total truncation error is at most $2/\sqrt N$ because all three individual errors lie in the same one-sided interval. Replacing the temperature parameter adds at most $12|K_N-K_c|$. To recover the exponent one first takes $N\to\infty$ at fixed step, then sends the step to zero. Equations (8.12) and (8.13) do not prove that the power law holds.

**Differential transcendence, PDF pages 54 and 82–89.** In the low-temperature expansion with plus boundary, a finite set with half-cut size $s$ has volume at most $\phi(s)=(s/3)^{3/2}$. For $s=3\ell^2$, a cube of side $\ell$ attains equality. Strict convexity prevents nonlinear products in the logarithm from reaching this highest degree, so the leading term survives. In a putative relation of minimal total degree, the first nonzero $y$-order among its partial derivatives yields a fixed nonzero linear operator. Acting on the highest-degree term gives a leading multiplier that is a nonzero combination of falling factorials in the degree. It can vanish for only finitely many degrees. All remaining terms have degree at most $\phi(s-1)+O(1)$, contradicting the unbounded gap. A nonvanishing finite minor of the columns of series then transfers the result to the field variable at a fixed transcendental $y$.

This argument does not cover arbitrary algebraic $y$ or the specialization $h=0$. For example, $(\xi-(1-y)/4)F(\xi,y)$ can remain differentially transcendental at fixed transcendental $y$ yet vanish identically along the zero-field curve. Appendix G makes this limitation explicit. Theorem 6.8 excludes only representations satisfying the stated assumptions on angular integration, algebraic functions and analytic branches.

**Dimensional reduction, PDF pages 77–81.** Setting $K_3=0$ in the anisotropic model factors the partition function by planes. The normalized Newton sums agree order by order with the two-dimensional ones. At zero field the known Onsager formula resums them. The four-to-three-dimensional reduction works similarly, with maximum degree eight and nine phases for projection. These checks support the normalization. Reconstructing a finite closed form at nonzero interplane coupling from a two-dimensional solution remains open.

[Findings](README.en.md) · [Numerical checks](Numerics.en.md) · [Reproduction](Reproduce.en.md)
