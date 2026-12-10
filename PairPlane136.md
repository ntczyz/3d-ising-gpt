# Exactly two interplane bonds and arbitrary in-plane temperature

Write \(t=\tanh K_z,\ q=t^2,\ w=\tanh K_y,\ u=w^2\). At zero interplane
activity the planes are independent. Selecting two distinct bonds in one
interface gives the following coefficient per site in the reduced pressure,
with \(C(x,y)\) the exact anisotropic square-lattice spin correlation:

\[
B_1(q,u)=\sum_{k\ge0}R_{1,k}(q)u^k
=\tfrac12\bigg(\sum_{(x,y)\in\mathbb Z^2} C(x,y)^2-1\bigg).
\]

A single bond has zero expectation at zero field. At second order, bonds in
different interfaces leave an odd spin count in an outer plane. The unordered
pair in the same interface gives the factor \(1/2\); removing self-pairs
subtracts the displayed constant. These equalities can first be taken in a
finite free slab and then coefficientwise in the high-temperature limit.

## Two-dimensional input

Use Bugrij–Lisovyy, equations (7), (24), (30)–(32) and (38)–(39), in the
infinite-plane high-temperature regime. Their finite-cylinder corrections
disappear in this limit. Their correlation expansion contains only odd
particle counts \(n=2a+1\). In each \(n\)-fold integral the propagation factor
is \(\exp(-|x|\sum\gamma(p_i)+iy\sum p_i)\), while the momentum amplitude is
\[
\frac{\xi\rho^{n^2/2}}{n!}
\prod_i\frac1{\sinh\gamma(p_i)}
\prod_{i<j}\frac{\sin^2((p_i-p_j)/2)}
{\sinh^2((\gamma(p_i)+\gamma(p_j))/2)},\qquad
\rho=\frac{w(1-t^2)}{t(1-w^2)} .
\]
The momentum measure is \(dp/(2\pi)\) per variable. Choose the high-temperature
germ of the product of \(\xi\) and the half-power; although either factor can
have a half-integer order in \(w\), their product in each odd sector has
integer order. [Primary paper](https://arxiv.org/pdf/0708.3643)

Put \(H=(1-t^2)/(2t)\). At \(w=0\), \(e^{-\gamma(p)}=t\),
\(\sinh\gamma(p)=H\), and \(\partial_w\log e^{-\gamma(p)}=2\cos p\) by the
dispersion relation (7). In (24), \(\xi=(H/(2w))^{1/2}(1+O(w^2))\).
Converting \(\sin^2((p-p')/2)=|e^{ip}-e^{ip'}|^2/4\), the leading momentum
measure of the \(2a+1\) sector becomes

\[
w^{2a(a+1)}\,4^a A(q)^{a(a+1)}\,
\frac{|\Delta(e^{ip_1},\dots,e^{ip_{2a+1}})|^2}{(2a+1)!}
\prod_{j=1}^{2a+1}\frac{dp_j}{2\pi},\qquad A(q)=\frac{q}{(1-q)^2}.
\]

The measure after the scalar factor is exactly the Weyl eigenangle
distribution of Haar probability on \(U(2a+1)\).
For \(t\ne0,\ t^2\ne1\), both the dispersion and the regularized amplitudes
have coefficients analytic locally in \(t\), uniformly for momenta on their
compact tori. Thus these factors cannot supply poles at the primitive roots
of interest. One may first sum in a real high-temperature region. In a fixed
Taylor coefficient only finitely many particle sectors contribute; continuing
their rational-in-\(t\) coefficient kernels gives their Laurent expansions at
the primitive roots. The momentum projection below is Haar integration over
a compact subtorus, so taking coefficients there requires no singular-measure
interchange.

## Exact pole selection and leading coefficient for every order

In the product of two sectors \(n=2a+1,\ m=2b+1\), the sum over all
transverse displacements constrains \(\sum_i p_i+\sum_j p'_j=0\bmod 2\pi\).
The normalized leading measure is therefore Haar probability on
\[
G_{n,m}=\{(U,V)\in U(n)\times U(m):\det U\,\det V=1\}.
\]
For example, this follows by Fourier projection in the central circle;
the determinant character has uniform Haar distribution, and the zero
Fourier mode integrates the unconstrained density to one. The longitudinal
sum including the prefactor \(1/2\) gives \((1+E)/(2(1-E))\), where
\(E=\exp(-\sum\gamma(p_i)-\sum\gamma(p'_j))\) satisfies \(E(0)=q^{a+b+1}\).
The numerator in this geometric factor takes the value 1 at resonance after
division by 2. Subtracting the origin changes none of these poles.

At a primitive \(r\)-th root \(\zeta\), \(r\ge2\), a resonance requires
\(r\mid a+b+1\). Its first possible \(u\)-order is
\(a(a+1)+b(b+1)\). At fixed \(a+b+1\) the minimum occurs at the balanced
pair, uniquely up to exchange; it rises strictly as the sum increases.
Consequently set

\[
k_0=\lfloor r^2/2\rfloor,\quad a=\lfloor(r-1)/2\rfloor,\quad b=\lfloor r/2\rfloor,
\quad n=2a+1,\quad m=2b+1,\quad d_r=\begin{cases}1&r\text{ odd},\\2&r\text{ even}.\end{cases}
\]

For \(k<k_0\), \(R_{1,k}\) is regular at \(\zeta\). For \(k\ge k_0\), put
\(h=2(k-k_0)\), and \(X=\operatorname{tr}U+\operatorname{tr}U^*
+\operatorname{tr}V+\operatorname{tr}V^*\). Then

\[
\lim_{q\to\zeta}(1-q^r)^{h+1}R_{1,k}(q)
=d_r4^{r-1}A(\zeta)^{k_0}\int_{G_{n,m}}X^h\,d\mu.
\]

Indeed each extra power of \(w\) in the expansion of \(1/(1-E)\) can raise
the pole order by at most one. To attain the maximal order all \(h\) powers
must come from the first-order displacement of \(E\), namely \(q^r X\).
Other derivatives, other odd-sector partitions, and higher positive
multiples of \(r\) yield a strictly smaller pole order. The constant is
nonzero: \(X\) is real, \(h\) is even, and a neighborhood of the identity in
\(G_{n,m}\) has positive Haar measure and \(X\ne0\). This establishes the
pole order exactly. In particular \(\Phi_r\) enters the rational row at
\(k_0\) and has multiplicity \(2(k-k_0)+1\) at every following order.
The argument with regularized amplitude requires \(r\ge2\).

The even moments have a computable exponential generating function from
Weyl integration and the determinant integral identity:
\[
\sum_{h\ge0}\frac{z^h}{h!}\int_{G_{n,m}}X^h\,d\mu
=\sum_{\ell\in\mathbb Z}
\det[I_{\ell+i-j}(2z)]_{1\le i,j\le n}
\det[I_{\ell+i-j}(2z)]_{1\le i,j\le m}.
\]
Here \(I_s\) is the modified Bessel function. Fourier projecting the product
of determinants of the unitary matrices gives the sum over \(\ell\).
Only \(|\ell|(n+m)\le h\) can contribute at order \(h\): each determinant
term has total index \(n\ell\) or \(m\ell\), and a Bessel series starts at
the absolute value of its index. The leading nonzero order needs no moment
calculation beyond total mass one.

## Differential-class consequence at independent temperatures

The first simple-pole obstruction of Li et al. §2.4 applies to \(B_1\) itself.
Take a hypothetical nonzero polynomial relation in its mixed jets under
\(u\partial_u,\partial_q\) over \(\mathbb C(q,u)\), with minimal total jet
degree after clearing denominators. Linearizing at the first nonvanishing
gradient order as in their equation (2.7), the jet order with the largest
number of \(q\)-derivatives gives a nonzero polynomial \(N(k,q)\) whose
degree in \(q\) is independent of \(k\). At \(k=k_0(r)\) the earlier
coefficients are regular at all primitive \(r\)-th roots, while the current
coefficient has a simple nonzero pole at each. Its highest \(q\)-derivative
therefore forces \(N(k_0(r),q)\) to vanish at all \(\varphi(r)\) roots,
except finitely many possible poles of the common fixed coefficient
denominator. The unbounded number of roots for large prime \(r\), and the
strictly increasing \(k_0(r)\), give a contradiction. This gives a
paper-level obstruction for the exact two-plane response with the two
temperatures independent. Isotropic specialization needs a separate argument.
[Original linearization](https://arxiv.org/html/2612.02396v1#S2.SS4)

## Checks and scope

The moment program compares multiplicities and all leading primitive-root
residues with the seven exact rational rows \(R_{1,1}\) through \(R_{1,7}\).
It also checks independent finite-box data for \(R_{1,8}\) and \(R_{1,9}\)
over \(\mathbf F_{50000017}\), using the previous modular transfer program.
The interpolating ansatz is certified over this field by the larger elementary
finite-box denominator and its universal degree: each sample retains a
distinct reciprocal, and the rational differences vanish at more points than
the universal degree. The modular tests concern one prime.

The \(r=4\) threshold is \(k_0=8\); at \(q=i\) the first three predicted
normalized coefficients are \(1/2,2,24\) for \(k=8,9,10\), with pole orders
\(1,3,5\). At primitive sixth roots the first coefficient is 2048 at \(k=18\).
Despite the pair of planes having an exact form-factor representation, the
three-dimensional pressure still contains interfaces crossed by four or
more bonds.

Lean verifies the discrete minimization and strict balancing criterion, the
evaluation of normalized geometric coefficients at a root via a ring
homomorphism, the fourth-root amplitude, and the rational arithmetic of its
first three moments given their values. The form-factor theorem, integration,
the differential-algebra argument, and numerical transfer run outside Lean.
