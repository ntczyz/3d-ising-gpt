# First independent correction at the primitive second root

For \(j=k-2\ge1\), put \(c=(1+q)/(1-q)\) and expand the exact mixed row
\[
R_{1,k}(q)=L_jc^{-(2j+1)}+N_jc^{-(2j-1)}+O(c^{-(2j-3)}).
\]
The inverse longitudinal temperature sends \(c\) to \(-c\). The even Laurent
slots therefore vanish by exact reciprocity. From the anisotropic form
factors and Weyl integration one gets
\[
L_j=\frac{1}{2\cdot4^{2j+1}}\binom{2j}{j}^3
      \frac{4(2j+1)^2}{(j+1)^3(j+2)^2},\qquad
\frac{N_j}{L_j}=-\frac{4j^4-12j^3-38j^2+12j+25}
 {(2j-1)(2j+1)^2}.
\]
The coefficient \(N_j\) can have either sign: \(N_4=1519/65536\) while
\(N_5=-2835/262144\). Thus positivity of the leading even Haar moment
does not apply to this correction.

## Expanding the true dispersion and form factors

At the second root the resonant sectors with the smallest entry order are
the exchanged \(1+3\) and \(3+1\) sectors. Both have cost \(w^4\), for
\(w=\tanh K_y\). The next resonant sectors start at \(w^{16}\) (three plus
five particles). At fixed \(j\ge1\) all nonresonant sectors are regular
in \(c\); the two singular Laurent slots above only use the \(1+3\) sector.
See equations (7), (24), and (38)–(39) in the [primary paper](https://arxiv.org/pdf/0708.3643).

Set \(w=cz\). In the \(1+3\) integral let \(x_s=2\cos p_s\), \(s=0,1,2,3\);
the last three momenta belong to the same three-particle block. Write
\(A_s=1-zx_s,\ X=\sum_sx_s,\ T=4-zX,\ U_n=\sum_s x_s^n,\ V=\sum_{s=1}^3 x_s\).
Choose \(t=\sqrt q=i\exp(-\operatorname{atanh} c)\) near the specified root.
Put \(\gamma(p)=y(p)-i\pi/2\). The exact dispersion becomes
\[
\sinh y(p)=\frac{c(1+w^2)-w x_p}{\sqrt{1-c^2}(1-w^2)},\qquad
y(p_s)=cA_s+c^3\left[z^2+(1/2+z^2)A_s-A_s^3/6\right]+O(c^5).
\]
The longitudinal sum including the unordered-pair factor is
\(\tfrac12\coth(\sum_s y_s/2)\). It equals
\(1/(cT)+c(T/12-B/T^2)+O(c^3)\), where
\[
B=4/3+(8-U_2/2)z^2+(-X+U_3/6)z^3.
\]
For the squared correlation, the scalar form-factor prefactor involves
\(\xi^2\rho^5\). Write \(H=(1-t^2)/(2t)\). Then
\[
\xi^2\rho^5=16H^6 w^4(1-w^2)^{-4}
\sqrt{1-\frac{4w^2}{H^2(1-w^2)^2}} .
\]
In this chart \(H^2=-1/(1-c^2)\). The normalization including both
orderings at \(c=0\) is \(w^4/2\) times Haar measure on
\(S(U(1)\times U(3))\). The scalar relative \(c^2\) correction is
\(3+6z^2\). The single-particle factors add \(-\sum_s A_s^2/2\), and pair
factors add \(-\sum_{1\le i<j\le3}(A_i+A_j)^2/4\). Thus
\[
J=-2+(X+2V)z+
\left[6-U_2/2-\bigg(\sum_{i=1}^3 x_i^2+V^2\bigg)/4\right]z^2 .
\]
The result for the pair of resonant sectors through the next independent slot is
\[
\frac{c^3z^4}{2}\,
\mathbb E\left[\frac1T+c^2\left(\frac{J}{T}-\frac B{T^2}+\frac{T}{12}\right)\right]
+O(c^7).
\]
The \(T/12\) term has no \(z^{2j}\) coefficient for \(j\ge1\).

## Evaluation without fitting

Write \(a,b,d\) for the three eigenangles as unit complex numbers.
The remaining eigenvalue is \((abd)^{-1}\). The identity
\(X=(1+ab)(1+bd)(1+da)/(abd)\) gives a closed constant-term calculation.
For any integer exponents \(A,B,C\) one has
\[
\operatorname{CT} a^A b^B d^C X^h =
\binom{h}{(h-A-B+C)/2}
\binom{h}{(h+A-B-C)/2}
\binom{h}{(h-A+B-C)/2}.
\]
Nonintegral and out-of-range binomial indices contribute zero. The three
indices count the choices in the three independent binomial factors.
For a symmetric insertion the Weyl integration factor can be replaced by
one alternant \((a-b)(a-d)(b-d)/(a^2b)\), having used permutations to fix
the second alternant. This independently gives the claimed leading moment
and reduces every insertion to finitely many shifted central binomial ratios.

For an insertion \(F\) that accompanies \(z^s\), define
\(m(F,s)=\mathbb E[FX^{2j-s}]/\binom{2j}{j}^3\). Write
\(D=(j+1)^3(j+2)^2\), \(J= -2+J_1z+J_2z^2\), \(B=4/3+B_2z^2+B_3z^3\).
The five normalized moments from the finite constant terms are

| \(F,s\) | \(D m(F,s)\) |
| --- | --- |
| \(1,0\) | \(4(2j+1)^2\) |
| \(J_1,1\) | \(4(2j+1)(5j+1)\) |
| \(J_2,2\) | \(-(j-1)(7j^2-9j-4)/(2j-1)\) |
| \(B_2,2\) | \(6(3j^2+2j+1)/(2j-1)\) |
| \(B_3,3\) | \(-(j^3+14j^2-7j+10)/(6(2j-1))\) |

The last displayed entry is its generic rational continuation; \(j=1\)
would call for a negative trace power, in which case that summand of the
power series is zero. Its multiplier \(2j-2\) vanishes there. All boundary
cases \(j=1,\dots,5\) were checked with the finite binomial formula, setting
terms outside their support to zero. For \(j\ge5\) every shifted factorial
used generically has a nonnegative argument. The \(1/T\) coefficients
supply powers of 4; those of \(1/T^2\) additionally supply \(2j-s+1\).
Combining the five moments gives the stated \(N_j/L_j\).

The five exact rational rows \(k=3,\ldots,7\) reproduce both \(L_j\) and
\(N_j\). The two independently computed modular rows \(k=8,9\) also agree;
their predicted rational \(N_j\) are \(-4315707/33554432\) and
\(-280049055/536870912\). The next untested value at \(k=10\) is
\(-7728679101/4294967296\). The calculation uses the frozen datasets of
PairPlane136, over the prime 50000017.

For each fixed even correction through relative \(c^{10}\), and \(j\)
sufficiently large that the relevant Laurent power remains singular, only
this \(U(3)\) group can enter. Finite Taylor expansion gives Laurent
polynomial insertions multiplied by powers of \(1/T\); the same binomial
reduction therefore applies. From relative \(c^{12}\) onward the
eight-particle sector must also be taken into account.

Lean verifies the trace factorization, the simplification of the leading
moment ratios, both insertion polynomials, and the final rational feedback
identity given the five evaluated moments. The identification of the
integrals with those finite binomial expressions, the analytic expansions,
and the transfer data are separate from those Lean checks.
