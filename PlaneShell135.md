# Highest axial pole of each transverse row

The variables of the cubic reduced pressure are the squared activities. Write
$q=\tanh^2 K_z, s=\tanh K_x, v=\tanh K_y$, and take the coefficient of
$s^{2j}v^{2k}$ before studying its rational dependence on $q$.
The edges parallel to the two transverse directions keep separate labels.

## Quantum-plane reduction

On a fixed finite free transverse rectangle use the even port states $S$.
Set $r(S)=|S|/2$, and let $X_e$ toggle the two endpoints of edge $e$.
The vacuum transfer is $T=D(q)\prod_e(1+w_eX_e)$, where $D_{SS}=q^{r(S)}$.
Set $q=1-\delta, s=\delta h, v=\delta g$. Then

$$
T=I+\delta H+O(\delta^2),\qquad
H=-\operatorname{diag}r+h\sum_{e\parallel x}X_e+g\sum_{e\parallel y}X_e.
$$

Indeed $M=(T-I)/\delta$ is a matrix of polynomials in the three new variables.
At their joint origin it is diagonal, with a simple zero eigenvalue at the empty
port and all other eigenvalues negative integers. The implicit function theorem
for its characteristic polynomial gives an analytic eigenvalue $b(\delta,h,g)$
through zero. At $h=g=0$ it is identically zero. At $\delta=0$ it is the
vacuum eigenvalue of $H$. The branch $1+\delta b$ of $T$ coincides with
the vacuum branch used for the rational rows at generic small nonzero δ, by
simplicity at $h=g=0$. Therefore $\delta^{-1}\log(1+\delta b)$ has a
removable singularity and tends coefficientwise to $b(0,h,g)$.

The pole order at 1 of $R_{jk}$ is at most $2(j+k)-1$; its Laurent coefficient
at this highest possible order equals the coefficient $[h^{2j}g^{2k}] b(0,h,g)$
after taking the four rectangle differences. This argument applies first to finite
matrices. Passing to bulk coefficients uses precisely the coefficientwise
rectangle-stabilization argument of the paper's Appendix A. The finite support
fits a $(j+1)\times(k+1)$ rectangle because every coordinate cut of a
connected closed port walk crosses an even number of transverse edges.
This avoids any need for a spectral gap uniform in the transverse area.

The operator $H$ is $-N/4-H_{\rm std}/4$ on the even sector, for
$H_{\rm std}=-\sum Z-4h\sum_{x} X_i X_j-4g\sum_{y} X_i X_j$. The
two-dimensional quantum model has kept both transverse directions.

## Exact finite computation

Normalize the empty component of its eigenvector to 1. In each positive grade
the vacuum equation gives the eigenvalue coefficient by adding the preceding
edge-pair components. The nonempty component is the sum of preceding
single-edge flip components minus all lower eigenvalue/eigenvector convolutions,
divided by $r(S)$. Direction parities imply that the vacuum returns have even
exponents in both variables. All intermediate states must be reachable from
the empty state in the number of assigned edges, both forward and backward;
the latter statement follows by unwinding each convolution into additional
closed walks at vacuum which can be appended as parity toggles. At grade
$(2j,2k)$ one needs $r(S)\le j+k$. Scaling eigenvector coefficients of
total degree $n$ by $D^n$ and energy coefficients by $D^{n-1}$, with
$D=\operatorname{lcm}(1,\ldots,\min(j+k,\lfloor N/2\rfloor))$, leaves
only integer arithmetic inside the rectangle.

The new program exactly reproduces all 15 previously computed rational-row
leading Laurent coefficients through grade six. The new grade-seven entries are

| $j,k$ | coefficient of $(1-q)^{-13}$ |
| --- | ---: |
| 0,7 | 17424 |
| 1,6 | 40132319933/648 |
| 2,5 | 6180069108193/1944 |
| 3,4 | 17967395003173/972 |

Counting both axis orders gives $86903888779/2$. Translating to the standard
quantum Hamiltonian gives $-86903888779/134217728$ at order 14. The published
independent quantum coefficients through order ten agree with the program,
including the order-ten value $-5420775/262144$.
[Primary thesis, Table 6.1](https://eldorado.tu-dortmund.de/server/api/core/bitstreams/d67195c4-8c0e-4a11-99b0-bf6d69d0bfae/content#page=91)

## The first independent curvature coefficient

Write $q=e^{-a}$, $A=-\operatorname{diag}r$, $B=hB_x+gB_y$, and $H=A+B$.
The transverse endpoint flips commute with one another. At activities
$s=\tanh(ah),v=\tanh(ag)$, their factors are proportional to exponentials.
Conjugating with half the longitudinal diagonal gives the symmetric transfer
$e^{aA/2}e^{aB}e^{aA/2}$. Its logarithm through cubic order equals

$$
aH+\frac{a^3}{24}\{[A,[A,B]]-2[H,[A,B]]\}+O(a^5).
$$

In a normalized top eigenvector of $H$, the expectation of the second
commutator vanishes. The first has matrix element
$(r(S)-r(U))^2B_{SU}$. Each transverse edge flips two distinct endpoints.
This weight is one when both endpoints are empty or both are occupied, and
zero when the occupation moves. Introduce $\alpha$ multiplying exactly the
first class. By the eigenvalue derivative formula the cubic correction equals
$a^3\partial_\alpha E(\alpha)|_{\alpha=1}/24$. The scalar cosh normalization
contains only even powers of $a$.

Write $e_{jk}$ for the quantum coefficients and $p_{jk}$ for their derivatives
with respect to $\alpha$ at 1. To extract at activities $s=ah,v=ag$ the quantum
couplings in the last expression become $h+a^2h^3/3+\cdots$ and
$g+a^2g^3/3+\cdots$. At fixed $(j,k)$ this feeds the two preceding quantum
grades into the cubic term. With $d=2(j+k)-1$ and $\delta=1-q$, the coefficient
of $\delta^{-d+2}$ of the original rational row is consequently

$$
\frac{p_{jk}}{24}
+\frac{2j-2}{3} e_{j-1,k}+\frac{2k-2}{3}e_{j,k-1}
+\frac{d(3d-5)}{24}e_{jk}.
$$

Terms with a negative index vanish. The last term is the second correction in
$(-\log(1-\delta))^{-d}$. For $j+k\ge2$ the coefficient at $\delta^{-d+1}$
is $-de_{jk}/2$; grade one also has the scalar normalization contribution
$-1/2$ at degree zero. The pair-response recurrence differentiates the same
finite-box eigenvalue equations before setting $\alpha=1$. It reproduces the
top three Laurent coefficients of every full row through grade six, 45 rational
comparisons. At transverse grade seven the summed result is

$$
T_7(q)=\frac{86903888779}{2\delta^{13}}
-\frac{1129750554127}{4\delta^{12}}+
\frac{262697819776319}{324\delta^{11}}+O(\delta^{-10}).
$$

The marked response summed over grade seven is $5636070554773/27$.
The JSON file records each fraction separately, including the four distinct
directional splittings. Lean additionally checks the cubic noncommutative
logarithm numerator identity, its stationary-expectation cancellation, the
double diagonal commutator as a matrix identity, and the rational sum at
seventh grade. The analytic first variation and formal changes of coordinates
remain paper arguments.

## Pure-plane rows through every order

On the face $v=0$, the square-lattice Kac–Ward formula for the reduced pressure
is half the two-variable constant term of the formal logarithm of
$(1+q)(1+s^2)-\sqrt q(1-s^2)(z+z^{-1})-s(1-q)(w+w^{-1})$.
[Planar periodic Ising free energy, Lemma 4.3](https://www.unige.ch/~duminil/publi/Kac%20Ward.pdf)

For $s=\delta h, q=1-\delta$, taking the $z$-constant term of the logarithm
gives $\log((A+\sqrt\Delta)/2)$, with $A=(1+q)(1+s^2)-s(1-q)(w+w^{-1})$
and $\Delta=A^2-4q(1-s^2)^2$. The branch at $h=0$ has
$\sqrt\Delta=\delta$. The exact discriminant has a factor $\delta^2$
and the remaining factor at $\delta=0$ is
$(1-4hw)(1-4h/w)$. The linear term in the reduced pressure is therefore

$$
\frac{\delta}{4}\operatorname{CT}_w\left(
  \sqrt{1-4hw}\sqrt{1-4h/w}-1\right).
$$

The coefficient at $h^{2k}$ in the expression divided by δ is
$16^k\binom{1/2}{k}^2/4=\mathrm{Catalan}_{k-1}^2$, for every $k\ge1$.

Keeping $q$ arbitrary gives the full row. Put $A_0=1+q-\sqrt q(z+z^{-1})$
and $B=2(1+q)-A_0$. Expansion of the same logarithm gives

$$
R_{0k}(q)=\frac12\sum_{p=0}^k
\frac{(-1)^{k+p+1}}{k+p}\binom{k+p}{2p}\binom{2p}{p}(1-q)^{2p}
\operatorname{CT}_z B^{k-p}A_0^{-k-p}.
$$

The constant term of $A_0^{-d}$ for $d\ge1$ equals
$\sum_{r=0}^{d-1}\binom{d-1}{r}^2q^r/(1-q)^{2d-1}$. This follows by
multiplying the two binomial series for $(1-\sqrt q z)^{-d}$ and its reversed
copy and applying Euler's hypergeometric transformation to their diagonal;
$d=0$ gives 1. Thus all pure rows have denominator dividing
$(1-q)^{2k-1}$, and the Catalan value proves the pole is attained.
The program compared these full rational functions with all six prior rows
and generated the complete seventh.

Let $f_2(x)$ be the exact reduced square-lattice pressure at equal squared
activities $x$, and $P_{6,\rm face}$ the part of $P_6$ containing a zero
directional exponent. Then $P_6+3f_2-P_{6,\rm face}$ contains every planar
coefficient, at all orders. Each nonzero planar contribution belongs to exactly
one of three plane orientations, since the log even-graph pressure on a line is
zero. The first additional coefficient is $3c_{077}x^{14}=(24035385/7)x^{14}$.
The first genuinely three-direction gap of $P_6$ already occurs at $x^{11}$.
The Laurent data at $q=1$ constrain the rational rows, while completing them for
general temperature will also require the other pole coefficients and regular
parts. The quantum scaling keeps $h,g$ small as $q\to1$; setting the original
three temperatures equal traces a different path.

## Verification

The Lean module imports the existing port-transfer definitions. It verifies
the first-order transfer on any finite edge list modulo a square-zero element,
the planar discriminant division and factorization, and the final rational
sum of the four seventh-order entries. The general analytic eigenvalue argument,
Kac–Ward step, constant-term evaluation and Python enumeration are outside that
Lean proof. Replay with the round-134 Lean 4.8.0 cache and `PortInverse134.olean`.
