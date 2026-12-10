# The complete mixed row \(R_{3,4}(q)\) via finite fields

This is the coefficient of \(s^6v^8\) in the three-dimensional reduced pressure
with \(q=\tanh^2K_z,\ s=\tanh K_x,\ v=\tanh K_y\).

## Computation

For each open \(L\times M\) rectangle compute the vacuum eigenvalue of
\(D(q)\prod_e(I+w_eX_e)\), with even ports \(S\), \(D_{SS}=q^{|S|/2}\) and
an endpoint-pair toggle \(X_e\). The vacuum eigenvector component is one.
In any positive bidegree \((a,b)\), a left-to-right edge sweep gathers the
contributions that used at least one edge. Its empty-state entry is the
eigenvalue coefficient. At each nonempty port multiply this edge-sweep value
by \(q^{|S|/2}\), subtract the lower eigenvalue/eigenvector convolutions,
and divide by \(1-q^{|S|/2}\). Differentiate the formal logarithm with the
total-degree Euler operator to obtain \(14[s^6v^8]\log\lambda\).
The bulk result uses the four-box difference \(4\times5-4\times4-3\times5+3\times4\).
The stabilization is the linked-support theorem in Appendix A of the paper.
[Finite rectangle coefficient formula](https://arxiv.org/html/2612.02396v1#A1.SS1)

The port mask drops the last bit since the spin-source parity is even. The
implementation retains only states reachable using \(a,b\) directional toggles
that can also return using the remaining budgets \(6-a,8-b\).
Missing states have a dedicated zero entry. Compact 32-bit gathers replace
dictionaries of partial polynomials. A direct run of all four boxes at one
point used 281 MiB peak process working set on this machine. The same program
reproduced \(R_{12},R_{23},R_{33}\) from their existing full rational functions
at \(q=2,3,-2,1/2\) over \(\mathbf F_{1000003}\).

Symmetry of the mixed rows under \(q\mapsto1/q\) with a minus sign makes their
numerator palindromic when the chosen denominator is anti-palindromic.
Using the predicted denominator of degree 34, solve 18 linear equations
modulo each of the first three primes. Centered CRT gives a candidate for the
14-fold numerator. The larger denominator and independent height bound below
certify the candidate even if the original pole-order prediction is discarded.

## Integer certificate with the elementary denominator

Let \(D_0=\prod_{r=1}^7\Phi_r\), \(L=D_0^{13}\), with \(\deg L=234\).
No active port has \(|S|/2>7\), since it must be reachable both from the
vacuum and back to the vacuum with a total of fourteen edge toggles. Every
nonempty solve divides by \(1-q^{|S|/2}\), whose reciprocal has denominator
dividing \(D_0\). By degree induction, \(D_0^n\) clears each degree-\(n\)
eigenvector coefficient, and \(D_0^{n-1}\) clears each degree-\(n\)
eigenvalue coefficient. The Euler logarithm recurrence gives
\(P=14LR_{34}\in\mathbb Z[q]\). Every denominator used here is primitive
and monic up to sign. The finite-box inversion for mixed rows gives
\(R_{34}(1/q)=-R_{34}(q)\), while \(L(1/q)=-q^{-234}L(q)\).
Thus \(P(q)=q^{234}P(1/q)\), including zero end coefficients if necessary.

For \(|q|\le4/5\), the diagonal matrix at zero transverse coupling is normal
and its vacuum eigenvalue 1 is separated by at least \(1/5\) from the other
eigenvalues. For \(|s|,|v|\le1/620\) there are at most 31 edge factors,
and the spectral-norm perturbation is at most
\((1+1/620)^{31}-1<1/10\). The contour of radius \(1/10\) about 1 therefore
surrounds exactly one eigenvalue, counting algebraic multiplicity, throughout
this polydisk. Its normalized logarithm has modulus less than 1. Cauchy
first in the two transverse variables, then in \(q\), gives

\[
\max_i |[q^i]P| \le
 56\cdot620^{14}(5/4)^{117}\sum_j |[q^j]L|(4/5)^j .
\]

The factor 56 incorporates the four rectangles and Euler multiplier. Only
the first 118 coefficients need the Cauchy bound because of the reversal.
All constants and the final comparison use rational or integer arithmetic.

For each of nine distinct primes near 50 million, recompute 118 distinct
temperature values via the four rectangles. Their reciprocals supply a
total of 236 distinct roots of the difference of the true and candidate
polynomials modulo that prime. Each sample avoids every root of \(D_0\).
The degree bound 234 forces the polynomial difference to vanish modulo the
prime. Every coefficient difference is divisible by their product. The
coefficient height bound plus the maximum absolute candidate coefficient
are together smaller than the modulus product, forcing equality over
\(\mathbb Z\). The certificate stores every rectangle residue and the
four-box result. The modular computations, analytic coefficient bound,
finite-section reduction and inversion have not all been formalized in Lean.

## Values

The reduced denominator is
\[
(1-q)^{13}(1+q)^9(1+q+q^2)^5(1+q^2).
\]
The numerator has degree 34, with middle coefficient \(634403695977062\).
The JSON lists all coefficients in ascending order. The Taylor expansion begins
\[
51+81410q+6870994q^2+192376810q^3+2807361792q^4+26310183630q^5+\cdots .
\]
The first four numbers match axis permutations of earlier rational rows.
The fifth equals the independent \(c_{443}\). All three highest Laurent
coefficients at \(q=1\) match the marked quantum-plane calculation.
The leading normalized residues are \(2229812\) at \(q=-1\) with
factor \((1-q^2)^9\), \(156736/81\) at primitive third roots with factor
\((1-q^3)^5\), and \(8\) at primitive fourth roots with factor \(1-q^4\).
These are values for this single row.

Lean reuses mathlib's polynomial root bound and integer divisibility theorem.
It also checks the complete numerator modulo \(q^2+1\) by Horner recursion
and the resulting cleared-denominator residue identity in any commutative ring.
The sample distinctness, 1,062 modular evaluations, and integer height
comparison are checked by the separate Python program.

Run `python -B PortMod135Recover.py --verify` to recheck the bundled certificate.
Use `--replay` to recompute all finite boxes first. The dependencies are NumPy
and SymPy; the certificate and sources are on the project E drive.
