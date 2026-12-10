# What the nontrivial cyclotomic pole parts leave undetermined

Write x,y,z for the three squared activities. Let F be the reduced
pressure and G=exp(F) the reduced partition unit. Even access to every
principal part of every transverse row at every root of unity other than 1
leaves room to change the physical diagonal. This remains true if one also
specifies any fixed number of leading Laurent coefficients at 1, any fixed
number of high- and low-temperature coefficients, the exact three coordinate
planes, and any fixed coefficientwise power-of-two precision for G.

Here is an explicit family exhibiting the freedom. Set A(x)=x/(1−x)²,
C(x)=(1+x)/(1−x), and write a=A(x), b=A(y), c=A(z). With positive integers
m,d, choose s=2^B and L=64s. Form the rational functions

    S = ab+bc+ca+abc,
    H = s C(x)C(y)C(z) (abc)^m / (1+L S)^(m+d),
    U = (1+H)/(1−H).

Compare G with G·U, or F with F+log U using the germ at the origin. This
compares functions subject to the listed data; a deformed function has not
been produced by the Ising transfer matrix.

* All coefficients of U are integers, and U−1=2H/(1−H) is divisible by
  2^(B+1). It equals 1 on every coordinate plane. It is symmetric under all
  axis permutations. Reversing any one variable fixes A, reverses C, and
  sends U to its inverse. Thus log U preserves the mixed-row reciprocal
  antisymmetry and leaves the pure planar rows untouched.
* Every transverse row of log U is a finite sum of rational functions of x
  with poles only at 1. Indeed expand log U as twice the sum of H^l/l over
  positive odd l. The base transverse costs are ml in EACH of y,z, and the
  denominator expands in S, all of whose monomials contain b or c. If a
  monomial from S^e contains extra powers i_x,i_y,i_z, then i_x≤i_y+i_z.
  For the row with j,k transverse powers this bounds the longitudinal pole
  order by 2(ml+i_x)+l ≤ 2(j+k)−(2m−1). Therefore every principal part
  away from 1 is identical, and the top 2m−2 Laurent coefficients relative
  to the 2(j+k)−1 bound at 1 are unchanged simultaneously for all rows.
* On the high-temperature diagonal, log U has leading term
  2s·x^(3m), with x=tanh²K. The parameter m can hide this nonzero change
  beyond any specified finite order, including all finite jets already
  computed. For example m=8,B=7 gives +256 tanh⁴⁸K.
* Clearing denominators in H gives denominator D^(m+d), where
  D=Π(1−x_i)²+L[xy(1−z)²+yz(1−x)²+zx(1−y)²+xyz]. The numerator is
  s Π(1+x_i)x_i^m(1−x_i)^(2d−1). At the all-ones corner D=L≠0.
  Hence log U vanishes to order 3(2d−1) in the low-temperature diagonal
  variable exp(−2K), and d can be taken arbitrarily large.
* The added pressure is real analytic on the open physical cube. For
  0≤x<1, 0<C(x)≤1+2a. With a,b,c≥0,
  abc(1+2a)(1+2b)(1+2c)≤19 S(1+S), by expansion into nonnegative
  monomials. Since abc≤S and L≥1 we get 0≤H≤19s/L^m≤19/64<1.
  Thus the multiplier is positive everywhere there, and the addition leaves
  the singular part of F at an interior real critical point unchanged modulo
  analytic functions. The counterexample does not assert that it obeys all
  correlation inequalities or spectral representations of the actual model.

RegularFreedom136.lean reuses the round-135 inversion lemmas and proves the
pole budget, modular factor, and the real polynomial majorants. The all-row
series expansion and the high/low-temperature leading-order identifications
are the written argument here. The purpose of the construction is to locate
the extra input needed to pass from Appendix A's arithmetic fingerprints
to an actual isotropic solution: physical regular parts or an equivalent
transfer identity are essential. [Preprint, §§2.3–2.4 and 5.2](https://arxiv.org/html/2612.02396v1#S2.SS3)
