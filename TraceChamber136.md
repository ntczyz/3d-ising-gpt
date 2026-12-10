# An all-order solution for the leading two-plane resonance

Use the zero-field simple cubic model and squared activities of Li et al.
A row $R_{1,k}(q)$ is the coefficient of the first squared interplane activity
and the kth squared in-plane transverse activity, with the remaining squared
activity $q$ symbolic. Fix a primitive rth root ζ, r≥2. Put k₀=floor(r²/2),
δ=1−qʳ, and let Aᵣ be the first normalized simple-pole coefficient.
PairPlane136.md derives from the exact square-lattice form factors that

    lim δ^(2j+1) R_{1,k₀+j}(q) = Aᵣ M_{2j},       j=0,1,2,…

Here p=q'=r for odd r, and p=r−1,q'=r+1 for even r. In this note n=p+q'=2r.
On the compact group G=S(U(p)×U(q')), let X=tr(U+U*+V+V*) and set
M_h=∫ X^h dμ for Haar probability μ. The form-factor identification is a
paper-level input. The following reductions start with this integral.
[Anisotropic 2D spin form factors](https://arxiv.org/abs/0708.3643) ·
[Three-dimensional series conventions](https://arxiv.org/html/2612.02396v1#A1.SS1)

## The complete r=2 tower in closed form

At r=2 the group is S(U(1)×U(3)). If the three eigenvalues of V are a,b,c,
the U(1) eigenvalue is (abc)⁻¹. As a Laurent polynomial its trace obeys

    X = (1+ab)(1+bc)(1+ca)/(abc).

On the unit torus, X²=|1+bc|²|1+ca|²|1+ab|². The map (a,b,c)↦(bc,ca,ab)
preserves normalized torus integrals: the only monomial mapped to the
constant monomial is the constant. It preserves the squared Vandermonde,
since e.g. |bc−ca|=|b−a|. Thus M₂ⱼ is the U(3) expectation of
|det(I+V)|^(2j). The weight in a single angle u is u^(−j)(1+u)^(2j), with
Fourier coefficients binom(2j,j+t). Expanding the two Vandermonde
determinants and integrating gives the Toeplitz determinant of these
coefficients. For offsets zero, one and two write A,B,C for the respective
binomials. The symmetric first row is (A,B,C) and the determinant is
A³−2AB²+2B²C−AC². Hence

    M₂ⱼ = 4(2j+1)² binom(2j,j)³ / [(j+1)³(j+2)²],
    M₂ⱼ₊₂/M₂ⱼ = 8(2j+1)(2j+3)² / [(j+2)(j+3)²].

Both identities of the actual 3×3 determinant are proved for EVERY j in
TraceThree136.lean, using mathlib's adjacent-binomial and central-binomial
theorems. With A₂=1/2 the first actual pole coefficients of R₁₂ through
R₁₇ are 1/2, 2, 25, 490, 12348, 365904. They agree with independent
rational finite-box computations. The integer M₂ⱼ is also MacMahon's number
of plane partitions in a j×j×3 box, equivalently the number of lozenge tilings
of the hexagon with successive side lengths j,j,3,j,j,3. Indeed the
factorial form of the product is ∏_{t=1}^3 (t−1)!(2j+t−1)!/(j+t−1)!².
[Boxed plane partitions and lozenge tilings](https://arxiv.org/abs/math/9801059)

The ordinary generating function V₂(s)=Σ M₂ⱼ sʲ equals

    ₄F₃(1, 1/2, 3/2, 3/2 ; 2, 3, 3 ; 64s).

Equivalently, with θ=s d/ds it satisfies
[(θ+1)(θ+2)²−8s(2θ+1)(2θ+3)²]V₂=4 and V₂(0)=1. Its radius is 1/64.
TraceEquation136.lean proves this equation for the full formal series
using mathlib's actual formal derivative.
The scaled sum δ⁻³ Σ_{k≥2}R_{1,k}(q)(sδ²)^k tends coefficientwise in s
to s²V₂(s)/2 as q→−1. This last statement identifies a formal scaling
limit; exchanging an infinite sum and a numerical q→−1 limit would require
a separate uniform bound on the discarded Laurent coefficients.

## One recurrence per root and a root-independent initial range

For general r the whole leading tower has the single integral

    Vᵣ(s)=∫_G 1/(1−sX²) dμ.

It is holomorphic off the real cut [1/(16r²),∞). On the disk |s|<1/(16r²)
the absolute tail after j=h is at most (16r²|s|)^(h+1)/(1−16r²|s|).
It is a rational-function constant term in finitely many Laurent variables
after removing one eigenangle with the determinant constraint. At fixed r this
is a D-finite period: multiplying the degree-j Laurent coefficient by a
large enough fixed monomial to the jth power makes the coefficient support
nonnegative, and the constant term becomes a generalized diagonal of a
rational series (the fixed Laurent Weyl weight gives finitely many shifts).
[D-finite series and diagonals](https://doi.org/10.1016/0021-8693%2889%2990222-6)

An integer recurrence independent of angle integration is in TraceChamber136.py.
Use two decreasing blocks of integer highest weights, initially all zero.
In one step change any coordinate by ±1 while keeping each block weakly
decreasing. Sum all returns in which every coordinate of both blocks is the
same integer ℓ. To derive the rule multiply the two Weyl alternants by X.
A move giving equal shifted exponents vanishes by antisymmetry; all other
moves are admissible. The common terminal ℓ is exactly the determinant
twist trivial on G. Odd moments vanish under multiplication by (−I,−I).

The first r even moments have a universal Gaussian value. Specifically

    M₂ⱼ = (2j)! 2ʲ/j!                   (0 ≤ j < r),
    M₂ᵣ = (2r)! 2ʳ/r! + 2 binom(2r,p) − 1_{r even} binom(2r,r).

Indeed no nonzero common determinant twist is reachable before 2r steps.
In the zero-twist sector, for U(d), the balanced trace moment
E|tr U|^(2a) equals Σ_{λ⊢a, length λ≤d} (dim λ)², hence a! for a≤d.
This is the Schur–Weyl decomposition of the tensor power; the sum over
all partitions is the dimension of the regular symmetric-group representation.
If a+b=j, the multinomial interleavings of a positive and a negative steps
in the first block, b of each sign in the second, give the displayed
Gaussian value upon summing. At 2r steps twists ±1 contribute binom(2r,p)
each. When r is even, the smaller block has dimension r−1, and at a=r the
single omitted partition is the column of height r, of dimension 1. This
removes binom(2r,r). Exact walks for r=2,3,4,5 give excesses 2,40,42,504
over the Gaussian value at this first order. Thus fixed-r collective modes
give an exact Gaussian answer for a calculable number of coefficients
before their determinant and antisymmetry constraints change it.
[Unitary trace moments](https://statistics.berkeley.edu/tech-reports/577)

## Endpoint asymptotics of this generating function

Let D=p²+q'²−1 be the real dimension of G and

    C = [∏_{a=1}^{p−1}a! · ∏_{b=1}^{q'−1}b!] / [sqrt(n) (2π)^((n−1)/2)].

For fixed r and j tending to infinity,

    M₂ⱼ ∼ 2 C · r^(D/2) (16r²)^j j^(−D/2).

Both X=2n and X=−2n are attained only at the corresponding scalar identity
points. Integrate first over n−1 independent eigenangles, the remaining
angle fixed by their sum. Near the identity X=2n−Σθᵢ²+O(‖θ‖⁴). The squared
Vandermonde tends after scaling θᵢ=sqrt(n/(2j))·uᵢ to the product of the two
ordinary squared Vandermondes. The total power of the scale is D. In a
fixed small chart the integrand after rescaling is bounded by a Gaussian
times a polynomial; the complement of both charts is exponentially small.
The constrained Gaussian integral equals the full two-block Gaussian
Vandermonde integral divided by sqrt(2πn), since the Vandermondes are
invariant under a common translation. For each group of t variables the
unconstrained integral is (2π)^(t/2)∏_{a=1}^t a!: expand the Vandermonde
in monic Hermite polynomials and integrate the determinant square by
orthogonality. Include both endpoint charts and divide by p!q'!(2π)^(n−1)
to obtain C above. For r=2 the asymptotic constant is 16/π^(3/2),
independently reproduced by Stirling's formula in the closed expression.
At the positive endpoint s=1/(16r²), the series tail is asymptotic to
[2 C r^(D/2)/(D/2−1)]h^(1−D/2) for r≥2. This is the endpoint in the
scaled arithmetic variable; no exponent at the physical cubic critical
coupling is inferred.

The kernel checks cover the Laurent factorization, invariance of a Weyl
pair, the constant-exponent condition, and the closed determinant and
recurrence. The form-factor theorem, unitary integral identification,
Schur–Weyl argument, and general saddle-point asymptotic are written
mathematics. Replacing all other sectors by this one would change the
three-dimensional partition function.
