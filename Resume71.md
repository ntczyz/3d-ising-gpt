# Round 71. A gap-free boundary bracket and an exact change of minimizing pattern

For an arbitrary finite connected transverse ferromagnetic section use the
single-plane Gibbs measure mu, u=tanh K_vertical, and

    (L f)(s) = E_{tau~mu} [ prod_i (1+u s_i tau_i) f(tau) ] .

Its Perron root lambda is the same reduced physical root as rounds 68–70,
with ordinary root lambda Z_plane cosh(K_vertical)^N. Write v_m=L^m 1,
v_0=1. Positive v_m(s) sums m new planes beyond a fixed slice s. Define

    U_m=v_m(+)/v_(m-1)(+),  L_m=E_mu v_m / E_mu v_(m-1), m>=1.

Then L_m <= lambda <= U_m for every finite section and 0<u<1. The uppers
decrease, the lowers increase, and both converge to lambda. No estimate of
the second eigenvalue, including the trace/Frobenius test of round 70, is
required. The symbols L_m and L denote a scalar bound and an operator.

## Why the maximal growth boundary really is all plus

Adding a free plane at the far end multiplies the slab partition function
by the conditional expectation of v_1 at its old far slice. The Walsh
coefficients of v_1 are u^|A| c_A >=0 from the even-edge expansion. For
each monomial on that slice its expectation with any near pinned boundary s
is <= its expectation with near pinned +. Here is a direct duplicate-spin
argument. On the same slab compare two full Gibbs systems sigma,tau, whose
near fields are h_i and h'_i, h_i>=|h'_i| (specifically K_vertical and
s_i K_vertical); internal couplings agree and are nonnegative. Put
x_i=(sigma_i+tau_i)/2, y_i=(sigma_i-tau_i)/2. The combined exponent is a
sum of monomials with nonnegative coefficients: 2J(x_i x_j+y_i y_j) and
(h_i+h'_i)x_i+(h_i-h'_i)y_i. The difference sigma_A-tau_A expands with
nonnegative coefficients (odd numbers of y's). Every one-site monomial
x_i^p y_i^q has nonnegative sum over the four allowed site values.
Termwise summing the absolutely convergent exponential series therefore
proves the comparison after division by the two positive partition sums.
The alternate sum sigma_A+tau_A gives the analogous absolute comparison.
At m=1 all-plus dominance follows directly from the coefficients of v_1.
This uses the classical duplicate-variable method; see also
https://www.csun.edu/~vcmth00m/correl.pdf .

Thus U_m is the actual maximum row ratio. The ratio at the next layer
is a convex average of previous ratios, giving monotonicity and the
Collatz upper bound. For the free lower note E_mu v_m = mu_(m+1) in round
70 notation. These are moments of a PSD matrix, so their successive
ratios increase to lambda, by Cauchy-Schwarz and positive Perron overlap.
The upper converges at each fixed finite width by primitivity of L.

## Summable boundary correction with an explicit budget

Let delta_m=(log U_m-log L_m)/N. The sum through m telescopes to
N^(-1) log(v_m(+)/E_mu v_m). It is at most log(1+u): v_m(+) is at most
(1+u)^N E_mu v_(m-1) by the kernel bound, while L_m>=1 from the
moment inequality (mu_0=mu_1=1). It is also bounded by -log mu(+)/N.
Consequently 0<=delta_m<=log(1+u)/m uniformly in section area. If one
takes a transverse thermodynamic limit at fixed thickness, each normalized
finite-slab log partition has a limit by the usual bounded-seam tiling
argument, also with a plus boundary; the fixed-thickness increments inherit
the same summable decreasing bound. For the limiting sequence this gives
m delta_m -> 0 by summing from floor(m/2) to m. This does not prove a
specific power better than one at criticality or uniform little-o over
all sections by exchange of limits.

## What the free and pinned bounds probe in the planar covariance

With b_s(A)=u^(|A|/2) sigma_A(s), v_m(s)=b_s^T T^m e. The average
of b_s is a=T e. Normalize psi_m=T^m e / (T^m)_(empty,empty).
Its update is psi_(m+1)=a+Q psi_m / <a,psi_m>, with Q from round 68.
Using psi_0=e and the pair block u² Gamma of Q, induction gives the
leading pair component of psi_(m+1)-psi_m as u^(2m+1) Gamma^m c,
where c is the vector of all planar pair means. Nonempty sources of
size >=4 are one order later. In the induction the difference of the
two scalar normalizers is O(u^(2m+2)); its effect when multiplied by
Q psi_m=O(u³) cannot affect the displayed leading coefficient.
Form the boundary ratios with b_s or with its free mean a. At fixed
plane coupling the difference U_(m+1)-L_(m+1) has coefficient
(1-c)^T Gamma^m c at order u^(2m+2), with remainder O(u^(2m+4)).
For a general boundary s replace 1 by its pair-spin signs. Thus even
the leading minimization can depend on weighted long-distance pairs.
This expansion is not needed to justify the all-temperature inequalities.

## Smallest example of temperature-dependent minimizing pattern

On the open 2x2 square set q=exp(-2K) isotropically. The four spin orbits
are uniform, one minority, stripe, and checker. Use reduced bond weights
1,q; a common scalar cancels in comparing growth ratios. At the second
step a one-minority boundary always has strictly larger gain than a stripe,
as verified by the positive product in Boundary71.lean. Uniform attains
the maximum by the argument above. Checker minus stripe after multiplying
by their positive one-step denominators equals

    -q^4(1-q²)^5 P(q),
    P(q)=q^8+4q^7+12q^5-5q^4+8q^3-2q²-2.

P has a single root in (0,1): substitute q=x/(1+x), multiply by (1+x)^8;
descending nonzero coefficients are 16,32,-80,-135,-116,-58,-16,-2.
Descartes' sign rule and opposite endpoint signs give existence and
uniqueness. Lean checks the strict bracket 0.6446893<q*<0.6446894.
Below q* stripes minimize; above q* checker minimizes; both do at q*.
This is a finite boundary-response crossover, not a bulk critical point.

## Physical certificates

For isotropic q=9/14 the reduced Perron intervals are:

| section | m | lower | upper |
|---|---:|---:|---:|
| 3x4 | 20 | 1.058341834340645 | 1.058341834340646 |
| 4x4 | 12 | 1.086794776034478 | 1.086794780450871 |

Boundary71.lean builds the spin transfer with integer tensor factors and
checks every individual row ratio is bounded by the all-plus ratio for
these two certificates, as well as both reported rational endpoints. It
also verifies the local duplicate-spin positivity and energy identity,
square graph counts, exact comparison polynomials and root bracket.
The comparison for arbitrary volumes, Cauchy-Schwarz/Perron reasoning,
Descartes argument and infinite-section limit remain written mathematics.
Boundary71.py independently tests the physical integer recursions. A
cosmetic tactic edit briefly broke the one-site proof because simp had
closed several cases before positivity ran; applying it only to remaining
goals restored the proof with no change of statement.
Next combine the certified plus envelope with the slab-moment Ritz
projection at larger width or isolate the boundary excess using the
planar covariance channel. A full three-dimensional analytic solution
and an unrestricted no-solution theorem remain unresolved.
