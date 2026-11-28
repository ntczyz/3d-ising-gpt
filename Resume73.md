# Round 73. Connected first-excess shell, with a width-uniform per-site bound

Keep the plane and span notation of Resume72. Let z mark span (it may be
complex), y=(I-z C)^(-1)v, delta=y-v, C the pair covariance. Call H(z)
the FIRST-EXCESS generating function, without its extra physical factor x.
Previously H was a difference of terms potentially quadratic in area.

## Pointwise subtraction

For two pairs p,q put B_pq=v_p v_q+delta_p v_q+v_p delta_q. Define a
directional derivative D=sum_p y_p partial_(J_p) on planar expectations
(temporary pair sources, even if p is not a physical edge); y is held
fixed in this differentiation. Then z D v=delta. For four distinct
sites U write k_U=c_U-sum_(3 pairings) v_p v_q for the fourth cumulant
and L_U=(1+zD) k_U. The product rule gives

    c_U+z(E y)_U = L_U + sum_(pairings of U) B_pq.

Expanding the double sum of B_pq² shows that one half of it equals
(v·delta)² + S(||y||²-S) + S²/2, precisely the three subtractions
in round 72 after division by z. All products here are bilinear,
including at complex z. Consequently H/z equals

    sum_U [ L_U² + 2 L_U sum_pi B_pi
                    + 2 sum_(pi<pi') B_pi B_pi' ]
       - (1/2) sum_(ordered p,q with p intersect q nonempty) B_pq² .

The cross-pairing product lives on a connected four-cycle of marked
sites; the overlapping-pair term lives on at most three connected
marked sites. In a disconnected plane, cross-component pair means and
their propagated amplitudes vanish (the cross-pair block of C is
decoupled from local pairs by independent spin flips). A quartet split
across components then has L_U=0 and at most one nonzero pairing.
Every mixed term disappears. This cancellation is local in the marked
sites, with no need to subtract two macroscopic thermodynamic limits.

## Width-uniform summability

Consider rectangular free sections of the square lattice or its ordinary
periodic tori. Balls of radius r have at most (2r+1)^2 sites. Let t=tanh
K_parallel, and fix positive alpha,R such that

    3t exp(alpha)<1,   A=(1+t exp(alpha))/(1-3t exp(alpha)),   R A²<1.

Then for all such sections and |z|<=R, |H(z)|/N is bounded by a finite
constant depending on t,alpha,R only, where N is transverse area.

1. Use the exponentially weighted row norm ||f||=sup_i sum_j
   exp(alpha dist(i,j)) |f_ij| for symmetric pair arrays extended by
   zero on the diagonal. The full spin two-point kernel, with unit
   diagonal, has norm <=A by the self-avoiding path bound of round 72.
   Lebowitz's bound for the pair covariance and the distance triangle
   inequality give ||C f||<=A²||f||: combine the two permutations of
   an unordered pair to bound by ordinary matrix multiplication c |f| c.
   Thus |v_ij|, |delta_ij|, |y_ij| <= Y exp(-alpha dist(i,j)),
   Y=A/(1-R A²). This also supplies an analytic continuation to |z|<=R.
   For the underlying inequality see https://doi.org/10.1007/BF01646608 .

2. For products f and g of spins on separated sets I,J, positive
   association gives |Cov(f,g)|<= sum_(i in I,j in J) c_ij. Indeed F=sum_I
   sigma_i and F±f are increasing, and likewise G±g. Apply FKG to the
   four choices of monotone functions, add the two bounds with the
   same sign for Cov(f,g), then repeat with the opposite sign.
   Repeated sites within a monomial can be removed using sigma_i²=1.

3. A fixed-order joint cumulant disappears if its arguments split
   into independent groups. Compare the actual moment-partition formula
   with that obtained by making the two groups independent but keeping
   each marginal. In each product of moments telescope a single factor
   at a time. Moments are bounded by one, and step 2 bounds each error.
   For k variables supported on <=6 labeled sites, a splitting gap l
   therefore gives modulus <=36 A C_k exp(-alpha l), with
   C_k=sum over partitions pi of (|pi|-1)! |pi|. The trivial bound C_k
   always holds even when sites coincide.

4. For four spin sites with diameter D0, link sites at distances <D0/6.
   There must be at least two components if D0>0 (a spanning path on at
   most six labels has at most five edges). This gives the splitting
   bound of step 3 for k_U. For its derivative, partial_(J_ab) k_U is
   the five-argument cumulant of the four spins and the variable
   sigma_a sigma_b, by differentiation of the log generating function.
   Take D0 to be the diameter of ALL SIX labels. If dist(a,b)>=D0/6,
   y_ab itself supplies the required exponential decay and use the
   trivial cumulant bound. Otherwise a,b lie in the same component,
   so the product variable never straddles the split, giving the
   bound <=36 A Y C_5 exp(-alpha D0/6) including the y_ab weight.
   Diameter zero uses the trivial bound. This is why a sum over
   non-neighbor pair perturbations is allowed here.

5. For an anchor site and s other labels the sum of exp(-alpha diameter/6)
   is at most V_s=sum_(r>=0)(2r+1)^(2s) exp(-alpha r/6), by grouping
   their maximum distance from the anchor. In particular
   sum_(U contains i)|L_U| <= B0=36 A(C_4 V_3+R Y C_5 V_5).
   This also bounds each individual L_U. Each B_pi is bounded by
   3Y² times exponential decay in the two pair lengths. In a product
   of different pairings the four edges connect every site, hence the
   sum of their lengths bounds the diameter. Overlapping-pair products
   obey the same estimate on two or three sites. One explicit loose bound is

       |H(z)|/N <= M=R*(B0*(B0+18Y²)+54Y^4 V_3+9Y^4 V_2).

   These constants are large, used for convergence rather than numerical
   evaluation. Counting overlapping pairs by one common anchor can
   double-count equal pairs, which is harmless for this upper estimate.

By Cauchy's estimate |h_(d,1)|/N<=M/R^d. For x=tanh² K_vertical<R,
the first-excess tail per site after span D is bounded absolutely by

    x M (x/R)^(D+1)/(1-x/R).

At isotropic q=exp(-2K)=9/14 use t=5/23, exp(alpha)=21/20, R=1/18.
Then A=113/29 and x/R=450/529. More generally such alpha,R exist if
3t<1 and tanh K_vertical*(1+t)/(1-3t)<1. This gives the round-72
isotropic interval t<sqrt(5)-2 for the per-site first-excess bound as
well as for the leading shell. No convergence in the excess index has
been shown. This does not control the entire critical Ising transfer.

## Checks

Connected73.py tests the identity, including each individual quartet,
using exact rational spin sums and planar pair-resolvent solves at
q=9/14. Dividing H by z gives -0.021870061418144 on one square,
-0.043740122836288 on two disconnected squares (exactly double), and
-0.06449856786403305 after adding a physical bridge between them.
Connected73.lean proves the summed square identity on arbitrary finite
pair index sets, the local subtraction algebra, the algebraic FKG
combination and the explicit geometric margin. It compiled without
diagnostics. The cumulant bounds, FKG and Lebowitz applications, and the
analytic tail estimate are written proofs, not end-to-end Lean theorems.
Next: at second excess isolate the sixth cumulant plus products connected
through two exceptional interfaces, preserving the spatial decay without
constants growing too quickly in the excess index. Full 3D solution open.
