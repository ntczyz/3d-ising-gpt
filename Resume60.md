# Round 60. How many modes does a free end actually excite?

For a connected finite transverse section G with N vertices, let e(s) count
broken transverse edges of spin configuration s. Let r be the number of
distinct e(s). For a given G, at all but finitely many q in (0,1), its
free-end partition function as a sequence of longitudinal lengths requires
at least r distinct exponential modes. Here q=exp(-2K) is the SAME parameter
on the transverse and longitudinal bonds. In particular the number of
required modes is unbounded with area, even for free rectangular sections.
This is a lower bound on the minimal order of a length-independent homogeneous
scalar linear recurrence at fixed section. It does not bound the algebraic
degree of just the largest root.

## Proof

Discard a known scalar per bond by assigning weight 1 to equal spins and q
to unequal spins. D is diagonal with entries q^e(s); V has entries
q^Hamming(s,u). Write B=DV and c=(1+q)^N, so V1=c1. For n>=1 the physical
reduced box partition function is Z_n=1ᵀ B^(n-1) D1. Thus
1ᵀ V B^n 1=c² Z_n. The reduction only changes an explicit geometric factor
in n and preserves recurrence order. V is positive definite (a tensor product
of matrices with eigenvalues 1±q). B is self-adjoint and strictly positive in
the V inner product: VB=VDV. Consequently its free-end moments are sums of
positive multiples of positive eigenvalues to the nth power. The number of
distinct eigenvalues with positive weight is the dimension of the span of
{B^n 1}, by spectral decomposition and Vandermonde independence. Dropping
the n=0 moment has no effect on the number of visible positive eigenvalues.

For each realized level d form u_d=(I+q^(-d)B)^(-1)1. These vectors belong
to the same cyclic span, since the inverse of the indicated nonsingular
matrix is a polynomial in B by Cayley-Hamilton. At row s of level e the
equation, after dividing by the common power with exponent min(e,d), is

    q^(d-min(e,d)) u_d(s) + q^(e-min(e,d)) (V u_d)(s) = q^(d-min(e,d)).

All coefficients now extend polynomially to zero. V(0)=I. The endpoint
system is diagonal with diagonal 1 when e differs from d and 2 when equal;
in particular it is invertible. Cramer's rule shows each entry extends
rationally and regularly to zero. There u_d(s) equals 0 for e<d, 1/2 for
e=d, and 1 for e>d. Pick one row per distinct level and order columns and
rows by increasing level. The response determinant at zero is 2^(-r).
It is therefore a nonzero rational function over Q. It vanishes at only
finitely many q, all algebraic; no pole can occur on (0,1). This proves the
claimed rank. Indeed *every transcendental q* in this interval works
simultaneously for all finite sections, by the same rationality argument.
There is no conclusion here that the critical parameter is transcendental.

For an open rectangular section of N>=2 vertices choose the larger
checkerboard color (ceil(N/2) sites). Starting from all plus, flip these
sites one by one. There are no shared edges between any two flipped sites,
and every site has positive degree. Broken-bond counts are successive
partial sums of these degrees, giving r>=ceil(N/2)+1. Thus a fixed number
of linear coordinates, with a time-independent linear update and readout,
cannot reproduce all free-box lengths for all widths at symbolic K. This
argument also applies to other sections containing a large independent set
of non-isolated sites.

## Verification and continuation

Shell60.lean (Lean 4.8) proves common-power cancellation, the endpoint
row identity, independence of the staircase rows for arbitrary r, and
strict increase of the cumulative broken-edge counts. The spectral
decomposition, Cramer's rule argument, and translation of the free boundary
condition into the matrix moment are written proofs above; the complete
Ising theorem has not been formalized end to end. The module compiled
without diagnostics. Shell60.py independently contracts the actual free
strips and computes a leading r-by-r Hankel determinant modulo 1009 at
q=1/2. Dimensions 2x2, 2x3, 2x4, 3x3, 3x4 give respectively
(r,det)=(3,570),(6,393),(9,307),(11,327),(16,217). These nonzero witnesses
also certify the indicated ranks at this single physical q. Neither the
minor nor the general argument determines the Perron factor alone.

Next target: the row-scaled resolvent separates energy shells near q=0.
To follow the principal eigenvalue specifically, keep the e=0 block and
Schur-complement the other shells. Distinguish shell poles with nonzero
residue in this principal block from those that are only free-end visible.
