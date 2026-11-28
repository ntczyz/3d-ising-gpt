# Reflection kernel across L terminal bonds

For spins s,r in {−1,+1}^L, let W_t(s,r) be the product over i of 1+t s_i r_i. For a real matrix B whose quadratic form is nonnegative and 0≤t≤1, the verified inequality is

    xᵀ(W_t ∘ B)x ≥ (2t)^L Σ_s B(s,s)x_s² .

For the matrix B of all ones, the right side becomes (2t)^L times the squared Euclidean norm. If t>0 and every diagonal entry of B is positive, the entrywise product has positive quadratic form on every nonzero vector and a nonzero determinant. Its full index size is 2^L. If B is symmetric, the entrywise product is positive definite in the usual Loewner ordering. The hypotheses allow t=1 and L=0 where appropriate. Positivity of the diagonal is necessary, since taking B=0 would make every product entry zero.

Expanding W_t gives a sum of t^|H| times the rank-one kernels chi_H(s)chi_H(r), one per subset H. After multiplication by B, the corresponding quadratic form is the nonnegative form of B evaluated at x_s chi_H(s). All coefficients dominate t^L. Setting t=1 in the remaining sum annihilates all off-diagonal entries and yields 2^L on the diagonal. This proof works for every L directly. No numerical diagonalization is used.

ReflectKernel126.lean supplies identity_floor, dominant, strict_form, and invertible. Reflect126.lean states the two defining clauses of real positive definiteness explicitly: self-adjointness and strict positivity of the quadratic form. Connecting B to a physical free-boundary Perron amplitude also requires reflection positivity and strictly positive diagonal for that physical matrix.
