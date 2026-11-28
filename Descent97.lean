import Strict97
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace Descent97

-- The row index can range over ALL Taylor coefficients. The number of
-- columns (the candidate monomials q^k lambda^j) must be finite.
theorem descend {I J : Type*} [Fintype I] (v : J → I → ℚ) (a : I → ℂ)
    (i : I) (nz : a i≠0) (rel : ∀ j, ∑ k, v j k • a k=0) :
    ∃ b : I → ℚ, b i≠0 ∧ ∀ j, ∑ k, v j k*b k=0 := by
  classical
  let B := Basis.ofVectorSpace ℚ ℂ
  have nonzero : B.repr (a i)≠0 := by
    intro h
    apply nz
    apply B.repr.injective
    simpa using h
  have someCoord : ∃ t, B.repr (a i) t≠0 := by
    by_contra! h
    apply nonzero
    ext t
    exact h t
  obtain ⟨t,ht⟩ := someCoord
  refine ⟨fun k => B.coord t (a k), ht, ?_⟩
  intro j
  have mapped := congrArg (B.coord t) (rel j)
  simpa only [map_sum,map_smul,map_zero,smul_eq_mul] using mapped

end Descent97
