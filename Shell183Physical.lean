import Shell183Bridge
import Shell183Rank
namespace Shell183
open Finset
section
variable {R : Type} [CommRing R]

/-- The first nonconstant term also survives in the raw difference. -/
theorem raw (q D E b N g : R) (m : ℕ)
    (prev : E = 1 + q*b) (inc : D = E*(1+q^m*(N+q*g))) :
    D-E = q^m*(N + q*(g + b*(N+q*g))) := by
  rw [inc,prev]
  ring

/-- A finite left-inverse certificate is stable under coefficient extension,
even if the candidate relation is allowed coefficients in the larger field. -/
theorem specialize {S : Type} [Field S] (φ : R →+* S)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (A : J → I → R) (L : I → J → R) (d : R)
    (left : ∀ i k, ∑ j, L i j * A j k = if i=k then d else 0)
    (unit : φ d ≠ 0) (v : I → S)
    (rel : ∀ j, ∑ k, φ (A j k)*v k = 0) :
    ∀ i, v i = 0 := by
  intro i
  have h : φ d * v i = 0 := by
    calc
      _ = ∑ k, φ (∑ j, L i j * A j k)*v k := by
        simp [left,apply_ite φ]
      _ = ∑ k, ∑ j, φ (L i j) * (φ (A j k)*v k) := by
        simp only [map_sum,map_mul,sum_mul,mul_assoc]
      _ = ∑ j, φ (L i j)*(∑ k, φ (A j k)*v k) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ = 0 := by simp [rel]
  exact (mul_eq_zero.mp h).resolve_left unit

end
#print axioms raw
#print axioms specialize
end Shell183
