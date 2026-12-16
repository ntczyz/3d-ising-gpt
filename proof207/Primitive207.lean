import Powers207
import Lift207

namespace Joint207
open Finset
open scoped BigOperators
noncomputable section

variable {E J : Type} [Field E] [CharZero E] [Fintype J]

theorem rationalize {K : Subfield E} (rat : ∀ q : ℚ, (q:E) ∈ K)
    {x : J → E}
    (free : ∀ a : J → ℤ, (∑ j, (a j:E)*x j) ∈ K → ∀ j, a j = 0)
    (q : J → ℚ) (hq : (∑ j, (q j:E)*x j) ∈ K) : ∀ j, q j = 0 := by
  obtain ⟨d,hd,a,he⟩ := clear_rat q
  have ha : (∑ j, (a j:E)*x j) ∈ K := by
    have e : ∑ j, (a j:E)*x j = (d:E) * ∑ j, (q j:E)*x j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [←mul_assoc,←Rat.cast_mul,he,Rat.cast_intCast]
    rw [e]
    exact K.mul_mem (rat d) hq
  intro j
  exact (mul_eq_zero.mp ((he j).trans (by rw [free a ha j,Int.cast_zero]))).resolve_left hd

/-- A base field K of Laurent series over the rationals. The field of
    constants is rational. Integer combinations suffice for the test. -/
def checked (f : Flow E) (K : Subfield E) (x : J → E)
    (closed : ∀ t ∈ K, f.d t ∈ K) (rat : ∀ q : ℚ, (q:E) ∈ K)
    (const : ∀ a, f.d a = 0 → ∃ q : ℚ, a = (q:E))
    (hin : ∀ j, f.d (x j) ∈ K)
    (free : ∀ a : J → ℤ, (∑ j, (a j:E)*x j) ∈ K → ∀ j, a j = 0) : Primitives E J where
  f := f
  K := K
  x := x
  stable := closed
  inside := hin
  noLine := by
    intro b hb a hconst he
    choose q hq using fun j => const _ (hconst j)
    have h₁ : f.d (b + ∑ j, a j*x j) = 0 := by
      rw [map_add,map_sum]
      simpa only [f.rule,hconst,zero_mul,zero_add] using he
    obtain ⟨c,hc⟩ := const _ h₁
    have h₂ : (∑ j, (q j:E)*x j) ∈ K := by
      have h : (∑ j, a j*x j) = (c:E) - b := by rw [←hc,add_sub_cancel_left]
      simp only [hq] at h
      exact h.symm ▸ K.sub_mem (rat c) hb
    intro j
    rw [hq,rationalize rat free q h₂ j,Rat.cast_zero]

theorem primitive_independent [DecidableEq J] (f : Flow E) (K : Subfield E) (x : J → E)
    (closed : ∀ t ∈ K, f.d t ∈ K) (rat : ∀ q : ℚ, (q:E) ∈ K)
    (const : ∀ a, f.d a = 0 → ∃ q : ℚ, a = (q:E))
    (hin : ∀ j, f.d (x j) ∈ K)
    (free : ∀ a : J → ℤ, (∑ j, (a j:E)*x j) ∈ K → ∀ j, a j = 0) (n : ℕ) :
    LinearIndependent K
      (fun i : J → Fin (n+1) => ∏ j, x j ^ (i j).val) :=
  (checked f K x closed rat const hin free).independent n

#print axioms rationalize
#print axioms checked
#print axioms primitive_independent
end
end Joint207
