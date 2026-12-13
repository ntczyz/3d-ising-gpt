import Shell184Bulk
import Mathlib.Tactic.Abel
namespace Shell184
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [DecidableEq V]
variable (e : I → V) (δ : V) (H : V → ℤ)
def event (i d : I) := δ + e i = e d
instance (i d : I) : Decidable (event e δ i d) := by unfold event; infer_instance
def one (i l : I) := H (δ+e i-e l)
def two (i d k l : I) := H (δ+e i-e d+e k-e l)
def total (f : I → I → I → I → ℤ) := ∑ i, ∑ d, ∑ k, ∑ l, f i d k l

theorem skip (z : δ ≠ 0) (i d : I) (x : event e δ i d) : i ≠ d := by
  intro h
  unfold event at x
  rw [h] at x
  exact z (add_right_cancel (x.trans (zero_add _).symm))

theorem local_rule (inj : Function.Injective e) (z : δ ≠ 0) (u : ℤ)
    (sym : ∀ k l, k ≠ l → H (e k-e l) = u) (i d k l : I) :
    admissible (event e δ) (two e δ H) i d k l =
    normal (event e δ) (two e δ H) i d k l - retrace (one e δ H) i d k l +
    rebate (event e δ) (H 0) u i d k l - charge (event e δ) u i d k l := by
  apply cell
  · intro x y
    exact inj (Eq.trans (Eq.symm x) y)
  · exact skip e δ z i d
  · intro y eq
    subst l
    exact y
  · intro h
    subst i
    simp [two,one]
  · intro h
    subst k
    simp [two,one]
  · intro x t
    subst k
    unfold event at x
    simp only [two,x]
    by_cases h : l=d
    · subst l
      simp
    · simp [h,sym d l (Ne.symm h)]
  · intro x t
    unfold event at x
    unfold two
    rw [x,show e l - e d + e k - e l = e k - e d by abel,sym k d t]

theorem dimensions (inj : Function.Injective e) (z : δ ≠ 0) (u : ℤ)
    (sym : ∀ k l, k ≠ l → H (e k-e l) = u) :
    total (admissible (event e δ) (two e δ H)) =
    total (normal (event e δ) (two e δ H)) -
      (2*(Fintype.card I : ℤ)-1)*(∑ i, ∑ l, one e δ H i l) +
      ∑ i, ∑ d, if event e δ i d then
        H 0 + (3-(Fintype.card I : ℤ))*((Fintype.card I : ℤ)-1)*u else 0 := by
  have b : total (rebate (event e δ) (H 0) u) - total (charge (event e δ) u) =
      ∑ i, ∑ d, if event e δ i d then
        H 0 + (3-(Fintype.card I : ℤ))*((Fintype.card I : ℤ)-1)*u else 0 := by
    unfold total
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    exact balance (event e δ) (H 0) u i (skip e δ z i)
  have a : total (retrace (one e δ H)) =
      (2*(Fintype.card I : ℤ)-1)*(∑ i, ∑ l, one e δ H i l) := backtracks _
  rw [← b,← a]
  unfold total
  simp_rw [local_rule e δ H inj z u sym, sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
  ring

theorem cubic (inj : Function.Injective e) (z : δ ≠ 0) (u : ℤ)
    (sym : ∀ k l, k ≠ l → H (e k-e l) = u) (dim : Fintype.card I = 3) :
    total (admissible (event e δ) (two e δ H)) =
    total (normal (event e δ) (two e δ H)) - 5*(∑ i, ∑ l, one e δ H i l) +
      ∑ i, ∑ d, if event e δ i d then H 0 else 0 := by
  rw [dimensions e δ H inj z u sym,dim]
  norm_num
#print axioms skip
#print axioms local_rule
#print axioms dimensions
#print axioms cubic
end Shell184
