import FanBox190

/-! No exact temperature-independent reweighting of finitely many
fixed excess classes for the cubic bond balls. At degree 2k+3 the
unknown class of index k enters with a nonzero coefficient. -/
namespace Bands190
open FanBox190 Fan190 Finset
open scoped BigOperators
noncomputable section

variable {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
def coeff (D : ℕ → ℕ → 𝕂) (w : ℕ → 𝕂) (k : ℕ) :=
  ∑ h ∈ range (k+1), w h * D (k-h+1) h

def truncate (b : ℕ) (w : ℕ → 𝕂) (h : ℕ) := if h≤b then w h else 0

variable (D : ℕ → ℕ → 𝕂)
  (root : ∀ j, D 1 j = ((4*u (j+1) : ℤ) : 𝕂))

theorem new_term (k : ℕ) : D 1 k ≠ 0 := by
  rw [root]
  exact_mod_cast all_coefficients u recurrence k

theorem identify (a b : ℕ → 𝕂) (m : ℕ) (eq : ∀ k, k≤m → coeff D a k=coeff D b k) :
    ∀ k, k≤m → a k=b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have r := eq k hk
    have p : (∑ j ∈ range k, a j * D (k-j+1) j) =
        ∑ j ∈ range k, b j * D (k-j+1) j := by
      refine sum_congr rfl ?_
      intro j hj
      have z := mem_range.mp hj
      rw [ih j z (by omega)]
    rw [coeff,coeff,sum_range_succ,sum_range_succ,p,add_right_inj,
        Nat.sub_self,zero_add] at r
    exact mul_right_cancel₀ (new_term D root k) r

theorem first_miss (b : ℕ) :
    coeff D (fun _ => 1) (b+1) - coeff D (truncate b (fun _ => 1)) (b+1)
      = ((4*u (b+2) : ℤ) : 𝕂) := by
  have p : (∑ j ∈ range (b+1), truncate b (fun _ => (1:𝕂)) j * D (b+1-j+1) j)
           = ∑ j ∈ range (b+1), (1:𝕂) * D (b+1-j+1) j := by
    refine sum_congr rfl ?_
    intro j hj
    rw [truncate, if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [coeff,coeff,sum_range_succ _ (b+1),sum_range_succ _ (b+1),p,Nat.sub_self,zero_add,root,
      truncate,if_neg (show ¬b+1≤b by omega),zero_mul,add_zero,one_mul,add_sub_cancel_left]

theorem no_finite (w : ℕ → 𝕂) (b : ℕ) :
    ∃ k≤b+1, coeff D (truncate b w) k≠coeff D (fun _ => 1) k := by
  by_contra! h
  have e := identify D root (truncate b w) (fun _ => 1) (b+1) h (b+1) le_rfl
  rw [truncate,if_neg (show ¬b+1≤b by omega)] at e
  exact zero_ne_one e

#print axioms new_term
#print axioms identify
#print axioms first_miss
#print axioms no_finite
end
end Bands190
