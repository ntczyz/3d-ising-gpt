import Gate167Test
open Gate165 Grid165 Grid166 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid167
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

def matching (L : Layout B V) (r : B → Tag) :=
  univ.filter (fun h => consistent L (lift r h))

theorem match_count (L : Layout B V) (r : B → Tag) :
    ((matching L r).card : ℝ) * 2^Fintype.card V =
      16^Fintype.card B * (if survives L mask r then ((kernel (record L)).card:ℝ) else 0) := by
  have u : (∑ h : B → Shift,∑ x : State V,boundary L (lift r h) x) =
      ((matching L r).card : ℝ) * 2^Fintype.card V := by
    simp only [project,←sum_filter,sum_const,nsmul_eq_mul,matching]
  rw [←u,sum_comm]
  have d : hom (channel mask L r) := boundary_mul L (mask ∘ r)
  simp only [lift_average,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum,eliminate (valid L) d,survives]

theorem has_origin (L : Layout B V) : (kernel (record L)).Nonempty := by
  refine ⟨nilState V,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro i
  rw [record,chi_sym]
  exact sign_nil (occupied (shape i.2))

theorem can_lift (L : Layout B V) (r : B → Tag) :
    survives L mask r ↔ ∃ h,consistent L (lift r h) := by
  have c := match_count L r
  have k := card_pos.mpr (has_origin L)
  have q : (matching L r).Nonempty ↔ ∃ h,consistent L (lift r h) := by
    simp [matching,Finset.Nonempty]
  rw [←q,←card_pos]
  by_cases w : survives L mask r
  · rw [if_pos w] at c
    have e : 0 < ((matching L r).card : ℝ) * 2^Fintype.card V := by rw [c]; positivity
    exact iff_of_true w (Nat.pos_of_ne_zero (by intro h; simp [h] at e))
  · rw [if_neg w,mul_zero] at c
    have e := (mul_eq_zero.mp c).resolve_right (pow_ne_zero _ (by norm_num))
    exact iff_of_false w (by have : (matching L r).card = 0 := by exact_mod_cast e
                             simp [this])

theorem shared_lift (g : Film B V) (r : Bool × B → Tag) :
    survives (place g) mask r ↔ ∃ (u : State V) (h : Bool × B → Shift),
      ∀ b,u ∘ place g b=code (r b,h b) := by
  rw [can_lift]
  constructor
  · rintro ⟨h,p⟩
    exact ⟨side g (lift r h) false,h,fun b => congrFun (recover g p) b⟩
  · rintro ⟨u,h,j⟩
    have e : lift r h=transmit g u := funext (fun b => (j b).symm)
    refine ⟨h,?_⟩
    rw [e,same_side,back_read,back_read]

#print axioms match_count
#print axioms can_lift
#print axioms shared_lift
end Grid167
