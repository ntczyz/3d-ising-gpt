import Gate167Response
open Gate165 Grid165 Grid166 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Grid167
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]
theorem same_term (K : ℝ) (L : Layout B V) (r : B → Tag) (x : State V)
    (q : survives L mask r) :
    term K L x r=value K L (read L x) r := by
  have e : read L (sectionWord L (read L x)) = read L x :=
    right_inverse L (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  rw [term,value,Grid167.phase,unit_phase L e q]

theorem group_term (K : ℝ) (L : Layout B V) (r : B → Tag) (l : B → Tag)
    (a : l ∈ words L) (q : survives L mask r) :
    (∑ x ∈ fiber (record L) (sectionWord L l),term K L x r) =
      value K L l r * ((kernel (record L)).card : ℝ) := by
  rw [fiber_sum (valid L)]
  have u (x : State V) (h : x ∈ kernel (record L)) :
      term K L (xorState (sectionWord L l) x) r = value K L l r := by
    have d : read L (xorState (sectionWord L l) x)=l := by
      have j := (shift_fiber (valid L) (sectionWord L l) x).mpr h
      have f : label L (xorState (sectionWord L l) x) = label L (sectionWord L l) :=
        funext (mem_filter.mp j).2
      rw [encode,encode,right_inverse L a] at f
      exact sig_inj f
    rw [same_term K L r _ q,d]
  rw [sum_congr rfl u,sum_const,nsmul_eq_mul,mul_comm]

theorem column (K : ℝ) (L : Layout B V) {r : B → Tag} (q : survives L mask r)
    (w : Fintype.card V=4*Fintype.card B) :
    (∑ l ∈ words L,value K L l r) * ((kernel (record L)).card:ℝ) =
      ∑ h ∈ matching L r,body K (lift r h) := by
  rw [←dual_sum K L r w,partition L,reindex,sum_image (fun _ _ _ _ h => sig_inj h),sum_mul]
  exact sum_congr rfl (fun l a => (group_term K L r l a q).symm)

theorem positive_match (K : ℝ) (L : Layout B V) {r : B → Tag}
    (q : survives L mask r) : 0 < ∑ h ∈ matching L r,body K (lift r h) := by
  obtain ⟨h,u⟩ := (can_lift L r).mp q
  apply sum_pos
  · exact fun _ _ => prod_pos (fun _ _ => boltz_pos _ _)
  · exact ⟨h,mem_filter.mpr ⟨mem_univ _,u⟩⟩

theorem positive (K : ℝ) (g : Film B V) {r : Bool × B → Tag}
    (a : r ∈ words (place g)) (w : Fintype.card V=4*Fintype.card (Bool × B)) :
    0 < ∑ l ∈ words (place g),value K (place g) l r := by
  have q := (allowed g r).mpr a
  have p := positive_match K (place g) q
  rw [←column K (place g) q w] at p
  exact pos_of_mul_pos_left p (by positivity)

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

theorem real_box (e : Motion I J H) (K : ℝ) (m : Block I J H → Axis)
    {r : Block I J H → Tag} (a : r ∈ words (layout e m)) :
    0 < ∑ l ∈ words (layout e m),value K (layout e m) l r :=
  positive K (frame e m) a Hyper167.site_count

#print axioms column
#print axioms positive
#print axioms real_box
end Grid167
