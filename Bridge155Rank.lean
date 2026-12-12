import Bridge155History
open scoped Matrix BigOperators
open Finset Tile148 Contact154 Pauli149
noncomputable section
namespace Bridge155
variable {I : Type*} [Fintype I] [DecidableEq I] {m n : ℕ} {t : ℝ}
local notation "U" => Config I

theorem rect_independent (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (len : n≤m)
    (c : Line U n → ℝ)
    (zero : ∀ u : Line U m, ∑ v, rect (plane t F) (V t) u v * c v = 0)
    (w : Line U n) : c w=0 := by
  cases m with
  | zero =>
    have e : n=0 := by omega
    subst n
    have h := zero w
    rw [sum_eq_single w,rect_zero,one_mul] at h
    · exact h
    · intro v _ ne
      exact False.elim (ne (Subsingleton.elim v w))
    · intro h
      exact (h (mem_univ _)).elim
  | succ H =>
    let A := Channel154.attach t ∅ (slab H F) (face H)
    let d := fun v : Line U n => c v / scale t ∅ (H+1) v
    have eq : (∑ v, d v • (Channel154.word A n v *ᵥ (fun _ => (1:ℝ))))=0 := by
      funext x
      obtain ⟨u,rfl⟩ := (stackEquiv I H).surjective x
      rw [Finset.sum_apply]
      refine Eq.trans ?_ (zero u)
      apply sum_congr rfl
      intro v _
      change d v * history t ∅ F u v=_
      dsimp only [d]
      rw [history_rect,←mul_assoc,div_mul_cancel₀ _ (scale_ne ht lt _ _ _),mul_comm]
    have h := free_state ht lt ∅ F len d eq w
    exact (div_eq_zero_iff.mp h).resolve_right (scale_ne ht lt ∅ (H+1) w)

theorem square_kernel (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (n : ℕ)
    (c : Line U n → ℝ) (zero : square (plane t F) (V t) n *ᵥ c = 0) :
    c=0 := by
  exact funext (rect_independent ht lt F (le_refl n) c (fun u => congrFun zero u))

theorem square_injective (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (n : ℕ) :
    Function.Injective (square (plane t F) (V t) n).mulVec := by
  intro c d e
  exact sub_eq_zero.mp (square_kernel ht lt F n (c-d)
    (by rw [Matrix.mulVec_sub,e,sub_self]))

#print axioms rect_independent
#print axioms square_kernel
#print axioms square_injective
end Bridge155
