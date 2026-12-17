import Feedback221
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false
namespace Interval221

theorem oneGrid (a b d : ℝ) (p : 0<d) (n : ℕ) (j : (n:ℝ)*d≤b-a) (k : Fin n) :
    a≤a+k.val*d ∧ a+k.val*d≤b := by
  have h : (k.val:ℝ)<n := by exact_mod_cast k.isLt
  exact ⟨le_add_of_nonneg_right (by positivity),
    by linarith [mul_lt_mul_of_pos_right h p]⟩

theorem distinctGrid (a b d e : ℝ) (k j : ℕ) (p : 2*e < d)
    (h : |b-(a+k*d)|≤e) (z : |b-(a+j*d)|≤e) : k=j := by
  obtain ⟨v,w⟩ := abs_le.mp h
  obtain ⟨x,y⟩ := abs_le.mp z
  have n : 0≤e := le_trans (abs_nonneg _) z
  have g : 0<d := lt_of_le_of_lt (mul_nonneg (by norm_num) n) p
  rcases lt_trichotomy k j with u|u|u
  · have l : (k:ℝ)+1≤j := by exact_mod_cast u
    linarith [mul_le_mul_of_nonneg_right l g.le]
  · exact u
  · have l : (j:ℝ)+1≤k := by exact_mod_cast u
    linarith [mul_le_mul_of_nonneg_right l g.le]

theorem netPacking {X I : Type} [Fintype I] [Fintype X] (m : ℕ) (a b d r : ℝ)
    (u : 0<d) (j : (m:ℝ)*d≤b-a) (v : 2*r<d)
    (f : X→I→ℝ) (p : ∀x,cube a b x → ∃y,near (f y) x r) :
    m^Fintype.card I ≤ Fintype.card X := by
  classical
  let z := fun y:I→Fin m=>fun i=>a+(y i).val*d
  have k : ∀y,cube a b (z y) := fun y i=>oneGrid _ _ _ u m j (y i)
  choose W h using fun y=>p (z y) (k y)
  have e : Function.Injective W := by
    intro y t E
    funext i
    have q := h y i
    rw [E] at q
    exact Fin.ext (distinctGrid a _ _ _ _ _ v q (h t i))
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective W e

#print axioms oneGrid
#print axioms distinctGrid
#print axioms netPacking
end Interval221
