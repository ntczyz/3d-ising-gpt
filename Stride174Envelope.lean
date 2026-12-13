import Minimal148

/-! Block d=w+1 successive moments. All residues use the same last-residue
envelope, but the first omitted coefficient is beyond the entire old block. -/
namespace Stride174
open Growth148 MovingPole148 PowerSeries Finset
open scoped BigOperators
noncomputable section
variable {a : ℕ → ℝ}

def top (w n : ℕ) := (w+1)*n+w
def envelope (a : ℕ → ℝ) (w n : ℕ) := a (top w n) / a w

theorem top_succ (w n : ℕ) : top w (n+1) = top w n + (w+1) := by
  unfold top
  ring

theorem env_moment (h : Moment a) (w : ℕ) : Moment (envelope a w) := by
  have p := h.pos w
  refine ⟨by simp [envelope,top,p.ne'],fun _ => div_pos (h.pos _) p,?_,?_⟩
  · intro n m nm
    exact div_le_div_of_nonneg_right
      (h.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ nm) _)) p.le
  · intro n
    have m : top w n ≤ top w (n+1) := by rw [top_succ]; omega
    have c := transfer h m (w+1)
    rw [←top_succ,←top_succ] at c
    rw [envelope,envelope,envelope, sq,div_mul_div_comm,div_mul_div_comm]
    exact div_le_div_of_nonneg_right c (mul_pos p p).le

abbrev Idx (w r : ℕ) := Fin (w+1) × Fin (r+1)

def sectionJet (a : ℕ → ℝ) (w r : ℕ) (ij : Idx w r) : Series :=
  PowerSeries.mk (fun n => (n:ℝ)^ij.2.val * a ((w+1)*n+ij.1.val))

theorem section_bound (h : Moment a) (w r : ℕ) :
    jetBound (envelope a w) (sectionJet a w r) := by
  rintro ⟨i,j⟩
  refine ⟨a w,j.val,h.pos w,?_⟩
  intro n
  simp only [sectionJet,coeff_mk,envelope]
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (h.pos _).le),
      mul_comm (a w),mul_assoc,mul_div_cancel₀ _ (h.pos w).ne']
  exact mul_le_mul (pow_le_pow_left (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one) _)
    (h.mono (Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) _)) (h.pos _).le (by positivity)

theorem move_bound (h : Moment a) {n k : ℕ} (le : n ≤ k)
    {C : ℝ} (small : a (k+1) ≤ C*a k) : a (n+1) ≤ C*a n := by
  apply le_of_mul_le_mul_right _ (h.pos k)
  exact (transfer h le 1).trans ((mul_le_mul_of_nonneg_left small (h.pos n).le).trans_eq
    (by ring))

#print axioms env_moment
#print axioms section_bound
#print axioms move_bound
end
end Stride174
