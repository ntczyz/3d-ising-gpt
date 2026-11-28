import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ZeroFree99
open BigOperators
variable {F : Type*} [NormedField F]

-- There are n other vertices after the anchor has already been removed.
theorem deleted_product (n : ℕ) (d : ℕ → F) (M : ℝ)
    (hM : 0≤M) (hd : ∀ i<n, ‖d i‖≤M) :
    ‖∏ i∈Finset.range n, d i‖ ≤ M^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,norm_mul,pow_succ]
    exact mul_le_mul (ih (fun i hi => hd i (by omega))) (hd n (by omega))
      (norm_nonneg _) (pow_nonneg hM _)

theorem nested_ratio (n : ℕ) (z : ℕ → F) (M : ℝ) (hM : 0≤M)
    (nz : ∀ i≤n, z i≠0) (h : ∀ i<n, ‖z (i+1)/z i‖≤M) :
    ‖z n/z 0‖ ≤ M^n := by
  have telescope : ∏ i∈Finset.range n, (z (i+1)/z i) = z n/z 0 := by
    induction n with
    | zero => simp [nz 0 (by omega)]
    | succ n ih =>
        rw [Finset.prod_range_succ, ih (fun i hi => nz i (by omega))
          (fun i hi => h i (by omega))]
        field_simp [nz 0 (by omega),nz n (by omega)]
        ring
  rw [← telescope]
  exact deleted_product n _ M hM h

-- General scalar step also usable for any state-dependent deletion order.
theorem norm_step (E : F) (M : ℝ) (hM : 1≤M)
    (small : ‖E‖*M≤M-1) : 1/M≤‖1+E‖ ∧ (1+E)≠0 ∧ ‖(1+E)⁻¹‖≤M := by
  have pos : 0<M := by linarith
  have triangle := norm_sub_le ((1:F)+E) E
  simp only [add_sub_cancel_right,norm_one] at triangle
  have h := mul_le_mul_of_nonneg_right triangle pos.le
  have lower : 1/M≤‖1+E‖ := (div_le_iff pos).2 (by nlinarith)
  have pn : 0<‖1+E‖ := lt_of_lt_of_le (one_div_pos.mpr pos) lower
  refine ⟨lower, (norm_pos_iff.mp pn),?_⟩
  rw [norm_inv, ← one_div]
  apply (div_le_iff pn).2
  simpa [mul_comm] using (div_le_iff pos).1 lower

-- S ranges over polymers containing the anchor. Each b(g) is the ratio
-- of the two smaller partition functions bounded by previous deletions.
theorem polymer_step {I : Type*} (S : Finset I) (w b : I → F)
    (n : I → ℕ) (M : ℝ) (hM : 1≤M)
    (hb : ∀ g∈S, ‖b g‖ ≤ M^(n g))
    (budget : ∑ g∈S, ‖w g‖*M^(n g+1) ≤ M-1)
    (Z Zprev : F) (hp : Zprev≠0)
    (del : Z/Zprev = 1 + ∑ g∈S, w g * b g) :
    1/M ≤ ‖Z/Zprev‖ ∧ Z≠0 ∧ ‖Zprev/Z‖ ≤ M := by
  have pos : 0<M := by linarith
  let E := ∑ g∈S, w g*b g
  have bnd : ‖E‖*M ≤ M-1 := by
    calc
      ‖E‖*M ≤ (∑ g∈S, ‖w g*b g‖)*M :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) pos.le
      _ = ∑ g∈S, ‖w g*b g‖*M := Finset.sum_mul _ _ _
      _ ≤ ∑ g∈S, ‖w g‖*M^(n g+1) := by
        apply Finset.sum_le_sum
        intro g hg
        rw [norm_mul,pow_succ,←mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb g hg) (norm_nonneg _)) pos.le
      _ ≤ M-1 := budget
  have step := norm_step E M hM bnd
  change Z/Zprev = 1+E at del
  rw [←del] at step
  obtain ⟨lo,nz,inv⟩ := step
  refine ⟨lo,?_,by simpa using inv⟩
  intro bad
  exact nz (by simp [bad,hp])

end ZeroFree99
