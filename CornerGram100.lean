import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CornerGram100
open BigOperators

def spin (b : Bool) : ℝ := if b then 1 else -1

-- Unnormalized sum over a free corner spin a with its two physical
-- incident edges ab, ac. Insert the observables a*b before summation.
theorem corner_sum (t : ℝ) (b c : Bool) :
    spin b * ((1+t*spin b)*(1+t*spin c) -
              (1-t*spin b)*(1-t*spin c)) =
      if b=c then 4*t else 0 := by
  cases b <;> cases c <;> simp [spin] <;> ring

-- The (N-2)-by-(N-2) principal minor of H is a strictly positive
-- weighted Gram matrix after summing the corner and enforcing b=c.
theorem strict_linear_gram {I : Type*} [Fintype I] [DecidableEq I] (w : (I → Bool) → ℝ)
    (hw : ∀ s, 0<w s) (v : I → ℝ) (nz : ∃ i, v i≠0) :
    0 < ∑ s : I → Bool, w s*(∑ j, v j*spin (s j))^2 := by
  classical
  obtain ⟨i,hi⟩ := nz
  let s : I → Bool := fun j => decide (0≤v j)
  have aligned (j : I) : v j*spin (s j)=|v j| := by
    by_cases h : 0≤v j
    · simp [s,spin,h,abs_of_nonneg h]
    · simp [s,spin,h,abs_of_neg (lt_of_not_ge h)]
  have ps : 0<∑ j, v j*spin (s j) := by
    simp_rw [aligned]
    exact lt_of_lt_of_le (abs_pos.mpr hi)
      (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))
  exact lt_of_lt_of_le (mul_pos (hw s) (pow_pos ps 2))
    (Finset.single_le_sum (fun r _ => mul_nonneg (hw r).le (sq_nonneg (∑ j, v j*spin (r j))))
      (Finset.mem_univ s))

-- A kernel vector for the weighted spin Gram acts trivially on every
-- site. This theorem proves that such a vector must vanish coordinatewise.
theorem gram_kernel {I : Type*} [Fintype I] [DecidableEq I]
    (w : (I → Bool) → ℝ) (hw : ∀ s, 0<w s) (v : I → ℝ)
    (null : ∀ i, ∑ s : I → Bool, w s*spin (s i)*(∑ j, v j*spin (s j))=0) :
    ∀ i, v i=0 := by
  classical
  by_contra! nz
  have pos := strict_linear_gram w hw v nz
  let m := fun s : I → Bool => ∑ j, v j*spin (s j)
  have zero : (∑ s : I → Bool, w s*(m s)^2)=0 := by
    calc
      _ = ∑ s, ∑ i, v i*(w s*spin (s i)*m s) := by
        apply Finset.sum_congr rfl
        intro s _
        simp_rw [show ∀ i, v i*(w s*spin (s i)*m s) =
          (v i*spin (s i))*(w s*m s) by intro i; ring]
        rw [←Finset.sum_mul]
        change w s*(m s)^2=m s*(w s*m s)
        ring
      _ = ∑ i, v i*(∑ s, w s*spin (s i)*m s) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = 0 := by simp [m,null]
  exact (ne_of_gt pos) zero

theorem projected_square {S : Type*} [Fintype S] (w f l : S → ℝ)
    (orth : ∑ s, w s*(f s-l s)*l s=0) :
    (∑ s, w s*(f s)^2) - (∑ s, w s*(l s)^2) =
      ∑ s, w s*(f s-l s)^2 := by
  have eq (s : S) : w s*(f s)^2-w s*(l s)^2 =
      w s*(f s-l s)^2+2*(w s*(f s-l s)*l s) := by ring
  rw [←Finset.sum_sub_distrib]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,orth]
  ring

theorem strict_error {S : Type*} [Fintype S] (w f l : S → ℝ)
    (hw : ∀ s, 0<w s) (orth : ∑ s, w s*(f s-l s)*l s=0)
    (separates : ∃ s, f s≠l s) (D : ℝ) (hD : 0<D) :
    (∑ s, w s*(l s)^2)/D < (∑ s, w s*(f s)^2)/D := by
  obtain ⟨s,h⟩ := separates
  have gap : 0<∑ r, w r*(f r-l r)^2 :=
    lt_of_lt_of_le (mul_pos (hw s) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
      (Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (sq_nonneg (f j-l j)))
        (Finset.mem_univ s))
  rw [←projected_square w f l orth] at gap
  exact (div_lt_div_right hD).2 (by linarith)

end CornerGram100
