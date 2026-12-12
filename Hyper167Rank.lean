import Hyper167
open Gate165 Vacuum166 Real
noncomputable section
namespace Hyper167

def column (K : ℝ) (s : Bool) (j : Port) := fun d => weight K s d j

theorem six (K : ℝ) (s : Bool) (j : Port) :
    column K s j = column K true 0 ∨ column K s j = column K false 0 ∨
    column K s j = column K false 1 ∨ column K s j = column K false 3 ∨
    column K s j = column K false 7 ∨ column K s j = column K false 2 := by
  cases s
  · right
    fin_cases j
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inr rfl)))
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
    · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inl rfl

theorem sinh_nonzero {x : ℝ} (hx : x ≠ 0) : sinh x ≠ 0 := by
  rw [sinh_eq]
  refine div_ne_zero (sub_ne_zero.mpr ?_) (by norm_num)
  intro g
  have e := Real.exp_injective g
  exact hx (by linarith)

theorem minor {K : ℝ} (k : K ≠ 0) (a b : ℝ)
    (h₂ : a * (sinh (2*K) * sinh (2*K) * cosh (2*K)) +
      b * (sinh (4*K) * sinh (4*K) * cosh (4*K)) = 0)
    (h₅ : a * (sinh (2*K) * sinh (2*K) * sinh (2*K)) +
      b * (sinh (4*K) * sinh (4*K) * sinh (4*K)) = 0) : a = 0 ∧ b = 0 := by
  have z := sinh_nonzero (show 2*K ≠ 0 from mul_ne_zero (by norm_num) k)
  have w := sinh_nonzero (show 4*K ≠ 0 from mul_ne_zero (by norm_num) k)
  have c : sinh (4*K) * cosh (2*K) - cosh (4*K) * sinh (2*K) = sinh (2*K) := by
    rw [←Real.sinh_sub,show 4*K-2*K=2*K by ring]
  have r : a*(sinh (2*K)*sinh (2*K)*sinh (2*K)) = 0 := by
    calc
      _ = a*(sinh (2*K)*sinh (2*K))*(sinh (4*K)*cosh (2*K)-cosh (4*K)*sinh (2*K)) := by rw [c]; ring
      _ = 0 := by
        have s := congrArg₂ (fun x y => sinh (4*K)*x-cosh (4*K)*y) h₂ h₅
        dsimp only at s
        simp only [mul_zero,sub_zero] at s
        convert s using 1
        ring
  rw [r,zero_add] at h₅
  exact ⟨(mul_eq_zero.mp r).resolve_right (mul_ne_zero (mul_ne_zero z z) z),
    (mul_eq_zero.mp h₅).resolve_right (mul_ne_zero (mul_ne_zero w w) w)⟩

set_option maxHeartbeats 500000 in
theorem independent {K : ℝ} (k : K ≠ 0) (a b u v w t : ℝ)
    (q : ∀ d : Port,a * column K true 0 d + b * column K false 0 d +
      u * column K false 1 d + v * column K false 3 d +
      w * column K false 7 d + t * column K false 2 d = 0) :
    a=0 ∧ b=0 ∧ u=0 ∧ v=0 ∧ w=0 ∧ t=0 := by
  have q₂ := q 2
  have q₅ := q 5
  simp (config := {decide := true}) [column,weight,h,C,fx,fy,fz] at q₂ q₅
  obtain ⟨e,f⟩ := minor k a b q₂ q₅
  subst a b
  have z := sinh_nonzero (show 4*K ≠ 0 from mul_ne_zero (by norm_num) k)
  have q₁ := q 1
  have q₃ := q 3
  have q₇ := q 7
  simp (config := {decide := true}) [column,weight,h,C,fx,fy,fz,z] at q₁ q₃ q₇
  subst u v w
  have q₀ := q 0
  simp (config := {decide := true}) [column,weight,h,C,fx,fy,fz] at q₀
  exact ⟨rfl,rfl,rfl,rfl,rfl,q₀⟩

#print axioms six
#print axioms minor
#print axioms independent
end Hyper167
