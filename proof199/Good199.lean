import Series199
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Series199
open PowerSeries
noncomputable section

def Good (g : S) := NN g ∧ constantCoeff ℝ g=0

theorem mulX {g : S} (h : NN g) : Good (X*g) := ⟨mul x h,by simp⟩
theorem goodX : Good X := ⟨x,by simp⟩

theorem divideGood {u v g : S} {t : ℝ} (ht : 0≤t) (d : Good (1-v))
    (h : (1+C ℝ t*v)*u=g) (hg : Good g) : Good u := by
  have p : 0<1+t := by positivity
  let a := C ℝ ((1+t)⁻¹)
  have ap : NN a := con (by positivity)
  have eq : a*(1+C ℝ t)=1 := by
    dsimp only [a]
    rw [←map_one (C ℝ),←map_add,←map_mul,inv_mul_cancel p.ne',map_one]
  have eq2 : (1-a*C ℝ t*(1-v))*u=a*g := by
    rw [←h]
    linear_combination -u*eq
  have z : constantCoeff ℝ (a*C ℝ t*(1-v))=0 := by rw [map_mul,d.2,mul_zero]
  refine ⟨divide eq2 (mul (mul ap (con ht)) d.1) z (mul ap hg.1),?_⟩
  have b := congrArg (constantCoeff ℝ) eq2
  rw [map_mul,map_sub,z,map_one,map_mul,hg.2] at b
  simpa using b

theorem scaled {m : S} {t : ℝ} (ht : 0≤t) (lt : t≤1) (h : Good (1-m)) :
    NN (1-C ℝ t*m) := by
  rw [show 1-C ℝ t*m=C ℝ (1-t)+C ℝ t*(1-m) by rw [map_sub,map_one];ring]
  exact add (con (sub_nonneg.mpr lt)) (mul (con ht) h.1)

theorem glue {m n F : S} {t : ℝ} (ht : 0≤t) (lt : t≤1) (h : Good (1-m*n))
    (eq : (1+C ℝ t*(m*n))*F=(1-C ℝ t)*(1-m*n)) : Good F := by
  apply divideGood ht h eq
  have a : NN (1-C ℝ t) := by simpa using con (sub_nonneg.mpr lt)
  exact ⟨mul a h.1,by rw [map_mul,h.2,mul_zero]⟩

#print axioms divideGood
#print axioms scaled
#print axioms glue
end
end Series199
