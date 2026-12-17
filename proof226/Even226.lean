import Uniform226
import Pin220
set_option autoImplicit false
namespace Infra226
open Field223 Real Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def invertSpin : (V→Bool) ≃ (V→Bool) where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem zeroMag (S : Finset V) (J : V→V→ℝ) (c : V→ℝ) :
    mean S J (ray 0 c) c=0 := by
  have y (s : V→Bool) (i : V) : spin (invertSpin s) i= -spin s i := by
    change spin (fun j=>!(s j)) i= _
    unfold spin
    cases h : s i <;> norm_num [h]
  have k (s : V→Bool) : weight S J (ray 0 c) (invertSpin s)=weight S J (ray 0 c) s := by
    simp only [weight,energy,ray,y,zero_mul,zero_add,mul_neg,sum_neg_distrib,neg_mul,neg_neg]
  have u (s : V→Bool) : linear S c (invertSpin s)= -linear S c s := by
    simp only [linear,y,mul_neg,sum_neg_distrib]
  have g := Lattice220.oddCancel invertSpin _ _ k u
  unfold mean raw
  exact (div_eq_zero_iff.mpr (Or.inl g))

theorem tiltField (S : Finset V) (J : V→V→ℝ) (x h : ℝ) (p : 0<h)
    (c : V→ℝ) (g : ∀i,0≤c i) (f : ∀i j,0≤J i j) :
    log (partition S J (ray x c))-log (partition S J (ray h c))≤
      mean S J (ray h c) c/(2*h)*(x^2-h^2) := by
  have b : partition S J (ray x c) ≤ partition S J (ray |x| c) := by
    apply (signedField S J _ _ f ?_).1
    intro i _
    simp only [ray,abs_mul,abs_of_nonneg (g i),le_refl]
  have t : ∀a b : ℝ, 0≤a → a≤b →
      variance S J (ray b c) c≤variance S J (ray a c) c := by
    intro a d v l
    apply (signedField S J _ _ f ?_).2 c
    intro i _
    rw [ray,ray,abs_of_nonneg (mul_nonneg v (g i))]
    exact mul_le_mul_of_nonneg_right l (g i)
  have r := modTilt _ _ _ |x| h p (rayPressure S J c) (meanDerivative S J c) (zeroMag S J c) t
    (abs_nonneg x)
  rw [sq_abs] at r
  exact (sub_le_sub_right (log_le_log (partitionPos S J _) b) _).trans r

#print axioms zeroMag
#print axioms tiltField
end
end Infra226
