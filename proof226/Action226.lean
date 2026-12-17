import Spectrum226
set_option autoImplicit false
namespace Infra226
open Finset Real Field223
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def action (J : V→V→ℝ) (z : V→ℝ) := ∑i,∑j,J i j*(1-(z i-z j)^2/2)
def lap (J : V→V→ℝ) (z : V→ℝ) (i : V) := ∑j,(J i j+J j i)*(z i-z j)

theorem lapTest (J : V→V→ℝ) (z w : V→ℝ) :
    ∑i,w i*lap J z i=∑i,∑j,J i j*(w i-w j)*(z i-z j) := by
  have u : (∑i,∑j, w i*J j i*(z i-z j))=∑i,∑j,w j*J i j*(z j-z i) := sum_comm
  calc
    _ = (∑i,∑j,w i*J i j*(z i-z j))+(∑i,∑j, w i*J j i*(z i-z j)) := by
      simp only [lap,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [u]
      simp only [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

theorem trueAction (J : V→V→ℝ) : Quadratic (action J) J (lap J) := by
  intro z s
  have r : energy univ J (lap J z) s=(∑i,spin s i*lap J z i)+
      ∑i,∑j,spin s i*(J i j*spin s j) := by
    simp only [energy,mul_add,mul_sum,sum_add_distrib]
  rw [r,lapTest,lapTest]
  simp only [action,Finset.sum_div,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have t := gradientSquare (spin s i) (spin s j) (z i) (z j)
    (by rw [pow_two,spinSq]) (by rw [pow_two,spinSq])
  linarith only [congrArg (fun a=>J i j*a) t]

theorem lapNull (J : V→V→ℝ) (x : ℝ) (i : V) : lap J (fun _=>x) i=0 := by
  simp only [lap,sub_self,mul_zero,sum_const_zero]

#print axioms lapTest
#print axioms trueAction
#print axioms lapNull
end
end Infra226
