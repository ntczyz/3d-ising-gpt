import Tangent224
import Pin220
set_option autoImplicit false
namespace Release224
open Finset Real
variable {I : Type}

theorem normalized (E : Finset I) (a J : I→ℝ) (h : E.Nonempty) (x y N : ℝ)
    (u : 0<N) : 3*(y-x)*(av E (fun i=>a i+x*J i) J/(3*N)) ≤
    log (total E (fun i=>a i+y*J i))/N-log (total E (fun i=>a i+x*J i))/N := by
  have w := tilt E a J h x y
  rw [←sub_div,←mul_div_assoc,div_le_div_iff (by positivity) u]
  linarith only [mul_le_mul_of_nonneg_right w u.le]

variable [Fintype I] [Nonempty I]
theorem band (a b : I→ℝ) (f : I≃I) (k : ∀i,a (f i)=a i) (l : ∀i,b (f i)= -b i)
    (N h : ℝ) (u : 0<N) (m : ∀i,b i≤N*h) :
    0≤log (total univ (fun i=>a i+b i))/N-log (total univ a)/N ∧
    log (total univ (fun i=>a i+b i))/N-log (total univ a)/N≤h := by
  have e : av univ a b=0 :=
    Lattice220.oddCancel f (fun i=>exp (a i)/total univ a) b (fun i=>by dsimp only;rw [k]) l
  have d := tangent univ a (fun i=>a i+b i) univ_nonempty
  simp only [add_sub_cancel_left,e] at d
  rw [←sub_div]
  refine ⟨div_nonneg d u.le,(div_le_iff u).mpr ?_⟩
  rw [mul_comm h]
  exact boundPressure _ _ _ univ_nonempty (N*h) (fun i _=>add_le_add_left (m i) _)

#print axioms normalized
#print axioms band
end Release224
