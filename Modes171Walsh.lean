import Gate165Network
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Modes171
variable {I : Type} [Fintype I] [LinearOrder I]

theorem mul_chi (x y z : State I) :
    chi (xorState x y) z=chi x z * chi y z := by
  simp only [chi,sign,xorState,spin_xor,prod_mul_distrib]

theorem shift (x : State I) : Function.Involutive (xorState x) := by
  intro y
  funext i
  simp only [xorState]
  cases x i <;> cases y i <;> rfl

def conv (v f : Tensor I) (x : State I) := ∑ y,v (xorState x y)*f y

theorem eigen (v : Tensor I) (k x : State I) :
    conv v (chi k) x = chi k x * walsh v k := by
  rw [conv,←Equiv.sum_comp (Equiv.ofBijective _ (shift x).bijective)]
  change (∑ y,v (xorState x (xorState x y))*chi k (xorState x y))=_
  simp only [(shift x) _,walsh,mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [chi_sym k,mul_chi,chi_sym x k]
  ring

theorem transformed (v f : Tensor I) (k : State I) :
    walsh (conv v f) k = walsh v k * walsh f k := by
  simp only [walsh,conv,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [←walsh]
  refine sum_congr rfl (fun y _ => ?_)
  have q := congrArg (fun z => z*f y) (eigen v k y)
  simp only [conv,sum_mul] at q
  calc
    _ = ∑ x,v (xorState y x) * chi k x * f y := by
      apply sum_congr rfl
      intro x _
      have e : xorState x y=xorState y x := funext (fun _ => Bool.xor_comm _ _)
      rw [chi_sym x k,e];ring
    _ = _ := by rw [q,chi_sym k y]; ring

theorem mix (d g : Tensor I) (k : State I) :
    (2:ℝ)^Fintype.card I * walsh (fun x => d x*g x) k =
      ∑ l,walsh d (xorState k l)*walsh g l := by
  rw [walsh,mul_sum]
  have h (x : State I) :
      (2:ℝ)^Fintype.card I * (chi x k*(d x*g x)) =
      ∑ l,chi x (xorState k l)*d x * walsh g l := by
    have u := Gate165.inverse g x
    calc
      _ = chi x k*d x*(∑ l,chi x l*walsh g l) := by rw [u];ring
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl (fun l _ => ?_)
        rw [chi_sym x (xorState k l),mul_chi,chi_sym k x,chi_sym l x]
        ring
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl (fun l _ => by rw [←sum_mul]; rfl)

#print axioms eigen
#print axioms transformed
#print axioms mix
end Modes171
