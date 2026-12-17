import Gibbs223
set_option autoImplicit false
namespace Field223
open Finset Real
variable {V : Type} [DecidableEq V] {S : Finset V} {i : V}

def swap (i : V) (s : V→Bool) : V→Bool := fun k=>if k=i then !(s k) else s k

def reverseAt (i : V) : (V→Bool) ≃ (V→Bool) where
  toFun := swap i
  invFun := swap i
  left_inv := by intro s;funext k;by_cases u : k=i <;> simp [swap,u]
  right_inv := by intro s;funext k;by_cases u : k=i <;> simp [swap,u]

theorem spinSwap (s : V→Bool) (i : V) : spin (swap i s) i= -spin s i := by
  simp only [spin,swap,if_true]
  cases s i <;> norm_num

theorem vanishSwap (J : V→V→ℝ) (h c : V→ℝ) (r : i∉S) (s : V→Bool) :
    weight S J h (swap i s) = weight S J h s ∧ linear S c (swap i s)=linear S c s := by
  have k : ∀j∈S,spin (swap i s) j=spin s j := by
    intro j w
    have q : j≠i := by rintro rfl;contradiction
    simp [spin,swap,q]
  constructor
  · unfold weight energy
    apply congrArg exp
    refine sum_congr rfl ?_
    intro j w
    rw [k j w]
    have g : (∑b∈S,J j b*spin (swap i s) b)=∑b∈S,J j b*spin s b :=
      sum_congr rfl fun b v=>by rw [k b v]
    rw [g]
  · exact sum_congr rfl fun j w=>by rw [k j w]

theorem fixedEnergy (J : V→V→ℝ) (h : V→ℝ) (s : V→Bool) (r : i∉S) :
    energy (insert i S) J h s = energy S J (pin J h i (spin s i)) s + h i*spin s i + J i i := by
  have e : energy S J (pin J h i (spin s i)) s =
      spin s i*(∑b∈S,J i b*spin s b)+
      ∑b∈S,spin s b*(h b+(J b i*spin s i+∑k∈S,J b k*spin s k)) := by
    rw [energy,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun b _=>by unfold pin;ring
  rw [e]
  simp only [energy,sum_insert r]
  linear_combination J i i * spinSq s i

theorem fixedTerm (J : V→V→ℝ) (h c : V→ℝ) (r : i∉S) (s : V→Bool)
    (t : ℝ) (m : spin s i=t) (F : ℝ→ℝ) :
    weight (insert i S) J h s*F (linear (insert i S) c s)=
    exp (J i i)*exp (h i*t)*(weight S J (pin J h i t) s*F (linear S c s + t*c i)) := by
  have e : linear (insert i S) c s=linear S c s + t*c i := by
    rw [linear,sum_insert r,linear,m,add_comm,mul_comm (c i) t]
  rw [e,weight,fixedEnergy J h s r,m,exp_add,exp_add,weight]
  ring

#print axioms spinSwap
#print axioms vanishSwap
#print axioms fixedEnergy
#print axioms fixedTerm
end Field223
