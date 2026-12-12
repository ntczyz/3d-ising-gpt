import Path172
import Perron172Project
open Gate165 Finset Classical Modes171
open scoped BigOperators
noncomputable section
namespace Perron172
variable {I E : Type} [Fintype I] [LinearOrder I] [Fintype E] [DecidableEq E]
variable (l r : E → I)

def horizontal (t : ℝ) (x : State I) :=
  ∏ e,(1+t*(spin (x (l e))*spin (x (r e))))
def expansion (q : State E) (x : State I) :=
  ∏ e,if q e then spin (x (l e))*spin (x (r e)) else 1
def coeff (t : ℝ) (q : State E) := ∏ e,if q e then t else 1

theorem split (t : ℝ) (x : State I) :
    horizontal l r t x=∑ q : State E,coeff t q*expansion l r q x := by
  let f (e : E) (b : Bool) := (if b then t else 1) *
    (if b then spin (x (l e))*spin (x (r e)) else 1)
  have w (e : E) : 1+t*(spin (x (l e))*spin (x (r e)))=∑ b,f e b := by
    simp [Fintype.sum_bool,f,add_comm]
  simp only [horizontal,w]
  rw [prod_univ_sum]
  refine sum_congr ?_ (fun q _ => ?_)
  · ext; simp
  · simp only [f,prod_mul_distrib,coeff,expansion]

theorem exp_mul (q : State E) (x y : State I) :
    expansion l r q (xorState x y) = expansion l r q x * expansion l r q y := by
  rw [expansion,expansion,expansion,←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  split
  · simp only [xorState,spin_xor];ring
  · simp

theorem nonnegative_char (f : State I → ℝ)
    (m : ∀ x y,f (xorState x y)=f x*f y) : 0 ≤ ∑ x,f x := by
  by_cases h : ∀ x,f x=1
  · simp [h]
  · push_neg at h
    obtain ⟨x,e⟩ := h
    have w := Equiv.sum_comp (Equiv.ofBijective _ (shift x).bijective) f
    change (∑ y,f (xorState x y))=∑ y,f y at w
    simp only [m,←mul_sum] at w
    have d : (f x-1)*∑ y,f y=0 := by rw [sub_mul,w,one_mul,sub_self]
    exact le_of_eq ((mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr e)).symm

theorem characters (t : ℝ) (k : State I) :
    walsh (horizontal l r t) k =
      ∑ q : State E,coeff t q*∑ x,chi x k*expansion l r q x := by
  simp only [walsh,split,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem signs (t : ℝ) (p : 0<t) (k : State I) (q : State E) :
    0<coeff t q ∧ 0 ≤ ∑ x,chi x k*expansion l r q x := by
  constructor
  · apply prod_pos
    intro e _
    split <;> positivity
  · apply nonnegative_char
    intro x y
    rw [mul_chi,exp_mul];ring

theorem all_nn (t : ℝ) (p : 0<t) (k : State I) : 0 ≤ walsh (horizontal l r t) k := by
  rw [characters]
  exact sum_nonneg (fun q _ => mul_nonneg (signs l r t p k q).1.le (signs l r t p k q).2)

theorem strict_even (t : ℝ) (p : 0<t) (a : I) (h : ∀ v,Path172.Reach l r a v)
    (k : State I) (hk : Even (occupied k).card) : 0 < walsh (horizontal l r t) k := by
  obtain ⟨s,w⟩ := Path172.even_boundary l r a h k hk
  let q : State E := fun e => decide (e∈s)
  have u (x : State I) : expansion l r q x=chi x k := by
    simp only [expansion,q,decide_eq_true_eq,←prod_filter,filter_mem_eq_inter,univ_inter,w]
  rw [characters]
  refine sum_pos' (fun j _ => mul_nonneg (signs l r t p k j).1.le (signs l r t p k j).2)
    ⟨q,mem_univ _,mul_pos (signs l r t p k q).1 ?_⟩
  simp only [u,chi,sign_sq,sum_const,card_univ,nsmul_eq_mul,mul_one]
  simp [State,Fintype.card_fun]

#print axioms characters
#print axioms all_nn
#print axioms strict_even
end Perron172
