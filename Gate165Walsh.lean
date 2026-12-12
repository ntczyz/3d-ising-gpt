import Gate165Cube
import Mathlib.Data.Fintype.BigOperators
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Gate165
variable {I : Type} [Fintype I] [LinearOrder I]

def chi (x y : State I) := sign (occupied y) x
def walsh (f : Tensor I) (y : State I) := ∑ x,chi x y*f x

theorem chi_sym (x y : State I) : chi x y=chi y x := by
  rw [chi,chi,sign,sign,occupied,occupied,prod_filter,prod_filter]
  apply prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp [spin]

theorem chi_turn (x y : State I) (i : I) :
    chi (turn i x) y=spin (y i)*chi x y := by
  rw [chi,sign_turn,chi]
  by_cases h : y i=true <;> simp [occupied,spin,h]

theorem chi_jump (x y : State I) (a b : I) :
    chi (jump a b x) y=spin (y a)*spin (y b)*chi x y := by
  rw [jump,chi_turn,chi_turn,mul_assoc]

theorem walsh_vac (y : State I) : walsh (vacuum I) y=1 := by
  rw [walsh,sum_eq_single (nilState I)]
  · simp [chi,vacuum,sign_nil,nilState,sign,spin]
  · intro x _ h
    have g : ¬∀ j,x j=false := fun r => h (funext r)
    rw [vacuum,if_neg g,mul_zero]
  · simp

theorem walsh_bond (a b : I) (t : ℝ) (f : Tensor I) (y : State I) :
    walsh (bond a b t f) y=(1+t*(spin (y a)*spin (y b)))*walsh f y := by
  have h : Function.Involutive (jump a b) := by
    intro x
    rw [jump,jump,commute b a,undo,undo]
  have d := Equiv.sum_comp (Equiv.ofBijective _ h.bijective)
    (fun x => chi x y * f (jump a b x))
  change (∑ x,chi (jump a b x) y*f (jump a b (jump a b x)))=_ at d
  simp only [chi_jump,h _,mul_assoc,←mul_sum] at d
  rw [walsh,walsh]
  simp only [bond,mul_add,sum_add_distrib]
  have m : (∑ x,chi x y*(t*f (jump a b x)))=t*∑ x,chi x y*f (jump a b x) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [m,←d]
  ring

theorem orthogonal (x y : State I) :
    ∑ z,chi x z * chi y z = if x=y then (2:ℝ)^Fintype.card I else 0 := by
  split
  · rename_i h
    subst y
    simp only [chi,sign_sq,sum_const,card_univ,nsmul_eq_mul,mul_one,State,Fintype.card_fun,
      Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  · rename_i g
    obtain ⟨j,h⟩ := Function.ne_iff.mp g
    have k : spin (x j)*spin (y j) = -1 := by rw [rel_eq,rel,if_neg h]
    have q := Equiv.sum_comp (Equiv.ofBijective _ (show Function.Involutive (turn j) from
      undo j).bijective) (fun z => chi x z*chi y z)
    change (∑ z,chi x (turn j z)*chi y (turn j z))=_ at q
    have u (z : State I) : chi x (turn j z)*chi y (turn j z)= -(chi x z*chi y z) := by
      rw [chi_sym x,chi_sym y,chi_turn,chi_turn,mul_mul_mul_comm,k,neg_one_mul,chi_sym z x,chi_sym z y]
    simp only [u,sum_neg_distrib] at q
    apply (mul_eq_zero.mp _).resolve_left (show (2:ℝ)≠0 by norm_num)
    rw [two_mul,←neg_eq_iff_add_eq_zero]
    exact q

theorem inverse (f : Tensor I) (x : State I) :
    ∑ z,chi x z*walsh f z=(2:ℝ)^Fintype.card I*f x := by
  simp only [walsh,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,orthogonal,ite_mul,zero_mul]
  simp

#print axioms walsh_bond
#print axioms inverse
end Gate165
