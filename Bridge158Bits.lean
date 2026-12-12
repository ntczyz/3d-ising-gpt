import Bridge158
import Mathlib.Data.Finset.Powerset
open Finset Flip158 Tile148
open scoped BigOperators Matrix
noncomputable section
namespace Bridge158
variable {n : ℕ}

abbrev Pos (n : ℕ) := Option (Fin n × Bool)

def bits (b : ℝ) (w : L n) : Pos n → Bool
  | none => decide (b * parity w = -1)
  | some (i,s) => w i s

theorem root_sign {b : ℝ} (hb : b^2=1) (w : L n) :
    spin (bits b w none) = b * parity w := by
  have e : (b * parity w - 1) * (b * parity w + 1)=0 := by
    have p : (b * parity w)^2=1 := by rw [mul_pow,hb,Bridge158.parity_sq,one_mul]
    linarith
  rcases mul_eq_zero.mp e with h|h
  · have k : b*parity w=1 := sub_eq_zero.mp h
    norm_num [spin,bits,k]
  · have k : b*parity w= -1 := by linarith
    norm_num [spin,bits,k]

theorem axis_sum (w : L n) :
    ∑ p : Fin n × Bool,spin (w p.1 p.2) = amount w := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool,amount,add_comm]

theorem axis_prod (w : L n) :
    (∏ p : Fin n × Bool,spin (w p.1 p.2)) = (-1:ℝ)^n * parity w := by
  rw [Fintype.prod_prod_type,parity]
  have e : (-1:ℝ)^n = ∏ _i : Fin n,(-1:ℝ) := by simp
  rw [e,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp [Fintype.prod_bool,phase,A,mul_comm]

theorem sign_prod {b : ℝ} (hb : b^2=1) (w : L n) :
    ∏ p,spin (bits b w p) = b * (-1:ℝ)^n := by
  rw [Fintype.prod_option,root_sign hb]
  change b*parity w * (∏ p : Fin n × Bool,spin (w p.1 p.2))=_
  rw [axis_prod]
  calc
    _ = b * (-1:ℝ)^n * (parity w)^2 := by ring
    _ = _ := by rw [Bridge158.parity_sq,mul_one]

theorem sign_sum {b : ℝ} (hb : b^2=1) (w : L n) :
    ∑ p,spin (bits b w p) = eigen b w := by
  rw [Fintype.sum_option,root_sign hb,eigen,←axis_sum]
  rfl

theorem pos_card (n : ℕ) : Fintype.card (Pos n)=2*n+1 := by
  simp [Pos,mul_comm]

def negatives (b : ℝ) (w : L n) := univ.filter (fun p => bits b w p = true)

theorem product_weight {b : ℝ} (hb : b^2=1) (w : L n) :
    (-1:ℝ)^(negatives b w).card = b * (-1:ℝ)^n := by
  rw [←sign_prod hb w,←prod_const,negatives,prod_filter]
  simp [spin]

theorem sum_weight {b : ℝ} (hb : b^2=1) (w : L n) :
    eigen b w = (2*n+1 : ℝ) - 2*(negatives b w).card := by
  have e (s : Bool) : spin s = (1:ℝ) - (if s then 2 else 0) := by cases s <;> norm_num [spin]
  rw [←sign_sum hb]
  simp only [e,sum_sub_distrib,←sum_filter,sum_const,card_univ,pos_card,nsmul_eq_mul,negatives]
  push_cast
  ring

#print axioms sum_weight
#print axioms product_weight
end Bridge158
