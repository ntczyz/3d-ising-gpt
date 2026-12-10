import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FullTrainValue144
open scoped BigOperators
noncomputable section

def orbit {R : Type*} (f g h : R) : Bool → Bool → R
  | false,false => f
  | true,true => h
  | _,_ => g

/-- Two actual leaf flips, with four original choices, compressed by the
number of occupied leaves. The middle row has a distinct binomial weight. -/
theorem lump {R : Type*} [CommRing R] (p q f g h : R) (i j : Bool) :
    q^2*orbit f g h i j+p*q*(orbit f g h (!i) j+orbit f g h i (!j))+
      p^2*orbit f g h (!i) (!j)=
    orbit (q^2*f+2*p*q*g+p^2*h) (p*q*f+(q^2+p^2)*g+p*q*h)
      (p^2*f+2*p*q*g+q^2*h) i j := by
  cases i <;> cases j <;> simp only [orbit,Bool.not_true,Bool.not_false] <;> ring

theorem mobius {R : Type*} [CommRing R] (f g h : R) :
    orbit f g h false false - orbit f g h true false -
     orbit f g h false true + orbit f g h true true=f-2*g+h := by
  simp only [orbit]
  ring

/-- Collatz interval, with the left Perron relation applied to the positive trial
vector (z). It only requires the stated row checks and positivity. -/
theorem collatz {V : Type*} [Fintype V] [Nonempty V]
    (z image left : V → ℝ) (a b lam : ℝ) (zl : ∀ i, 0<z i) (ll : ∀ i, 0<left i)
    (low : ∀ i, a*z i≤image i) (high : ∀ i, image i≤b*z i)
    (eig : (∑ i,left i*image i)=lam*(∑ i,left i*z i)) : a≤lam ∧ lam≤b := by
  have pos : 0 < ∑ i,left i*z i :=
    Finset.sum_pos (fun i _ => mul_pos (ll i) (zl i)) Finset.univ_nonempty
  have comp (c : ℝ) : c*(∑ i,left i*z i)=∑ i,left i*(c*z i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · apply (mul_le_mul_right pos).mp
    rw [comp,←eig]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (low i) (ll i).le
  · apply (mul_le_mul_right pos).mp
    rw [comp b,←eig]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (high i) (ll i).le

#print axioms lump
#print axioms collatz
end
end FullTrainValue144
