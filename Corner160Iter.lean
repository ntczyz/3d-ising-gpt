import Corner160Step
open Finset Tile148 Classical
open scoped BigOperators
noncomputable section
namespace Fold160
variable {n : ℕ}

def Z (p : ArrayC n) := ∑ x,factor read p x

theorem one (p : ArrayC (n+1)) :
    Z p = ∑ S : Finset (Key n), if even read S then
      (2:ℝ)^Fintype.card (Node n) * Z (adjust p S) else 0 := by
  have fixed (x : Config (Node n)) :
      (∑ y,factor read p ((rows n).symm (x,y))) =
        ∑ S : Finset (Key n),mono read S x * Z (adjust p S) := by
    let e := Equiv.ofBijective _ (show Function.Involutive (Tile148.flip x) from
      flip_twice x).bijective
    rw [←Equiv.sum_comp e]
    change (∑ a,factor read p ((rows n).symm (x,Tile148.flip x a)))=_
    simp only [together]
    rw [sum_comm]
    simp only [←mul_sum,Z]
  rw [Z,←Equiv.sum_comp (rows n).symm,Fintype.sum_prod_type]
  simp only [fixed]
  rw [sum_comm]
  refine sum_congr rfl (fun S _ => ?_)
  rw [←sum_mul,orthogonal read read_lin]
  split <;> simp

def solve : (m : ℕ) → ArrayC m → ℝ
  | 0,p => Z p
  | m+1,p => ∑ S : Finset (Key m), if even read S then
    (2:ℝ)^Fintype.card (Node m) * solve m (adjust p S) else 0

theorem exact_all (n : ℕ) (p : ArrayC n) : solve n p=Z p := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [solve,one]
    simp only [ih]

#print axioms one
#print axioms exact_all
end Fold160
