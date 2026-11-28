import Mathlib.Algebra.Polynomial.Derivative
import Bands34
namespace Newton37
open Polynomial
variable {R : Type*} [CommRing R]
noncomputable def ker (l : List R) : Polynomial R := (l.map (fun e => 1+C e*X)).prod
theorem differential (l : List R) (he : ∀ e∈l,e^2=1) :
  (1-X^2)*derivative (ker l)=(C l.sum-C (l.length:R)*X)*ker l := by
  induction l with
  | nil => simp [ker]
  | cons e es ih =>
    have ee : (C e : Polynomial R)^2=1 := by rw [←map_pow,he e (List.mem_cons_self ..),map_one]
    have hyp:=ih (fun y hy => he y (List.mem_cons_of_mem _ hy))
    have e1 : (1-X^2)*C e=(C e-X)*(1+C e*X) := by
      linear_combination (norm := ring) -(X : Polynomial R)*ee
    simp only [ker,List.map_cons,List.prod_cons,List.sum_cons,map_add,
      List.length_cons,Nat.cast_succ,map_one] at *
    rw [derivative_mul]
    simp only [map_add,derivative_one,derivative_mul,derivative_C,derivative_X,
      zero_mul,mul_one,zero_add]
    linear_combination (norm := ring) (es.map (fun e => 1+C e*X)).prod*e1+
      (1+C e*(X : Polynomial R))*hyp
-- h=k+3. The two initial values K0=1 and K1 below complete the recursion.
theorem coefficient (l : List R) (he : ∀ e∈l,e^2=1) (k : Nat) :
    ((k:R)+3)*(ker l).coeff (k+3)=
      l.sum*(ker l).coeff (k+2)-((l.length:R)-k-1)*(ker l).coeff (k+1) := by
  have hp:=congrArg (fun p : Polynomial R => p.coeff (k+2)) (differential l he)
  simp only [sub_mul,one_mul,mul_assoc,coeff_sub,coeff_X_pow_mul,coeff_C_mul,coeff_X_mul,coeff_derivative] at hp
  push_cast at hp
  linear_combination (norm := ring) hp
theorem degree_two (l : List R) (he : ∀ e∈l,e^2=1) :
    (2:R)*(ker l).coeff 2=l.sum*(ker l).coeff 1-(l.length:R)*(ker l).coeff 0 := by
  have hp:=congrArg (fun p : Polynomial R => p.coeff 1) (differential l he)
  simp [sub_mul,mul_assoc,coeff_X_pow_mul',coeff_C_mul,coeff_X_mul,coeff_derivative] at hp
  linear_combination (norm := ring) hp
theorem bond_twice (s e : Nat) : (s ^^^ e) ^^^ e=s := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

end Newton37



