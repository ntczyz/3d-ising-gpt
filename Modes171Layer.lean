import Modes171Walsh
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Modes171
variable {I : Type} [Fintype I] [LinearOrder I]
variable {R : Type} [Fintype R]

def layer (d : R → Tensor I) (v : R → R → Tensor I) (f : R → Tensor I)
    (r : R) (x : State I) := d r x * ∑ s,conv (v r s) (f s) x

theorem full (d : R → Tensor I) (v : R → R → Tensor I) (f : R → Tensor I)
    (r : R) (k : State I) :
    2^Fintype.card I * walsh (layer d v f r) k =
      ∑ l,walsh (d r) (xorState k l) * ∑ s,walsh (v r s) l * walsh (f s) l := by
  unfold layer
  rw [mix]
  refine sum_congr rfl (fun l _ => congrArg (fun z => walsh (d r) (xorState k l)*z) ?_)
  rw [walsh]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun s _ => transformed _ _ _)

def walk (v : Tensor I) : ℕ → State I → State I → ℝ
  | 0 => fun x y => if x=y then 1 else 0
  | n+1 => fun x y => ∑ z,v (xorState x z) * walk v n z y

theorem propagation (v : Tensor I) (n : ℕ) (k x : State I) :
    (∑ y,walk v n x y * chi k y)=(walsh v k)^n * chi k x := by
  induction n generalizing x with
  | zero => simp [walk,ite_mul]
  | succ n ih =>
    simp only [walk,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [←mul_sum,ih]
    calc
      _ = (walsh v k)^n * conv v (chi k) x := by
        rw [conv,mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [eigen,pow_succ];ring

theorem restricted (v : Tensor I) (n : ℕ) :
    (∑ x,walk v n x x)=∑ k,(walsh v k)^n := by
  have h (x : State I) :
      (2:ℝ)^Fintype.card I * walk v n x x=∑ k,(walsh v k)^n := by
    rw [←Gate165.inverse (walk v n x) x]
    apply sum_congr rfl
    intro k _
    have w : walsh (walk v n x) k = (walsh v k)^n * chi k x := by
      rw [←propagation,walsh]
      exact sum_congr rfl (fun y _ => by rw [chi_sym y k,mul_comm])
    rw [w,chi_sym x k,mul_left_comm,chi,sign_sq,mul_one]
  apply mul_left_cancel₀ (show (2:ℝ)^Fintype.card I≠0 by positivity)
  rw [mul_sum]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,State,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat]

#print axioms full
#print axioms propagation
#print axioms restricted
end Modes171
