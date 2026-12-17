import Euler226
set_option autoImplicit false
namespace Infra226
open Finset Filter Real
noncomputable section
variable {I : Type*} [Fintype I]
def pair (W : I→I→ℝ) (x y : I→ℝ) : ℝ := ∑i,∑j,x i*y j*W i j
def Pos (F : I→I→ℝ) : Prop := ∀f : I→ℝ, 0≤pair F f f

theorem positiveOne : Pos (fun _ _ : I=>(1:ℝ)) := by
  intro f
  have v := mul_self_nonneg (∑i,f i)
  rw [sum_mul_sum] at v
  simpa only [pair,mul_one] using v

theorem diagonal (W : I→I→ℝ) (h : Pos W) (x : I→ℝ) :
    Pos (fun i j=>W i j*x i*x j) := by
  intro f
  apply le_trans (h (fun i=>f i*x i))
  apply le_of_eq
  unfold pair
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem multiplyLinear (F : I→I→ℝ) (x : I→ℝ) (a : ℝ) (v : 0≤a) (h : Pos F) :
    Pos (fun i j=>F i j*(1+a*x i*x j)) := by
  intro f
  apply le_trans (add_nonneg (h f) (mul_nonneg v (diagonal F h x f)))
  apply le_of_eq
  unfold pair
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem multiplyPower (F : I→I→ℝ) (x : I→ℝ) (a : ℝ) (v : 0≤a) (h : Pos F) (n : ℕ) :
    Pos (fun i j=>F i j*(1+a*x i*x j)^n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_one] using h
  | succ n ih => simpa only [pow_succ,mul_assoc] using multiplyLinear _ x a v ih

theorem expKernel (F : I→I→ℝ) (x : I→ℝ) (a : ℝ) (v : 0≤a) (h : Pos F) :
    Pos (fun i j=>F i j*exp (a*x i*x j)) := by
  intro f
  let A := fun n : ℕ=>fun i j=>F i j*(1+a*x i*x j/n)^n
  have t : Tendsto (fun n=>pair (A n) f f) atTop
      (nhds (pair (fun i j=>F i j*exp (a*x i*x j)) f f)) := by
    unfold pair
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (euler _))
  apply ge_of_tendsto t
  filter_upwards [] with n
  have y : A n = fun i j=>F i j*(1+(a/n)*x i*x j)^n := by
    funext i j
    dsimp only [A]
    congr 3
    ring
  rw [y]
  exact multiplyPower _ _ _ (div_nonneg v (Nat.cast_nonneg _)) h n f

theorem oneGaussian (F : I→I→ℝ) (x : I→ℝ) (a : ℝ) (v : 0≤a) (h : Pos F) :
    Pos (fun i j=>F i j*exp (-a/2*(x i-x j)^2)) := by
  have e := diagonal _ (expKernel F x a v h) (fun i=>exp (-a/2*(x i)^2))
  have W : (fun i j=>F i j*exp (a*x i*x j)*exp (-a/2*(x i)^2)*exp (-a/2*(x j)^2)) =
      (fun i j=>F i j*exp (-a/2*(x i-x j)^2)) := by
    funext i j
    rw [mul_assoc,←exp_add,mul_assoc,←exp_add]
    congr 2
    ring
  rw [←W]
  exact e

theorem portGaussian {V : Type*} (S : Finset V) (x : V→I→ℝ) (a : V→ℝ)
    (v : ∀s,0≤a s) :
    Pos (fun i j=>exp (∑s∈S,-a s/2*(x s i-x s j)^2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty,exp_zero] using (positiveOne (I:=I))
  | @insert b S hb ih =>
    simp only [sum_insert hb,add_comm (-a b/2*_),exp_add]
    exact oneGaussian _ (x b) _ (v b) ih

#print axioms positiveOne
#print axioms expKernel
#print axioms oneGaussian
#print axioms portGaussian
end
end Infra226
