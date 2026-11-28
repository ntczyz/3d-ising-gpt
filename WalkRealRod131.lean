import RodTransfer131
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace WalkConvergence131
open Sparse57 (Point)
open RodTransfer131 (rod p)
open CubicSupport131 (per)
open scoped BigOperators
noncomputable section

-- Real-temperature partition sum with the actual boundary edges of Z³.
def q (w : ℝ) (n : Nat) := ∑ s∈(rod n).powerset,w^(per s)
def A (w : ℝ) (n : Nat) := ∑ s∈(rod n).powerset,if p n∈s then 0 else w^(per s)
def B (w : ℝ) (n : Nat) := ∑ s∈(rod n).powerset,if p n∈s then w^(per s) else 0
def b (w : ℝ) := w^4*(1-w^2)
def f (w : ℝ) (n : Nat) := q w (n+2)*q w n/(q w (n+1))^2

theorem q_one_le (w : ℝ) (n : Nat) (hw : 0≤w) : 1≤q w n := by
  have zero : (∅:Finset Point)∈(rod n).powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have key := Finset.single_le_sum (f:=fun s : Finset Point => w^per s)
    (fun s _ => pow_nonneg hw _) zero
  simpa only [(CubicSupport131.ground ∅).mpr rfl,pow_zero,q] using key

-- Taking the constant term of a sum of constant power series transfers the
-- established combinatorial split without evaluating any infinite series.
theorem split_sum (n : Nat) (h : Finset Point → ℝ) :
    (∑ s∈(rod (n+1)).powerset,h s)=∑ s∈(rod n).powerset,(h s+h (insert (p (n+1)) s)) := by
  have id := congrArg (PowerSeries.constantCoeff ℝ)
    (RodTransfer131.split n (fun s => PowerSeries.C ℝ (h s)))
  simpa only [map_sum,map_add,PowerSeries.constantCoeff_C] using id

theorem states (w : ℝ) (n : Nat) : q w n=A w n+B w n := by
  unfold q A B
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : p n∈s <;> simp [h]

theorem stepA (w : ℝ) (n : Nat) : A w (n+1)=q w n := by
  unfold A q
  rw [split_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp [show p (n+1)∉s from fun h => RodTransfer131.fresh n (Finset.mem_powerset.mp hs h)]

theorem stepB (w : ℝ) (n : Nat) : B w (n+1)=w^6*A w n+w^4*B w n := by
  unfold A B
  rw [split_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have sub := Finset.mem_powerset.mp hs
  have off : p (n+1)∉s := fun e => RodTransfer131.fresh n (sub e)
  by_cases last : p n∈s <;> simp [off,last,RodTransfer131.per_step n s sub,pow_add,mul_comm]

theorem recurrence (w : ℝ) (n : Nat) :
    q w (n+2)=(1+w^4)*q w (n+1)-b w*q w n := by
  have u : B w (n+1)=q w (n+1)-q w n := by rw [states w (n+1),stepA]; ring
  rw [states w (n+2),stepA,stepB,stepA,u]; unfold b; ring

theorem initial (w : ℝ) : q w 0=1 ∧ q w 1=1+w^6 := by
  have empty : rod 0=∅ := by decide
  have g0 := (CubicSupport131.ground ∅).mpr rfl
  have base : A w 0=1 ∧ B w 0=0 := by simp [A,B,empty,g0]
  have q0 : q w 0=1 := by rw [states,base.1,base.2,add_zero]
  exact ⟨q0,by rw [states w 1,show 1=0+1 by rfl,stepA,stepB,q0,base.1,base.2]; ring⟩

def cas (w : ℝ) (n : Nat) := q w (n+2)*q w n-(q w (n+1))^2
theorem cas_step (w : ℝ) (n : Nat) : cas w (n+1)=b w*cas w n := by
  change q w (n+1+2)*q w (n+1)-(q w (n+2))^2=b w*(q w (n+2)*q w n-(q w (n+1))^2)
  rw [recurrence w (n+1)]
  linear_combination -(q w (n+2))*(recurrence w n)

theorem cassini (w : ℝ) (n : Nat) : cas w n=w^6*(b w)^(n+1) := by
  induction n with
  | zero => unfold cas; rw [recurrence, (initial w).1,(initial w).2]; unfold b; ring
  | succ n ih => rw [cas_step,ih,pow_succ (b w) (n+1)]; ring

theorem increment (w : ℝ) (n : Nat) (hw : 0≤w) :
    f w n-1=w^6*(b w)^(n+1)/(q w (n+1))^2 := by
  have hq : q w (n+1)≠0 := by linarith only [q_one_le w (n+1) hw]
  rw [←cassini,cas,f,sub_div,(div_self (pow_ne_zero _ hq))]

theorem b_bounds (w : ℝ) (hw : 0≤w) (w1 : w≤1) : 0≤b w ∧ b w≤4/27 := by
  have sq : w^2≤1 := by nlinarith only [mul_nonneg hw (sub_nonneg.mpr w1),w1]
  constructor
  · exact mul_nonneg (pow_nonneg hw _) (sub_nonneg.mpr sq)
  · have h := mul_nonneg (sq_nonneg (w^2-2/3)) (show 0≤w^2+1/3 by positivity)
    unfold b; nlinarith only [h]

end
end WalkConvergence131
