import ClosedThermal105
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace PinWitness129
open scoped BigOperators
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
def spin (s : Bool) : ℝ := if s then -1 else 1
def chi (q : V → Nat) (s : V → Bool) : ℝ := ∏ v, spin (s v)^q v
def total (q : V → Nat) (edges : Finset E) (m : E → V → Nat) (w : E → ℝ) : ℝ :=
  ∑ s : V → Bool, chi q s * ∏ e ∈ edges, (1+w e*chi (m e) s)

def grade (q : V → Nat) (H : Finset E) (m : E → V → Nat) (v : V) :=
  q v+∑ e ∈ H, m e v

theorem combined (q : V → Nat) (H : Finset E) (m : E → V → Nat) (s : V → Bool) :
    chi q s * ∏ e ∈ H, chi (m e) s = chi (grade q H m) s := by
  classical
  unfold chi grade
  rw [Finset.prod_comm (s:=H) (t:=Finset.univ),←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [pow_add,Finset.prod_pow_eq_pow_sum]

theorem single (q : Nat) : (∑ b : Bool, spin b^q)=if Even q then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [spin,if_true,Bool.false_eq_true,if_false,one_pow]
  by_cases h : Even q
  · norm_num [h,h.neg_one_pow]
  · have ho : Odd q := (Nat.even_or_odd q).resolve_left h
    simp [h,ho.neg_one_pow]

theorem free (q : V → Nat) :
    (∑ s : V → Bool, chi q s) = ∏ v, (if Even (q v) then (2:ℝ) else 0) := by
  classical
  have h := Finset.sum_prod_piFinset (ι:=V) Finset.univ (fun v b => spin b^q v)
  simpa only [chi,Fintype.piFinset_univ,single] using h

theorem expansion (q : V → Nat) (edges : Finset E) (m : E → V → Nat) (w : E → ℝ) :
    total q edges m w = ∑ H ∈ edges.powerset,
      (∏ e ∈ H,w e) * (∏ v, if Even (grade q H m v) then (2:ℝ) else 0) := by
  classical
  unfold total
  have step (s : V → Bool) : (∏ e ∈ edges,(1+w e*chi (m e) s)) =
      ∑ H ∈ edges.powerset, (∏ e ∈ H,w e)*(∏ e ∈ H,chi (m e) s) := by
    simpa [add_comm,Finset.prod_mul_distrib] using
      (Finset.prod_add (fun e => w e*chi (m e) s) (fun _ => (1:ℝ)) edges)
  simp only [step,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  rw [←free, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [←combined]
  ring

theorem nonnegative (q : V → Nat) (edges : Finset E) (m : E → V → Nat) (w : E → ℝ)
    (hw : ∀ e ∈ edges,0≤w e) : 0≤total q edges m w := by
  rw [expansion]
  apply Finset.sum_nonneg
  intro H h
  exact mul_nonneg (Finset.prod_nonneg (fun e he => hw e ((Finset.mem_powerset.mp h) he)))
    (Finset.prod_nonneg (fun v _ => by split <;> norm_num))

theorem witness (q : V → Nat) (edges H : Finset E) (m : E → V → Nat) (w : E → ℝ)
    (hw : ∀ e ∈ edges,0≤w e) (sub : H ⊆ edges)
    (positive : ∀ e ∈ H,0<w e) (boundary : ∀ v,Even (grade q H m v)) :
    0<total q edges m w := by
  rw [expansion]
  apply Finset.sum_pos'
  · intro G h
    exact mul_nonneg (Finset.prod_nonneg (fun e he => hw e ((Finset.mem_powerset.mp h) he)))
      (Finset.prod_nonneg (fun v _ => by split <;> norm_num))
  · refine ⟨H,Finset.mem_powerset.mpr sub,mul_pos (Finset.prod_pos positive) ?_⟩
    apply Finset.prod_pos
    intro v _
    simp [boundary]
end
end PinWitness129


