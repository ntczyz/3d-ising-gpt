import Ising218
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
set_option autoImplicit false
namespace Cumulant218
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

def weight (G : List (Wire V ℝ)) (σ : V→Bool) :=
  Real.exp (G.map fun e=>e.t*(spin ℝ (σ e.x)*spin ℝ (σ e.y))).sum
def scale (G : List (Wire V ℝ)) := (G.map fun e=>Real.cosh e.t).prod
def edgeChanges (G : List (Wire V ℝ)) := G.map fun e=> {e with t:=Real.tanh e.t}

theorem factors (G : List (Wire V ℝ)) (σ : V→Bool) :
    weight G σ=scale G * factor (edgeChanges G) σ := by
  induction G with
  | nil => simp [weight,scale,edgeChanges,factor]
  | cons e G ih =>
    -- Same single-bond normalization as GraphSources105.physical_bond.
    have w : Real.exp (e.t*(spin ℝ (σ e.x)*spin ℝ (σ e.y))) =
        Real.cosh e.t*(1+Real.tanh e.t*(spin ℝ (σ e.x)*spin ℝ (σ e.y))) := by
      have j := (Real.cosh_pos e.t).ne'
      rw [Real.tanh_eq_sinh_div_cosh]
      cases σ e.x <;> cases σ e.y <;> simp [spin] <;>
        field_simp [j] <;> rw [Real.cosh_eq,Real.sinh_eq] <;> ring
    simp only [weight,scale,edgeChanges,List.map_cons,List.sum_cons,List.prod_cons,
      Real.exp_add,factor,w] at ih ⊢
    rw [ih]
    ring

theorem scalePositive (G : List (Wire V ℝ)) : 0<scale G := by
  induction G with
  | nil => simp [scale]
  | cons e G ih =>
    simp only [scale,List.map_cons,List.prod_cons] at ih ⊢
    exact mul_pos (Real.cosh_pos e.t) ih

theorem trueK (G : List (Wire V ℝ)) (s : V→ℕ) :
    (∑σ,observable ℝ s σ * weight G σ)=(2:ℝ)^Fintype.card V * scale G * table (edgeChanges G) s := by
  calc
    _ = scale G*(∑σ,observable ℝ s σ * factor (edgeChanges G) σ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [factors]
      ring
    _ = _ := by rw [isingIdentity];ring

theorem exactReal (G : List (Wire V ℝ)) (s : V→ℕ) :
    (∑σ,observable ℝ s σ * weight G σ)/(∑σ,weight G σ)=
    table (edgeChanges G) s/table (edgeChanges G) 0 := by
  have q := trueK G 0
  simp [observable] at q
  rw [trueK,q]
  exact mul_div_mul_left _ _ (mul_pos (by positivity) (scalePositive G)).ne'

#print axioms factors
#print axioms scalePositive
#print axioms trueK
#print axioms exactReal
end
end Cumulant218
