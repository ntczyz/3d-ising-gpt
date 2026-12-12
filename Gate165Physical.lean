import Gate165Walsh
import Mathlib.Data.Complex.Exponential
open Finset Classical Real
open scoped BigOperators
noncomputable section
namespace Gate165

def cubeEdges : List (Port × Port) :=
  [(4,7),(0,3),(6,7),(5,6),(4,5),(2,3),(1,2),(0,1),(3,4),(2,5),(1,6),(0,7)]

def assemble (t : ℝ) : List (Port × Port) → Cube
  | [] => vacuum Port
  | (a,b)::es => bond a b t (assemble t es)

def energyWeight (K : ℝ) (y : State Port) : List (Port × Port) → ℝ
  | [] => 1
  | (a,b)::es => exp (K*(spin (y a)*spin (y b)))*energyWeight K y es

theorem physical_edge (K : ℝ) (a b : Bool) :
    exp (K*(spin a*spin b))=cosh K*(1+tanh K*(spin a*spin b)) := by
  have h : 0 < cosh K := by
    rw [cosh_eq]
    exact div_pos (add_pos (exp_pos _) (exp_pos _)) (by norm_num)
  rw [tanh_eq_sinh_div_cosh,mul_add,←mul_assoc (cosh K) (sinh K/cosh K),
    mul_div_cancel₀ _ h.ne']
  cases a <;> cases b <;> norm_num [spin,cosh_eq,sinh_eq] <;> ring

theorem walsh_edges (es : List (Port × Port)) (K : ℝ) (y : State Port) :
    energyWeight K y es=(cosh K)^es.length*walsh (assemble (tanh K) es) y := by
  induction es with
  | nil => simp [energyWeight,assemble,walsh_vac]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [energyWeight,physical_edge,ih,assemble,walsh_bond,List.length_cons,pow_succ]
    ring

def fromPairs (t : ℝ) (x : State Port) :=
  if sign low x=sign high x then
    if sign low x=1 then extension 1 t x else extension (-1) t x
  else 0

theorem cube_physical (K : ℝ) (y : State Port) :
    energyWeight K y cubeEdges = (cosh K)^12*walsh (fromPairs (tanh K)) y := by
  have h : cube (tanh K)=fromPairs (tanh K) := funext (two_sectors _)
  rw [←h]
  exact walsh_edges cubeEdges K y

theorem response (K : ℝ) (x : State Port) :
    ∑ y,chi x y * energyWeight K y cubeEdges =
      (cosh K)^12 * (2^Fintype.card Port * fromPairs (tanh K) x) := by
  rw [←inverse (fromPairs (tanh K)) x,mul_sum]
  refine sum_congr ?_ (fun y _ => ?_)
  · ext z; simp
  · rw [cube_physical,mul_left_comm]

#print axioms physical_edge
#print axioms cube_physical
#print axioms response
end Gate165
