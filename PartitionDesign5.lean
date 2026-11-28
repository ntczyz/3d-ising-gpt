import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

namespace PartitionDesign5
-- A local transition matches distinct incident occupied half-edges.
def mates : ℕ → List ℕ → ℕ
  | 0, [] => 1
  | 0, _::_ => 0
  | _+1, [] => 1
  | n+1, _::rest => (rest.map (fun b => mates n (rest.erase b))).sum
theorem counts :
    mates 0 [] = 1 ∧ mates 1 (List.range 2)=1 ∧
    mates 2 (List.range 4)=3 ∧ mates 3 (List.range 6)=15 := by decide
theorem six_soft : (1:ℝ)/3^3 ≤ 1/15 := by norm_num
theorem eight_contact : 30*(1/3 : ℝ)=10 ∧ 30*(2/3 : ℝ)=20 := by norm_num
end PartitionDesign5
