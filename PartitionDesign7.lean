import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace PartitionDesign7
-- Periods in (u,z) equal (k,2k) and (-k,2k), u=x on x+y=constant.
-- One period in u changes both x and y, so physical length is 2|u|+|z|.
theorem taxicab (a b : ℤ) :
    |a+b|+|a-b|=2*max |a| |b| := by simp only [abs_eq_max_neg]; omega
theorem physical_length (k a b : ℤ) (hk : 0≤k) :
    2*|k*(a-b)|+|2*k*(a+b)|=4*k*max |a| |b| := by
  have hk2 : 0≤2*k := by omega
  rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hk2]
  have h := taxicab a b
  calc
    _ = 2*k*(|a+b|+|a-b|) := by ring
    _ = _ := by rw [h]; ring

-- Integer coordinate chart is invertible, and three types of physical bond
-- are represented by exactly the three increments in the next theorem.
abbrev P := ℤ × ℤ × ℤ
def chart (p : P) : P := (p.1+p.2.1,p.1,p.2.2)
def unchart (p : P) : P := (p.2.1,p.1-p.2.1,p.2.2)
theorem inverse (p : P) : unchart (chart p)=p ∧ chart (unchart p)=p := by
  rcases p with ⟨x,y,z⟩; simp [chart,unchart]
theorem chart_bonds (x y z : ℤ) :
    chart (x+1,y,z)=(x+y+1,x+1,z) ∧
    chart (x,y+1,z)=(x+y+1,x,z) ∧
    chart (x,y,z+1)=(x+y,x,z+1) := by simp [chart]; omega
end PartitionDesign7
