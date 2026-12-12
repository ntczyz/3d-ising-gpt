import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary positive eigenpair for a finite symmetric strictly positive matrix.
    Maximize on a compact set and use a quadratic variation, with no derivative. -/
open Finset
open scoped BigOperators
noncomputable section
namespace Perron150
variable {J : Type*} [Fintype J] [DecidableEq J]
def len (v : J → ℝ) : ℝ := ∑ i, v i*v i
def bil (A : J → J → ℝ) (v w : J → ℝ) : ℝ := ∑ i, ∑ j, v i*A i j*w j
def quad (A : J → J → ℝ) (v : J → ℝ) := bil A v v
def feasible (J : Type*) [Fintype J] :=
  Set.Icc (fun _ : J => (0:ℝ)) (fun _ => (1:ℝ)) ∩ {v : J → ℝ | len v = 1}
def point (i : J) : J → ℝ := fun j => if i=j then 1 else 0

theorem compact : IsCompact (feasible J) := by
  refine isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)
  exact continuous_finset_sum univ fun i _ => (continuous_apply i).mul (continuous_apply i)

theorem point_in (i : J) : point i ∈ feasible J := by
  refine ⟨⟨fun j => ?_,fun j => ?_⟩,?_⟩
  · simp only [point]; split <;> norm_num
  · simp only [point]; split <;> norm_num
  · change len (point i)=1
    simp [len,point,ite_mul]

theorem attained (A : J → J → ℝ) (a : J) :
    ∃ v ∈ feasible J, ∀ y ∈ feasible J, quad A y ≤ quad A v := by
  have c : Continuous (quad A) := by
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  obtain ⟨v,hv,m⟩ := compact.exists_isMaxOn ⟨point a,point_in _⟩ c.continuousOn
  exact ⟨v,hv,fun _ hy => m hy⟩

theorem unitize (x : J → ℝ) (h : 0 < len x) :
    (fun i => |x i| / Real.sqrt (len x)) ∈ feasible J := by
  have rp := Real.sqrt_pos.mpr h
  refine ⟨⟨fun i => div_nonneg (abs_nonneg _) rp.le,?_⟩,?_⟩
  · intro i
    apply (div_le_one rp).mpr
    apply Real.le_sqrt_of_sq_le
    rw [sq,abs_mul_abs_self]
    exact single_le_sum (s:=univ) (f:=fun i => x i*x i)
      (fun i _ => mul_self_nonneg _) (mem_univ i)
  · change (∑ i, |x i| / Real.sqrt (len x) * (|x i| / Real.sqrt (len x)))=1
    simp only [div_mul_div_comm,abs_mul_abs_self,←sum_div,Real.mul_self_sqrt h.le]
    exact div_self h.ne'

theorem bound {A : J → J → ℝ} (hp : ∀ i j, 0<A i j)
    {v : J → ℝ} (peak : ∀ y ∈ feasible J, quad A y ≤ quad A v)
    (x : J → ℝ) : quad A x ≤ quad A v * len x := by
  by_cases l : 0<len x
  · let u := fun i => |x i|/Real.sqrt (len x)
    have hu := peak u (unitize _ l)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu l.le)
    simp only [quad,bil,sum_mul]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    calc
      _ ≤ |x i * A i j * x j| := le_abs_self _
      _ = _ := by
        rw [abs_mul,abs_mul,abs_of_pos (hp i j)]
        dsimp [u]
        field_simp
  · have vanish : x=fun _ => 0 := by
      funext i
      have z : x i * x i ≤ len x :=
        single_le_sum (s:=univ) (f:=fun i => x i*x i)
          (fun i _ => mul_self_nonneg _) (mem_univ i)
      exact mul_self_eq_zero.mp (le_antisymm (z.trans (not_lt.mp l)) (mul_self_nonneg _))
    rw [vanish]
    simp [len,quad,bil]

#print axioms compact
#print axioms attained
#print axioms bound
end Perron150
