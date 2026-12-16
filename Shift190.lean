import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

/-! Eliminate the equilibrium boundary entirely. The constant
source representing annihilated masks drops out before any limit. -/
namespace Shift190
open Filter Finset
open scoped BigOperators Topology
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (T : V →ₗ[ℝ] V) (r : V →ₗ[ℝ] ℝ)

def image (T : V →ₗ[ℝ] V) (b : V) : ℕ → V
  | 0 => b
  | n+1 => T (image T b n)

theorem shift (Z : ℕ → V) (a : V)
    (law : ∀ n, Z (n+1)=a+T (Z n)) (n : ℕ) :
    Z n - Z (n+1) = image T (Z 0-Z 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [image,←ih,map_sub]
    conv_lhs => rw [law (n+1),law n]
    simp only [add_sub_add_left_eq_sub,law n]

theorem gain (Z : ℕ → V) (a : V) (P : ℕ → ℝ) (p : ℝ)
    (law : ∀ n, Z (n+1)=a+T (Z n))
    (readout : ∀ n, P n=p+r (Z n)) (n : ℕ) :
    P n-P (n+1)=r (image T (Z 0-Z 1) n) := by
  rw [←shift T Z a law n,map_sub,readout,readout,add_sub_add_left_eq_sub]

theorem identity (Z : ℕ → V) (a : V) (P : ℕ → ℝ) (p u : ℝ)
    (law : ∀ n, Z (n+1)=a+T (Z n))
    (readout : ∀ n, P n=p+r (Z n))
    (variation : Summable (fun n => |P n-P (n+1)|))
    (limit : Tendsto P atTop (𝓝 u)) :
    Summable (fun n => |r (image T (Z 0-Z 1) n)|) ∧
    u=P 0-∑' n, r (image T (Z 0-Z 1) n) := by
  have d := gain T r Z a P p law readout
  have s : Summable (fun n => |r (image T (Z 0-Z 1) n)|) := by
    simpa only [d] using variation
  refine ⟨s,?_⟩
  have t : Summable (fun n => r (image T (Z 0-Z 1) n)) := summable_abs_iff.mp s
  have e (m : ℕ) : P 0-(∑ k ∈ range m, r (image T (Z 0-Z 1) k))=P m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,←d m,←sub_sub,ih]
      ring
  apply tendsto_nhds_unique limit
  simpa only [e] using (tendsto_const_nhds (x:=P 0)).sub t.hasSum.tendsto_sum_nat

def a1 (h2 h4 h6 : ℝ) := (h6+4*h4+5*h2)/32
def a3 (h2 h6 : ℝ) := (h6-3*h2)/32
def a5 (h2 h4 h6 : ℝ) := (h6-4*h4+5*h2)/32
theorem six (h2 h4 h6 : ℝ) :
    6*a1 h2 h4 h6+20*a3 h2 h6+6*a5 h2 h4 h6=h6 ∧
    4*a1 h2 h4 h6-4*a5 h2 h4 h6=h4 ∧
    2*a1 h2 h4 h6-4*a3 h2 h6+2*a5 h2 h4 h6=h2 := by
  unfold a1 a3 a5
  constructor
  · ring
  constructor <;> ring

#print axioms shift
#print axioms gain
#print axioms identity
#print axioms six
end
end Shift190
