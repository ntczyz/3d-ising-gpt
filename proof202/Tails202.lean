import Poisson202
import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace Tails202
open Finset Filter Kernel202
open scoped Topology BigOperators
noncomputable section

def chunk (B : ℕ → ℝ) (N j : ℕ) := (1-B (N+j+1))*rate (N+j+1 : ℝ)

theorem finite (B : ℕ → ℝ) (b : ∀ n,2≤n → 0≤B n ∧ B n≤5/2)
    (N : ℕ) (hn : 1≤N) (m : ℕ) :
    -3/2*mass N ≤ ∑ j ∈ range m,chunk B N j ∧
    (∑ j ∈ range m,chunk B N j) ≤ mass N ∧
    (∑ j ∈ range m,|chunk B N j|) ≤ 3/2*mass N := by
  have p : 1≤(N:ℝ) := by exact_mod_cast hn
  let f (j : ℕ) := rate ((N:ℝ)+j+1)
  have hm : (∑ j ∈ range m,f j)≤mass N := by
    rw [show (∑ j ∈ range m,f j)=mass N-mass (N+m) from tail N p m]
    exact sub_le_self _ (mass_bound _ (by linarith [Nat.cast_nonneg (α:=ℝ) m])).1
  have z (j : ℕ) : 0≤f j := by
    exact div_nonneg (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) j])
  have lo (j : ℕ) : -3/2*f j≤chunk B N j := by
    rw [chunk]
    exact mul_le_mul_of_nonneg_right (by linarith [(b (N+j+1) (by omega)).2]) (z j)
  have hi (j : ℕ) : chunk B N j≤f j := by
    rw [chunk]
    exact mul_le_of_le_one_left (z j) (sub_le_self _ (b (N+j+1) (by omega)).1)
  constructor
  · apply (mul_le_mul_of_nonpos_left hm (by norm_num : (-3:ℝ)/2 ≤ 0)).trans
    rw [mul_sum];exact sum_le_sum fun j _ => lo j
  constructor
  · exact (sum_le_sum fun j _ => hi j).trans hm
  · apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤3/2))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [abs_le]
    constructor <;> linarith only [lo j,hi j,z j]

theorem bound (B : ℕ → ℝ) (b : ∀ n,2≤n → 0≤B n ∧ B n≤5/2)
    (N : ℕ) (hn : 1≤N) (V : ℝ)
    (id : Tendsto (fun m => ∑ j ∈ range m,chunk B N j) atTop (𝓝 V)) :
    -3/2*mass N≤V ∧ V≤mass N ∧ Summable (fun j => |chunk B N j|) := by
  have f := finite B b N hn
  exact ⟨ge_of_tendsto' id (fun m => (f m).1),le_of_tendsto' id (fun m => (f m).2.1),
    summable_of_sum_range_le (fun _ => abs_nonneg _) (fun m => (f m).2.2)⟩

#print axioms finite
#print axioms bound
end
end Tails202
