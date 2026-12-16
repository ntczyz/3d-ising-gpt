import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convergence certificates for nested cylinder brackets.
The common thermodynamic limit is an explicit hypothesis. -/
namespace Bracket189
open Filter Finset
open scoped BigOperators Topology
noncomputable section

structure Bracket (L U : ℕ → ℝ) (g : ℝ) : Prop where
  lower : Monotone L
  upper : Antitone U
  encloses : ∀ n, L n ≤ g ∧ g ≤ U n
  closes : ∀ ε : ℝ, 0 < ε → ∃ n, U n - L n < ε

variable {L U : ℕ → ℝ} {g : ℝ}
def inc (L : ℕ → ℝ) (j : ℕ) := L (j+1)-L j

theorem positive (B : Bracket L U g) (n : ℕ) : 0 ≤ inc L n :=
  sub_nonneg.mpr (B.lower (Nat.le_succ n))

theorem telescope (L : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, inc L i = L n-L 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,inc]; ring

theorem tail (B : Bracket L U g) (n : ℕ) :
    0 ≤ g-(L 0+∑ i ∈ range n, inc L i) ∧
    g-(L 0+∑ i ∈ range n, inc L i) ≤ U n-L n := by
  rw [telescope]
  obtain ⟨a,b⟩ := B.encloses n
  constructor <;> linarith

theorem finiteSum (B : Bracket L U g) (F : Finset ℕ) :
    ∑ i ∈ F, inc L i ≤ g-L 0 := by
  let n := F.sup id + 1
  have sub : F ⊆ range n := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (show i ≤ F.sup id from le_sup (f:=id) hi))
  calc
    _ ≤ ∑ i ∈ range n, inc L i :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => positive B i)
    _ ≤ _ := by rw [telescope]; exact sub_le_sub_right (B.encloses n).1 _

theorem converges (B : Bracket L U g) : HasSum (inc L) (g-L 0) := by
  unfold HasSum
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨n,hn⟩ := B.closes ε hε
  refine ⟨range n, ?_⟩
  intro F hF
  have low : ∑ i ∈ range n, inc L i ≤ ∑ i ∈ F, inc L i :=
    sum_le_sum_of_subset_of_nonneg hF (fun i _ _ => positive B i)
  rw [telescope] at low
  have up := finiteSum B F
  have a := (B.encloses n).2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem series (B : Bracket L U g) : g=L 0+∑' i, inc L i := by
  rw [(converges B).tsum_eq]
  ring

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
theorem uniform (L U : ℕ → X → ℝ) (g : X → ℝ)
    (B : ∀ x, Bracket (fun n => L n x) (fun n => U n x) (g x))
    (hc : ∀ n, Continuous (fun x => U n x - L n x))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ x, U n x - L n x < ε := by
  let V (n : ℕ) := {x | U n x-L n x < ε}
  have incV : Monotone V := by
    intro i j hij x hx
    exact lt_of_le_of_lt (sub_le_sub ((B x).upper hij) ((B x).lower hij)) hx
  have covers : Set.univ ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨n,hn⟩ := (B x).closes ε hε
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  have openV : ∀ n, IsOpen (V n) :=
    fun n => isOpen_lt (hc n) continuous_const
  obtain ⟨N,hN⟩ := isCompact_univ.elim_directed_cover V openV covers
      (fun i j => ⟨max i j, incV (le_max_left i j), incV (le_max_right i j)⟩)
  exact ⟨N,fun n hn x => (incV hn) (hN (Set.mem_univ x))⟩

#print axioms positive
#print axioms telescope
#print axioms tail
#print axioms finiteSum
#print axioms converges
#print axioms series
#print axioms uniform
end
end Bracket189
