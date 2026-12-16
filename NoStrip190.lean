import Dimension190
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp

/-! No real interval admits a common exponential coefficient bound for
the polynomial-in-dimension continuation. Integer dimensions are separate. -/
namespace NoStrip190
open Dimension190 Nodes190 Finset
open scoped BigOperators
noncomputable section

def chordRule (u : ℕ → ℝ) :=
  u 0=1 ∧ (∀ i, 0≤u i) ∧ ∀ i,
    u (i+1) = ((i:ℝ)+1)*∑ j ∈ range (i+1), u j * u (i-j)

theorem lower {u : ℕ → ℝ} (h : chordRule u) (k : ℕ) :
    (k.factorial:ℝ) ≤ u k := by
  induction k with
  | zero => simpa using h.1.ge
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,h.2.2 k]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e := single_le_sum (s:=range (k+1)) (f:=fun j => u j*u (k-j))
      (fun j _ => mul_nonneg (h.2.1 j) (h.2.1 (k-j))) (mem_range.mpr (Nat.zero_lt_succ k))
    simp only [Nat.sub_zero,h.1,one_mul] at e
    exact le_trans ih e

theorem strip (c : ℕ → ℕ → ℝ)
    (top : ∀ k, 2^k*(k.factorial:ℝ) ≤ c k k) {a b A : ℝ}
    (lt : a<b) (pos : 0<A) :
    ∃ k : ℕ, 0<k ∧ ∃ y : ℝ, a<y ∧ y<b ∧ A^k < |row (c k) k y| := by
  obtain ⟨m,hm⟩ := exists_nat_gt (10*A/(b-a))
  have p : 0 < (m:ℝ) := lt_trans (div_pos (by positivity) (sub_pos.mpr lt)) hm
  have mp : 0<m := by exact_mod_cast p
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast mp
  let h := 2*A/(m:ℝ)^3
  let x (i : ℕ) := a+((i:ℝ)+1)*h
  have hp : 0<h := by dsimp only [h]; positivity
  have eq (i : ℕ) : x (i+1)-x i=h := by dsimp only [x]; push_cast; ring
  have mono : StrictMono x := strictMono_nat_of_lt_succ (fun i => by
    apply sub_pos.mp
    rw [eq]
    exact hp)
  obtain ⟨i,hi,e⟩ := obstruction m mp (c (order m)) A pos (top _) mono (fun i => (eq i).ge)
  refine ⟨order m, by unfold order; positivity,x i,?_,?_,e⟩
  · exact lt_add_of_pos_right _ (by positivity)
  · have f : (i:ℝ) ≤ 4*(m:ℝ)^2 := by unfold order at hi; exact_mod_cast hi
    have w : (i:ℝ)+1 ≤ 5*(m:ℝ)^2 := by nlinarith
    have s : 10*A/(m:ℝ) < b-a := by
      rw [div_lt_iff p]
      rw [div_lt_iff (sub_pos.mpr lt)] at hm
      linarith
    calc
      _ ≤ a+5*(m:ℝ)^2*h := add_le_add_left (mul_le_mul_of_nonneg_right w hp.le) _
      _ = a+10*A/(m:ℝ) := by dsimp only [h]; field_simp; ring
      _ < b := by linarith

theorem no_uniform (c : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (h : chordRule u)
    (top : ∀ k, c k k=2^k*u k) {a b : ℝ} (lt : a<b) :
    ¬∃ A : ℝ, 0<A ∧ ∀ k : ℕ, 0<k → ∀ y : ℝ,
            a<y → y<b → |row (c k) k y| ≤ A^k := by
  rintro ⟨A,hA,w⟩
  have lead (k : ℕ) : 2^k*(k.factorial:ℝ)≤c k k := by
    rw [top]
    exact mul_le_mul_of_nonneg_left (lower h k) (by positivity)
  obtain ⟨k,kp,y,a',b',bad⟩ := strip c lead lt hA
  exact (not_lt_of_le (w k kp y a' b')) bad

#print axioms lower
#print axioms strip
#print axioms no_uniform
end
end NoStrip190
