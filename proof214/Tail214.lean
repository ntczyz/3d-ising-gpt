import Tails202

namespace Boundary214
open Kernel202 Finset Filter
open scoped Topology
noncomputable section

def loss (B : ℕ → ℝ) (N j : ℕ) := B (N+j+1)*rate ((N:ℝ)+j+1)

theorem tailBounds (B : ℕ → ℝ) (N : ℕ) (hn : 1 ≤ N) (p a b : ℝ)
    (hp : Tendsto (fun k => ∑ i ∈ range k, loss B N i) atTop (𝓝 p))
    (h : ∀ j, a ≤ B (N+j+1) ∧ B (N+j+1) ≤ b) :
    a*mass N ≤ p ∧ p ≤ b*mass N := by
  have nd : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have pos (i : ℕ) : 0 ≤ rate ((N:ℝ)+i+1) :=
    div_nonneg (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) i])
  have low (k : ℕ) : a*(mass N-mass ((N:ℝ)+k)) ≤ ∑ i ∈ range k, loss B N i := by
    rw [← tail N nd k, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (pos i)
  have high (k : ℕ) : (∑ i ∈ range k, loss B N i) ≤ b*(mass N-mass ((N:ℝ)+k)) := by
    rw [← tail N nd k, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (pos i)
  have top : Tendsto (fun k : ℕ => (N:ℝ)+k) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_left (Nat.cast_nonneg N))
      tendsto_natCast_atTop_atTop
  have van : Tendsto (fun k : ℕ => mass ((N:ℝ)+k)) atTop (𝓝 0) := by
    have w (k : ℕ) := mass_bound ((N:ℝ)+k) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop top) (fun k => (w k).1) (fun k => (w k).2)
  have sub : Tendsto (fun k : ℕ => mass N-mass ((N:ℝ)+k)) atTop (𝓝 (mass N)) := by
    simpa using (tendsto_const_nhds (x:=mass N) (f:=atTop)).sub van
  exact ⟨le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul sub) hp low,
    le_of_tendsto_of_tendsto' hp (tendsto_const_nhds.mul sub) high⟩

theorem tailError (B : ℕ → ℝ) (N : ℕ) (hn : 1 ≤ N) (p m ε : ℝ)
    (hp : Tendsto (fun k => ∑ i ∈ range k, loss B N i) atTop (𝓝 p))
    (h : ∀ j, |B (N+j+1)-m| ≤ ε) : |p-m*mass N| ≤ ε*mass N := by
  obtain ⟨lo,hi⟩ := tailBounds B N hn p (m-ε) (m+ε) hp
    (by intro j; constructor <;> linarith only [abs_le.mp (h j)])
  rw [abs_le]
  constructor <;> linarith

theorem certificate (B : ℕ → ℝ) (N : ℕ) (hn : 1 ≤ N) (p C : ℝ)
    (hp : Tendsto (fun k => ∑ i ∈ range k, loss B N i) atTop (𝓝 p))
    (M : ℕ → ℝ) (major : ∀ j, 0 ≤ B (N+j+1) ∧ B (N+j+1) ≤ 5/2 * M (N+j+1))
    (mon : ∀ n > N, M n ≤ M N) (cap : M N ≤ 4*C) :
    0 ≤ p ∧ p ≤ 10*C*mass N := by
  have h (j : ℕ) : 0 ≤ B (N+j+1) ∧ B (N+j+1) ≤ 10*C := by
    refine ⟨(major j).1, ?_⟩
    linarith only [(major j).2,mon (N+j+1) (by omega),cap]
  simpa using tailBounds B N hn p 0 (10*C) hp h

#print axioms tailBounds
#print axioms tailError
#print axioms certificate
end
end Boundary214
