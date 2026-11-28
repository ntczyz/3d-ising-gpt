import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
namespace SeamBudget119
open Finset BigOperators

theorem budget {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    (∑ i∈s, (1+2*k i)) = s.card + 2*(∑ i∈s,k i) := by
  simp [Finset.sum_add_distrib,Finset.mul_sum]

theorem heavy {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ι → ℕ) :
    (s.filter (fun i => 0<k i)).card ≤ ∑ i∈s,k i := by
  calc
    _ = ∑ i∈s, (if 0<k i then 1 else 0) := by simp
    _ ≤ _ := by apply sum_le_sum; intro i _; split <;> omega

theorem only_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ι → ℕ)
    (h : ∑ i∈s,k i = 1) : ∃ i∈s, k i = 1 ∧ ∀ j∈s, j≠i → k j=0 := by
  classical
  have hp : ∃ i∈s, k i ≠ 0 := by
    by_contra! n
    have := sum_eq_zero (fun i hi => n i hi)
    omega
  obtain ⟨i,hi,hn⟩ := hp
  have splitSum := Finset.add_sum_erase s k hi
  have rest : ∑ j∈s.erase i,k j = 0 := by omega
  refine ⟨i,hi,by omega,?_⟩
  intro j hj hji
  have le := Finset.single_le_sum (f:=k) (fun n _ => Nat.zero_le (k n))
    (Finset.mem_erase.mpr ⟨hji,hj⟩)
  omega

-- All possible interior positions of a distinguished block, with order preserved.
def insert {M : Type*} [Semiring M] (c b : M) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), c^k*b*c^(n-k)

theorem insert_step {M : Type*} [Semiring M] (c b : M) (n : ℕ) :
    insert c b (n+1) = insert c b n*c + c^(n+1)*b := by
  unfold insert
  rw [Finset.sum_range_succ,Finset.sum_mul]
  simp only [Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have h : k≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n+1-k=n-k+1 by omega,pow_succ]
  simp only [mul_assoc]

end SeamBudget119



