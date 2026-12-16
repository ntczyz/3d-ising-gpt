import Axis192

/-! Minimal order of a scalar constant-coefficient recurrence, including
relations required only on a tail. The basis uses (E+1)^i. -/
namespace Sharp192
open Axis192 Finset
open scoped BigOperators
noncomputable section

theorem plus (r i : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    window r (window i f) k=window (r+i) f k := by
  induction r generalizing k with
  | zero => simp [window]
  | succ r ih =>
    rw [step,ih,ih,show r+1+i=r+i+1 by omega,step f]

theorem diag (r k : ℕ) : window r (basis r) k=(-1:ℝ)^k := by
  induction r with
  | zero => simp [window,basis]
  | succ r ih =>
    rw [step_input]
    simp only [first]
    exact ih

theorem peak (a : ℕ → ℝ) (d k : ℕ) : window d (jet d a) k=a d*(-1)^k := by
  simp only [window,jet,mul_sum]
  rw [sum_comm]
  have fact (j : ℕ) : (∑ i ∈ range (d+1), (d.choose i:ℝ)*(a j*basis j (k+i))) =
      a j*window d (basis j) k := by
    rw [window,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [sum_eq_single d]
  · rw [fact,diag]
  · intro j hj h
    rw [fact,annihilate j d (by have q:=mem_range.mp hj; omega),mul_zero]
  · simp

theorem minimum (a : ℕ → ℝ) (d k0 : ℕ) (top : a d≠0)
    (c : ℕ → ℝ) (h : ∀ k, k0≤k → (∑ i ∈ range (d+1), c i*window i (jet d a) k)=0) :
    ∀ j≤d,c j=0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let f := jet d a
    have u : (∑ i ∈ range (d+1), c i*window (d-j+i) f k0)=0 := by
      have p : (∑ t ∈ range (d-j+1), ((d-j).choose t:ℝ)*
          (∑ i ∈ range (d+1),c i*window i f (k0+t)))=0 := by
        apply sum_eq_zero
        intro t _
        rw [show (∑ i ∈ range (d+1),c i*window i f (k0+t))=0 from h _ (by omega),mul_zero]
      simp only [mul_sum] at p
      rw [sum_comm] at p
      rw [←p]
      apply sum_congr rfl
      intro i _
      rw [←plus,window,mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    rw [sum_eq_single j] at u
    · rw [show d-j+j=d by omega,show f=jet d a from rfl,peak] at u
      exact (mul_eq_zero.mp u).resolve_right
        (mul_ne_zero top (pow_ne_zero _ (by norm_num)))
    · intro i _ ne
      rcases lt_or_gt_of_ne ne with g|g
      · rw [ih i g (by omega), zero_mul]
      · rw [show f=jet d a from rfl,annihilate_jet a d _ (by omega),mul_zero]
    · intro bad
      exact (bad (mem_range.mpr (by omega))).elim

#print axioms plus
#print axioms diag
#print axioms peak
#print axioms minimum
end
end Sharp192
