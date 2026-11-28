import Root97

namespace Strict97

-- FK weights for no edge / either single edge / both parallel edges.
theorem parallel_cov (u v : ℝ) :
    (2*u*v)*(4+2*u+2*v+2*u*v)-(2*u+2*u*v)*(2*v+2*u*v)=4*u*v := by ring

-- Strong convexity on integer heights implies the Gaussian decay of normalized
-- Hankel entries, before exponentiating. The bound is required only on the
-- segment being used; the globally stated version is convenient for induction.
theorem slope {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ k, a≤(f (k+2)-f (k+1))-(f (k+1)-f k)) (k t : ℕ) :
    t*a ≤ (f (k+t+1)-f (k+t))-(f (k+1)-f k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs := h (k+t)
    push_cast
    simp only [Nat.add_succ] at *
    linarith

theorem midpoint {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ k, a≤(f (k+2)-f (k+1))-(f (k+1)-f k)) (k t : ℕ) :
    (t:ℝ)^2*a ≤ f (k+2*t)+f k-2*f (k+t) := by
  induction t with
  | zero => simp; linarith
  | succ t ih =>
    have u := slope h (k+t) t
    have v := slope h (k+t) (t+1)
    have e : k+t+t=k+2*t := by omega
    have e' : k+t+(t+1)=k+2*t+1 := by omega
    rw [e] at u
    rw [e'] at v
    have e'' : k+2*(t+1)=k+2*t+1+1 := by omega
    rw [e'']
    push_cast at *
    rw [← Nat.add_assoc k t 1]
    linarith only [ih,u,v]

-- Diagonal dominance as an explicit obstruction to a nonzero kernel vector.
theorem row_obstruction {I : Type*} [Fintype I] [DecidableEq I]
    (B : I → I → ℝ) (x : I → ℝ) (i : I)
    (peak : ∀ j, |x j|≤|x i|) (ne : x i≠0) (diag : B i i=1)
    (small : (∑ j ∈ Finset.univ.erase i, |B i j|)<1) :
    (∑ j, B i j*x j)≠0 := by
  intro hz
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),diag,one_mul] at hz
  have eq : ∑ j ∈ Finset.univ.erase i, B i j*x j= -x i := by linarith
  have bound : |∑ j ∈ Finset.univ.erase i, B i j*x j| ≤
      (∑ j ∈ Finset.univ.erase i, |B i j|)*|x i| := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |B i j*x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, (abs (B i j))*(abs (x i)) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (peak j) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [eq,abs_neg] at bound
  have strict := mul_lt_mul_of_pos_right small (abs_pos.mpr ne)
  linarith
end Strict97
