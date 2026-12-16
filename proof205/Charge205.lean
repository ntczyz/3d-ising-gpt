import Budget205

namespace Stack205
open Finset Real Filter
open scoped BigOperators Topology
noncomputable section

/-- Apply separately to ordered log words with fixed length, total costs
    and connected union, up to translation. The i-th permutation swaps
    factor 0 with factor i. -/
theorem charge_denominator {l m : ℕ} {T : Type*} [Fintype T]
    (b : T → Fin (l+1) → ℕ) (u : T → ℤ) (tot : ∀ x, ∑ i, b x i = m)
    (swap : Fin (l+1) → T ≃ T) (same : ∀ i x, u (swap i x) = u x)
    (read : ∀ i x, b (swap i x) 0 = b x i) :
    (m:ℤ)*(∑ x, u x) = ((l+1:ℕ):ℤ)*(∑ x, (b x 0:ℤ)*u x) := by
  have eq (i : Fin (l+1)) :
      ∑ x, (b x i:ℤ)*u x = ∑ x, (b x 0:ℤ)*u x := by
    apply Fintype.sum_equiv (swap i)
    intro x
    rw [read,same]
  calc
    _ = ∑ x, ∑ i, (b x i:ℤ)*u x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [←sum_mul,←Nat.cast_sum,tot]
    _ = _ := by
      rw [sum_comm]
      simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

variable {F : Type*} [NormedField F]

lemma strong_sum (strong : ∀ a b : F, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (v : ℕ → F) (N : ℕ) (small : ∀ k < N, ‖v k‖ < 1) :
    ‖∑ k ∈ range N, v k‖ < 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    exact (strong _ _).trans_lt
      (max_lt (ih (fun k hk => small k (by omega))) (small n (by omega)))

theorem unit_dominates (strong : ∀ a b : F, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (v : ℕ → F) (N : ℕ) (small : ∀ k < N, ‖v k‖ < 1) :
    ‖(1:F)+∑ k ∈ range N, v k‖ = 1 := by
  let t := ∑ k ∈ range N, v k
  have low : ‖t‖ < 1 := strong_sum strong v N small
  have upper := strong 1 t
  rw [norm_one,max_eq_left low.le] at upper
  apply le_antisymm upper
  by_contra! h
  have g := strong (1+t) (-t)
  rw [add_neg_cancel_right,norm_one,norm_neg] at g
  exact (max_lt h low).not_le g

theorem ultrametric_rim (strong : ∀ a b : F, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {q : ℝ} (hq : 1 < q) (v : ℕ → ℕ → F)
    (near : ∀ r k : ℕ, 0 < k → k < r → ‖v r k‖ ≤ (1/q)^k)
    (far : ∀ r k : ℕ, 0 < k → r ≤ k → ‖v r k‖ ≤ 2*(r:ℝ)*(1/q)^k) :
    ∀ᶠ r : ℕ in atTop, ‖(1:F) + ∑ i ∈ range (r^2), v r (i+1)‖ = 1 := by
  have hp : 0 < 1/q := one_div_pos.mpr (by linarith)
  have hu : 1/q < 1 := (div_lt_one (by linarith)).mpr hq
  have z := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hp.le hu).const_mul 2
  rw [mul_zero] at z
  filter_upwards [z.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr
  rw [pow_one,←mul_assoc] at hr
  apply unit_dominates strong (fun i => v r (i+1))
  intro i _
  by_cases e : i+1 < r
  · exact (near r (i+1) (by omega) e).trans_lt
      (pow_lt_one hp.le hu (by omega))
  · exact (far r (i+1) (by omega) (by omega)).trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hp.le hu.le (by omega : r ≤ i+1)) (by positivity)) hr)

#print axioms charge_denominator
#print axioms unit_dominates
#print axioms ultrametric_rim
end
end Stack205
