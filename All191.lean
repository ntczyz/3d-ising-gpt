import Tail191

/-! No unknown constants in the two scalar series bounds. -/
namespace All191
open Green191 Tilt191 Tail191 Finset
open scoped BigOperators
noncomputable section

theorem nonneg (u : ℕ → ℕ) (n : ℕ) : 0 ≤ term u n :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg link.2.2.1.le n)

theorem total (f v : ℕ → ℕ) (m : ℕ) (h : ∀ n, f n≤v n)
    (step : ∀ n, v (n+1)≤m*v n) (gm : (m:ℝ)*w < 1) :
    Summable (term f) ∧ part f ≤ ∑' i, term f i ∧
    (∑' i, term f i) ≤ part f+error m (v 96) := by
  have hw := link.2.2.1
  have gap := sub_pos.mpr gm
  have majorant (n : ℕ) : term f n ≤ term v n :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h n)) (pow_nonneg hw.le _)
  have ratio (n : ℕ) : term v (n+1) ≤ (m:ℝ)*w*term v n := by
    rw [term,term,pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (step n))
      (by positivity))
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)
  have ind (n : ℕ) (hn : 96≤n) :
      (∑ i ∈ range n,term f i)+ term v n/(1-m*w) ≤ part f+error m (v 96) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [sum_range_succ,add_assoc]
      apply le_trans _ ih
      apply add_le_add_left
      rw [le_div_iff gap, add_mul, div_mul_cancel₀ _ gap.ne']
      linarith only [ratio n,mul_le_mul_of_nonneg_right (majorant n) gap.le]
  have alln (n : ℕ) : (∑ i ∈ range n, term f i) ≤ part f+error m (v 96) := by
    by_cases q : 96≤n
    · exact le_trans (le_add_of_nonneg_right (div_nonneg (nonneg _ _) gap.le)) (ind n q)
    · apply le_trans _ (le_trans (le_add_of_nonneg_right
        (div_nonneg (nonneg _ _) gap.le)) (ind 96 le_rfl))
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => nonneg _ i)
  have u := summable_of_sum_range_le (nonneg f) alln
  exact ⟨u,sum_le_tsum _ (fun i _ => nonneg f i) u,
    le_of_tendsto u.hasSum.tendsto_sum_nat (Filter.eventually_of_forall alln)⟩

def N := g * ∑' i, term rowN i
def F := g^2 * ∑' i, term rowF i

theorem N_bound :
    Summable (term rowN) ∧ 111/100 ≤ N ∧ N ≤ 1117/1000 := by
  have a := total rowN rowN 432 (fun _ => le_rfl) N_step
    (by norm_num [w,Tilt191.a,b])
  have p := link.2.2.2.2.1
  exact ⟨a.1,le_trans Nlo (mul_le_mul_of_nonneg_left a.2.1 p.le),
    le_trans (mul_le_mul_of_nonneg_left a.2.2 p.le) Nhi⟩

theorem F_bound_total :
    Summable (term rowF) ∧ 0≤F ∧ F ≤ 436/100 := by
  have x := total rowF major 441 F_bound F_step (by norm_num [w,a,b])
  exact ⟨x.1,mul_nonneg (sq_nonneg _) (tsum_nonneg (nonneg rowF)),
    le_trans (mul_le_mul_of_nonneg_left x.2.2 (sq_nonneg _)) Fhi⟩

#print axioms total
#print axioms N_bound
#print axioms F_bound_total
end
end All191
