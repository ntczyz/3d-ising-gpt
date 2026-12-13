import Mixed179Section
namespace Mixed179
open Growth148 MovingPole148 Stride174 Filter PowerSeries
open Speed178 (Band slower slower_jet)
noncomputable section
variable {a b : ℕ → ℝ} {w r : ℕ}
variable {l u v z : ℝ}

theorem fast_even (h : Band b l u) :
    ∃ c : ℝ, 0<c ∧ ∃ M : ℕ, ∀ n ≥ M, c*(n:ℝ)^3 ≤ Real.log (b (2*n)) := by
  have neg := Real.log_neg h.up h.small
  obtain ⟨c,hc,lt⟩ := exists_between (show 0 < -Real.log u/6 by linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.low _ lt)
  refine ⟨c,hc,M,fun n hn => ?_⟩
  exact (hM n hn).trans (Real.log_le_log (h.moment.pos n) (h.moment.mono (by omega)))

theorem band_slow (ha : Band a l u) (hb : Band b v z) (h : u<v) (j : ℕ) :
    slower a (jets b (fun i : ℕ => i) j) := by
  have gg := Real.log_lt_log ha.up h
  have fa := Real.log_neg ha.up ha.small
  obtain ⟨B,hB,b1⟩ := exists_between (show -Real.log v/6 < -Real.log u/6 by linarith)
  obtain ⟨A,a1,hA⟩ := exists_between (show max B 0 < -Real.log u/6 from
    max_lt b1 (by linarith))
  obtain ⟨M,hm⟩ := eventually_atTop.1 ((ha.low A hA).and (hb.high B hB))
  exact slower_jet ((le_max_right B 0).trans_lt a1) ((le_max_left B 0).trans_lt a1)
    ha.moment hb.moment M (fun i hi => (hm i hi).1)
    (fun i hi => (hm i hi).2) _ j

theorem section_slow (ha : Band a l u) (h : Moment b)
    (hb : Band (envelope b w) v z) (lt : u<v) (i : Idx w r) :
    slower a (sectionJet b w r i) := by
  intro L
  obtain ⟨D,pd,bd⟩ := band_slow ha hb lt i.2.val L
  refine ⟨D*b w,mul_pos pd (h.pos _),fun n => ?_⟩
  have eq := bd n
  rw [jets,coeff_mk,abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _)
    (hb.moment.pos n).le)] at eq
  rw [sectionJet,coeff_mk,abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _)
    (h.pos _).le)]
  calc
    _ ≤ (n:ℝ)^i.2.val * b (top w n) :=
      mul_le_mul_of_nonneg_left (h.mono (Nat.add_le_add_left
        (Nat.le_of_lt_succ i.1.isLt) _)) (by positivity)
    _ = ((n:ℝ)^i.2.val * envelope b w n) * b w := by
      rw [mul_assoc,envelope,div_mul_cancel₀ _ (h.pos w).ne']
    _ ≤ (D*a (n-L))*b w := mul_le_mul_of_nonneg_right eq (h.pos _).le
    _ = _ := by ring

structure Bundle {I : Type} (v : ℝ) (f : I → Series) : Prop where
  limit : ∀ {a : ℕ → ℝ} {l u : ℝ}, Band a l u → u<v → ∀ i,slower a (f i)
  free : ∀ p : Relation I, bounded p → ∀ c : I → ℝ,
    ev (fun i => PowerSeries.C ℝ (c i)) p ≠ 0 → ev f p ≠ 0

theorem empty (v : ℝ) : Bundle v (fun i : Empty => i.elim) := by
  constructor
  · intro _ _ _ _ _ i
    exact i.elim
  · intro p _ c hz
    have e : (fun i : Empty => i.elim : Empty → Series) = (fun i => PowerSeries.C ℝ (c i)) :=
      funext (fun i => i.elim)
    rw [e]
    exact hz

#print axioms fast_even
#print axioms band_slow
#print axioms section_slow
#print axioms empty
end
end Mixed179
