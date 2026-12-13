import Scale177Moment
namespace Scale177
open InverseLimit148 Filter
open scoped Topology
noncomputable section

theorem force_zero {D C : ℝ} (le : ∀ j : ℕ, (j:ℝ)*D ≤ C) : D ≤ 0 := by
  by_contra! pos
  obtain ⟨j,hj⟩ := exists_nat_gt (C/D)
  exact not_lt.mpr (le j) ((div_lt_iff pos).mp hj)

theorem uniqueness (μ ν : ℕ → Spectrum) {A : ℝ} (p : 0<A) (N : ℕ)
    (agree : ∀ k ≥ N,Tendsto (fun l => moment (μ l) k - A*moment (ν l) k) atTop (𝓝 0))
    (k r : ℕ) {b c p₁ p₂ : ℝ}
    (hb : Tendsto (fun l => actual (μ l) k r) atTop (𝓝 b))
    (hc : Tendsto (fun l => actual (ν l) k r) atTop (𝓝 c))
    (hm : Tendsto (fun l => invMoment (μ l) (N+r+1)) atTop (𝓝 p₁))
    (hn : Tendsto (fun l => invMoment (ν l) (N+r+1)) atTop (𝓝 p₂)) :
    b = A*c := by
  have a (j : ℕ) : Tendsto (fun l => trial (μ l) N j k r - A*trial (ν l) N j k r)
      atTop (𝓝 0) := power_agree agree j (N+r) (N+k) (by omega)
  have t (j : ℕ) : Tendsto (fun l => (j:ℝ)*((actual (μ l) k r - A*actual (ν l) k r)
      - (trial (μ l) N j k r - A*trial (ν l) N j k r))) atTop (𝓝 ((j:ℝ)*(b-A*c))) := by
    simpa only [sub_zero] using ((hb.sub (hc.const_mul A)).sub (a j)).const_mul (j:ℝ)
  apply le_antisymm
  · apply sub_nonpos.mp
    apply force_zero (C:=((N+r:ℕ):ℝ)*p₁)
    intro j
    apply le_of_tendsto_of_tendsto' (t j) (hm.const_mul _)
    intro l
    have x := (bound (μ l) N j k r).2
    have y := mul_nonneg (mul_nonneg (Nat.cast_nonneg j) p.le)
      (bound (ν l) N j k r).1
    linarith only [x,y]
  · apply sub_nonpos.mp
    apply force_zero (C:=A*(((N+r:ℕ):ℝ)*p₂))
    intro j
    rw [←neg_sub b, mul_neg]
    apply le_of_tendsto_of_tendsto' (t j).neg ((hn.const_mul _).const_mul A)
    intro l
    have y := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (bound (μ l) N j k r).1
    have x := mul_le_mul_of_nonneg_left (bound (ν l) N j k r).2 p.le
    linarith only [x,y]

structure Data where
  spec : ℕ → Spectrum
  c : ℕ → ℝ
  b : ℕ → ℝ
  hc : ∀ j,Tendsto (fun l => moment (spec l) j) atTop (𝓝 (c j))
  hb : ∀ j,Tendsto (fun l => invMoment (spec l) j) atTop (𝓝 (b j))

theorem all_moments (F T : Data) (d : ℕ) {A : ℝ} (p : 0<A)
    (N : ℕ) (eq : ∀ j ≥ N, F.c (d*j)=A*T.c j) :
    (∀ j, F.c (d*j)=A*T.c j) ∧ (∀ j, F.b (d*j)=A*T.b j) := by
  let μ := fun l => stretch d (F.spec l)
  have fc (j : ℕ) : Tendsto (fun l => moment (μ l) j) atTop (𝓝 (F.c (d*j))) := by
    simp only [μ,pos_stretch]
    exact F.hc _
  have fb (j : ℕ) : Tendsto (fun l => invMoment (μ l) j) atTop (𝓝 (F.b (d*j))) := by
    simp only [μ,inv_stretch]
    exact F.hb _
  have h (j : ℕ) (hj : j≥N) :
      Tendsto (fun l => moment (μ l) j - A*moment (T.spec l) j) atTop (𝓝 0) := by
    simpa only [eq j hj,sub_self] using (fc j).sub ((T.hc j).const_mul A)
  constructor
  · intro j
    refine uniqueness μ T.spec p N h j 0 ?_ ?_ (fb _) (T.hb _)
    · simpa only [actual,moment,pow_zero,mul_one] using fc j
    · simpa only [actual,moment,pow_zero,mul_one] using T.hc j
  · intro j
    refine uniqueness μ T.spec p N h 0 j ?_ ?_ (fb _) (T.hb _)
    · simpa only [actual,invMoment,pow_zero,one_mul] using fb j
    · simpa only [actual,invMoment,pow_zero,one_mul] using T.hb j

#print axioms uniqueness
#print axioms all_moments
end
end Scale177
