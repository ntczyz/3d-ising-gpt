import Average203
namespace Average203
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]

theorem along (L : List I) (s : Finset I) (u : ℝ) (hu : 0≤u) (hu' : u≤1)
    (f : ℝ → F I) (d : F I) (C : I → F I)
    (hd : ∀ b, HasDerivAt (fun v => f v b) (d b) u)
    (cp : ∀ i ∈ L,∀ b,0≤C i b)
    (step : ∀ i ∈ L,∀ b,f u (insert i b)-f u b≤C i b) :
    ∃ a, HasDerivAt (fun v => avg L v (f v) s) a u ∧
      (1-u)*a≤avg L u (fun b => (1-u)*d b+total L C b) s := by
  induction L generalizing s with
  | nil => exact ⟨d s,hd s,by simp [avg,total]⟩
  | cons i L ih =>
    have tail (r : Finset I) := ih r (fun j hj => cp j (by simp [hj])) (fun j hj => step j (by simp [hj]))
    obtain ⟨a,ha,h⟩ := tail s
    obtain ⟨b,hb,k⟩ := tail (insert i s)
    have id := hasDerivAt_id' u
    have dz := (((hasDerivAt_const u (1:ℝ)).sub id).mul ha).add (id.mul hb)
    refine ⟨_,dz,?_⟩
    have inc : avg L u (f u) (insert i s) - avg L u (f u) s ≤ avg L u (C i) s := by
      rw [insert_avg,←avg_sub]
      exact avg_mono L u s _ _ hu hu' (step i (by simp))
    have pos : 0≤avg L u (C i) (insert i s) := by
      have r := avg_mono L u (insert i s) (fun _ => 0) (C i) hu hu' (cp i (by simp))
      rwa [avg_const] at r
    have e : (fun r => (1-u)*d r+total (i::L) C r) =
        (fun r => (1-u)*d r+total L C r+C i r) := by
      funext r
      rw [total]
      ring
    rw [e,avg,avg_add L u s _ (C i),avg_add L u (insert i s) _ (C i)]
    have pu := sub_nonneg.mpr hu'
    linarith only [mul_le_mul_of_nonneg_left h pu,mul_le_mul_of_nonneg_left k hu,
      mul_le_mul_of_nonneg_left inc pu,mul_nonneg hu pos]

theorem dominate (L : List I) (s : Finset I) (u : ℝ) (hu : 0<u) (hu' : u<1)
    (f : ℝ → F I) (d : ℝ → F I) (C : ℝ → I → F I)
    (hd : ∀ v ∈ Set.Icc 0 u,∀ b,HasDerivAt (fun x => f x b) (d v b) v)
    (cp : ∀ v ∈ Set.Icc 0 u,∀ i ∈ L,∀ b,0≤C v i b)
    (step : ∀ v ∈ Set.Icc 0 u,∀ i ∈ L,∀ b,f v (insert i b)-f v b≤C v i b)
    (balance : ∀ v ∈ Set.Icc 0 u,∀ b,(1-v)*d v b+total L (C v) b≤0) :
    avg L u (f u) s ≤ f 0 s := by
  let g := fun v => avg L v (f v) s
  have local_bound (v : ℝ) (hv : v ∈ Set.Icc 0 u) :
      HasDerivAt g (deriv g v) v ∧ deriv g v≤0 := by
    have p := lt_of_le_of_lt hv.2 hu'
    obtain ⟨a,ha,e⟩ := along L s v hv.1 p.le f (d v) (C v) (hd v hv) (cp v hv) (step v hv)
    change HasDerivAt g a v at ha
    rw [ha.deriv]
    have h := avg_mono L v s _ (fun _ => 0) hv.1 p.le (balance v hv)
    rw [avg_const] at h
    exact ⟨ha,nonpos_of_mul_nonpos_right (e.trans h) (sub_pos.mpr p)⟩
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope g (deriv g) hu
    (fun x hx => (local_bound x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (local_bound x (Set.Ioo_subset_Icc_self hx)).1)
  have v := (local_bound x (Set.Ioo_subset_Icc_self hx)).2
  rw [e,div_le_iff (sub_pos.mpr hu),zero_mul] at v
  change avg L u (f u) s - avg L 0 (f 0) s≤0 at v
  rwa [empty_prob,sub_nonpos] at v

#print axioms along
#print axioms dominate
end
end Average203
