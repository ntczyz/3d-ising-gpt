import OrbitPeak149

/-! Only a resolution of the *one* positive probe by ordinary transfer modes
    is needed. The probe need not have a component in every mode. -/
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace OrbitPeak149
variable {I J : Type*} [Fintype I] [Fintype J]
variable {P : I → I → ℝ} {r s : ℝ} {u v : I → ℝ}
theorem sign_change (h : Mode P s v) : Mode P s (fun i => -v i) := by
  intro i
  simpa only [act,mul_neg,sum_neg_distrib] using congrArg Neg.neg (h i)

theorem compare (hp : ∀ i j, 0 ≤ P i j)
    (hu : Mode P r u) (pos : ∀ i, 0 < u i) (hv : Mode P s v) (nz : ∃ i, v i ≠ 0) : s ≤ r := by
  obtain ⟨i,hi⟩ := nz
  rcases lt_or_gt_of_ne hi with g | g
  · exact dominate hp hu pos (sign_change hv) ⟨i,neg_pos.mpr g⟩
  · exact dominate hp hu pos hv ⟨i,g⟩

theorem witness (h : Connected P) (hp : ∀ i j, 0 ≤ P i j)
    (S : Finset ℝ) (f : ℝ → I → ℝ)
    (hf : ∀ z ∈ S, Mode P z (f z)) (hz : ∀ z ∈ S, 0 < z)
    (test : ∀ i, 0 < ∑ z ∈ S, f z i) (bound : ∀ z ∈ S, z ≤ s)
    (hv : Mode P s v) (nz : ∃ i, v i ≠ 0) :
    s ∈ S ∧ (∀ i, 0 < f s i) ∧ (∃ c : ℝ, c ≠ 0 ∧ ∀ i, v i=c*f s i) := by
  classical
  obtain ⟨a,ha⟩ := nz
  let A := S.filter fun z => ∃ i, f z i ≠ 0
  have tst (i : I) : 0 < ∑ z ∈ A, f z i := by
    rw [sum_subset (filter_subset _ _) (f:=fun z => f z i) (by
      intro z hz hn
      by_contra nz
      exact hn (mem_filter.mpr ⟨hz,i,nz⟩))]
    exact test i
  have an : A.Nonempty := by
    by_contra e
    have k := tst a
    rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at k
    exact lt_irrefl _ k
  obtain ⟨b,hb,top⟩ := exists_max_image A id an
  have sub : A ⊆ S := filter_subset _ _
  have pos := extract h hp A f (fun z h => hf z (sub h)) (fun z h => hz z (sub h))
    tst hb top (mem_filter.mp hb).2
  have eq := le_antisymm (bound b (sub hb)) (compare hp (hf b (sub hb)) pos hv ⟨a,ha⟩)
  subst b
  obtain ⟨c,hc⟩ := simple h hp (hf s (sub hb)) pos hv a
  exact ⟨sub hb,pos,c,fun e => ha (by rw [hc,e,zero_mul]),hc⟩

/-- Intertwining against one ordinary left eigenvector; T may include its scalar. -/
def project (W : I → J → ℝ) (a : J → ℝ) (i : I) : ℝ := ∑ k, a k * W i k
def Link (P : I → I → ℝ) (T : J → J → ℝ) (W : I → J → ℝ) :=
  ∀ i k, ∑ j, P i j * W j k = ∑ l, T k l * W i l

theorem map_mode {T : J → J → ℝ} {W : I → J → ℝ} {a : J → ℝ}
    (h : Link P T W) (ha : Mode (fun i j => T j i) r a) :
    Mode P r (project W a) := by
  intro i
  simp only [act,project,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ k, a k * (∑ j, P i j * W j k) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [h i,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [←mul_assoc, ←ha l]
      simp only [act,sum_mul]
      apply sum_congr rfl
      intro k _
      ring

theorem readout {T : J → J → ℝ} {W : I → J → ℝ} {a : J → ℝ}
    (h : Connected P) (hp : ∀ i j, 0 ≤ P i j) (l : Link P T W)
    (S : Finset ℝ) (f : ℝ → J → ℝ)
    (hf : ∀ z ∈ S, Mode (fun i j => T j i) z (f z)) (hz : ∀ z ∈ S, 0 < z)
    (x : J) (pos : ∀ i, 0 < W i x)
    (split : ∀ i, ∑ z ∈ S, project W (f z) i = W i x)
    (bound : ∀ z ∈ S, z ≤ s)
    (ha : Mode (fun i j => T j i) s a) (nz : ∃ i, project W a i ≠ 0) :
    (∀ i, 0 < project W (f s) i) ∧ (∀ i, project W a i ≠ 0) ∧
    (∀ r v, Mode P r v → (∃ i, v i ≠ 0) → r ≤ s) := by
  have m : ∀ z ∈ S, Mode P z (project W (f z)) := fun z k => map_mode l (hf z k)
  obtain ⟨hs,p,c,c₀,v⟩ := witness h hp S (fun z => project W (f z)) m hz
     (fun i => by rw [split]; exact pos i) bound (map_mode l ha) nz
  refine ⟨p,?_,fun _ _ mode ne => compare hp (m s hs) p mode ne⟩
  intro i
  rw [v i]
  exact mul_ne_zero c₀ (p i).ne'

#print axioms map_mode
#print axioms witness
#print axioms readout
end OrbitPeak149

