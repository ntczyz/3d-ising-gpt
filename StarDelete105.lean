import GraphSources105
import ThinPaths105
import Isolated105

namespace StarDelete105
open BigOperators Finset
noncomputable section
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

theorem padded (u : ℝ) (hu : 0≤u) (h1 : u≤1) (L : List ℝ)
    (sz : L.length≤6) (terms : ∀ t∈L, |t|≤u) : ThinPaths105.even L≤1+31*u^2 := by
  let zeros := List.replicate (6-L.length) (0:ℝ)
  have h := ThinPaths105.six_star u hu h1 (L++zeros) (by simp [zeros]; omega) (by
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact terms t h
    · have hz : t=0 := List.eq_of_mem_replicate h
      simpa [hz] using hu)
  simpa [ThinPaths105.even,ThinPaths105.plus,ThinPaths105.minus,zeros,List.map_append] using h

def weights (a b : I → V) (E : Finset I) (u : ℝ) (σ : V → Bool) :=
  E.prod (fun e => 1+u*(Incident102.sign (σ (a e))*Incident102.sign (σ (b e))))
def delete (a b : I → V) (v : V) (E : Finset I) := E.filter (fun e => a e≠v ∧ b e≠v)
def star (a b : I → V) (v : V) (E : Finset I) := E \ delete a b v E
def flip (v : V) : (V → Bool) ≃ (V → Bool) where
  toFun σ p := if p=v then !(σ p) else σ p
  invFun σ p := if p=v then !(σ p) else σ p
  left_inv σ := by funext p; by_cases h : p=v <;> simp [h]
  right_inv σ := by funext p; by_cases h : p=v <;> simp [h]

theorem pointwise (a b : I → V) (v : V) (E : Finset I) (u : ℝ) (hu : 0≤u) (h1 : u≤1)
    (loops : ∀ e∈E,a e≠b e) (sz : (star a b v E).card≤6) (σ : V → Bool) :
    weights a b E u σ+weights a b E u (flip v σ) ≤
      2*(1+31*u^2)*weights a b (delete a b v E) u σ := by
  classical
  let D := delete a b v E
  let S := star a b v E
  let t (e : I) := u*(Incident102.sign (σ (a e))*Incident102.sign (σ (b e)))
  have td (e : I) (he : e∈D) :
      u*(Incident102.sign (flip v σ (a e))*Incident102.sign (flip v σ (b e)))=t e := by
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp he
    simp [flip,t,ha,hb]
  have ts (e : I) (he : e∈S) :
      u*(Incident102.sign (flip v σ (a e))*Incident102.sign (flip v σ (b e)))= -t e := by
    have hh := Finset.mem_sdiff.mp he
    have ab := loops e hh.1
    by_cases ha : a e=v <;> by_cases hb : b e=v
    · exact (ab (ha.trans hb.symm)).elim
    · cases hσ : σ v <;> simp [flip,t,ha,hb,hσ,Incident102.sign] <;> split_ifs <;> simp
    · cases hσ : σ v <;> simp [flip,t,ha,hb,hσ,Incident102.sign]
    · exact (hh.2 (Finset.mem_filter.mpr ⟨hh.1,ha,hb⟩)).elim
  have abs_t (e) : |t e|≤u := by
    cases h : σ (a e) <;> cases h' : σ (b e) <;> simp [t,Incident102.sign,h,h',abs_of_nonneg hu]
  let L := S.toList.map t
  have h := padded u hu h1 L (by simpa [L,S] using sz) (by
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact abs_t e)
  have dp : 0≤D.prod (fun e => 1+t e) := Finset.prod_nonneg (fun e _ => by
    have lb := (abs_le.mp (abs_t e)).1
    linarith)
  have divided (f : I → ℝ) :
      E.prod f = S.prod f * D.prod f := (Finset.prod_sdiff (Finset.filter_subset _ _) : _).symm
  unfold ThinPaths105.even ThinPaths105.plus ThinPaths105.minus at h
  simp only [L,List.map_map,Function.comp_apply,Finset.prod_to_list] at h
  unfold weights
  rw [divided,divided]
  have flipD : D.prod (fun e => 1+u*(Incident102.sign (flip v σ (a e))*Incident102.sign (flip v σ (b e))))=
      D.prod (fun e => 1+t e) := Finset.prod_congr rfl (fun e he => by rw [td e he])
  have flipS : S.prod (fun e => 1+u*(Incident102.sign (flip v σ (a e))*Incident102.sign (flip v σ (b e))))=
      S.prod (fun e => 1-t e) := Finset.prod_congr rfl (fun e he => by rw [ts e he,sub_eq_add_neg])
  rw [flipD,flipS]
  apply le_trans (le_of_eq (add_mul _ _ _).symm)
  apply mul_le_mul_of_nonneg_right _ dp
  linarith only [h]

def vac [Fintype V] (a b : I → V) (E : Finset I) (u : ℝ) :=
  GraphSources105.source E a b u (fun _ => 0)

theorem sum_weights [Fintype V] (a b : I → V) (E : Finset I) (u : ℝ) :
    (∑ σ : V → Bool,weights a b E u σ)=(2:ℝ)^Fintype.card V*vac a b E u := by
  simpa [GraphSources105.raw,GraphSources105.chi,weights,vac,add_comm] using
    GraphSources105.expansion E a b u (fun _ => 0)

theorem one_vertex [Fintype V] (a b : I → V) (v : V) (E : Finset I) (u : ℝ)
    (hu : 0≤u) (h1 : u≤1) (loops : ∀ e∈E,a e≠b e) (sz : (star a b v E).card≤6) :
    vac a b E u ≤ (1+31*u^2)*vac a b (delete a b v E) u := by
  have bound := Finset.sum_le_sum (fun σ (_ : σ∈Finset.univ) => pointwise a b v E u hu h1 loops sz σ)
  rw [Finset.sum_add_distrib,(flip v).sum_comp (weights a b E u),←Finset.mul_sum,
    sum_weights,sum_weights] at bound
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^Fintype.card V) _ (by positivity)
  linarith only [bound]

def trim (a b : I → V) (T : Finset V) (E : Finset I) :=
  E.filter (fun e => a e∉T ∧ b e∉T)

theorem star_mono (a b : I → V) (v : V) {E F : Finset I} (h : E⊆F) :
    star a b v E ⊆ star a b v F := by
  intro e he
  simp only [star,delete,Finset.mem_sdiff,Finset.mem_filter] at *
  exact ⟨h he.1,fun q => he.2 ⟨he.1,q.2⟩⟩

theorem many [Fintype V] (a b : I → V) (E : Finset I) (u : ℝ) (hu : 0≤u) (h1 : u≤1)
    (loops : ∀ e∈E,a e≠b e) (sz : ∀ v,(star a b v E).card≤6) (T : Finset V) :
    vac a b E u ≤ (1+31*u^2)^T.card*vac a b (trim a b T E) u := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [trim]
  | @insert v T hv ih =>
    have sub : trim a b T E ⊆ E := Finset.filter_subset _ _
    have h := one_vertex a b v (trim a b T E) u hu h1 (fun e he => loops e (sub he))
      ((Finset.card_le_card (star_mono a b v sub)).trans (sz v))
    have eq : delete a b v (trim a b T E) = trim a b (insert v T) E := by
      ext e
      simp [delete,trim]; tauto
    rw [eq] at h
    rw [Finset.card_insert_of_not_mem hv,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left h (by positivity))

def vertices [Fintype V] (a b : I → V) (x : V) (P : Finset I) : Finset V := by
  classical
  exact Finset.univ.filter (Isolated105.Reach a b P x)

theorem lower [Fintype V] (a b : I → V) (E : Finset I) (x y : V) (K : ℝ)
    (hu : 0≤Real.tanh K) (h1 : Real.tanh K≤1) (loops : ∀ e∈E,a e≠b e)
    (sz : ∀ v,(star a b v E).card≤6) (F : Finset (Finset I))
    (sub : ∀ p∈F,p⊆E) (rooted : ∀ p∈F, Isolated105.Rooted a b p x)
    (src : ∀ p∈F, SourceTrail105.Valid a b p x y) (L : ℕ)
    (lengths : ∀ p∈F,(vertices a b x p).card≤L) :
    (∑ p∈F,(Real.tanh K)^p.card)/(1+31*(Real.tanh K)^2)^L ≤
      GraphSources105.gibbs E a b K (GraphSources105.ends x y)/GraphSources105.gibbs E a b K (fun _ => 0) := by
  classical
  let c := 1+31*(Real.tanh K)^2
  have hc : 1≤c := by dsimp [c]; nlinarith [sq_nonneg (Real.tanh K)]
  have hcpos : 0<c := zero_lt_one.trans_le hc
  rw [div_eq_inv_mul]
  apply Isolated105.gibbs_lower a b E x y K _ hu F sub rooted src
  intro p hp
  have h := many a b E _ hu h1 loops sz (vertices a b x p)
  have eq : trim a b (vertices a b x p) E=Isolated105.away a b E p x := by
    ext e
    simp [trim,vertices,Isolated105.away]
  rw [eq] at h
  have pow : c^(vertices a b x p).card ≤ c^L := pow_le_pow_right hc (lengths p hp)
  have non : 0 ≤ vac a b (Isolated105.away a b E p x) (Real.tanh K) :=
    zero_le_one.trans (GraphSources105.vacuum_ge_one _ _ _ _ hu)
  have final := h.trans (mul_le_mul_of_nonneg_right pow non)
  change (c^L)⁻¹*vac a b E (Real.tanh K) ≤ vac a b (Isolated105.away a b E p x) (Real.tanh K)
  rw [←div_eq_inv_mul]
  exact (div_le_iff (pow_pos hcpos L)).2 (by simpa only [mul_comm] using final)

end
end StarDelete105

