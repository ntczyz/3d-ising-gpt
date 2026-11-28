import GibbsMono105
namespace FreeState105
open GraphSources105 CoreBox105 PhysicalScale105 GibbsMono105
open CoreGeometry105 (level)
open Sparse57 (Point)
open Incident102 (Edge tip)
open Filter
open scoped Topology
noncomputable section

theorem box_bounds (D : Finset Point) (d : ℕ) (K : ℝ) (hk : 0≤K) :
    0≤box D d K ∧ box D d K≤1 := by
  unfold box
  split_ifs
  · exact bounds _ _ _ _ hk _
  · norm_num

theorem grow (d : ℕ) (K : ℝ) (hk : 0≤K) : Monotone (fun D => box D d K) := by
  intro D F sub
  by_cases hD : footprint d⊆D
  · have hF := hD.trans sub
    let x : D := ⟨level 0 0,hD (by simp [footprint])⟩
    let f := retract D x
    let g := retract F ⟨level 0 0,hF (by simp [footprint])⟩
    let j : D ↪ F := ⟨fun v => ⟨v.val,sub v.property⟩,fun _ _ h => Subtype.ext (congrArg (fun v : F => v.val) h)⟩
    have inside' (p : Point) (hp : p∈D) : j (f p)=g p := Subtype.ext ((inside x hp).trans (inside _ (sub hp)).symm)
    have edges : induced D ⊆ induced F := by
      intro e he
      obtain ⟨a,b⟩ := (induced_spec D e).1 he
      exact (induced_spec F e).2 ⟨sub a,sub b⟩
    have e := corr_embed (induced D) (fun e => f e.1) (fun e => f (tip e))
      (fun e => g e.1) (fun e => g (tip e)) j
      (fun e he => inside' _ ((induced_spec D e).1 he).1)
      (fun e he => inside' _ ((induced_spec D e).1 he).2)
      K (f (level 0 0)) (f (level d 0))
    rw [inside' _ x.property,inside' _ (hD (by simp [footprint]))] at e
    simpa only [box,dif_pos hD,dif_pos hF] using e.le.trans (monotone _ _ K hk _ edges)
  · change box D d K ≤ box F d K
    rw [show box D d K=0 by simp [box,hD]]
    exact (box_bounds _ _ _ hk).1

def correlation (K : ℝ) (d : ℕ) := ⨆ D : Finset Point,box D d K

theorem exists_free (K : ℝ) (hk : 0≤K) (d : ℕ) : BoxLimit d K (correlation K d) := by
  apply tendsto_atTop_ciSup (grow d K hk)
  exact ⟨1,fun _ ⟨D,eq⟩ => eq ▸ (box_bounds D d K hk).2⟩

theorem obstruction (m : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
    ¬ ∃ (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ),
    ∀ d,correlation K d=TransferLimit104.propagate m T a b d := by
  apply Interval105.interval
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with K h
  exact exists_free K (le_of_lt h)

end
end FreeState105

#print axioms FreeState105.obstruction
