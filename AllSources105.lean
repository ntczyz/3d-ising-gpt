import StarCancel105
namespace AllSources105
open Sparse57 (Point)
open Incident102 (Edge tip)
open CoreGeometry105 (level)
open GraphSources105 CoreBox105 GibbsMono105 Filter
noncomputable section
structure A where
  carrier : Finset Point
  pow : Point → ℕ
  root : level 0 0∈carrier
  off : ∀ x,x∉carrier → pow x=0

def box (D : Finset Point) (s : A) (K : ℝ) :=
  if h : s.carrier⊆D then
    let f := retract D ⟨level 0 0,h s.root⟩
    corr (induced D) (fun e => f e.1) (fun e => f (tip e)) K (fun v => s.pow v.val)
  else 0
def C (K : ℝ) (s : A) := ⨆ D,box D s K

theorem bound (D : Finset Point) (s : A) (K : ℝ) (hk : 0≤K) :
    0≤box D s K ∧ box D s K≤1 := by
  unfold box; split_ifs
  · exact bounds _ _ _ _ hk _
  · norm_num
theorem grow (s : A) (K : ℝ) (hk : 0≤K) : Monotone (fun D => box D s K) := by
  intro D F sub
  by_cases hD : s.carrier⊆D
  · have hF := hD.trans sub
    let x : D := ⟨level 0 0,hD s.root⟩
    let f := retract D x
    let g := retract F ⟨level 0 0,hF s.root⟩
    let j : D ↪ F := ⟨fun v => ⟨v.val,sub v.property⟩,fun _ _ h => Subtype.ext (congrArg (fun v : F => v.val) h)⟩
    have inside' (p : Point) (hp : p∈D) : j (f p)=g p := Subtype.ext ((inside x hp).trans (inside _ (sub hp)).symm)
    have edges : induced D ⊆ induced F := fun e he => (induced_spec F e).2
      ⟨sub ((induced_spec D e).1 he).1,sub ((induced_spec D e).1 he).2⟩
    have emb : corr (induced D) (fun e => f e.1) (fun e => f (tip e)) K (fun v => s.pow v.val)=
        corr (induced D) (fun e => g e.1) (fun e => g (tip e)) K (fun v => s.pow v.val) := by
      simp only [corr,exact_correlation]
      congr 1
      · apply source_embed _ _ _ _ _ j (fun e he => inside' _ ((induced_spec D e).1 he).1)
          (fun e he => inside' _ ((induced_spec D e).1 he).2) (fun v : D => s.pow v.val) (fun v : F => s.pow v.val) (fun _ => rfl)
        intro w hw
        exact s.off _ (fun h => hw ⟨⟨w.val,hD h⟩,Subtype.ext rfl⟩)
      · exact source_embed _ _ _ _ _ j (fun e he => inside' _ ((induced_spec D e).1 he).1)
          (fun e he => inside' _ ((induced_spec D e).1 he).2) _ _ (fun _ => rfl) (fun _ _ => rfl) _
    simpa only [box,dif_pos hD,dif_pos hF] using emb.le.trans (monotone _ _ K hk _ edges)
  · change box D s K ≤ box F s K
    rw [show box D s K=0 by simp [box,hD]]; exact (bound _ _ _ hk).1

theorem limit (s : A) (K : ℝ) (hk : 0≤K) : Tendsto (fun D => box D s K) atTop (nhds (C K s)) := by
  exact tendsto_atTop_ciSup (grow s K hk) ⟨1,fun _ ⟨D,e⟩ => e ▸ (bound D s K hk).2⟩
theorem Cbound (s : A) (K : ℝ) (hk : 0≤K) : |C K s|≤1 := by
  rw [abs_of_nonneg (ge_of_tendsto (limit s K hk) (eventually_of_forall (fun D => (bound D s K hk).1)))]
  exact le_of_tendsto' (limit s K hk) (fun D => (bound D s K hk).2)

def axis (d : ℕ) : A where
  carrier := footprint d
  pow := ends (level 0 0) (level d 0)
  root := by simp [footprint]
  off := by intro x h; have n : x≠level 0 0 := fun e => h (by simp [e,footprint])
            have m : x≠level d 0 := fun e => h (by simp [e,footprint])
            simp [ends,n,m]

theorem axial (d : ℕ) (K : ℝ) : C K (axis d)=FreeState105.correlation K d := by
  unfold C FreeState105.correlation
  apply congrArg iSup
  funext D
  dsimp only [box,PhysicalScale105.box,axis]
  split_ifs with h
  · unfold corr
    congr 2
    funext v
    let f := retract D ⟨level 0 0,h (by simp [footprint])⟩
    have e (p : Point) (hp : p∈D) : v=f p ↔ v.val=p := by
      exact Subtype.ext_iff.trans (by rw [show (f p).val=p from inside _ hp])
    change ends (level 0 0) (level d 0) v.val=ends (f (level 0 0)) (f (level d 0)) v
    simp only [ends,e (level 0 0) (h (by simp [footprint])),e (level d 0) (h (by simp [footprint]))]
  · rfl
end
end AllSources105
