import CatalogValue131
import TripodFamily131

namespace CutCount131
open Sparse57 (Point)
open Incident102 (Edge tip)
open AnimalSize131 FiberSize131 Place131
open scoped BigOperators
noncomputable section

def edges (s : Finset Point) : Finset Edge :=
  (s ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun e => tip e∈s)
def index (e : Edge) : Fin 3 × ℤ := (e.2,axis e.2 e.1)

theorem edge_mem (s : Finset Point) (e : Edge) : e∈edges s ↔ e.1∈s ∧ tip e∈s := by
  simp [edges]
theorem edges_mono {s t : Finset Point} (h : s⊆t) : edges s⊆edges t := by
  intro e he
  obtain ⟨l,r⟩ := (edge_mem s e).mp he
  exact (edge_mem t e).mpr ⟨h l,h r⟩

theorem tree_bound {s : Finset Point} (g : Grow s) : s.card≤(edges s).card+1 := by
  induction g with
  | one p => simp
  | @add t _ p q hp adj ih =>
    by_cases h : q∈t
    · simpa only [Finset.insert_eq_of_mem h] using ih
    · have step : edges t ⊂ edges (insert q t) := by
        apply (Finset.ssubset_iff_of_subset (edges_mono (Finset.subset_insert _ _))).mpr
        obtain ⟨e,way⟩ := adj
        refine ⟨e,?_⟩
        rcases way with ⟨a,b⟩|⟨a,b⟩ <;> simp [edge_mem,a,b,hp,h]
      have growth := Finset.card_lt_card step
      rw [Finset.card_insert_of_not_mem h]
      omega

def heights (s : Finset Point) (h : s.Nonempty) (d : Fin 3) :=
  (layers s d).erase ((layers s d).max' (h.image _))

def slots (s : Finset Point) (h : s.Nonempty) :=
  Finset.univ.biUnion (fun d : Fin 3 => (heights s h d).image (fun i : ℤ => (d,i)))

theorem index_mem {s : Finset Point} (h : s.Nonempty) {e : Edge} (he : e∈edges s) :
    index e∈slots s h := by
  obtain ⟨h0,h1⟩ := (edge_mem s e).mp he
  have y : axis e.2 (tip e)∈layers s e.2 := Finset.mem_image_of_mem _ h1
  have atMost := Finset.le_max' _ _ y
  have delta := TripodFamily131.tip_axis e.2 e
  simp at delta
  have low : axis e.2 e.1 < (layers s e.2).max' (h.image _) := by
    apply lt_of_lt_of_le _ atMost
    rw [delta]
    omega
  have take : axis e.2 e.1∈heights s h e.2 :=
    Finset.mem_erase.mpr ⟨ne_of_lt low,Finset.mem_image_of_mem _ h0⟩
  exact Finset.mem_biUnion.mpr ⟨e.2,Finset.mem_univ _,Finset.mem_image_of_mem _ take⟩

theorem layer_dim {s : Finset Point} (g : Grow s) (d : Fin 3) :
    (layers s d).card=CatalogValue131.dim (axis d) s := by
  rw [CatalogValue131.dim,dif_pos (inhabited g)]
  exact layer_card s g d

theorem volume_upper {s : Finset Point} (g : Grow s)
    (inj : Set.InjOn index (edges s : Set Edge)) :
    s.card+2≤CatalogValue131.dim X s+CatalogValue131.dim Y s+CatalogValue131.dim Z s := by
  let h := inhabited g
  have lower := tree_bound g
  have embedded : (edges s).card≤(slots s h).card :=
    Finset.card_le_card_of_inj_on index (fun _ he => index_mem h he) inj
  have slots_bound : (slots s h).card≤∑ d : Fin 3,((layers s d).card-1) := by
    apply (Finset.card_biUnion_le ..).trans
    apply Finset.sum_le_sum
    intro d _
    apply Finset.card_image_le.trans
    rw [heights,Finset.card_erase_of_mem (Finset.max'_mem _ _)]
  have pos (d : Fin 3) : 0<(layers s d).card := Finset.card_pos.mpr (h.image _)
  have d0 := pos 0
  have d1 := pos 1
  have d2 := pos 2
  simp only [Fin.sum_univ_succ] at slots_bound
  change (slots s h).card≤(layers s 0).card-1+((layers s 1).card-1+((layers s 2).card-1+0)) at slots_bound
  change s.card+2≤CatalogValue131.dim (axis 0) s+CatalogValue131.dim (axis 1) s+CatalogValue131.dim (axis 2) s
  rw [←layer_dim g 0,←layer_dim g 1,←layer_dim g 2]
  omega

end
end CutCount131
