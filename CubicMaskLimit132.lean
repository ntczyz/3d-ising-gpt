import BondIter132
import CubeInfluence132

namespace CubicMaskLimit132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubeInfluence132 (tail head)
open CoreBox105 (induced)
open Thinning132 (footprint)
open scoped BigOperators
open Filter
noncomputable section

def vertices (B : Finset Edge) := B.image Prod.fst ∪ B.image tip

def touching (S : Finset Point) := S.biUnion Degree103.star

theorem touching_spec (S : Finset Point) (e : Edge) :
    e∈touching S ↔ e.1∈S ∨ tip e∈S := by
  simp only [touching,Finset.mem_biUnion,Degree103.star_spec]
  constructor
  · rintro ⟨p,hp,h|h⟩
    · exact Or.inl (h.symm ▸ hp)
    · exact Or.inr (h.symm ▸ hp)
  · rintro (h|h)
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩

def expand (S : Finset Point) := S ∪ vertices (touching S)
def collar : ℕ → Finset Point → Finset Point
  | 0,S => S
  | n+1,S => collar n (expand S)

def coeff (w : ℝ) (B : Finset Edge) := (1-w^2)^B.card/(1+w^6)^(vertices B).card
def value (w : ℝ) : ℕ → Finset Edge → ℝ
  | 0,B => if B=∅ then 1 else 0
  | n+1,B => coeff w B * ∑ C∈(touching (vertices B)).powerset,(-1:ℝ)^C.card*value w n C

theorem vertices_mono {B C : Finset Edge} (h : B⊆C) : vertices B⊆vertices C :=
  Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)

theorem expand_mono {S T : Finset Point} (h : S⊆T) : expand S⊆expand T :=
  Finset.union_subset_union h (vertices_mono (fun e he =>
    (touching_spec T e).2 (((touching_spec S e).1 he).imp (@h _) (@h _))))

theorem collar_mono (n : ℕ) {S T : Finset Point} (h : S⊆T) : collar n S⊆collar n T := by
  induction n generalizing S T with
  | zero => exact h
  | succ _ ih => exact ih (expand_mono h)

theorem within (n : ℕ) (S : Finset Point) : S⊆collar n S := by
  induction n generalizing S with
  | zero => rfl
  | succ _ ih => exact (Finset.subset_union_left _ _ : S⊆expand S).trans (ih _)

theorem endpoints {B : Finset Edge} {e : Edge} (he : e∈B) : e.1∈vertices B ∧ tip e∈vertices B :=
  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩

theorem interior {D : Finset Point} {B : Finset Edge} (h : vertices B⊆D) : B⊆induced D :=
  fun e he => (CoreBox105.induced_spec D e).2 ⟨h (endpoints he).1,h (endpoints he).2⟩

theorem region_inside {D S : Finset Point} (h : expand S⊆D) : touching S⊆induced D :=
  interior ((Finset.subset_union_right _ _ : vertices (touching S)⊆expand S).trans h)

theorem actual_vertices {D : Finset Point} (o : D) (B : Finset Edge) (h : vertices B⊆D) :
    (footprint (tail o) (head o) B).image Subtype.val=vertices B := by
  rw [footprint,Finset.image_union,Finset.image_image,Finset.image_image]
  unfold vertices
  congr 1
  · apply Finset.image_congr
    intro e he
    exact CoreBox105.inside o (h (endpoints he).1)
  · apply Finset.image_congr
    intro e he
    exact CoreBox105.inside o (h (endpoints he).2)

theorem actual_vertex {D : Finset Point} (o : D) (B : Finset Edge) (h : vertices B⊆D) (v : D) :
    v∈footprint (tail o) (head o) B ↔ v.val∈vertices B := by
  rw [←actual_vertices o B h,Finset.mem_image]
  constructor
  · intro hv; exact ⟨v,hv,rfl⟩
  · rintro ⟨u,hu,huv⟩
    rwa [←(Subtype.ext huv : u=v)]

theorem region {D : Finset Point} (o : D) (B : Finset Edge) (h : expand (vertices B)⊆D) :
    BondIter132.nextRegion (tail o) (head o) (induced D) B=touching (vertices B) := by
  have hs := (Finset.subset_union_left _ _ : vertices B⊆expand (vertices B)).trans h
  ext e
  simp only [BondIter132.nextRegion,CoverRecurrence132.incident,Finset.mem_filter,touching_spec,
    actual_vertex o B hs]
  constructor
  · rintro ⟨he,hh⟩
    have eqn := CubeInfluence132.true_ends o (Finset.Subset.refl _) he
    simpa only [eqn.1,eqn.2] using hh
  · intro hh
    have he := region_inside h ((touching_spec _ _).2 hh)
    have eqn := CubeInfluence132.true_ends o (Finset.Subset.refl _) he
    exact ⟨he,by simpa only [eqn.1,eqn.2] using hh⟩

theorem saturated_degree {D : Finset Point} (o v : D)
    (h : Degree103.star v.val⊆induced D) :
    GraphSources105.deg (tail o) (head o) (induced D) v=6 := by
  have count : GraphSources105.deg (tail o) (head o) (induced D) v=
      ∑ e∈induced D,if e∈Degree103.star v.val then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro e he
    have loop := CubeInfluence132.no_loop o (Finset.Subset.refl _) he
    have eqn := CubeInfluence132.true_ends o (Finset.Subset.refl _) he
    have contact : e∈Degree103.star v.val ↔ v=tail o e ∨ v=head o e := by
      rw [Degree103.star_spec,←eqn.1,←eqn.2,Subtype.val_inj,Subtype.val_inj]
      tauto
    by_cases a : v=tail o e <;> by_cases b : v=head o e <;> simp_all [GraphSources105.ends]
  rw [count,Finset.sum_boole]
  have eqn : (induced D).filter (fun e => e∈Degree103.star v.val)=Degree103.star v.val := by
    ext e; simp only [Finset.mem_filter,and_iff_right_iff_imp]; exact @h e
  rw [eqn,Degree103.star_card]
  norm_num

theorem scalar {D : Finset Point} (o : D) (w : ℝ) (B : Finset Edge) (h : expand (vertices B)⊆D) :
    BondIter132.coeff (tail o) (head o) (induced D) w B=coeff w B := by
  have hs := (Finset.subset_union_left _ _ : vertices B⊆expand (vertices B)).trans h
  have hc := congrArg Finset.card (actual_vertices o B hs)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  unfold BondIter132.coeff coeff CoverDuality132.scale
  congr 1
  calc
    _ = ∏ _v∈footprint (tail o) (head o) B,(1+w^6) := by
      apply Finset.prod_congr rfl
      intro v hv
      have hval := (actual_vertex o B hs v).1 hv
      rw [saturated_degree o v (fun e he => region_inside h (Finset.mem_biUnion.mpr ⟨v.val,hval,he⟩))]
    _ = _ := by rw [Finset.prod_const,hc]

theorem local_value (w : ℝ) (n : ℕ) (B : Finset Edge) {D : Finset Point} (o : D)
    (h : collar n (vertices B)⊆D) :
    BondIter132.value (tail o) (head o) (induced D) w n B=value w n B := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    have hex := (within n (expand (vertices B))).trans h
    rw [BondIter132.value,value,scalar o w B hex,region o B hex]
    congr 1
    apply Finset.sum_congr rfl
    intro C hC
    have sub : vertices C⊆expand (vertices B) :=
      (vertices_mono (Finset.mem_powerset.mp hC)).trans (Finset.subset_union_right _ _)
    rw [ih C ((collar_mono n sub).trans h)]

theorem eventual_local (w : ℝ) (n : ℕ) (B : Finset Edge) :
    ∀ᶠ D : Finset Point in atTop, ∀ o : D,
      BondIter132.value (tail o) (head o) (induced D) w n B=value w n B := by
  filter_upwards [eventually_ge_atTop (collar n (vertices B))] with D h o
  exact local_value w n B o h

#print axioms saturated_degree
#print axioms local_value
#print axioms eventual_local
end
end CubicMaskLimit132
