import CoreIndex105
import StarDelete105
namespace CoreBox105
open Incident102 (Edge tip)
open Sparse57 (Point)
open CoreGeometry105 CoreParity105 CoreIndex105 GraphSources105
open BigOperators

theorem mapReach {V W I : Type*} {a b : I → V} {c d : I → W} {B : Finset I}
    (f : V → W) (ha : ∀ e∈B, f (a e)=c e) (hb : ∀ e∈B, f (b e)=d e)
    {x y : V} (h : Isolated105.Reach a b B x y) : Isolated105.Reach c d B (f x) (f y) := by
  induction h with
  | root => exact .root
  | forward e he _ ih => rw [hb e he]; exact .forward e he (ha e he ▸ ih)
  | backward e he _ ih => rw [ha e he]; exact .backward e he (hb e he ▸ ih)

noncomputable def retract (D : Finset Point) (x : D) (v : Point) : D :=
  if h : v∈D then ⟨v,h⟩ else x

theorem inside {D : Finset Point} (x : D) {v : Point} (h : v∈D) :
    ((retract D x v : D) : Point)=v := by simp [retract,h]

theorem lower (d : ℕ) (E : Finset Edge) (D : Finset Point)
    (hx : level 0 0∈D) (hy : level d 0∈D)
    (incl : ∀ e∈E, e.1∈D ∧ tip e∈D)
    (cover : ∀ B∈family d,B⊆E) (K : ℝ) (hu : 0≤Real.tanh K) (h1 : Real.tanh K≤1) :
    let f := retract D ⟨level 0 0,hx⟩
    (Real.tanh K)^d * CoreLimit105.core (d+1) (Real.tanh K) / (1+31*(Real.tanh K)^2)^(2*(d+1)) ≤
    gibbs E (fun e => f e.1) (fun e => f (tip e)) K (ends (f (level 0 0)) (f (level d 0))) /
    gibbs E (fun e => f e.1) (fun e => f (tip e)) K (fun _ => 0) := by
  classical
  let f := retract D ⟨level 0 0,hx⟩
  have fa (e : Edge) (he : e∈E) : (f e.1 : Point)=e.1 := inside _ (incl e he).1
  have fb (e : Edge) (he : e∈E) : (f (tip e) : Point)=tip e := inside _ (incl e he).2
  have fx : (f (level 0 0) : Point)=level 0 0 := inside _ hx
  have fy : (f (level d 0) : Point)=level d 0 := inside _ hy
  rw [← total]
  apply StarDelete105.lower _ _ _ _ _ _ hu h1 _ _ _ cover
  · intro B hB e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    have h := rooted d _ (valid_steps d (fill i.1 i.2)) e he
    rw [origin] at h
    exact mapReach f (fun _ _ => rfl) (fun _ _ => rfl) h
  · intro B hB v
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    rename_i hi
    have h := source_schedule d (fill i.1 i.2) (closes hi) v.val
    have eqv (p : Point) (hp : (f p : Point)=p) : v=f p ↔ v.val=p := ⟨fun h => (congrArg Subtype.val h).trans hp,fun h => Subtype.ext (h.trans hp.symm)⟩
    have eqd : deg (fun e : Edge => f e.1) (fun e => f (tip e)) (bonds d i) v =
        deg Prod.fst tip (bonds d i) v.val := Finset.sum_congr rfl (fun e he => by
      have hm := cover _ hB he
      simp only [ends,eqv _ (fa _ hm),eqv _ (fb _ hm)])
    change Even (ends (f (level 0 0)) (f (level d 0)) v + deg (fun e : Edge => f e.1) (fun e => f (tip e)) (bonds d i) v)
    rw [eqd]
    simpa only [ends,eqv _ fx,eqv _ fy,bonds] using h
  · intro B hB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    let z := schedule d (fill i.1 i.2)
    let verts := StarDelete105.vertices (fun e : Edge => f e.1) (fun e => f (tip e)) (f (level 0 0)) (bonds d i)
    have sub : verts.image Subtype.val ⊆ nodes d z := by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      have h := mapReach Subtype.val (fun e he => fa e (cover _ hB he)) (fun e he => fb e (cover _ hB he)) (Finset.mem_filter.mp hv).2
      rw [fx] at h
      apply (exactly_nodes d z (valid_steps _ _) _).1
      simpa [z,origin,bonds] using h
    exact (Finset.card_image_of_injective verts Subtype.val_injective).symm.le.trans ((Finset.card_le_card sub).trans (nodes_card d z))
  · intro e he eq
    have h := congrArg Subtype.val eq
    rw [fa e he,fb e he] at h
    obtain ⟨⟨x,y,z⟩,i⟩ := e
    fin_cases i <;> simp [tip] at h
  · intro v
    apply le_trans (Finset.card_le_card (t := Degree103.star v.val) _) ((Degree103.star_card _).le)
    intro e he
    obtain ⟨hE,hn⟩ := Finset.mem_sdiff.mp he
    apply (Degree103.star_spec _ _).2
    by_contra! h
    apply hn
    exact Finset.mem_filter.mpr ⟨hE,fun ea => h.1 ((fa e hE).symm.trans (congrArg Subtype.val ea)),
      fun eb => h.2 ((fb e hE).symm.trans (congrArg Subtype.val eb))⟩

noncomputable def footprint (d : ℕ) : Finset Point :=
  {level 0 0,level d 0} ∪ (family d).biUnion (fun B => B.image Prod.fst ∪ B.image tip)

def induced (D : Finset Point) : Finset Edge :=
  (D.biUnion Degree103.star).filter (fun e => e.1∈D ∧ tip e∈D)

theorem induced_spec (D : Finset Point) (e : Edge) : e∈induced D ↔ e.1∈D ∧ tip e∈D := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,h.1,(Degree103.star_spec _ _).2 (Or.inl rfl)⟩,h⟩

theorem in_box (d : ℕ) (D : Finset Point) (box : footprint d ⊆ D)
    (K : ℝ) (hu : 0≤Real.tanh K) (h1 : Real.tanh K≤1) :
    let f := retract D ⟨level 0 0,box (by simp [footprint])⟩
    (Real.tanh K)^d * CoreLimit105.core (d+1) (Real.tanh K) / (1+31*(Real.tanh K)^2)^(2*(d+1)) ≤
    gibbs (induced D) (fun e => f e.1) (fun e => f (tip e)) K (ends (f (level 0 0)) (f (level d 0))) /
    gibbs (induced D) (fun e => f e.1) (fun e => f (tip e)) K (fun _ => 0) := by
  apply lower d _ D _ (box (by simp [footprint])) (fun e he => (induced_spec D e).1 he) _ K hu h1
  intro B hB e he
  apply (induced_spec D e).2
  constructor
  · apply box
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨B,hB,Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)⟩)
  · apply box
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨B,hB,Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩)

end CoreBox105


