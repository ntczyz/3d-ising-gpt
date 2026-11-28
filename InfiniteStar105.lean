import AllSources105
namespace InfiniteStar105
open BigOperators Filter Finset AllSources105 CoreBox105
open CoreGeometry105 (level)
open Sparse57 (Point)
open Incident102 (Edge tip)
open GraphSources105 GibbsMono105
noncomputable section
def touch (H : Finset Edge) := H.image Prod.fst ∪ H.image tip
theorem contains (H : Finset Edge) {e : Edge} (he : e∈H) : e.1∈touch H ∧ tip e∈touch H :=
  ⟨mem_union_left _ (mem_image_of_mem _ he),mem_union_right _ (mem_image_of_mem _ he)⟩
theorem grows {H G : Finset Edge} (h : H⊆G) : touch H⊆touch G :=
  Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)
def child (s : A) (H : Finset Edge) : A where
  carrier := s.carrier∪touch H
  pow := fun x => s.pow x+deg Prod.fst tip H x
  root := mem_union_left _ s.root
  off := by
    intro x hx
    have no := not_or.mp (fun h => hx (mem_union.mpr h))
    change s.pow x+deg Prod.fst tip H x=0
    rw [s.off _ no.1,zero_add]
    apply Finset.sum_eq_zero
    intro e he
    have ha : x≠e.1 := fun q => no.2 (q ▸ (contains H he).1)
    have hb : x≠tip e := fun q => no.2 (q ▸ (contains H he).2)
    simp [ends,ha,hb]
def area (s : A) (v : Point) := insert v (s.carrier∪touch (Degree103.star v))

theorem finite (s : A) (v : Point) (hv : Odd (s.pow v)) (D : Finset Point)
    (big : area s v⊆D) (K : ℝ) :
    box D s K= -∑ H∈(Degree103.star v).powerset.erase ∅,(-Real.tanh K)^H.card*box D (child s H) K := by
  let G := Degree103.star v
  have vd : v∈D := big (mem_insert_self ..)
  have sd : s.carrier⊆D := fun p hp => big (mem_insert_of_mem (mem_union_left _ hp))
  have gd : touch G⊆D := fun p hp => big (mem_insert_of_mem (mem_union_right _ hp))
  let root : D := ⟨level 0 0,sd s.root⟩
  let f := retract D root
  let E := induced D
  let t : D := ⟨v,vd⟩
  let a := fun e : Edge => f e.1
  let b := fun e : Edge => f (tip e)
  have actual (p : Point) (hp : p∈D) : (f p).val=p := inside root hp
  have eqv (p : Point) (hp : p∈D) : f p=t ↔ p=v := by
    rw [Subtype.ext_iff]; change (f p).val=v ↔ _; rw [actual p hp]
  have star : StarDelete105.star a b t E=G := by
    ext e
    have gE (he : e∈G) : e∈E := (induced_spec _ _).2 ⟨gd (contains G he).1,gd (contains G he).2⟩
    by_cases hm : e∈E
    · have h := (induced_spec _ _).1 hm
      simp only [StarDelete105.star,StarDelete105.delete,mem_sdiff,mem_filter,hm,true_and,
        not_and_or,not_not,a,b,eqv _ h.1,eqv _ h.2,G,Degree103.star_spec]
    · exact iff_of_false (fun q => hm (mem_sdiff.mp q).1) (fun q => hm (gE q))
  have ident := StarCancel105.normalized a b E t K (fun x : D => s.pow x.val) hv
  rw [star] at ident
  rw [box,dif_pos sd]
  refine ident.trans (congrArg Neg.neg (Finset.sum_congr rfl ?_))
  intro H hH
  have sub := mem_powerset.mp (mem_erase.mp hH).2
  have hd : (child s H).carrier⊆D := Finset.union_subset sd ((grows sub).trans gd)
  rw [box,dif_pos hd]
  apply congrArg (fun q : ℝ => (-K.tanh)^H.card*q)
  change corr E a b K _=corr E a b K _
  apply congrArg (corr E a b K)
  funext x
  apply congrArg (s.pow x.val+·)
  apply Finset.sum_congr rfl
  intro e he
  have va := gd (contains G (sub he)).1
  have vb := gd (contains G (sub he)).2
  simp only [ends,a,b,Subtype.ext_iff,actual _ va,actual _ vb]

theorem update (s : A) (v : Point) (hv : Odd (s.pow v)) (K : ℝ) (hk : 0≤K) :
    C K s= -∑ H∈(Degree103.star v).powerset.erase ∅,(-Real.tanh K)^H.card*C K (child s H) := by
  have cv := (tendsto_finset_sum ((Degree103.star v).powerset.erase ∅) (fun H _ => (limit (child s H) K hk).const_mul ((-Real.tanh K)^H.card))).neg
  apply tendsto_nhds_unique (limit s K hk)
  exact cv.congr' ((eventually_ge_atTop (area s v)).mono (fun D big => (finite s v hv D big K).symm))
end
end InfiniteStar105
#print axioms InfiniteStar105.update
