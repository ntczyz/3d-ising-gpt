import WalshGibbs105
namespace WalshPast105
open InfiniteStar105 ResumStar105
open BigOperators Filter Finset AllSources105 CoreBox105
open CoreGeometry105 (level)
open Sparse57 (Point)
open Incident102 (Edge tip)
open GraphSources105 GibbsMono105
noncomputable section
theorem finite (s : A) (v : Point) (hv : Odd (s.pow v)) (D : Finset Point)
    (big : area s v⊆D) (K : ℝ) :
    let u := K.tanh
    let M := fun k => ∑ H∈(Degree103.star v).powersetCard k,box D (child s H) K
    den u*box D s K=a1 u*M 1+a3 u*M 3+a5 u*M 5 := by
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
  have loops (i : Edge) (hi : i∈E) : a i ≠ b i := by
    intro he
    have e := congrArg Subtype.val he
    change (f i.1).val=(f (tip i)).val at e
    rw [actual _ ((induced_spec D i).1 hi).1,actual _ ((induced_spec D i).1 hi).2] at e
    obtain ⟨⟨x,y,z⟩,j⟩ := i
    fin_cases j <;> simp [tip] at e
  have ident := WalshGibbs105.normalized a b t E loops ((congrArg Finset.card star).trans (Degree103.star_card _)) K
    (fun x : D => s.pow x.val) hv
  dsimp only at ident ⊢
  rw [star] at ident
  have group (k : ℕ) :
      (∑ H∈G.powersetCard k,corr E a b K (fun x => s.pow x.val+deg a b H x))=
      ∑ H∈G.powersetCard k,box D (child s H) K := by
    apply Finset.sum_congr rfl
    intro H hH
    have sub := (mem_powersetCard.mp hH).1
    have hd : (child s H).carrier⊆D := Finset.union_subset sd ((grows sub).trans gd)
    rw [box,dif_pos hd]
    change corr E a b K _=corr E a b K _
    apply congrArg (corr E a b K)
    funext x
    apply congrArg (s.pow x.val+·)
    apply Finset.sum_congr rfl
    intro e he
    have va := gd (contains G (sub he)).1
    have vb := gd (contains G (sub he)).2
    simp only [ends,a,b,Subtype.ext_iff,actual _ va,actual _ vb]
  simp only [group] at ident
  rw [box,dif_pos sd]; exact ident

theorem update (s : A) (v : Point) (hv : Odd (s.pow v)) (K : ℝ) (hk : 0≤K) :
    let u := K.tanh
    let M := fun k => ∑ H∈(Degree103.star v).powersetCard k,C K (child s H)
    den u*C K s=a1 u*M 1+a3 u*M 3+a5 u*M 5 := by
  have cv (k : ℕ) := tendsto_finset_sum ((Degree103.star v).powersetCard k)
    (fun H _ => limit (child s H) K hk)
  have sum := (((cv 1).const_mul (a1 K.tanh)).add ((cv 3).const_mul (a3 K.tanh))).add
    ((cv 5).const_mul (a5 K.tanh))
  apply tendsto_nhds_unique ((limit s K hk).const_mul (den K.tanh))
  exact sum.congr' ((eventually_ge_atTop (area s v)).mono (fun D big => (finite s v hv D big K).symm))
end
end WalshPast105
#print axioms WalshPast105.update

