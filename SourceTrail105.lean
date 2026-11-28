import GraphSources105

namespace SourceTrail105
open GraphSources105 (ends deg)
open Finset BigOperators
noncomputable section
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

def Valid (a b : I → V) (H : Finset I) (x y : V) :=
  ∀ v,Even (ends x y v+deg a b H v)
def Vacuum (a b : I → V) (H : Finset I) := ∀ v,Even (deg a b H v)

theorem reached (a b : I → V) (H : Finset I) (x : V) (h : Valid a b H x x) :
    Vacuum a b H := by
  intro v
  have t := h v
  unfold ends at t
  by_cases v=x <;> simp_all [Nat.even_iff]

theorem has_incident (a b : I → V) (H : Finset I) (x y : V) (ne : x≠y)
    (h : Valid a b H x y) : ∃ e∈H, a e=x ∨ b e=x := by
  by_contra! none
  have dh : deg a b H x=0 := Finset.sum_eq_zero (fun e he => by
    obtain ⟨ha,hb⟩ := none e he
    simp [ends,Ne.symm ha,Ne.symm hb])
  have odd := h x
  simp [ends,ne,dh] at odd

theorem remove (a b : I → V) (H : Finset I) (x y : V) (e : I) (he : e∈H)
    (h : Valid a b H x y) (inc : a e=x ∨ b e=x) :
    Valid a b (H.erase e) (if a e=x then b e else a e) y := by
  intro v
  have old := h v
  have eq : deg a b (H.erase e) v + ends (a e) (b e) v = deg a b H v :=
    Finset.sum_erase_add _ _ he
  rw [←eq] at old
  rcases inc with ha|hb
  · subst x
    simp only [if_pos rfl]
    unfold ends at *
    split_ifs at * <;> simp [Nat.even_iff] at * <;> omega
  · subst x
    by_cases ab : a e=b e
    · rw [if_pos ab]
      rw [ab] at old
      unfold ends at *
      split_ifs at * <;> simp [Nat.even_iff] at * <;> omega
    · rw [if_neg ab]
      unfold ends at *
      split_ifs at * <;> simp [Nat.even_iff] at * <;> omega

inductive Walk (a b : I → V) : V → List I → V → Prop
  | stop (x : V) : Walk a b x [] x
  | forward (e : I) {q y} : Walk a b (b e) q y → Walk a b (a e) (e::q) y
  | backward (e : I) {q y} : Walk a b (a e) q y → Walk a b (b e) (e::q) y

theorem extract (a b : I → V) (H : Finset I) (x y : V) (h : Valid a b H x y) :
    ∃ (w : List I) (R : Finset I), Walk a b x w y ∧ w.Nodup ∧
      Disjoint w.toFinset R ∧ H=w.toFinset∪R ∧ Vacuum a b R := by
  induction' H using Finset.strongInductionOn with H ih generalizing x
  by_cases eq : x=y
  · subst y
    exact ⟨[],H,Walk.stop x,by simp,by simp,by simp,reached _ _ _ _ h⟩
  obtain ⟨e,he,inc⟩ := has_incident a b H x y eq h
  obtain ⟨w,R,walk,nodup,dis,union,vac⟩ := ih (H.erase e) (Finset.erase_ssubset he)
    _ (remove _ _ _ _ _ _ he h inc)
  have absent : e∉w.toFinset ∧ e∉R := by
    have : e∉H.erase e := Finset.not_mem_erase _ _
    simpa [union] using this
  refine ⟨e::w,R,?_,by simpa [nodup] using absent.1,?_,?_,vac⟩
  · by_cases ha : a e=x
    · subst x
      exact Walk.forward e (by simpa using walk)
    · have hb := inc.resolve_left ha
      subst x
      exact Walk.backward e (by simpa [ha] using walk)
  · simpa [Finset.disjoint_insert_left,dis] using absent.2
  · rw [List.toFinset_cons,Finset.insert_union,←union,Finset.insert_erase he]

theorem upper [Fintype V] (a b : I → V) (E : Finset I) (x y : V) (u : ℝ) (hu : 0≤u)
    (P : Finset (List I)) (cover : ∀ w, Walk a b x w y → w.Nodup → w.toFinset⊆E → w∈P) :
    GraphSources105.source E a b u (ends x y) ≤
      (∑ w∈P,u^w.length)*GraphSources105.source E a b u (fun _ => 0) := by
  classical
  let S := E.powerset.filter (fun H => Valid a b H x y)
  let D := E.powerset.filter (Vacuum a b)
  have get (H : S) := extract a b H.val x y (Finset.mem_filter.mp H.property).2
  let w (H : S) := (get H).choose
  let R (H : S) := (get H).choose_spec.choose
  have spec (H : S) := (get H).choose_spec.choose_spec
  let key (H : S) := (w H,R H)
  have injective : Function.Injective key := by
    intro h k eq
    apply Subtype.ext
    exact (spec h).2.2.2.1.trans ((congrArg (fun p : List I × Finset I => p.1.toFinset∪p.2) eq).trans
      (spec k).2.2.2.1.symm)
  have member (H : S) : key H∈P ×ˢ D := by
    obtain ⟨path,nd,_,union,vac⟩ := spec H
    have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp H.property).1
    change H.val=(w H).toFinset∪R H at union
    rw [union] at sub
    apply Finset.mem_product.mpr
    exact ⟨cover _ path nd (Finset.union_subset_iff.mp sub).1,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset_iff.mp sub).2,vac⟩⟩
  let weight (p : List I × Finset I) := u^p.1.length*u^p.2.card
  have weigh (H : S) : u^H.val.card=weight (key H) := by
    obtain ⟨_,nd,dis,union,_⟩ := spec H
    change H.val=(w H).toFinset∪R H at union
    rw [union,Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup nd,pow_add]
  have bound := Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.univ.image key ⊆ P ×ˢ D by
      intro p hp
      obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hp
      exact member h)
    (fun p _ _ => (show 0≤weight p from mul_nonneg (pow_nonneg hu _) (pow_nonneg hu _)))
  rw [Finset.sum_image (fun _ _ _ _ h => injective h)] at bound
  simp_rw [←weigh] at bound
  have evalS : GraphSources105.source E a b u (ends x y) = ∑ H∈S,u^H.card := by
    simp [S,Valid,GraphSources105.source,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro H _
    split_ifs <;> rfl
  have evalD : GraphSources105.source E a b u (fun _ => 0) = ∑ H∈D,u^H.card := by
    simp [D,Vacuum,GraphSources105.source,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro H _
    split_ifs <;> rfl
  rw [evalS,evalD]
  have lhs : (∑ H : S,u^H.val.card)=∑ H∈S,u^H.card := by
    exact Finset.sum_attach S (fun H => u^H.card)
  rw [lhs,Finset.sum_product] at bound
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,weight] at *
  exact bound

theorem gibbs_upper [Fintype V] (a b : I → V) (E : Finset I) (x y : V) (K : ℝ)
    (hu : 0≤Real.tanh K) (P : Finset (List I))
    (cover : ∀ w, Walk a b x w y → w.Nodup → w.toFinset⊆E → w∈P) :
    GraphSources105.gibbs E a b K (ends x y)/GraphSources105.gibbs E a b K (fun _ => 0)
      ≤ ∑ w∈P,(Real.tanh K)^w.length := by
  rw [GraphSources105.exact_correlation]
  apply (div_le_iff (lt_of_lt_of_le zero_lt_one (GraphSources105.vacuum_ge_one E a b _ hu))).2
  exact upper a b E x y _ hu P cover

end
end SourceTrail105
