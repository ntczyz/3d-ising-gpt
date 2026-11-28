import CycleSum132
namespace CycleLogCluster132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131 CutCount131 CycleTrace132 CycleLattice132 CycleMobius132 AnimalSize131 Linked131 Connected131
open scoped BigOperators
noncomputable section

def physical (w : ℝ) (s : Finset Point) := ∑ t∈s.powerset,w^per t
def F (w : ℝ) (s : Finset Point) := Real.log (physical w s)

def cluster (w : ℝ) (s : Finset Point) : ℝ :=
  F w s-∑ t : ↑(s.powerset.erase s),cluster w t.1
termination_by s.card
decreasing_by
  obtain ⟨ne,h⟩ := Finset.mem_erase.mp t.2
  exact Finset.card_lt_card ((Finset.mem_powerset.mp h).ssubset_of_ne ne)

theorem extract (w : ℝ) (s : Finset Point) : zeta (cluster w) s=F w s := by
  unfold zeta
  rw [←Finset.add_sum_erase s.powerset _ (Finset.mem_powerset.mpr (Finset.Subset.rfl (s:=s)))]
  nth_rw 1 [cluster]
  rw [Finset.sum_coe_sort]; ring

theorem empty (w : ℝ) : cluster w ∅=0 := by
  have ground := (CubicSupport131.ground ∅).mpr rfl
  simpa [zeta,F,physical,ground] using extract w ∅

theorem pos (w : ℝ) (hw : 0≤w) (s : Finset Point) : 0<physical w s := by
  have g := (CubicSupport131.ground ∅).mpr rfl
  have u := Finset.single_le_sum (f:=fun t => w^per t) (fun t _ => pow_nonneg hw (per t))
    (Finset.mem_powerset.mpr (Finset.empty_subset s))
  simp [g] at u
  exact lt_of_lt_of_le zero_lt_one u

theorem apart (w : ℝ) (hw : 0≤w) {a b : Finset Point} (dis : Disjoint a b)
    (ind : Independent per a b) : F w (a∪b)=F w a+F w b := by
  have prod : physical w (a∪b)=physical w a*physical w b := by
    change zeta (fun s => w^per s) (a∪b)=_
    rw [split_sum _ dis,physical,physical,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x hx; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y hy
    rw [ind x (Finset.mem_powerset.mp hx) y (Finset.mem_powerset.mp hy),pow_add]
  unfold F; rw [prod,Real.log_mul (pos w hw a).ne' (pos w hw b).ne']

theorem disconnected (w : ℝ) (hw : 0≤w) {a b : Finset Point} (dis : Disjoint a b)
    (ha : a.Nonempty) (hb : b.Nonempty) (sep : Apart a b) : cluster w (a∪b)=0 := by
  let f := cluster w
  let g := fun s => (if s⊆a then f s else 0)+(if s⊆b then f s else 0)
  have eqn : f (a∪b)=g (a∪b) := by
    apply zeta_unique
    intro t ht
    have ind := cost_independent sep dis
    have idn := apart w hw (dis.mono (Finset.inter_subset_right t a) (Finset.inter_subset_right t b))
      (fun x hx y hy => ind x (hx.trans (Finset.inter_subset_right t a)) y (hy.trans (Finset.inter_subset_right t b)))
    rw [reunite ht] at idn
    change zeta (cluster w) t = ∑ x∈t.powerset,((if x⊆a then f x else 0)+(if x⊆b then f x else 0))
    rw [extract,Finset.sum_add_distrib,idn]
    exact congrArg₂ (·+·) ((extract w _).symm.trans (restrict_inter f t a).symm) ((extract w _).symm.trans (restrict_inter f t b).symm)
  have na : ¬a∪b⊆a := by
    obtain ⟨x,hx⟩ := hb; exact fun u => Finset.disjoint_left.mp dis (u (Finset.mem_union_right _ hx)) hx
  have nb : ¬a∪b⊆b := by
    obtain ⟨x,hx⟩ := ha; exact fun u => Finset.disjoint_left.mp dis hx (u (Finset.mem_union_left _ hx))
  simpa [g,f,na,nb] using eqn

theorem grow (w : ℝ) (hw : 0≤w) {s : Finset Point} (hs : s.Nonempty) (nz : cluster w s≠0) : Grow s := by
  have enlarge (n : Nat) : ∀ t⊆s,(s\t).card≤n → Grow t → Grow s := by
    induction n with
    | zero =>
      intro t ht small g
      have e : s\t=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero small)
      exact (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp e) ht) ▸ g
    | succ n ih =>
      intro t ht small g
      by_cases h : s\t=∅
      · exact (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) ht) ▸ g
      obtain ⟨p,hp,q,hq,e⟩ : ∃ p∈t,∃ q∈s\t,Adj p q := by
        by_contra! no
        have sep : Apart t (s\t) := by
          intro e
          exact ⟨fun z => no _ z.1 _ z.2 ⟨e,Or.inl ⟨rfl,rfl⟩⟩,
            fun z => no _ z.2 _ z.1 ⟨e,Or.inr ⟨rfl,rfl⟩⟩⟩
        have cover : t∪(s\t)=s := Finset.union_sdiff_of_subset ht
        have zero := disconnected w hw Finset.disjoint_sdiff (inhabited g)
          (Finset.nonempty_iff_ne_empty.mpr h) sep
        exact nz (cover ▸ zero)
      have ss : s\(insert q t) ⊂ s\t := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨q,hq,?_⟩
        · intro x hx
          obtain ⟨hx,off⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨hx,fun h => off (Finset.mem_insert_of_mem h)⟩
        · simp
      have dec := Finset.card_lt_card ss
      exact ih (insert q t) (Finset.insert_subset (Finset.mem_sdiff.mp hq).1 ht)
        (by omega) (.add g p q hp e)
  obtain ⟨p,hp⟩ := hs
  exact enlarge _ {p} (Finset.singleton_subset_iff.mpr hp) le_rfl (.one p)


theorem local_sum (U : Finset Point) (L : Fin (n+1) → Finset Point) (sub : ∀ i,L i⊆U) (w : ℝ) :
    (∑ i,F w (L i))=∑ s∈U.powerset,∑ i,if s⊆L i then cluster w s else 0 := by
  calc
    _ = ∑ i,∑ s∈U.powerset,if s⊆L i then cluster w s else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←extract w,restrict_sum _ (sub i)]
    _ = _ := Finset.sum_comm

theorem mobius (C : CycleLattice132.Ring n) (w : ℝ) (hw : 0≤w) :
    F w (carrier C)-(∑ i,F w (del C i))+(∑ i,F w (delPair C i))=
      cluster w (carrier C) := by
  let U := carrier C
  have dsub (i) : del C i⊆U := Finset.erase_subset _ _
  have psub (i) : delPair C i⊆U := (Finset.erase_subset _ _).trans (dsub i)
  rw [local_sum U _ dsub,local_sum U _ psub,←extract w]
  change (∑ s∈U.powerset,cluster w s)-_+_=_
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  have term (s : Finset Point) (hs : s⊆U) :
      cluster w s-(∑ i,if s⊆del C i then cluster w s else 0)+
        (∑ i,if s⊆delPair C i then cluster w s else 0)=
        (1-(s.card:ℝ)+(edges s).card)*cluster w s := by
    have one (i : Fin (n+1)) : (if s⊆del C i then cluster w s else 0)=
        (1-mark C s i)*cluster w s := by
      by_cases h : C.site i∈s <;> simp [del,Finset.subset_erase,hs,h,mark]
    have two (i : Fin (n+1)) : (if s⊆delPair C i then cluster w s else 0)=
        (1-mark C s i)*(1-mark C s (next i))*cluster w s := by
      by_cases h : C.site i∈s <;> by_cases j : C.site (next i)∈s <;>
        simp [delPair,del,Finset.subset_erase,hs,h,j,mark]
    rw [←charge C hs]
    simp only [one,two,←Finset.sum_mul]
    ring
  refine (Finset.sum_eq_single_of_mem U (Finset.mem_powerset.mpr Finset.Subset.rfl) ?_).trans ?_
  · intro s hs pr
    have sub := Finset.mem_powerset.mp hs
    rw [term s sub]
    by_cases nz : cluster w s=0
    · simp [nz]
    · have ne : s.Nonempty := by
        by_contra no; exact nz (Finset.not_nonempty_iff_eq_empty.mp no ▸ empty w)
      have g := grow w hw ne nz
      have ec := tree_edges C sub pr g
      have zero : 1-(s.card:ℝ)+(edges s).card=0 := by exact_mod_cast (by omega : (1:ℤ)-s.card+(edges s).card=0)
      rw [zero,zero_mul]
  · have all (i : Fin (n+1)) : C.site i∈U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have one (i) : ¬U⊆del C i := fun h => Finset.not_mem_erase _ _ (h (all i))
    have two (i) : ¬U⊆delPair C i := fun h => one i (h.trans (Finset.erase_subset _ _))
    simp [one,two]


theorem isomorphic (w : ℝ) (s : Finset Point) (f : Point → Point) (inj : Set.InjOn f s)
    (adj : ∀ p∈s,∀ q∈s,Adj (f p) (f q) ↔ Adj p q) : F w (s.image f)=F w s := by
  unfold F physical; rw [GraphWeight131.powerset_sum f s inj]
  congr 1; apply Finset.sum_congr rfl
  intro t ht; have sub:=Finset.mem_powerset.mp ht
  have ec := GraphWeight131.adj_count f t (inj.mono sub) (fun p hp q hq => adj p (sub hp) q (sub hq))
  have idn := GraphWeight131.perimeter_edges (t.image f)
  rw [Finset.card_image_iff.mpr (inj.mono sub),ec] at idn
  have p := GraphWeight131.perimeter_edges t
  rw [show per (t.image f)=per t by omega]

theorem actual (w : ℝ) (hw : 0≤w) (C : CycleLattice132.Ring (m+2)) :
    cluster w (carrier C)=CycleLog132.logWeight w (m+3) := by
  have arc (base : Fin (m+2+1)) (skip h : Nat) (room : h+skip≤m+2) :
      F w ((RodTransfer131.rod h).image (CycleArc132.embed C base skip))=Real.log (WalkConvergence131.q w h) :=
    isomorphic _ _ _ (CycleArc132.arc_iso C base skip h room).1 (CycleArc132.arc_iso C base skip h room).2
  have one (i : Fin (m+2+1)) := (congrArg (F w) (CycleWeight132.single_arc C i)).symm.trans (arc i 0 _ (by omega))
  have two (i : Fin (m+2+1)) := (congrArg (F w) (CycleWeight132.double_arc C i)).symm.trans (arc i 1 _ (by omega))
  rw [←mobius C w hw]
  simp only [one,two,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [F,physical,partition]
  unfold CycleLog132.logWeight
  rw [show m+3-1=m+2 by omega,show m+3-2=m+1 by omega]
  push_cast; ring

end
end CycleLogCluster132
