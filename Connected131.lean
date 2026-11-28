import Linked131

namespace Connected131
open Linked131 PowerSeries
open scoped BigOperators
noncomputable section
variable {V : Type} [DecidableEq V]

theorem parts {a b x y : Finset V} (dis : Disjoint a b) (ha : x⊆a) (hb : y⊆b) :
    (x∪y)∩a=x ∧ (x∪y)∩b=y := by
  have d1 : Disjoint y a := dis.symm.mono_left hb
  have d2 : Disjoint x b := dis.mono_left ha
  simp only [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr ha,
    Finset.inter_eq_left.mpr hb,Finset.disjoint_iff_inter_eq_empty.mp d1,
    Finset.disjoint_iff_inter_eq_empty.mp d2,Finset.union_empty,Finset.empty_union,and_self]

theorem reunite {s a b : Finset V} (h : s⊆a∪b) : (s∩a)∪(s∩b)=s := by
  rw [←Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr h]

theorem split_sum {R : Type} [AddCommMonoid R] (f : Finset V → R)
    {a b : Finset V} (dis : Disjoint a b) :
    zeta f (a∪b)=∑ x∈a.powerset,∑ y∈b.powerset,f (x∪y) := by
  classical
  unfold zeta
  rw [←Finset.sum_product' (f:=fun x y => f (x∪y))]
  symm
  apply Finset.sum_bij (fun p _ => p.1∪p.2)
  · intro p hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hx) (Finset.mem_powerset.mp hy))
  · intro p hp q hq eqn
    obtain ⟨px,py⟩ := Finset.mem_product.mp hp
    obtain ⟨qx,qy⟩ := Finset.mem_product.mp hq
    have hp' := parts dis (Finset.mem_powerset.mp px) (Finset.mem_powerset.mp py)
    have hq' := parts dis (Finset.mem_powerset.mp qx) (Finset.mem_powerset.mp qy)
    rw [eqn] at hp'
    exact Prod.ext (hp'.1.symm.trans hq'.1) (hp'.2.symm.trans hq'.2)
  · intro s hs
    exact ⟨(s∩a,s∩b),Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.inter_subset_right _ _),
      Finset.mem_powerset.mpr (Finset.inter_subset_right _ _)⟩,reunite (Finset.mem_powerset.mp hs)⟩
  · intro _ _; rfl

variable (c : Finset V → Nat)
def Independent (a b : Finset V) := ∀ x⊆a,∀ y⊆b,c (x∪y)=c x+c y
theorem partition_split {a b : Finset V} (dis : Disjoint a b) (h : Independent c a b) :
    Q c (a∪b)=Q c a*Q c b := by
  change zeta (fun s => (X : PowerSeries ℝ)^c s) (a∪b)=_
  rw [split_sum _ dis,Q,Q,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [h x (Finset.mem_powerset.mp hx) y (Finset.mem_powerset.mp hy),pow_add]

theorem numerator_split {a b : Finset V} (dis : Disjoint a b) (h : Independent c a b) :
    energyNum c (a∪b)=energyNum c a*Q c b+Q c a*energyNum c b := by
  change zeta (fun s => C ℝ (2*(c s:ℝ))*(X : PowerSeries ℝ)^c s) (a∪b)=_
  rw [split_sum _ dis,energyNum,Q,Q,energyNum,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  rw [h x (Finset.mem_powerset.mp hx) y (Finset.mem_powerset.mp hy),pow_add,Nat.cast_add,mul_add,map_add]
  ring

theorem energy_split {a b : Finset V} (dis : Disjoint a b) (h : Independent c a b)
    (ground : ∀ s⊆a∪b,c s=0 ↔ s=∅) : F c (a∪b)=F c a+F c b := by
  have ga := fun s (hs : s⊆a) => ground s (hs.trans (Finset.subset_union_left _ _))
  have gb := fun s (hs : s⊆b) => ground s (hs.trans (Finset.subset_union_right _ _))
  have nz : Q c (a∪b)≠0 := fun e => by
    have h1 := Qunit c _ ground
    rw [e,map_zero] at h1
    exact zero_ne_one h1
  apply mul_right_cancel₀ nz
  rw [normalized c _ ground,numerator_split c dis h,partition_split c dis h,
    ←normalized c _ ga,←normalized c _ gb]
  ring

theorem zeta_unique (f g : Finset V → ℝ) (s : Finset V)
    (e : ∀ t⊆s,zeta f t=zeta g t) : f s=g s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have z := e s Finset.Subset.rfl
    have self : s∈s.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
    have lower : (∑ t∈s.powerset.erase s,f t)=∑ t∈s.powerset.erase s,g t := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ne,hp⟩ := Finset.mem_erase.mp ht
      have sub := Finset.mem_powerset.mp hp
      exact ih t (sub.ssubset_of_ne ne) (fun v hv => e v (hv.trans sub))
    unfold zeta at z
    rw [← Finset.add_sum_erase _ _ self,←Finset.add_sum_erase _ g self,lower] at z
    exact add_right_cancel z

theorem restrict_inter (f : Finset V → ℝ) (t a : Finset V) :
    zeta (fun s => if s⊆a then f s else 0) t=zeta f (t∩a) := by
  unfold zeta
  rw [←Finset.sum_filter]
  congr 1
  ext s
  simp [Finset.subset_inter_iff]

theorem disconnected {u a b : Finset V} (hu : a∪b⊆u) (dis : Disjoint a b)
    (ha : a.Nonempty) (hb : b.Nonempty) (indep : Independent c a b)
    (ground : ∀ s⊆a∪b,c s=0 ↔ s=∅) (k : Nat) : phi c u k (a∪b)=0 := by
  let f := phi c u k
  let g := fun s => (if s⊆a then f s else 0)+(if s⊆b then f s else 0)
  have idn : f (a∪b)=g (a∪b) := by
    apply zeta_unique
    intro t ht
    have t1 := Finset.inter_subset_left t a
    have t2 := Finset.inter_subset_left t b
    have gh (v : Finset V) (hv : v⊆a∪b) := fun s (hs : s⊆v) => ground s (hs.trans hv)
    have h := energy_split c (dis.mono (Finset.inter_subset_right t a) (Finset.inter_subset_right t b))
      (fun x hx y hy => indep x (hx.trans (Finset.inter_subset_right t a)) y (hy.trans (Finset.inter_subset_right t b)))
      (gh _ ((reunite ht).le.trans ht))
    rw [reunite ht] at h
    have coeffId := congrArg (coeff ℝ k) h
    rw [map_add,extraction c u t (ht.trans hu) (gh t ht),
      extraction c u _ (t1.trans (ht.trans hu)) (gh _ (t1.trans ht)),
      extraction c u _ (t2.trans (ht.trans hu)) (gh _ (t2.trans ht))] at coeffId
    change zeta f t = ∑ x∈t.powerset, ((if x⊆a then f x else 0)+(if x⊆b then f x else 0))
    rw [Finset.sum_add_distrib]
    exact coeffId.trans (congrArg₂ (·+·) (restrict_inter f t a).symm (restrict_inter f t b).symm)
  have na : ¬a∪b⊆a := by
    obtain ⟨x,hx⟩ := hb
    exact fun h => Finset.disjoint_left.mp dis (h (Finset.mem_union_right _ hx)) hx
  have nb : ¬a∪b⊆b := by
    obtain ⟨x,hx⟩ := ha
    exact fun h => Finset.disjoint_left.mp dis hx (h (Finset.mem_union_left _ hx))
  simpa [g,na,nb,f] using idn

end
end Connected131
