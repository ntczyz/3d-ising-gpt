import EndpointCost131
import CutCount131

namespace GraphWeight131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131 CutCount131 EndpointCost131 AnimalSize131 Linked131
open scoped BigOperators
noncomputable section

def incoming (s : Finset Point) :=
  (s ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun e => back e.1 e.2∈s)

theorem incoming_image (s : Finset Point) : (incoming s).image fromTip=edges s := by
  ext e
  obtain ⟨p,d⟩ := e
  simp only [incoming,Finset.mem_image,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,
    edge_mem]
  constructor
  · rintro ⟨⟨q,j⟩,⟨hq,hb⟩,eqn⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqn
    exact ⟨hb,by simpa only [tip_back] using hq⟩
  · rintro ⟨hp,ht⟩
    exact ⟨(tip (p,d),d),⟨ht,by simpa only [back_tip] using hp⟩,by simp [fromTip,back_tip]⟩

theorem perimeter_edges (s : Finset Point) : per s+2*(edges s).card=6*s.card := by
  have inc : (incoming s).card=(edges s).card := by
    rw [←incoming_image,Finset.card_image_of_injective _ fromTip_inj]
  have first : (edges s).card+(upper s).card=3*s.card := by
    unfold edges upper
    rw [Finset.filter_card_add_filter_neg_card_eq_card,Finset.card_product]
    simp [Nat.mul_comm]
  have second : (incoming s).card+(lower s).card=3*s.card := by
    unfold incoming lower
    rw [Finset.filter_card_add_filter_neg_card_eq_card,Finset.card_product]
    simp [Nat.mul_comm]
  rw [per,partition,Finset.card_union_of_disjoint (disjoint s),Finset.card_image_of_injective _ fromTip_inj]
  omega

theorem powerset_sum {R : Type*} [AddCommMonoid R] (f : Point → Point) (s : Finset Point)
    (inj : Set.InjOn f (s : Set Point)) (G : Finset Point → R) :
    (∑ u∈(s.image f).powerset,G u)=∑ u∈s.powerset,G (u.image f) := by
  classical
  symm
  apply Finset.sum_bij (fun u _ => u.image f)
  · intro u hu
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hu))
  · intro u hu v hv eqn
    have su := Finset.mem_powerset.mp hu
    have sv := Finset.mem_powerset.mp hv
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,e⟩ := Finset.mem_image.mp (eqn ▸ Finset.mem_image_of_mem f hp)
      exact inj (sv hq) (su hp) e ▸ hq
    · intro hp
      obtain ⟨q,hq,e⟩ := Finset.mem_image.mp (eqn.symm ▸ Finset.mem_image_of_mem f hp)
      exact inj (su hq) (sv hp) e ▸ hq
  · intro u hu
    have sub := Finset.mem_powerset.mp hu
    refine ⟨s.filter (fun p => f p∈u),Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub hy)
      exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hx,hy⟩)
  · intros
    rfl

theorem weight_of_edges (f : Point → Point) (s : Finset Point) (inj : Set.InjOn f (s : Set Point))
    (keep : ∀ t⊆s,(edges (t.image f)).card=(edges t).card) (k : ℕ) :
    Orbit131.weight k (s.image f)=Orbit131.weight k s := by
  have size (t : Finset Point) (ht : t⊆s) : (t.image f).card=t.card :=
    Finset.card_image_iff.mpr (inj.mono ht)
  have preserve (t : Finset Point) (ht : t⊆s) : per (t.image f)=per t := by
    have p := perimeter_edges (t.image f)
    rw [size t ht,keep t ht] at p
    have q := perimeter_edges t
    omega
  have energy (t : Finset Point) (ht : t⊆s) : F per (t.image f)=F per t := by
    have mask (i : Finset Point) (hi : i∈t.powerset) := preserve i ((Finset.mem_powerset.mp hi).trans ht)
    have part : Q per (t.image f)=Q per t := by
      rw [Q,powerset_sum _ _ (inj.mono ht),Q]
      exact Finset.sum_congr rfl (fun i hi => by rw [mask i hi])
    have num : energyNum per (t.image f)=energyNum per t := by
      rw [energyNum,powerset_sum _ _ (inj.mono ht),energyNum]
      exact Finset.sum_congr rfl (fun i hi => by rw [mask i hi])
    rw [F,part,num,F]
  apply Connected131.zeta_unique (fun u => phi per (s.image f) k (u.image f)) (phi per s k) s
  intro t ht
  unfold zeta
  rw [←powerset_sum _ _ (inj.mono ht),←energy_coefficient (Finset.image_subset_image ht) k,
    ←energy_coefficient ht k,energy _ ht]

def grade (p : Point) : ℤ := p.1+p.2.1+p.2.2
theorem grade_tip (e : Edge) : grade (tip e)=grade e.1+1 := by
  rcases e with ⟨⟨x,y,z⟩,d⟩
  fin_cases d <;> simp [tip,grade] <;> omega

def ends (e : Edge) : Point × Point := (e.1,tip e)
def reverse (e : Edge) : Point × Point := (tip e,e.1)
theorem ends_inj : Function.Injective ends := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  obtain ⟨rfl,dir⟩ := Prod.mk.inj h
  rcases p with ⟨x,y,z⟩
  fin_cases i <;> fin_cases j <;> simp_all [tip]
theorem reverse_inj : Function.Injective reverse := by
  intro e a eqn
  exact ends_inj (congrArg Prod.swap eqn)

def ordered (s : Finset Point) : Finset (Point × Point) := by
  classical
  exact (s ×ˢ s).filter (fun e => Adj e.1 e.2)
theorem ordered_mem (s : Finset Point) (p q : Point) :
    (p,q)∈ordered s ↔ (p∈s ∧ q∈s) ∧ Adj p q := by classical simp [ordered]
theorem orientations (s : Finset Point) :
    ordered s=(edges s).image ends∪(edges s).image reverse := by
  ext ⟨p,q⟩
  rw [ordered_mem,Finset.mem_union]
  constructor
  · rintro ⟨⟨hp,hq⟩,e,h|h⟩
    · left
      exact Finset.mem_image.mpr ⟨e,(edge_mem _ _).mpr ⟨h.1 ▸ hp,h.2 ▸ hq⟩,Prod.ext h.1 h.2⟩
    · right
      exact Finset.mem_image.mpr ⟨e,(edge_mem _ _).mpr ⟨h.1 ▸ hq,h.2 ▸ hp⟩,Prod.ext h.2 h.1⟩
  · rintro (l|r)
    · obtain ⟨e,he,eqn⟩ := Finset.mem_image.mp l
      obtain ⟨h0,h1⟩ := Prod.mk.inj eqn
      exact ⟨(h0 ▸ h1 ▸ (edge_mem _ _).mp he),e,Or.inl ⟨h0,h1⟩⟩
    · obtain ⟨e,he,eqn⟩ := Finset.mem_image.mp r
      obtain ⟨h0,h1⟩ := Prod.mk.inj eqn
      obtain ⟨hl,hr⟩ := (edge_mem _ _).mp he
      exact ⟨⟨h0 ▸ hr,h1 ▸ hl⟩,e,Or.inr ⟨h1,h0⟩⟩

theorem ordered_card (s : Finset Point) : (ordered s).card=2*(edges s).card := by
  have dis : Disjoint ((edges s).image ends) ((edges s).image reverse) := by
    apply Finset.disjoint_left.mpr
    intro pair h₁ h₂
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨t,_,eqn⟩ := Finset.mem_image.mp h₂
    obtain ⟨h0,h1⟩ := Prod.mk.inj eqn
    have d1 := grade_tip e
    have d2 := grade_tip t
    rw [h0] at d2
    rw [h1] at d2
    omega
  rw [orientations,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ ends_inj,
    Finset.card_image_of_injective _ reverse_inj]
  omega

theorem adj_count (f : Point → Point) (s : Finset Point) (inj : Set.InjOn f (s : Set Point))
    (adj : ∀ p∈s,∀ q∈s,Adj (f p) (f q) ↔ Adj p q) :
    (edges (s.image f)).card=(edges s).card := by
  let pair := fun pq : Point × Point => (f pq.1,f pq.2)
  have bij : ordered (s.image f)=(ordered s).image pair := by
    ext ⟨x,y⟩
    rw [ordered_mem]
    constructor
    · rintro ⟨⟨hx,hy⟩,he⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨(p,q),(ordered_mem _ _ _).mpr ⟨⟨hp,hq⟩,(adj p hp q hq).mp he⟩,rfl⟩
    · intro hit
      obtain ⟨⟨p,q⟩,hm,eqn⟩ := Finset.mem_image.mp hit
      obtain ⟨⟨hp,hq⟩,he⟩ := (ordered_mem _ _ _).mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqn
      exact ⟨⟨Finset.mem_image_of_mem f hp,Finset.mem_image_of_mem f hq⟩,(adj _ hp _ hq).mpr he⟩
  have ii : Set.InjOn pair (ordered s : Set (Point × Point)) := by
    rintro ⟨p,q⟩ hp ⟨v,w⟩ hv eqn
    obtain ⟨⟨hp₁,hp₂⟩,_⟩ := (ordered_mem _ _ _).mp hp
    obtain ⟨⟨hv₁,hv₂⟩,_⟩ := (ordered_mem _ _ _).mp hv
    exact Prod.ext (inj hp₁ hv₁ (Prod.mk.inj eqn).1) (inj hp₂ hv₂ (Prod.mk.inj eqn).2)
  have cnt := congrArg Finset.card bij
  rw [Finset.card_image_iff.mpr ii,ordered_card,ordered_card] at cnt
  omega

theorem invariant (f : Point → Point) (s : Finset Point) (inj : Set.InjOn f (s : Set Point))
    (adj : ∀ p∈s,∀ q∈s,Adj (f p) (f q) ↔ Adj p q) (k : ℕ) :
    Orbit131.weight k (s.image f)=Orbit131.weight k s :=
  weight_of_edges f s inj (fun t sub =>
    adj_count f t (inj.mono sub) (fun p hp q hq => adj p (sub hp) q (sub hq))) k

end
end GraphWeight131
