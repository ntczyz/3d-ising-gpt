import CubicSupport131

namespace EndpointCost131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131
open scoped BigOperators

def fromTip (p : Edge) : Edge := (back p.1 p.2,p.2)

theorem fromTip_inj : Function.Injective fromTip := by
  intro a b e
  have dirs := congrArg Prod.snd e
  have pos := congrArg tip e
  exact Prod.ext (by simpa only [fromTip,tip_back] using pos) dirs

def upper (s : Finset Point) : Finset Edge := (s ×ˢ Finset.univ).filter fun e => tip e∉s
def lower (s : Finset Point) : Finset Edge := (s ×ˢ Finset.univ).filter fun e => back e.1 e.2∉s

theorem partition (s : Finset Point) :
    boundary s = upper s ∪ (lower s).image fromTip := by
  ext e
  obtain ⟨p,d⟩ := e
  simp only [mem_boundary,Finset.mem_union,upper,lower,Finset.mem_filter,
    Finset.mem_product,Finset.mem_univ,and_true,Finset.mem_image]
  constructor
  · intro h
    by_cases hp : p∈s
    · exact Or.inl ⟨hp,fun ht => h ⟨fun _ => ht,fun _ => hp⟩⟩
    · have ht : tip (p,d)∈s := by tauto
      exact Or.inr ⟨(tip (p,d),d),⟨ht,by simpa only [back_tip] using hp⟩,by simp [fromTip,back_tip]⟩
  · rintro (⟨hp,ht⟩|⟨⟨q,i⟩,⟨hq,hb⟩,e⟩)
    · tauto
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp only [tip_back]
      tauto

theorem disjoint (s : Finset Point) : Disjoint (upper s) ((lower s).image fromTip) := by
  rw [Finset.disjoint_left]
  intro e he hl
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hl
  exact (Finset.mem_filter.mp hq).2 (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1

def tally (s : Finset Point) : Nat := ∑ p∈s,∑ d : Fin 3,
  ((if tip (p,d)∈s then 0 else 1) + (if back p d∈s then 0 else 1))

theorem cardinal (s : Finset Point) : per s = tally s := by
  rw [per,partition,Finset.card_union_of_disjoint (disjoint s),Finset.card_image_of_injective _ fromTip_inj]
  unfold tally upper lower
  have cnt (u : Finset Edge) (P : Edge → Prop) [DecidablePred P] :
      (u.filter P).card=∑ e∈u,if P e then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [cnt,cnt,Finset.sum_product,Finset.sum_product,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [←Finset.sum_add_distrib]
  simp only [ite_not]

end EndpointCost131
