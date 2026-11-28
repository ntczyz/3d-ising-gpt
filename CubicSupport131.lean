import Connected131
import Incident102

namespace CubicSupport131
open Sparse57 (Point)
open Incident102 (Edge tip)
open Linked131 Connected131 PowerSeries
open scoped BigOperators
noncomputable section

def back (p : Point) (d : Fin 3) : Point :=
  if d=0 then (p.1-1,p.2.1,p.2.2) else if d=1 then (p.1,p.2.1-1,p.2.2) else (p.1,p.2.1,p.2.2-1)
theorem back_tip (p : Point) (d : Fin 3) : back (tip (p,d)) d=p := by
  rcases p with ⟨x,y,z⟩
  fin_cases d <;> simp [back,tip]
theorem tip_back (p : Point) (d : Fin 3) : tip (back p d,d)=p := by
  rcases p with ⟨x,y,z⟩
  fin_cases d <;> simp [back,tip]

def incident (t : Finset Point) : Finset Edge :=
  t.biUnion (fun p => Finset.univ.biUnion (fun d : Fin 3 => {(p,d),(back p d,d)}))
theorem mem_incident (t : Finset Point) (e : Edge) : e∈incident t ↔ e.1∈t ∨ tip e∈t := by
  rcases e with ⟨q,b⟩
  simp only [incident,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨p,hp,d,h|h⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inl hp
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr ((tip_back p b).symm ▸ hp)
  · rintro (hq|hq)
    · exact ⟨q,hq,b,Or.inl rfl⟩
    · exact ⟨tip (q,b),hq,b,Or.inr (by rw [back_tip])⟩

def boundary (s : Finset Point) := (incident s).filter (fun e => ¬((e.1∈s) ↔ (tip e∈s)))
def per (s : Finset Point) := (boundary s).card
theorem mem_boundary (s : Finset Point) (e : Edge) :
    e∈boundary s ↔ ¬((e.1∈s) ↔ (tip e∈s)) := by
  simp only [boundary,Finset.mem_filter,mem_incident]
  tauto

theorem subadd (a b : Finset Point) : per (a∪b)≤per a+per b := by
  apply (Finset.card_le_card (s:=boundary (a∪b)) (t:=boundary a∪boundary b) _).trans (Finset.card_union_le _ _)
  intro e
  simp only [mem_boundary,Finset.mem_union]
  tauto

theorem ground (s : Finset Point) : per s=0 ↔ s=∅ := by
  by_cases empty : s=∅
  · simp [empty,per,boundary,incident]
  · rw [iff_false_intro empty]
    have hs := Finset.nonempty_iff_ne_empty.mpr empty
    let xs := s.image (fun p : Point => p.1)
    have hx : xs.Nonempty := hs.image _
    obtain ⟨p,hp,eqn⟩ := Finset.mem_image.mp (Finset.max'_mem xs hx)
    let e : Edge := (p,0)
    have off : tip e ∉s := by
      intro h
      have le := Finset.le_max' xs (tip e).1 (Finset.mem_image_of_mem _ h)
      rw [←eqn] at le
      rcases p with ⟨x,y,z⟩
      simp [e,tip] at le
    have he : e∈boundary s := (mem_boundary s e).mpr (fun h => off (h.mp hp))
    exact iff_false_intro (Nat.ne_of_gt (Finset.card_pos.mpr ⟨e,he⟩))

def Apart (a b : Finset Point) := ∀ e : Edge,
    ¬(e.1∈a ∧ tip e∈b) ∧ ¬(e.1∈b ∧ tip e∈a)

theorem cost_independent {a b : Finset Point} (h : Apart a b) (dis : Disjoint a b) :
    Independent per a b := by
  intro x hx y hy
  have local_sep (p : Point) : ¬(p∈x ∧ p∈y) :=
    fun z => (Finset.disjoint_left.mp dis) (hx z.1) (hy z.2)
  have reach (e : Edge) : ¬(e.1∈x ∧ tip e∈y) ∧ ¬(e.1∈y ∧ tip e∈x) :=
    ⟨fun z => (h e).1 ⟨hx z.1,hy z.2⟩,fun z => (h e).2 ⟨hy z.1,hx z.2⟩⟩
  have cut : boundary (x∪y)=boundary x∪boundary y := by
    ext e
    simp only [Finset.mem_union,mem_boundary]
    have h1 := local_sep e.1
    have h2 := local_sep (tip e)
    have h3 := reach e
    tauto
  have no : Disjoint (boundary x) (boundary y) := by
    apply Finset.disjoint_left.mpr
    intro e ha hb
    rw [mem_boundary] at ha hb
    have h1 := local_sep e.1
    have h2 := local_sep (tip e)
    have h3 := reach e
    tauto
  exact (congrArg Finset.card cut).trans (Finset.card_union_of_disjoint no)

theorem energy_coefficient {t u : Finset Point} (h : t⊆u) (k : Nat) :
    coeff ℝ k (F per t)=∑ s∈t.powerset,phi per u k s :=
  extraction per u t h (fun s _ => ground s) k

theorem cost_cutoff (u s : Finset Point) (k : Nat) (small : k<per s) : phi per u k s=0 :=
  support_order per u subadd k s small

theorem disconnected_zero {u a b : Finset Point} (hu : a∪b⊆u) (dis : Disjoint a b)
    (ha : a.Nonempty) (hb : b.Nonempty) (sep : Apart a b) (k : Nat) :
    phi per u k (a∪b)=0 := disconnected per hu dis ha hb (cost_independent sep dis) (fun s _ => ground s) k

def bondNum (t : Finset Point) (e : Edge) : PowerSeries ℝ :=
  ∑ s∈t.powerset,if e∈boundary s then 2*(X : PowerSeries ℝ)^per s else 0
theorem all_bonds (t : Finset Point) :
    F per t = ∑ e∈incident t, bondNum t e*(Q per t)⁻¹ := by
  unfold F bondNum
  rw [←Finset.sum_mul]
  congr 1
  unfold energyNum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have bd : boundary s⊆incident t := by
    intro e he
    rw [mem_incident]
    rcases (mem_incident s e).mp (Finset.mem_filter.mp he).1 with h|h
    · exact Or.inl (Finset.mem_powerset.mp hs h)
    · exact Or.inr (Finset.mem_powerset.mp hs h)
  rw [← Finset.sum_filter]
  have f : (incident t).filter (fun e => e∈boundary s)=boundary s := by
    ext e; simp only [Finset.mem_filter]; exact ⟨And.right,fun h => ⟨bd h,h⟩⟩
  rw [f,Finset.sum_const,nsmul_eq_mul]
  simp [per,map_mul,mul_comm,mul_assoc,mul_left_comm]

end
end CubicSupport131
