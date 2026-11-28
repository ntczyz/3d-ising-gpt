import GraphWeight131
import RodTransfer131

namespace TreeGluing132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131
open Linked131 (zeta)
open scoped BigOperators
noncomputable section

def Cross (s t : Finset Point) (e : Edge) := (e.1∈s ∧ tip e∈t) ∨ (e.1∈t ∧ tip e∈s)

/-- A single allowed edge between disjoint supports. Either endpoint may also be absent. -/
structure Bond (s t : Finset Point) (u v : Point) where
  dis : Disjoint s t
  root_off : u∉t
  edge : Edge
  ends : (edge.1=u ∧ tip edge=v) ∨ (edge.1=v ∧ tip edge=u)
  only : ∀ e : Edge,Cross s t e → e=edge

theorem toggle {a b : Finset Point} (dis : Disjoint a b) :
    per (a∪b)+2*(boundary a∩boundary b).card=per a+per b := by
  have xor : boundary (a∪b)=(boundary a \ boundary b)∪(boundary b \ boundary a) := by
    ext e
    have sep (v : Point) : ¬(v∈a ∧ v∈b) := fun h => Finset.disjoint_left.mp dis h.1 h.2
    have l := sep e.1
    have r := sep (tip e)
    simp only [Finset.mem_union,Finset.mem_sdiff,mem_boundary]
    tauto
  have no : Disjoint (boundary a \ boundary b) (boundary b \ boundary a) :=
    Finset.disjoint_left.mpr (fun _ h j => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp j).1)
  unfold per
  rw [xor,Finset.card_union_of_disjoint no]
  have h := Finset.card_sdiff_add_card_inter (boundary a) (boundary b)
  have g := Finset.card_sdiff_add_card_inter (boundary b) (boundary a)
  rw [Finset.inter_comm] at g
  omega

theorem cross_iff {a b : Finset Point} (dis : Disjoint a b) (e : Edge) :
    e∈boundary a∩boundary b ↔ Cross a b e := by
  have sep (v : Point) : ¬(v∈a ∧ v∈b) := fun h => Finset.disjoint_left.mp dis h.1 h.2
  have h := sep e.1
  have j := sep (tip e)
  simp only [Finset.mem_inter,mem_boundary,Cross]
  tauto

theorem common {s t a b : Finset Point} {u v : Point} (h : Bond s t u v) (ha : a⊆s) (hb : b⊆t) :
    boundary a∩boundary b=if u∈a ∧ v∈b then {h.edge} else ∅ := by
  have nr : u∉b := fun hu => h.root_off (hb hu)
  have only (e : Edge) (cross : Cross a b e) : e=h.edge := by
    apply h.only
    exact cross.elim (fun z => Or.inl ⟨ha z.1,hb z.2⟩) (fun z => Or.inr ⟨hb z.1,ha z.2⟩)
  have self : Cross a b h.edge ↔ u∈a ∧ v∈b := by
    unfold Cross
    rcases h.ends with ⟨r,l⟩|⟨r,l⟩ <;> rw [r,l] <;> tauto
  ext e
  rw [cross_iff (h.dis.mono ha hb)]
  by_cases both : u∈a ∧ v∈b
  · rw [if_pos both,Finset.mem_singleton]
    exact ⟨only e,fun eqn => eqn ▸ self.mpr both⟩
  · simp only [if_neg both,Finset.not_mem_empty,iff_false]
    intro cross
    exact both (self.mp (only e cross ▸ cross))

theorem wall {s t a b : Finset Point} {u v : Point} (h : Bond s t u v) (ha : a⊆s) (hb : b⊆t) :
    per (a∪b)+(if u∈a ∧ v∈b then 2 else 0)=per a+per b := by
  have idn := toggle (h.dis.mono ha hb)
  rw [common h ha hb] at idn
  split_ifs at idn ⊢ <;> simpa using idn

variable {R : Type} [CommSemiring R]
def offWeight (w : R) (u : Point) (a : Finset Point) := if u∈a then 0 else w^per a
def onWeight (w : R) (u : Point) (a : Finset Point) := if u∈a then w^per a else 0
def off (w : R) (s : Finset Point) (u : Point) := zeta (offWeight w u) s
def occupied (w : R) (s : Finset Point) (u : Point) := zeta (onWeight w u) s
def part (w : R) (s : Finset Point) := zeta (fun a => w^per a) s

theorem states (w : R) (s : Finset Point) (u : Point) : part w s=off w s u+occupied w s u := by
  unfold part off occupied zeta
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : u∈a <;> simp [offWeight,onWeight,h]

theorem factor {s t : Finset Point} (dis : Disjoint s t) (f g j : Finset Point → R)
    (each : ∀ a⊆s,∀ b⊆t,f (a∪b)=g a*j b) : zeta f (s∪t)=zeta g s*zeta j t := by
  rw [Connected131.split_sum f dis,zeta,zeta,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b hb => each a (Finset.mem_powerset.mp ha) b (Finset.mem_powerset.mp hb))

theorem attach_off {s t : Finset Point} {u v : Point} (h : Bond s t u v) (w : R) :
    off w (s∪t) u=off w s u*(off w t v+occupied w t v) := by
  rw [←states]
  apply factor h.dis
  intro a ha b hb
  have nr : u∉b := fun hu => h.root_off (hb hu)
  have step := wall h ha hb
  by_cases z : u∈a
  · simp [offWeight,z]
  · simp [z] at step
    simp [offWeight,z,nr,step,pow_add]

theorem attach_on {s t : Finset Point} {u v : Point} (h : Bond s t u v) (w : R) :
    w^2*occupied w (s∪t) u=occupied w s u*(w^2*off w t v+occupied w t v) := by
  let msg := fun b : Finset Point => w^2*offWeight w v b+onWeight w v b
  have zmsg : zeta msg t=w^2*off w t v+occupied w t v := by
    simp only [msg,zeta,off,occupied,Finset.mul_sum,Finset.sum_add_distrib]
  rw [←zmsg,show w^2*occupied w (s∪t) u=zeta (fun a => w^2*onWeight w u a) (s∪t) from Finset.mul_sum ..]
  apply factor h.dis
  intro a ha b hb
  have nr : u∉b := fun hu => h.root_off (hb hu)
  have step := wall h ha hb
  by_cases x : u∈a
  · by_cases y : v∈b
    · simp only [x,y,and_self,if_true] at step
      simp only [msg,offWeight,onWeight,Finset.mem_union,x,y,true_or,if_true,mul_zero,zero_add]
      rw [mul_comm,←pow_add,step,pow_add]
    · simp [y] at step
      simp [msg,offWeight,onWeight,x,y,step,pow_add,mul_comm,mul_left_comm,mul_assoc]
  · simp [onWeight,x,nr]

end
end TreeGluing132
