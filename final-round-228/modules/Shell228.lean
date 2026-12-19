import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset
variable {X : Type} [DecidableEq X]
variable (f : X→ℕ)

theorem hole (U : Finset X) : ∃r:ℕ,r≤U.card ∧ r∉U.image f := by
  by_contra h
  have h' : range (U.card+1)⊆U.image f := by
    intro i hi
    by_contra he
    exact h ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),he⟩
  have g := (card_le_card h').trans card_image_le
  rw [card_range] at g
  exact Nat.not_succ_le_self _ g

def radius (U : Finset X) := Nat.find (hole f U)

theorem radiusBound (S T : Finset X) : radius f (S∪T)≤S.card+T.card :=
  (Nat.find_spec (hole f (S∪T))).1.trans (card_union_le S T)

theorem missing (U:Finset X) (x:X) (e:f x=radius f U) : x∉U :=
  fun h=>(Nat.find_spec (hole f U)).2 (mem_image.mpr ⟨x,h,e⟩)

def mix (r : ℕ) (S T:Finset X) := S.filter (fun x=> r≤f x) ∪ T.filter (fun x=>f x<r)

theorem memMix (r:ℕ) (S T:Finset X) (x:X) :
    x∈mix f r S T ↔ (x∈S ∧ r≤f x) ∨ (x∈T ∧ f x<r) := by
  simp only [mix,mem_union,mem_filter]

theorem unionMix (r:ℕ) (S T:Finset X) : mix f r S T ∪ mix f r T S=S∪T := by
  ext x
  rcases lt_or_ge (f x) r with h|h
  · simp [memMix,h,not_le.mpr h,or_comm]
  · simp [memMix,h,not_lt.mpr h]

theorem doubleMix (r:ℕ) (S T:Finset X) : mix f r (mix f r S T) (mix f r T S)=S := by
  ext x
  rcases lt_or_ge (f x) r with h|h
  · simp [memMix,h,not_le.mpr h]
  · simp [memMix,h,not_lt.mpr h]

theorem cardMix (r:ℕ) (S T:Finset X) :
    (mix f r S T).card+(mix f r T S).card=S.card+T.card := by
  have p : mix f r S T ∩ mix f r T S=S∩T := by
    ext x
    rcases lt_or_ge (f x) r with h|h
    · simp [memMix,h,not_le.mpr h,and_comm]
    · simp [memMix,h,not_lt.mpr h]
  rw [←card_union_add_card_inter,unionMix,p,card_union_add_card_inter]

theorem subsetMix (r:ℕ) (S T A:Finset X) (u:S⊆A) (v:∀x,f x<r→x∈A) : mix f r S T⊆A := by
  intro x hx
  rcases (memMix f r S T x).mp hx with h|h
  · exact u h.1
  · exact v x h.2

theorem memRoot (S T:Finset X) (x:X) (v:f x=0) :
    x∈mix f (radius f (S∪T)) S T ↔ x∈T := by
  by_cases h : f x=radius f (S∪T)
  · have u := missing f _ _ h
    simp only [mem_union,not_or] at u
    simp [memMix,u.1,u.2]
  · have a : f x<radius f (S∪T) := lt_of_le_of_ne (by rw [v]; exact Nat.zero_le _) h
    simp [memMix,a,not_le.mpr a]

def swapR (n:ℕ) (p:Finset X × Finset X) :=
  if p.1.card+p.2.card≤n then radius f (p.1∪p.2) else 0

def switch (n:ℕ) (p:Finset X × Finset X) :=
  (mix f (swapR f n p) p.1 p.2,mix f (swapR f n p) p.2 p.1)

theorem switchTwice (n:ℕ) (p:Finset X × Finset X) : switch f n (switch f n p)=p := by
  have h : swapR f n (switch f n p)=swapR f n p := by
    simp only [switch,swapR,cardMix,unionMix]
  rw [switch,h]
  simp only [switch,doubleMix,Prod.mk.eta]

theorem swapBound (n:ℕ) (p:Finset X × Finset X) : swapR f n p≤n := by
  unfold swapR
  split
  · exact (radiusBound f _ _).trans (by assumption)
  · exact Nat.zero_le _

theorem switchMem (n:ℕ) (A B:Finset X) (p:Finset X × Finset X)
    (a:∀x,f x<n→x∈A) (b:∀x,f x<n→x∈B) (hp:p∈A.powerset×ˢ B.powerset) :
    switch f n p∈A.powerset×ˢ B.powerset := by
  simp only [mem_product,mem_powerset] at hp ⊢
  exact ⟨subsetMix _ _ _ _ _ hp.1 (fun x h=>a x (h.trans_le (swapBound f n p))),
    subsetMix _ _ _ _ _ hp.2 (fun x h=>b x (h.trans_le (swapBound f n p)))⟩

#print axioms hole
#print axioms cardMix
#print axioms memRoot
#print axioms switchTwice
#print axioms switchMem

end Audit228
end
