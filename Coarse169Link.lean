import Coarse169Count
import Mathlib.Data.Fin.Basic
open Gate165 Grid165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Coarse169

def twice (m : ℕ) := m+m+1
abbrev Segment (m : ℕ) := Fin (m+1)
abbrev Box (m n p : ℕ) := Site (Segment m) (Segment n) (Segment p)
abbrev Large (m n p : ℕ) := Cells (twice m) (twice n) (twice p)
variable {m n p : ℕ}

def pack (i : Segment m) (d : Bool) : Segment (twice m) :=
  ⟨2*i.val+d.toNat, by unfold twice; cases d <;> simp <;> omega⟩

theorem separate {i j : Segment m} {d t : Bool} (q : pack i d=pack j t) :
    i=j ∧ d=t := by
  have h := congrArg Fin.val q
  simp only [pack] at h
  rw [Fin.ext_iff]
  cases d <;> cases t <;> simp at h ⊢ <;> omega

theorem forward (i : Segment m) (d : Bool) :
    pack (if d then turnBy m i else i) (!d)=turnBy (twice m) (pack i d) := by
  apply Fin.ext
  change (pack (if d then i+1 else i) (!d)).val=(pack i d+1).val
  have h : pack i d=Fin.last (twice m) ↔ i=Fin.last m ∧ d=true := by
    rw [Fin.ext_iff,Fin.ext_iff]
    simp only [pack,Fin.val_last,twice]
    cases d <;> simp <;> omega
  rw [Fin.val_add_one]
  simp only [h]
  cases d
  · simp [pack]
  · simp only [if_true,pack,Bool.not_true,Bool.toNat_false,Bool.toNat_true,
      Fin.val_add_one,and_true]
    split <;> omega

def toLarge (v : Box m n p) : Large m n p :=
  (pack v.1.1 v.2.1,pack v.1.2.1 v.2.2.1,pack v.1.2.2 v.2.2.2)

theorem large_bij (m n p : ℕ) :
    Function.Bijective (toLarge : Box m n p → Large m n p) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨⟨i,j,k⟩,a,b,c⟩ ⟨⟨u,v,w⟩,d,e,f⟩ q
    simp only [toLarge,Prod.mk.injEq] at q
    obtain ⟨rfl,rfl⟩ := separate q.1
    obtain ⟨rfl,rfl⟩ := separate q.2.1
    obtain ⟨rfl,rfl⟩ := separate q.2.2
    rfl
  · simp only [Box,Segment,Site,Corner,Large,Cells,Cell,twice,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool]
    ring

def axisScale (m n p : ℕ) := Equiv.ofBijective _ (large_bij m n p)

theorem commute_step (i : Axis) (v : Box m n p) :
    axisScale m n p (advance (torus m n p) i v) =
      step (torus (twice m) (twice n) (twice p)) i (axisScale m n p v) := by
  change toLarge _ = step _ _ (toLarge v)
  cases i <;> simp only [advance,torus,step,toLarge,forward]

#print axioms forward
#print axioms large_bij
#print axioms commute_step
end Coarse169
