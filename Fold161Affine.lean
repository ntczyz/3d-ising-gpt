import Fold161Count
open Finset Tile148 Classical Fold160
open scoped BigOperators symmDiff
noncomputable section
namespace Fold161
variable {n : ℕ}
local notation "Kset" => Finset (Key n)

theorem xor_mono (S T : Kset) (x : Config (Node n)) :
    mono read (S ∆ T) x = mono read S x * mono read T x := by
  have h : S ∆ T = (S ∪ T) \ (S ∩ T) := by
    ext e
    rw [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    tauto
  let f := fun e : Key n => read e x
  have q : (∏ e ∈ S ∩ T,f e)^2=1 := by rw [←prod_pow]; simp [f,read_sq]
  have z : S ∩ T ⊆ S ∪ T := fun _ h => mem_union.mpr (Or.inl (mem_inter.mp h).1)
  rw [h]
  change (∏ e ∈ (S ∪ T) \ (S ∩ T),f e)=(∏ e ∈ S,f e)*(∏ e ∈ T,f e)
  rw [←prod_union_inter,←prod_sdiff z,mul_assoc,←sq,q,mul_one]

theorem xor_even {S T : Kset} (a : even read S) (b : even read T) :
    even read (S ∆ T) := by
  intro x
  rw [xor_mono,a x,b x,mul_one]

def viable (p : ArrayC (n+1)) (S : Kset) : Prop := ∀ e,adjust p S e ≠ (0,0)
def choices (p : ArrayC (n+1)) : Finset Kset :=
  univ.filter (fun S => even read S ∧ viable p S)

def flexible (p : ArrayC (n+1)) : Kset :=
  univ.filter (fun e => adjust p ∅ e ≠ (0,0) ∧ adjust p univ e ≠ (0,0))

theorem local_dep (p : ArrayC (n+1)) {S T : Kset} {e : Key n} (h : e∈S ↔ e∈T) :
    adjust p S e = adjust p T e := by
  simp only [adjust,update,h]

theorem differs {p : ArrayC (n+1)} {S T : Kset}
    (a : viable p S) (b : viable p T) : S ∆ T ⊆ flexible p := by
  intro e h
  have l {U : Kset} (g : viable p U) (j : e∈U) : adjust p univ e ≠ (0,0) := by
    rw [local_dep p (T:=U) (by simp [j])]
    exact g e
  have r {U : Kset} (g : viable p U) (j : e∉U) : adjust p ∅ e ≠ (0,0) := by
    rw [local_dep p (T:=U) (by simp [j])]
    exact g e
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases mem_symmDiff.mp h with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨r b v,l a u⟩
  · exact ⟨r a v,l b u⟩

theorem toggle_ok {p : ArrayC (n+1)} {S T : Kset} (a : viable p S)
    (b : T ⊆ flexible p) : viable p (S ∆ T) := by
  intro e
  by_cases h : e ∈ T
  · have g := (mem_filter.mp (b h)).2
    by_cases j : e ∈ S ∆ T
    · rw [local_dep p (T:=univ) (by simp [j])]
      exact g.2
    · rw [local_dep p (T:=∅) (by simp [j])]
      exact g.1
  · rw [local_dep p (T:=S) (by simp [mem_symmDiff,h])]
    exact a e

#print axioms xor_mono
#print axioms differs
#print axioms toggle_ok
end Fold161
