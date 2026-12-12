import Fold162Gauge
open Finset Tile148 Classical Fold160 Fold161 Fold162
open scoped BigOperators
noncomputable section
namespace Fold163

def rich (p : C) := p.1≠0 ∧ p.2≠0
def mass (p : C) := p.1+p.2
def flat (p : C) := p.1=0 ∨ p.2=0 ∨ p.1=p.2
def pair (b : Bool) (p q : C) := if b then live p q else off p q

theorem rich_pair (b : Bool) (p q : C) : rich (pair b p q) ↔ rich p ∧ rich q := by
  cases b <;> simp [pair,rich,live,off] <;> tauto

theorem add_zero {x y : ℝ} (h : 0≤x) (k : 0≤y) : x+y=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro q; constructor <;> linarith
  · rintro ⟨rfl,rfl⟩; norm_num

theorem rich_mul {p q : C} (a : nn p) (b : nn q) (c : mul p q≠(0,0)) :
    rich (mul p q) ↔ rich p ∨ rich q := by
  have l := add_zero (mul_nonneg a.1 b.1) (mul_nonneg a.2 b.2)
  have r := add_zero (mul_nonneg a.1 b.2) (mul_nonneg a.2 b.1)
  simp only [rich,Fold160.mul,ne_eq,Prod.mk.injEq,l,r,mul_eq_zero] at c ⊢
  by_cases h₁ : p.1=0 <;> by_cases h₂ : p.2=0 <;> by_cases h₃ : q.1=0 <;> by_cases h₄ : q.2=0 <;>
    simp [h₁,h₂,h₃,h₄] at c ⊢

theorem mass_mul (p q : C) : mass (mul p q)=mass p * mass q := by
  simp only [mass,Fold160.mul]
  ring

theorem flat_mul {p q : C} (a : flat p) (b : flat q) : flat (mul p q) := by
  rcases a with h|h|h <;> rcases b with g|g|g <;>
    simp [flat,Fold160.mul,h,g,add_comm]

theorem flat_pair {p q : C} (b : Bool) (u : flat p) (v : flat q) : flat (pair b p q) := by
  cases b <;> rcases u with h|h|h <;> rcases v with k|k|k <;>
    simp [flat,pair,off,live,h,k]

def copies (p q : C) : ℝ := if rich p ∨ rich q then 2 else 1

theorem balance {p q : C} (b : Bool) (u : flat p) (v : flat q)
    (h : pair b p q≠(0,0)) :
    copies p q * mass (pair b p q)=mass p * mass q := by
  rw [copies]
  split
  · rename_i g
    rcases g with l|r
    · have e := (u.resolve_left l.1).resolve_left l.2
      cases b <;> simp only [pair,off,live,mass,e,if_true,Bool.false_eq_true,if_false] <;> ring
    · have e := (v.resolve_left r.1).resolve_left r.2
      cases b <;> simp only [pair,off,live,mass,e,if_true,Bool.false_eq_true,if_false] <;> ring
  · rename_i g
    have a : p.1=0 ∨ p.2=0 := by by_contra z;exact g (.inl ⟨fun i=>z (.inl i),fun i=>z (.inr i)⟩)
    have d : q.1=0 ∨ q.2=0 := by by_contra z;exact g (.inr ⟨fun i=>z (.inl i),fun i=>z (.inr i)⟩)
    cases b <;> rcases a with i|i <;> rcases d with j|j <;>
      simp [pair,live,off,mass,i,j] at h ⊢

#print axioms rich_mul
#print axioms balance
end Fold163
