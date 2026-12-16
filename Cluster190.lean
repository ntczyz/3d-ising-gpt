import Dynamics190
import Mathlib.Tactic.FieldSimp

/-! No enumeration of connected components is needed. A spin labelling
is admissible if it is constant along the equality constraints. A separating
labelling pairs all contributions of opposite sign. -/
namespace Cluster190
open Finset Dynamics190 Flip190
open scoped BigOperators
noncomputable section
open Classical
variable {V : Type*}
local notation "Ω" => V → Bool

def agrees (C : V → V → Prop) (s : Ω) := ∀ x y, C x y → s x=s y
def joins (C : V → V → Prop) (x y : V) := ∀ s, agrees C s → s x=s y
def good (C : V → V → Prop) (F : (Ω) → ℝ) := ∀ s, agrees C s → F s=1
def twist (s a : Ω) : Ω := fun i => decide (s i = a i)
def character (F : (Ω) → ℝ) := ∀ s a, F (twist s a)=F s*F a

theorem downward {C D : V → V → Prop} {s : Ω}
    (h : ∀ x y, C x y → D x y) (u : agrees D s) : agrees C s :=
  fun x y p => u x y (h x y p)

theorem joins_mono {C D : V → V → Prop}
    (h : ∀ x y, C x y → D x y) (x y : V) (u : joins C x y) : joins D x y :=
  fun _ a => u _ (downward h a)

theorem good_mono {C D : V → V → Prop}
    (h : ∀ x y, C x y → D x y) (F : (Ω) → ℝ) (u : good C F) : good D F :=
  fun _ a => u _ (downward h a)

theorem twice (s : Ω) : Function.Involutive (twist s) := by
  intro a
  funext i
  unfold twist
  cases s i <;> cases a i <;> decide

theorem stable {C : V → V → Prop} {s : Ω} (h : agrees C s) (a : Ω) :
    agrees C (twist s a) ↔ agrees C a := by
  have f (b : Ω) (u : agrees C b) : agrees C (twist s b) := by
    intro x y e
    simp only [twist,h x y e,u x y e]
  exact ⟨fun u => (twice s a) ▸ (f _ u),f _⟩

theorem spin_product (s a : Ω) (i : V) :
    spin (twist s a i)=spin (s i)*spin (a i) := by
  unfold twist
  cases s i <;> cases a i <;> norm_num [spin]

theorem parity_char (A : Finset V) : character (parity A) := by
  intro s a
  simp only [parity,spin_product,prod_mul_distrib]

theorem edge_char (x y : V) : character (fun s => bond s x y) := by
  intro s a
  simp only [bond,spin_product]
  ring

theorem edge_good (C : V → V → Prop) (x y : V) :
    good C (fun s => bond s x y) ↔ joins C x y := by
  constructor
  · intro h s u
    have z := h s u
    unfold bond at z
    cases a : s x <;> cases b : s y <;> norm_num [a,b,spin] at z ⊢
  · intro h s u
    dsimp only [bond]
    rw [h s u]
    cases s y <;> norm_num [spin]

variable [Fintype V]
def value (C : V → V → Prop) (F : (Ω) → ℝ) :=
  ∑ a : (Ω), if agrees C a then F a else 0
def size (C : V → V → Prop) := value C (fun _ => 1)

theorem cancel {C : V → V → Prop} {F : (Ω) → ℝ} (hf : character F)
    (h : ¬ good C F) : value C F=0 := by
  unfold good at h
  push_neg at h
  obtain ⟨s,hs,ne⟩ := h
  let p := Function.Involutive.toPerm _ (twice s)
  have e : value C F=F s * value C F := by
    unfold value
    conv_lhs => rw [←Equiv.sum_comp p]
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    change (if agrees C (twist s a) then F (twist s a) else 0) =
            F s * (if agrees C a then F a else 0)
    simp only [stable hs,hf s a,mul_ite,mul_zero]
  have k : (F s-1)*value C F=0 := by rw [sub_mul,one_mul,←e,sub_self]
  exact (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr ne)

theorem dichotomy (C : V → V → Prop) {F : (Ω) → ℝ} (hf : character F) :
    value C F = if good C F then size C else 0 := by
  split
  · rename_i h
    unfold size value
    refine sum_congr rfl ?_
    intro a _
    by_cases m : agrees C a <;> simp [m,h a]
  · exact cancel hf (by assumption)

def matchCount (C : V → V → Prop) (x y : V) :=
  value C (fun s => if s x=s y then 1 else 0)

theorem conditional (C : V → V → Prop) (x y : V) :
    2*matchCount C x y = if joins C x y then 2*size C else size C := by
  have e : 2*matchCount C x y=size C+value C (fun s => bond s x y) := by
    simp only [matchCount,size,value,mul_sum,←sum_add_distrib]
    refine sum_congr rfl ?_
    intro s _
    by_cases h : agrees C s
    · simp only [if_pos h,bond]
      cases s x <;> cases s y <;> norm_num [spin]
    · simp [h]
  rw [e,dichotomy C (edge_char x y),edge_good]
  split <;> ring

#print axioms joins_mono
#print axioms good_mono
#print axioms stable
#print axioms parity_char
#print axioms edge_char
#print axioms edge_good
#print axioms cancel
#print axioms dichotomy
#print axioms conditional
end
end Cluster190
