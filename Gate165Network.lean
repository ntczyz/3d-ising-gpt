import Gate165Walsh
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Gate165
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]
abbrev Layout (B V : Type) := B → Port → V
abbrev Messages (B : Type) := B → State Port

def boundary (L : Layout B V) (p : Messages B) (x : State V) :=
  ∏ b,chi (p b) (x ∘ L b)

def consistent (L : Layout B V) (p : Messages B) := ∀ x,boundary L p x=1

def xorState (x y : State V) : State V := fun i => xor (x i) (y i)

theorem spin_xor (a b : Bool) : spin (xor a b)=spin a*spin b := by
  cases a <;> cases b <;> norm_num [spin]

theorem chi_xor (p x y : State Port) : chi p (xorState x y)=chi p x*chi p y := by
  rw [chi_sym,chi_sym p x,chi_sym p y]
  simp only [chi,sign,xorState,spin_xor,prod_mul_distrib]

theorem boundary_mul (L : Layout B V) (p : Messages B) (x y : State V) :
    boundary L p (xorState x y)=boundary L p x * boundary L p y := by
  rw [boundary,boundary,boundary,←prod_mul_distrib]
  exact prod_congr rfl (fun b _ => chi_xor _ _ _)

theorem project (L : Layout B V) (p : Messages B) :
    (∑ x,boundary L p x)=if consistent L p then 2^Fintype.card V else 0 := by
  split
  · rename_i h
    unfold consistent at h
    simp only [h,sum_const,card_univ,nsmul_eq_mul,mul_one,State,Fintype.card_fun,
      Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  · rename_i g
    unfold consistent at g
    push_neg at g
    obtain ⟨a,h⟩ := g
    have f : Function.Involutive (xorState a) := by
      intro x
      funext i
      simp only [xorState]
      cases a i <;> cases x i <;> rfl
    have w := Equiv.sum_comp (Equiv.ofBijective _ f.bijective) (boundary L p)
    change (∑ x,boundary L p (xorState a x))=_ at w
    simp only [boundary_mul,←mul_sum] at w
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr h)
    rw [sub_mul,one_mul,sub_eq_zero]
    exact w

def contract (L : Layout B V) (f : B → Cube) :=
  ∑ p : Messages B,if consistent L p then ∏ b,f b (p b) else 0

theorem distribute (L : Layout B V) (f : B → Cube) (x : State V) :
    (∏ b,walsh (f b) (x ∘ L b))=∑ p : Messages B,boundary L p x * ∏ b,f b (p b) := by
  simp only [walsh]
  rw [prod_univ_sum]
  refine sum_congr ?_ (fun p _ => ?_)
  · ext p; simp
  · simp only [prod_mul_distrib,boundary]

theorem network (L : Layout B V) (f : B → Cube) :
    (∑ x,∏ b,walsh (f b) (x ∘ L b))=2^Fintype.card V*contract L f := by
  simp only [distribute,contract]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [←sum_mul,project]
  split <;> simp

#print axioms project
#print axioms network
end Gate165
