import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Hex168
variable {A B C D E F X Y Z U V W : Type}
def chain [Fintype B] (p : A → B → ℝ) (q : B → C → ℝ) (a : A) (c : C) :=
  ∑ b,p a b * q b c
local infixr:70 " ⋆ " => chain

def tr [Fintype A] (p : A → A → ℝ) := ∑ a,p a a
def pick (s : A → X) (x : X) (a : A) : ℝ := if s a=x then 1 else 0

theorem associate [Fintype B] [Fintype C]
    (p : A → B → ℝ) (q : B → C → ℝ) (r : C → D → ℝ) :
    (p ⋆ q) ⋆ r=p ⋆ q ⋆ r := by
  funext a d
  simp only [chain,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem rotate [Fintype A] [Fintype B] (p : A → B → ℝ) (q : B → A → ℝ) :
    tr (p ⋆ q)=tr (q ⋆ p) := by
  simp only [tr,chain]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_comm _ _))

theorem glue [Fintype X] (s : A → X) (v : B → X → ℝ) :
    v ⋆ pick s=fun b a => v b (s a) := by
  funext b a
  simp [chain,pick,mul_ite]

def frequency [Fintype A] (s : A → X) (t : A → Y) (x : X) (y : Y) :=
  (univ.filter (fun a => s a=x ∧ t a=y)).card

theorem histogram [Fintype A] [Fintype Y] (s : A → X) (t : A → Y) (p : Y → Z → ℝ) :
    pick s ⋆ (fun a z => p (t a) z) = (fun x y => (frequency s t x y:ℝ)) ⋆ p := by
  funext x z
  simp only [chain,pick,ite_mul,one_mul,zero_mul,←sum_filter]
  rw [←sum_fiberwise_of_maps_to (g:=t) (t:=univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl (fun y _ => ?_)
  rw [filter_filter]
  have w := sum_congr (s₁:=univ.filter (fun a => s a=x ∧ t a=y))
    rfl (f:=fun a => p (t a) z) (g:=fun _ => p y z)
    (fun a h => congrArg (fun b => p b z) (mem_filter.mp h).2.2)
  rw [w,sum_const,nsmul_eq_mul,frequency]

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

theorem six (a : X → A → ℝ) (b : Y → B → ℝ) (c : Z → C → ℝ)
    (d : U → D → ℝ) (e : V → E → ℝ) (f : W → F → ℝ)
    (p : A → Y → ℝ) (q : B → Z → ℝ) (r : C → U → ℝ)
    (s : D → V → ℝ) (t : E → W → ℝ) (u : F → X → ℝ) :
    tr ((p ⋆ b) ⋆ (q ⋆ c) ⋆ (r ⋆ d) ⋆ (s ⋆ e) ⋆ (t ⋆ f) ⋆ (u ⋆ a)) =
    tr ((a ⋆ p) ⋆ (b ⋆ q) ⋆ (c ⋆ r) ⋆ (d ⋆ s) ⋆ (e ⋆ t) ⋆ (f ⋆ u)) := by
  simp only [associate]
  rw [rotate a]
  simp only [associate]

theorem twice (p : X → Y → ℝ) (q : Y → Z → ℝ) (r : Z → X → ℝ) :
    tr (p ⋆ q ⋆ r ⋆ p ⋆ q ⋆ r)=∑ i,∑ j,(p ⋆ q ⋆ r) i j * (p ⋆ q ⋆ r) j i := by
  have h : (p ⋆ q ⋆ r) ⋆ (p ⋆ q ⋆ r)=p ⋆ q ⋆ r ⋆ p ⋆ q ⋆ r := by simp only [associate]
  rw [←h]
  rfl

#print axioms glue
#print axioms histogram
#print axioms six
#print axioms twice
end Hex168
