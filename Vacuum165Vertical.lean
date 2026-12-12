import Vacuum165Shift
import Mathlib.Tactic.FinCases
open Finset Classical Gate165
noncomputable section
namespace Vacuum165

def pairValue (t : ℝ) (x y : Bool) := if x=y then if x then t else 1 else 0
def bundle (a b c d : ℝ) : Cube := fun x =>
  pairValue a (x 0) (x 7) * pairValue b (x 1) (x 6) *
    pairValue c (x 2) (x 5) * pairValue d (x 3) (x 4)

theorem link_add (t : ℝ) (x y : Bool) :
    pairValue t x y = pairValue 0 x y + t * pairValue 0 (!x) (!y) := by
  cases x <;> cases y <;> simp [pairValue]

theorem init_bundle : vacuum Port = bundle 0 0 0 0 := by
  funext x
  have h (i j : Port) :
      pairValue 0 (x i) (x j) = if x i=false ∧ x j=false then 1 else 0 := by
    cases x i <;> cases x j <;> norm_num [pairValue]
  by_cases v : ∀ i,x i=false
  · simp [vacuum,v,bundle,pairValue]
  rw [vacuum,if_neg v]
  push_neg at v
  obtain ⟨i,hi⟩ := v
  simp at hi
  simp only [bundle,h]
  fin_cases i
  · change x 0 = true at hi
    simp [hi]
  · change x 1 = true at hi
    simp [hi]
  · change x 2 = true at hi
    simp [hi]
  · change x 3 = true at hi
    simp [hi]
  · change x 4 = true at hi
    simp [hi]
  · change x 5 = true at hi
    simp [hi]
  · change x 6 = true at hi
    simp [hi]
  · change x 7 = true at hi
    simp [hi]


theorem bundle_first (t : ℝ) : bond 0 7 t (bundle 0 0 0 0)=bundle t 0 0 0 := by
  funext x
  norm_num [bond,bundle,jump,turn]
  conv_rhs => rw [link_add t]
  ring

theorem bundle_second (t : ℝ) : bond 1 6 t (bundle t 0 0 0)=bundle t t 0 0 := by
  funext x
  norm_num [bond,bundle,jump,turn]
  conv_rhs => rw [link_add t (x 1)]
  ring

theorem bundle_third (t : ℝ) : bond 2 5 t (bundle t t 0 0)=bundle t t t 0 := by
  funext x
  norm_num [bond,bundle,jump,turn]
  conv_rhs => rw [link_add t (x 2)]
  ring

theorem bundle_fourth (t : ℝ) : bond 3 4 t (bundle t t t 0)=bundle t t t t := by
  funext x
  norm_num [bond,bundle,jump,turn]
  conv_rhs => rw [link_add t (x 3)]
  ring

theorem vertical_eval (t : ℝ) : vertical t=bundle t t t t := by
  rw [vertical,init_bundle,bundle_first,bundle_second,bundle_third,bundle_fourth]

#print axioms vertical_eval
end Vacuum165



