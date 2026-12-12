import Corner160Flow
import Words160Components
open Finset Tile148 Classical
open Pauli149 (pair plane)
open scoped BigOperators
noncomputable section
namespace Corner160
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I
local notation "E" => Finset (I×I)

def smaller (t : ℝ) (D S : E) (H P : Finset I) :=
  let q := Words160.component id S
  Words160.partition t (Words160.edges q id) (D \ S) q H (P.image q)

theorem join (t : ℝ) (D S : E) (H P : Finset I) :
    (∑ a : U,if Words160.pinned P a then weight t D S a*Words160.field t id H a else 0) =
      (2*t)^S.card * smaller t D S H P := by
  have h := Words160.contract (Words160.canonical id S) t (D \ S) id H P
  rw [smaller,←show _=Words160.partition t (Words160.edges (Words160.component id S) id)
    (D \ S) (Words160.component id S) H (P.image (Words160.component id S)) from h,mul_sum]
  apply sum_congr rfl
  intro a _
  have k : Words160.agrees id S a ↔ agree S a := Iff.rfl
  have p : plane (t^2) (D \ S) a=Words160.bare t id (D \ S) a := by
    simp only [plane,Words160.bare,id_eq,pair,mul_assoc]
  simp only [weight,k,p]
  by_cases u : Words160.pinned P a <;> by_cases v : agree S a <;> simp [u,v,mul_assoc]

theorem grouped (t : ℝ) (D B : E) (H P : Finset I) :
    Z t D B H P =
    ∑ a : U,if Words160.pinned P a then
      (∑ x,plane t D x*plane t D (Tile148.flip x a)*plane t B x)*Words160.field t id H a
    else 0 := by
  rw [Z]
  have h (x : U) :
      (∑ y,physical t D B H P x y)=∑ a,physical t D B H P x (Tile148.flip x a) :=
    (Equiv.sum_comp (Equiv.ofBijective _ (show Function.Involutive (Tile148.flip x)
      from flip_twice x).bijective) (physical t D B H P x)).symm
  simp only [h,convert_color]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => by by_cases b : Words160.pinned P a <;> simp [b,sum_mul])

theorem mirror (t : ℝ) (D B : E) (H P : Finset I) :
    Z t D B H P = ∑ S ∈ D.powerset,∑ T ∈ B.powerset,if closed S T then
      (2:ℝ)^Fintype.card I * t^T.card * ((2*t)^S.card * smaller t D S H P) else 0 := by
  rw [grouped,←sum_filter]
  simp only [project,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun S _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun T _ => ?_)
  by_cases e : closed S T
  · rw [if_pos e,←join,←sum_filter,mul_sum]
    exact sum_congr rfl (fun a _ => by rw [if_pos e,mul_assoc])
  · simp [e]

#print axioms join
#print axioms grouped
#print axioms mirror
end Corner160
