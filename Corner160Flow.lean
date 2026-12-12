import Corner160
import Words160
open Finset Tile148
open Pauli149 (pair plane)
open scoped BigOperators
noncomputable section
namespace Corner160
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I
local notation "E" => Finset (I×I)

def weight (t : ℝ) (D S : E) (a : U) :=
  if agree S a then (2*t)^S.card * plane (t^2) (D \ S) a else 0

theorem doubled (t : ℝ) (D : E) (x a : U) :
    plane t D x * plane t D (Tile148.flip x a) =
      ∑ S ∈ D.powerset,weight t D S a * char S x := by
  rw [plane,plane,←prod_mul_distrib]
  simp only [active]
  rw [prod_add]
  refine sum_congr rfl (fun S _ => ?_)
  rw [active_prod,weight,plane]
  split <;> ring

theorem single (t : ℝ) (B : E) (x : U) :
    plane t B x = ∑ T ∈ B.powerset,t^T.card * char T x := by
  rw [plane]
  have f (e : I×I) : 1+t*pair x e=t*pair x e+1 := by ring
  simp only [f]
  rw [prod_add]
  simp only [char,prod_mul_distrib,prod_const,prod_const_one,one_pow,mul_one]

open Classical in
theorem project (t : ℝ) (D B : E) (a : U) :
    (∑ x,plane t D x * plane t D (Tile148.flip x a) * plane t B x) =
    ∑ S ∈ D.powerset,∑ T ∈ B.powerset,if closed S T then
      (2:ℝ)^Fintype.card I * t^T.card * weight t D S a else 0 := by
  simp only [doubled]
  simp only [single,sum_mul,mul_sum]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl (fun S _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun T _ => ?_)
  have p (x : U) : weight t D S a*char S x*(t^T.card*char T x) =
      t^T.card*weight t D S a*(char S x*char T x) := by ring
  simp only [p,←mul_sum,even_sum]
  split <;> ring

def physical (t : ℝ) (D B : E) (H P : Finset I) (x y : U) :=
  if (∀ i∈P,x i=y i) then
    plane t D x*plane t D y*plane t B x*
      ∏ i∈H,(1+t*spin (x i)*spin (y i)) else 0

def Z (t : ℝ) (D B : E) (H P : Finset I) :=
  ∑ x,∑ y,physical t D B H P x y

open Classical in
theorem convert_color (t : ℝ) (D B : E) (H P : Finset I) (x a : U) :
    physical t D B H P x (Tile148.flip x a) =
    if Words160.pinned P a then
      plane t D x * plane t D (Tile148.flip x a)*plane t B x*Words160.field t id H a
    else 0 := by
  have b (i : I) : x i=Tile148.flip x a i ↔ a i=false := by
    cases e : x i <;> simp [Tile148.flip,e]
  simp only [physical,b,Words160.pinned]
  split
  · congr 1
    apply prod_congr rfl
    intro i _
    simp only [mix_spin,id_eq]
    linear_combination t * spin (a i) * Pauli149.spin_sq (x i)
  · rfl

#print axioms doubled
#print axioms single
#print axioms project
#print axioms convert_color
end Corner160
