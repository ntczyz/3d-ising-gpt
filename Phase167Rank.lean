import Transport165Flux
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
open Transport165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Phase167
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def compress (u : J → Bits I → ℝ) : (Bits I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun a j := ∑ x,a x*u j x
  map_add' a b := by funext j; simp [add_mul,sum_add_distrib]
  map_smul' c a := by funext j; simp [mul_assoc,mul_sum]

theorem independent (u v : J → Bits I → ℝ)
    (h : ∀ x y,chi x y = ∑ j,u j x*v j y) :
    Function.Injective (compress u) := by
  have recover (a : Bits I → ℝ) (y : Bits I) :
      ∑ j,compress u a j*v j y = ∑ x,a x*chi x y := by
    simp only [compress,LinearMap.coe_mk,AddHom.coe_mk,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [←mul_sum,←h]
  have full (a : Bits I → ℝ) (z : Bits I) :
      ∑ y,(∑ j,compress u a j*v j y)*chi z y = a z * 2^Fintype.card I := by
    simp only [recover,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [←mul_sum,orthogonal]
    simp
  intro a b e
  funext z
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card I) (show (2:ℝ) ≠ 0 by norm_num))
  rw [←full a z,←full b z,e]

theorem lower (u v : J → Bits I → ℝ)
    (h : ∀ x y,chi x y = ∑ j,u j x*v j y) :
    2^Fintype.card I ≤ Fintype.card J := by
  have k := LinearMap.finrank_le_finrank_of_injective (independent u v h)
  simpa [FiniteDimensional.finrank_pi,Bits,Fintype.card_fun] using k

theorem weighted (u v : J → Bits I → ℝ) (a b : Bits I → ℝ)
    (ha : ∀ x,a x ≠ 0) (hb : ∀ y,b y ≠ 0)
    (h : ∀ x y,chi x y * (a x * b y) = ∑ j,u j x*v j y) :
    2^Fintype.card I ≤ Fintype.card J := by
  apply lower (fun j x => u j x/a x) (fun j y => v j y/b y)
  intro x y
  simp only [div_mul_div_comm,←sum_div,←h]
  exact (mul_div_cancel_right₀ _ (mul_ne_zero (ha x) (hb y))).symm

#print axioms weighted
end Phase167
