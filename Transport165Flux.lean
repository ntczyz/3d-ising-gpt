import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
open Finset
open scoped BigOperators
noncomputable section
namespace Transport165
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
abbrev Bits (I : Type*) := I → Bool

def phase (p c : Bool) : ℝ := if p && c then -1 else 1
def chi (x y : Bits I) := ∏ i, phase (x i) (y i)

theorem flux (p c s b : Bool) :
    phase (xor p s) c * phase (xor p s) (!c) *
    phase (xor (!p) s) (xor c b) * phase (xor (!p) s) (!(xor c b)) = -1 := by
  cases p <;> cases c <;> cases s <;> cases b <;> simp [phase]

theorem cross_sum (x y : Bool) :
    (∑ z,phase x z * phase y z) = if x=y then 2 else 0 := by
  cases x <;> cases y <;> norm_num [Fintype.sum_bool,phase]

theorem symm (x y : Bits I) : chi x y = chi y x := by
  refine prod_congr rfl (fun i _ => ?_)
  rw [phase,phase,Bool.and_comm]

theorem square (x y : Bits I) : chi x y * chi x y = 1 := by
  rw [chi,←prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rw [phase]
  split <;> simp

theorem orthogonal (x y : Bits I) :
    (∑ z, chi x z * chi y z) = if x=y then (2:ℝ)^Fintype.card I else 0 := by
  simp only [chi,←prod_mul_distrib]
  have e := prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i z => phase (x i) z * phase (y i) z)
  rw [Fintype.piFinset_univ] at e
  rw [←e]
  simp only [cross_sum]
  by_cases h : x=y
  · subst y
    simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

def coefficient (F : Bits I → Bits I → ℝ) (a b : Bits I) :=
  ∑ x, ∑ y, F x y * chi b y * chi a x

theorem transform (a b : Bits I) :
    coefficient chi a b = (2:ℝ)^Fintype.card I * chi a b := by
  simp only [coefficient,←sum_mul,orthogonal]
  simp

theorem reconstruct (x y : Bits I) :
    ∑ a, ∑ b, chi a b * chi y b * chi x a = (2:ℝ)^Fintype.card I * chi x y :=
  transform x y

theorem line (a b u v : Bits I) (c : ℝ) :
    coefficient (fun x y => c*chi u x*chi v y) a b =
    c * (if v=b then (2:ℝ)^Fintype.card I else 0) *
        (if u=a then (2:ℝ)^Fintype.card I else 0) := by
  have e (x y : Bits I) : c * chi u x * chi v y * chi b y * chi a x =
      (c * (chi v y * chi b y)) * (chi u x * chi a x) := by ring
  simp only [coefficient,e,←sum_mul,←mul_sum,orthogonal]

theorem linearity (a b : Bits I) (F : J → Bits I → Bits I → ℝ) :
    coefficient (fun x y => ∑ j, F j x y) a b = ∑ j, coefficient (F j) a b := by
  simp only [coefficient,sum_mul]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]

theorem every_pair (u v : J → Bits I) (c : J → ℝ)
    (e : ∀ x y, chi x y = ∑ j, c j*chi (u j) x*chi (v j) y) (a b : Bits I) :
    ∃ j, u j=a ∧ v j=b ∧ c j≠0 := by
  by_contra z
  have h : coefficient chi a b = 0 := by
    rw [show chi=(fun x y => ∑ j, c j*chi (u j) x*chi (v j) y) from funext
      (fun x => funext (e x)),linearity a b (fun j x y => c j*chi (u j) x*chi (v j) y)]
    apply sum_eq_zero
    intro j _
    rw [line]
    by_cases h1 : u j=a
    · by_cases h2 : v j=b
      · have k : c j=0 := not_ne_iff.mp (fun q => z ⟨j,h1,h2,q⟩)
        simp [k]
      · simp [h2]
    · simp [h1]
  rw [transform] at h
  have nz : chi a b≠0 := fun p => by have q := square a b; simp [p] at q
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) nz h

theorem minimal (u v : J → Bits I) (c : J → ℝ)
    (e : ∀ x y, chi x y = ∑ j, c j*chi (u j) x*chi (v j) y) :
    4^Fintype.card I ≤ Fintype.card J := by
  have sur : Function.Surjective (fun j => (u j,v j)) := by
    rintro ⟨a,b⟩
    obtain ⟨j,h,g,_⟩ := every_pair u v c e a b
    exact ⟨j,Prod.ext h g⟩
  have m := Fintype.card_le_of_surjective _ sur
  simpa [Bits,Fintype.card_fun,←mul_pow] using m

#print axioms flux
#print axioms orthogonal
#print axioms transform
#print axioms reconstruct
#print axioms every_pair
#print axioms minimal
end Transport165
