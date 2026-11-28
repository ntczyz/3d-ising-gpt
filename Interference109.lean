import Plane107
import Score108

namespace Interference109
open Finset
open scoped BigOperators

-- Square of an unnormalized Walsh coefficient: reorganize actual pairs
-- of configurations by their separation in the binary vector space.
theorem square_sum {V : Type*} [AddGroup V] [Fintype V] (s : V → ℤ) :
    (∑ x, s x)^2 = ∑ h, ∑ x, s x*s (x+h) := by
  rw [sum_comm,sq,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [←mul_sum]
  have e := Equiv.sum_comp (Equiv.addLeft x) s
  exact congrArg (fun a => s x*a) e.symm

-- When a quadratic phase is shifted by h, the x-dependent part is
-- the ordinary binary character of the polar form applied to h.
theorem quadratic_square {I : Type*} [Fintype I] [DecidableEq I]
    (s sign : (I → Bool) → ℤ) (polar : (I → Bool) → (I → Bool))
    (law : ∀ h x, s x*s (fun i => xor (x i) (h i)) =
      sign h*Score108.character (polar h) x) :
    (∑ x, s x)^2 = ∑ h, if ∀ i, polar h i=false
      then sign h*(2:ℤ)^Fintype.card I else 0 := by
  classical
  let shift := fun (x : I → Bool) => (Equiv.mk (fun h i => xor (x i) (h i))
    (fun h i => xor (x i) (h i))
    (fun h => by funext i; dsimp only; cases x i <;> cases h i <;> rfl)
    (fun h => by funext i; dsimp only; cases x i <;> cases h i <;> rfl))
  calc
    _ = ∑ x, s x * (∑ h, s (shift x h)) := by
      rw [sq,sum_mul]
      apply sum_congr rfl
      intro x _
      rw [(shift x).sum_comp]
    _ = ∑ h, ∑ x, sign h * Score108.character (polar h) x := by
      simp only [mul_sum, shift, Equiv.coe_fn_mk,law]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro h _
      rw [←mul_sum]
      unfold Score108.character
      rw [Gauss92.character_sum]
      split <;> simp_all

-- Unit jump of the folded Green kernel on its source layer.
theorem cassini {R : Type*} [CommRing R] [CharP R 2] (h : R) (m : ℕ) :
    let p := Plane107.pair h m
    p.1^2+h*p.1*p.2+p.2^2=1 := by
  induction m with
  | zero => simp [Plane107.pair]
  | succ m ih =>
    dsimp only [Plane107.pair] at *
    have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
    linear_combination ih + (h*(Plane107.pair h m).1*(Plane107.pair h m).2
      + h^2*(Plane107.pair h m).2^2)*h2

-- Each accessible coset provides at most w centre configurations.
theorem accessible_bound {D C : Type*} [DecidableEq C] (choices : Finset D)
    (reachable : D → Finset C) (w : ℕ) (bound : ∀ d ∈ choices, (reachable d).card ≤ w) :
    (choices.biUnion reachable).card ≤ choices.card*w := by
  calc
    _ ≤ ∑ d ∈ choices, (reachable d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ choices, w := sum_le_sum bound
    _ = _ := by simp

-- Vanishing summands below the coset distance force a zero of that order,
-- even after the edge variables are all specialized to one variable.
theorem missing_orders {D R : Type*} [CommRing R] (s : Finset D)
    (deg : D → ℕ) (coeff : D → R) (p : ℕ)
    (miss : ∀ d ∈ s, deg d<p → coeff d=0) :
    (Polynomial.X : Polynomial R)^p ∣
      ∑ d ∈ s, Polynomial.C (coeff d) * Polynomial.X^(deg d) := by
  apply Finset.dvd_sum
  intro d hd
  by_cases h : deg d<p
  · simp [miss d hd h]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    exact ⟨Polynomial.C (coeff d)*Polynomial.X^k, by rw [hk,pow_add]; ring⟩

end Interference109
