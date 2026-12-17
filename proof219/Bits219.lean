import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
set_option autoImplicit false
namespace Port219
open Finset

theorem dyadicCancellation (r s : ℕ) (x y : ℤ) (j : s≤r) :
    (2^s*x≡2^s*y [ZMOD (2:ℤ)^r]) ↔ x≡y [ZMOD (2:ℤ)^(r-s)] := by
  have v : (2:ℤ)^r=2^s*2^(r-s) := by rw [←pow_add,Nat.add_sub_of_le j]
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,←mul_sub,v,
    mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (2:ℤ)≠0))]

theorem extractDigit (k : ℕ) (x y : Fin (2^k))
    (p : (x.val:ℤ) ≡ (y.val:ℤ) [ZMOD (2:ℤ)^k]) : x=y := by
  have a : (x.val:ℤ) < (2:ℤ)^k := by exact_mod_cast x.isLt
  have b : (y.val:ℤ) < (2:ℤ)^k := by exact_mod_cast y.isLt
  unfold Int.ModEq at p
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) a,Int.emod_eq_of_lt (Int.natCast_nonneg _) b] at p
  exact Fin.ext (Int.ofNat_inj.mp p)

theorem extractShifted (r s : ℕ) (j : s≤r) (x y : Fin (2^(r-s))) (z : ℤ)
    (h : (2:ℤ)^s*(x.val+z) ≡ (2:ℤ)^s*(y.val+z) [ZMOD (2:ℤ)^r]) : x=y := by
  have w := (dyadicCancellation r s _ _ j).mp h
  apply extractDigit
  rw [Int.modEq_iff_dvd] at w ⊢
  simpa only [add_sub_add_right_eq_sub] using w

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Word (b : I→ℕ) := (i:I)→Fin (2^(b i))

theorem rows (b : I→ℕ) (n : ℕ) :
    Fintype.card (Fin n→Word b)=2^((∑i,b i)*n) := by
  rw [Fintype.card_fun,Fintype.card_fin]
  unfold Word
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [prod_pow_eq_pow_sum,←pow_mul]

theorem countLower {X : Type} [Fintype X] (b : I→ℕ) (n : ℕ) (s : (Fin n→Word b)→X)
    (h : Function.Injective s) : 2^((∑i,b i)*n) ≤ Fintype.card X := by
  rw [←rows]
  exact Fintype.card_le_of_injective s h

theorem countUpper {X : Type} [Fintype X] (b : I→ℕ) (n : ℕ) (s : X→(Fin n→Word b))
    (h : Function.Injective s) : Fintype.card X ≤ 2^((∑i,b i)*n) := by
  rw [←rows]
  exact Fintype.card_le_of_injective s h

#print axioms dyadicCancellation
#print axioms extractDigit
#print axioms extractShifted
#print axioms rows
#print axioms countLower
#print axioms countUpper
end Port219
