import Mathlib.Data.Nat.Choose.Basic

namespace Cyclotomic139

/-- Adjacent plateaus have distinct populations. -/
def compressed (a : ℕ) : List ℕ → Prop
  | [] => True
  | b :: xs => a ≠ b ∧ compressed b xs

def gap (a b : ℕ) : ℕ := a-b + (b-a)

/-- Variation from a given population through the list, ending at zero. -/
def variation (a : ℕ) : List ℕ → ℕ
  | [] => a
  | b :: xs => gap a b + variation b xs

def visits (mark : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | b :: xs => (if mark b then 1 else 0) + visits mark xs

/-- Charge each later marked plateau one unit, and reserve the truncated
current height for the eventual return to zero. -/
theorem tail_bound (d : ℕ) (mark : ℕ → Bool) (high : ∀ a, mark a = true → d ≤ a)
    (xs : List ℕ) (a : ℕ) (sep : compressed a xs) :
    min a d + visits mark xs ≤ variation a xs := by
  induction xs generalizing a with
  | nil => simp [visits,variation]; omega
  | cons b xs ih =>
    rcases sep with ⟨hne, rest⟩
    have next := ih b rest
    cases h : mark b with
    | false =>
      simp only [variation, visits, h, Bool.false_eq_true, if_false, Nat.zero_add, gap]
      omega
    | true =>
      have hb := high b h
      simp only [variation, visits, h, if_true, gap]
      omega

/-- Pay for the ascent to the first marked plateau before charging the rest. -/
theorem marked_bound (d : ℕ) (mark : ℕ → Bool) (high : ∀ x, mark x = true → d ≤ x)
    (xs : List ℕ) (a : ℕ) (sep : compressed a xs) (hit : 0 < visits mark xs) :
    d-a + d + visits mark xs - 1 ≤ variation a xs := by
  induction xs generalizing a with
  | nil => simp [visits] at hit
  | cons b xs ih =>
    rcases sep with ⟨_, rest⟩
    cases h : mark b with
    | false =>
      simp [visits,h] at hit ⊢
      have next := ih b rest hit
      simp only [variation,gap]
      omega
    | true =>
      have hb := high b h
      have next := tail_bound d mark high xs b rest
      simp only [visits,variation,h,if_true,gap]
      omega

def multiple (d x : ℕ) : Bool := decide (0 < x ∧ d ∣ x)

/-- For a zero-padded positive profile, visiting R positive multiples of d
costs at least 2d+R-1 variation, including separated visits to the same value. -/
theorem multiples_variation (d : ℕ) (xs : List ℕ) (sep : compressed 0 xs)
    (hit : 0 < visits (multiple d) xs) :
    2*d + (visits (multiple d) xs - 1) ≤ variation 0 xs := by
  have high (x : ℕ) (hm : multiple d x = true) : d ≤ x := by
    have hx : 0 < x ∧ d ∣ x := of_decide_eq_true hm
    exact Nat.le_of_dvd hx.1 hx.2
  have bound := marked_bound d (multiple d) high xs 0 sep hit
  omega

/-- Signed orders can be negative, so the pole exponent is compared in ℤ. -/
theorem pole_order (d h : ℕ) (xs : List ℕ) (sep : compressed 0 xs)
    (hit : 0 < visits (multiple d) xs) :
    (visits (multiple d) xs : ℤ) + h - (variation 0 xs : ℤ) ≤ (h : ℤ) - 2*d + 1 := by
  have bound := multiples_variation d xs sep hit
  omega

#print axioms tail_bound
#print axioms marked_bound
#print axioms multiples_variation
#print axioms pole_order

end Cyclotomic139
