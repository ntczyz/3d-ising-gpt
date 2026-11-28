import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Return100
open BigOperators

-- A cardinal step is parameterized bijectively by the signs of Δ(x+y)
-- and Δ(x-y). The four cases are east, north, south, west.
def step : Bool → Bool → ℤ × ℤ
  | true, true => (1,0)
  | true, false => (0,1)
  | false, true => (0,-1)
  | false, false => (-1,0)
def sign (b : Bool) : ℤ := if b then 1 else -1
theorem diag_step (p q : Bool) :
    (step p q).1+(step p q).2=sign p ∧ (step p q).1-(step p q).2=sign q := by
  cases p <;> cases q <;> decide

def net {k : ℕ} (p : Finset (Fin k)) : ℤ :=
  ∑ i : Fin k, sign (decide (i∈p))

theorem net_count {k : ℕ} (p : Finset (Fin k)) :
    net p=2*(p.card:ℤ)-k := by
  have each (i : Fin k) : sign (decide (i∈p)) =
      2*(if i∈p then (1:ℤ) else 0)-1 := by
    by_cases h : i∈p <;> simp [h,sign]
  simp only [net,each,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole]
  simp

def endAt {k : ℕ} (p q : Finset (Fin k)) : ℤ × ℤ :=
  (∑ i : Fin k, (step (decide (i∈p)) (decide (i∈q))).1,
   ∑ i : Fin k, (step (decide (i∈p)) (decide (i∈q))).2)

theorem closed_iff {k : ℕ} (p q : Finset (Fin k)) :
    endAt p q=(0,0) ↔ 2*p.card=k ∧ 2*q.card=k := by
  have h₁ : (endAt p q).1+(endAt p q).2=net p := by
    unfold endAt net
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (diag_step _ _).1)
  have h₂ : (endAt p q).1-(endAt p q).2=net q := by
    unfold endAt net
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => (diag_step _ _).2)
  rw [net_count] at h₁ h₂
  constructor
  · intro h
    rw [h] at h₁ h₂
    simp at h₁ h₂
    omega
  · intro ⟨a,b⟩
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def returning (k : ℕ) := ((Finset.univ : Finset (Fin k)).powerset ×ˢ
  (Finset.univ : Finset (Fin k)).powerset).filter (fun pq => endAt pq.1 pq.2=(0,0))

theorem closed_count (n : ℕ) :
    (returning (2*n)).card = (Nat.choose (2*n) n)^2 := by
  let a := (Finset.univ : Finset (Fin (2*n))).powersetCard n
  have h : returning (2*n)=a ×ˢ a := by
    ext x
    simp [returning,a,closed_iff,Finset.mem_powersetCard]
  rw [h,Finset.card_product]
  simp [a,Finset.card_powersetCard,pow_two]

theorem no_odd (n : ℕ) : returning (2*n+1)=∅ := by
  ext x
  simp [returning,closed_iff]
  omega

-- Coefficientwise identity [0] exp(sA)=I₀(2s)². I₀(2s) has even
-- coefficients 1/(j!)², so its square gives the antidiagonal convolution.
open Finset Finset.Nat Polynomial

private theorem vander (n : ℕ) :
    (2*n).choose n = ∑ ij∈antidiagonal n, n.choose ij.1*n.choose ij.2 := by
  rw [two_mul]
  calc
    (n+n).choose n = ((X+1 : Polynomial ℕ)^(n+n)).coeff n := by
      simp [coeff_X_add_one_pow]
    _ = _ := by
      rw [pow_add,coeff_mul]
      simp [coeff_X_add_one_pow]

private theorem choose_ratio (n i j : ℕ) (h : i+j=n) :
    (n.choose i:ℚ) = (n.factorial:ℚ)/((i.factorial:ℚ)*(j.factorial:ℚ)) := by
  have nat := Nat.choose_mul_factorial_mul_factorial (show i≤n by omega)
  rw [show n-i=j by omega] at nat
  apply (eq_div_iff (by positivity)).2
  rw [←mul_assoc]
  exact_mod_cast nat

theorem bessel_square (n : ℕ) :
    ((returning (2*n)).card:ℚ)/((2*n).factorial:ℚ) =
      ∑ ij∈antidiagonal n,
        1/(ij.1.factorial:ℚ)^2 * (1/(ij.2.factorial:ℚ)^2) := by
  have num : (((2*n).choose n):ℚ) =
      ∑ ij∈antidiagonal n, (n.choose ij.1:ℚ)*(n.choose ij.2:ℚ) := by
    exact_mod_cast vander n
  rw [closed_count,Nat.cast_pow]
  calc
    _ = ((2*n).choose n:ℚ)/(n.factorial:ℚ)^2 := by
      rw [choose_ratio (2*n) n n (by omega)]
      field_simp
      ring
    _ = ∑ ij∈antidiagonal n,
          ((n.choose ij.1:ℚ)*(n.choose ij.2:ℚ))/(n.factorial:ℚ)^2 := by
      rw [←Finset.sum_div,num]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ij hij
      have hh := Finset.mem_antidiagonal.mp hij
      rw [choose_ratio n ij.1 ij.2 hh,choose_ratio n ij.2 ij.1 (by omega)]
      field_simp
      ring

end Return100
