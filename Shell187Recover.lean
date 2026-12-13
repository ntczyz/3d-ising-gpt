import Tropical149
import Speed178Map

namespace Jet187
open Finset
open scoped BigOperators
noncomputable section

/-- n counts from the deepest retained band towards the first band.
    The first coordinate accumulates the loss and the second the degree. -/
def counts (B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => let p := counts B n
           (p.1+2*(p.2+(B+p.1)), p.2+(B+p.1))

def multiplicity (B n : ℕ) := B + (counts B n).1

theorem degree_count (B n : ℕ) :
    (counts B n).2 = ∑ i ∈ range n, multiplicity B i := by
  induction n with
  | zero => simp [counts]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

theorem loss_count (B n : ℕ) :
    (counts B n).1 = ∑ i ∈ range n, 2*(n-i)*multiplicity B i := by
  induction n with
  | zero => simp [counts]
  | succ n ih =>
    have t : (∑ i ∈ range n, 2*(n+1-i)*multiplicity B i) =
        (counts B n).1 + 2*(counts B n).2 := by
      rw [ih,degree_count,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [show n+1-i=n-i+1 by omega]
      ring
    rw [sum_range_succ,t,show n+1-n=1 by omega]
    simp only [counts,multiplicity]
    ring

theorem success (B n : ℕ) :
    multiplicity B n - (∑ i ∈ range n, 2*(n-i)*multiplicity B i) = B := by
  rw [← loss_count,multiplicity]
  omega

theorem even_mult (r n : ℕ) : 2 ∣ multiplicity (2*r) n := by
  rw [multiplicity,loss_count]
  exact dvd_add (dvd_mul_right _ _) (dvd_sum fun _ _ =>
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem high_band (r : ℕ) : 2*r+2 ≤ 8*(r/4+1) := by omega

def residual (c : ℕ → ℝ) : List ℝ → ℕ → ℝ
  | [], n => c n
  | a::as, n => residual c as n - a * residual c as (n+1)

def from_positive (c : ℕ → ℝ) : List ℝ → ℕ → ℝ
  | [], _ => 0
  | a::as, n => from_positive c as n + a * residual c as (n+1)

theorem recovery (c : ℕ → ℝ) (as : List ℝ) (n : ℕ) :
    c n = from_positive c as n + residual c as n := by
  induction as with
  | nil => simp [from_positive,residual]
  | cons a as ih =>
    rw [from_positive,residual]
    linarith only [ih]

theorem finite_spectral (c : ℕ → ℝ) {I : Type*} (s : Finset I) (v p : I → ℝ)
    (h : ∀ n, c n = ∑ i ∈ s, v i * p i^n) (as : List ℝ) (n : ℕ) :
    residual c as n =
      ∑ i ∈ s, v i * p i^n * (as.map fun a => 1-a*p i).prod := by
  induction as generalizing n with
  | nil => simp [residual,h]
  | cons a as ih =>
    rw [residual,ih,ih,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [List.map_cons,List.prod_cons,pow_succ]
    ring

theorem square_bound (c : ℕ → ℝ) {I : Type*} (s : Finset I) (v p : I → ℝ)
    (h : ∀ n, c n = ∑ i ∈ s, v i * p i^n) (pos : ∀ i ∈ s, 0 ≤ v i)
    (as : List ℝ) : from_positive c (as++as) 0 ≤ c 0 := by
  have r := recovery c (as++as) 0
  rw [finite_spectral c s v p h] at r
  have z : 0 ≤ ∑ i ∈ s, v i * p i^0 * ((as++as).map fun a => 1-a*p i).prod := by
    apply sum_nonneg
    intro i hi
    rw [pow_zero,mul_one,List.map_append,List.prod_append,← sq]
    exact mul_nonneg (pos i hi) (sq_nonneg _)
  linarith only [r,z]

#print axioms degree_count
#print axioms loss_count
#print axioms success
#print axioms even_mult
#print axioms high_band
#print axioms recovery
#print axioms finite_spectral
#print axioms square_bound
end
end Jet187
