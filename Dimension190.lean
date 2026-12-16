import Nodes190

/-! A finite obstruction to joint analyticity of the dimension-polynomial
interpolation. Input is the top-coefficient lower bound for one order k.
The real nodes need not be equally spaced. -/
namespace Dimension190
open Nodes190
noncomputable section

variable {x : ℕ → ℝ} {h : ℝ}

theorem interval (sep : ∀ i, h ≤ x (i+1)-x i) (n i : ℕ) :
    (n:ℝ)*h ≤ x (i+n)-x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,←Nat.add_assoc]
    linarith [sep (i+n)]

theorem estimate (inc : StrictMono x) (hh : 0<h) (sep : ∀ i, h ≤ x (i+1)-x i)
    (f : ℝ → ℝ) (B : ℝ) (n i : ℕ) (upper : ∀ j, j≤n → |f (x (i+j))| ≤ B) :
    |dd x f n i| * h^n*(n.factorial:ℝ) ≤ 2^n*B := by
  induction n generalizing i with
  | zero => simpa [dd] using upper 0 le_rfl
  | succ n ih =>
    have r := ih (i+1) (by
      intro j hj
      rw [show i+1+j=i+(j+1) by omega]
      exact upper _ (by omega))
    have l := ih i (fun j hj => upper _ (by omega))
    have z : |dd x f (n+1) i| * (x (i+(n+1))-x i) ≤
        |dd x f n (i+1)|+|dd x f n i| := by
      have a := congrArg abs (step inc f n i)
      rw [abs_mul,abs_of_pos (gap inc n i)] at a
      rw [a]
      exact abs_sub _ _
    calc
      _ = |dd x f (n+1) i| * ((↑(n+1 : ℕ):ℝ)*h)*h^n*(n.factorial:ℝ) := by
        rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
        ring
      _ ≤ (|dd x f n (i+1)|+|dd x f n i|)*h^n*(n.factorial:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_le_mul_of_nonneg_left (interval sep _ _) (abs_nonneg _)).trans z
      _ ≤ _ := by rw [pow_succ (2:ℝ)]; linarith only [r,l]

theorem necessary (inc : StrictMono x) (hh : 0<h) (sep : ∀ i, h ≤ x (i+1)-x i)
    (c : ℕ → ℝ) (A : ℝ) (n : ℕ)
    (top : 2^n*(n.factorial:ℝ) ≤ c n)
    (bound : ∀ j, j≤n → |row c n (x j)| ≤ A^n) :
    (n.factorial:ℝ)^2*h^n ≤ A^n := by
  have e := estimate inc hh sep (row c n) (A^n) n 0 (by simpa using bound)
  rw [coefficient inc] at e
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^n by positivity)
  calc
    _ = 2^n*(n.factorial:ℝ)*h^n*(n.factorial:ℝ) := by ring
    _ ≤ |c n| * h^n*(n.factorial:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (top.trans (le_abs_self _)) (by positivity)
    _ ≤ _ := e

def order (m : ℕ) := 4*m^2
theorem growth (m : ℕ) :
    ((m:ℝ)^3)^order m ≤ ((order m).factorial:ℝ)^2 := by
  have e : (m^2)^(3*m^2) ≤ (order m).factorial := by
    calc
      _ ≤ (m^2+1)^(3*m^2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m^2).factorial*(m^2+1)^(3*m^2) := by
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ _ := by rw [show order m=m^2+3*m^2 by unfold order; ring]
                  exact Nat.factorial_mul_pow_le_factorial
  calc
    _ = (((m:ℝ)^2)^(3*m^2))^2 := by
      rw [←pow_mul,←pow_mul,←pow_mul,show 3*order m=2*(3*m^2*2) by unfold order; ring]
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_left e 2

theorem obstruction (m : ℕ) (hm : 0<m) (c : ℕ → ℝ) (A : ℝ) (ha : 0<A)
    (top : 2^order m*((order m).factorial:ℝ) ≤ c (order m))
    (inc : StrictMono x) (sep : ∀ i, 2*A/(m:ℝ)^3 ≤ x (i+1)-x i) :
    ∃ j, j≤order m ∧ A^order m < |row c (order m) (x j)| := by
  by_contra! e
  have hh : 0 < 2*A/(m:ℝ)^3 := by positivity
  have b := necessary inc hh sep c A (order m) top e
  have t : 0 < order m := by unfold order; positivity
  have z : (2*A)^order m ≤ A^order m := by
    calc
      _ = ((m:ℝ)^3)^order m*(2*A/(m:ℝ)^3)^order m := by
        rw [←mul_pow,mul_div_cancel₀ _ (by positivity)]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (growth m) (by positivity)).trans b
  exact (not_le_of_lt (pow_lt_pow_left (show A<2*A by linarith) ha.le t.ne')) z

#print axioms interval
#print axioms estimate
#print axioms necessary
#print axioms growth
#print axioms obstruction
end
end Dimension190
