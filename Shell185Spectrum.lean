import Shell185Change
namespace Shell185
open Finset
noncomputable section

def L (x : ℝ) := 18*(x-1)
def M (x : ℝ) := (9*x-9)*(45*x-11)

/-- r1 and r2 count all insertions, including consecutive steps. -/
def r1 (x : ℝ) (n : ℕ) := x^n*((n:ℝ)*L x)
def r2 (x : ℝ) (n : ℕ) := x^n*(8+(n:ℝ)*M x+((n:ℝ)*(n-1)/2)*(L x)^2)

theorem insert1 (x : ℝ) (n : ℕ) :
    r1 x (n+1) = x*r1 x n+(x*L x)*x^n := by
  unfold r1
  rw [pow_succ,Nat.cast_succ]
  ring

theorem start2 (x : ℝ) : r2 x 1 = x*(M x+8) := by
  unfold r2
  rw [Nat.cast_one]
  ring

theorem insert2 (x : ℝ) (n : ℕ) :
    r2 x (n+2) = x*r2 x (n+1) + x*L x*r1 x (n+1) +
      x*(M x+8)*x^(n+1) - 8*x^2*x^n := by
  unfold r2 r1
  rw [pow_succ x (n+1),pow_succ]
  push_cast
  ring

/-- Reserve 2k powers of the killed walk for the two endpoint estimates. -/
theorem one_zero (x : ℝ) (k n : ℕ) (hx : 0 ≤ x) (b : x ≤ 1) (hn : n ≤ 4*(k+1)) :
    (n:ℝ)*(1-x)*x^k ≤ 4 := by
  have p : (n:ℝ) ≤ 4*((k:ℝ)+1) := by exact_mod_cast hn
  have t := mul_le_mul_of_nonneg_right p
    (mul_nonneg (sub_nonneg.mpr b) (pow_nonneg hx k))
  have h := Shell184.damping x hx b k
  linarith only [h,t,pow_nonneg hx (k+1)]

theorem double_zero (x : ℝ) (k n : ℕ) (hx : 0 ≤ x) (b : x ≤ 1)
    (hn : n ≤ 4*(k+1)) :
    (n:ℝ)^2*(1-x)^2*x^(2*k) ≤ 16 := by
  have p := pow_le_pow_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
    (sub_nonneg.mpr b)) (pow_nonneg hx k)) (one_zero x k n hx b hn) 2
  rw [Nat.mul_comm 2 k,pow_mul]
  rw [mul_pow,mul_pow] at p
  linarith only [p]

theorem bound1 (x : ℝ) (k n : ℕ) (hx : 0 ≤ x) (b : x ≤ 1) (hn : n ≤ 4*(k+1)) :
    |x^(2*k)*((n:ℝ)*L x)| ≤ 72 := by
  have pow := pow_le_one k hx b
  have t := mul_le_mul_of_nonneg_left pow (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr b)) (pow_nonneg hx k))
  have u := one_zero x k n hx b hn
  have v := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr b))
    (pow_nonneg hx (2*k))
  rw [two_mul,pow_add] at v ⊢
  unfold L
  apply abs_le.mpr
  constructor <;> linarith only [u,t,v]

theorem bound2 (x : ℝ) (k n : ℕ) (hx : 0 ≤ x) (b : x ≤ 1)
    (hn : n ≤ 4*(k+1)) (p : 1 ≤ n) :
    |x^(2*k)*(8+(n:ℝ)*M x+((n:ℝ)*(n-1)/2)*(L x)^2)| ≤ 3824 := by
  have hi : (1:ℝ) ≤ n := by exact_mod_cast p
  have t : 0 ≤ x^(2*k)*((n:ℝ)*(n-1)/2)*(L x)^2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hx _) (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hi)) (by norm_num))) (sq_nonneg _)
  have m : x^(2*k)*((n:ℝ)*(n-1)/2)*(L x)^2 ≤ 2592 := by
    have g := double_zero x k n hx b hn
    have w := mul_nonneg (mul_nonneg (pow_nonneg hx (2*k)) (Nat.cast_nonneg (α := ℝ) n))
      (sq_nonneg (1-x))
    unfold L
    linarith only [g,w]
  have h : M x = L x * ((45*x-11)/2) := by unfold M L;ring
  have v : |(45*x-11)/2| ≤ 17 := abs_le.mpr ⟨by linarith,by linarith⟩
  have u := mul_le_mul (bound1 x k n hx b hn) v (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at u
  rw [h]
  apply abs_le.mpr
  constructor <;> linarith only [t,m,(abs_le.mp u).1,(abs_le.mp u).2,
    pow_nonneg hx (2*k),pow_le_one (2*k) hx b]

theorem bilinear {I : Type} (s : Finset I) (f g u : I → ℝ) (C : ℝ)
    (hp : 0 ≤ C) (h : ∀ i ∈ s, |u i| ≤ C) :
    2*|∑ i ∈ s, f i*g i*u i| ≤ C*((∑ i ∈ s, f i^2)+(∑ i ∈ s, g i^2)) := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
  rw [← sum_add_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_mul]
  have p := mul_le_mul_of_nonneg_left (h i hi)
    (mul_nonneg (abs_nonneg (f i)) (abs_nonneg (g i)))
  have q := mul_nonneg hp (sq_nonneg (|f i|-|g i|))
  rw [sub_sq,sq_abs,sq_abs] at q
  linarith only [p,q]
end
#print axioms insert1
#print axioms start2
#print axioms insert2
#print axioms one_zero
#print axioms double_zero
#print axioms bound1
#print axioms bound2
#print axioms bilinear
end Shell185
