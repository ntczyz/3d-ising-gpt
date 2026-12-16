import Rows188

/-! Boundary identities on two consecutive diagonals. The reduced band
and the physical identification of A are external inputs. No analytic
uniformity in n is required by the following implications. -/
namespace Frontier188
open Transfer188 Rows188

theorem pulse (f g : ℕ → ℤ) (k n : ℕ) (x : ℤ)
    (now : f n = g n + x)
    (after : ∀ j, n < j → f j = g j) :
    dif f k n = dif g k n + x := by
  induction k with
  | zero => exact now
  | succ k ih =>
    rw [dif,dif,ih,window f g k (n+1) (by intros; apply after; omega)]
    ring

theorem pulses (f g : ℕ → ℤ) (k n : ℕ) (x y : ℤ)
    (now : f n = g n + x) (next : f (n+1) = g (n+1) + y)
    (after : ∀ j, n+1 < j → f j = g j) :
    dif f k n = dif g k n + x - (k:ℤ)*y := by
  induction k with
  | zero => simpa [dif]
  | succ k ih =>
    rw [dif,dif,ih,pulse f g k (n+1) y next after,Nat.cast_succ]
    ring

def q (n : ℕ) : ℤ := 168*(n:ℤ)^2+568*n+776

/-- A_r(j)=P_r(j)+leading cluster and first correction
in the region r ≤ j+5. This is exactly the band input being used. -/
structure FirstTwo (A P : ℕ → ℕ → ℤ) : Prop where
  tail : ∀ r j, r ≤ j+3 → A r j = P r j
  first : ∀ j, A (j+4) j = P (j+4) j + 24
  second : ∀ j, A (j+5) j = P (j+5) j + q j
  degree : ∀ r n, dif (P r) (2*r+1) n = 0

theorem frontier (A P : ℕ → ℕ → ℤ) (h : FirstTwo A P) (n : ℕ) :
    dif (A (n+4)) (2*n+9) n = 24 ∧
    dif (A (n+5)) (2*n+11) n = 168*(n:ℤ)^2+520*n+512 := by
  constructor
  · rw [pulse _ (P (n+4)) _ n 24 (h.first n) (by intros; apply h.tail; omega),
      show 2*n+9=2*(n+4)+1 by omega, h.degree,zero_add]
  · have hnext : A (n+5) (n+1) = P (n+5) (n+1)+24 := h.first (n+1)
    rw [pulses _ (P (n+5)) _ n (q n) 24 (h.second n) hnext
        (by intros; apply h.tail; omega), show 2*n+11=2*(n+5)+1 by omega,h.degree,q]
    push_cast
    ring

theorem exact_start (A P : ℕ → ℕ → ℤ) (h : FirstTwo A P) (r n : ℕ)
    (start : r ≤ n+3) : dif (A r) (2*r+1) n = 0 := by
  rw [window _ (P r) _ _ (by intros; apply h.tail; omega),h.degree]

theorem optimal (A P : ℕ → ℕ → ℤ) (h : FirstTwo A P) (n : ℕ) :
    dif (A (n+4)) (2*(n+4)+1) n ≠ 0 ∧
    ∀ j, n < j → dif (A (n+4)) (2*(n+4)+1) j = 0 := by
  constructor
  · rw [show 2*(n+4)+1=2*n+9 by omega, (frontier A P h n).1]
    decide
  · intros
    apply exact_start A P h
    omega

theorem arithmetic (n : ℕ) : q (n+1) - q n = 336*(n:ℤ) + 736 ∧
    q (n+2) - 2*q (n+1) + q n = 336 := by
  unfold q
  push_cast
  constructor <;> ring

#print axioms pulse
#print axioms pulses
#print axioms frontier
#print axioms exact_start
#print axioms optimal
#print axioms arithmetic
end Frontier188
