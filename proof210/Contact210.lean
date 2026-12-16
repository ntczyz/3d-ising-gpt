import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.LinearCombination

namespace Contact210
variable {R : Type} [CommRing R]

/-- Conditional weights are a and b for the spin +1 and -1.
    t is its conditional mean. No division by a+b is used. -/
theorem contact {a b t : R} (h : a-b=t*(a+b)) (n : ℕ) :
    a - (-1:R)^n*b =
      t*(a+(-1:R)^n*b) +
      (if n%2=1 then (1-t^2)*(a+b) else 0) := by
  have e : (-1:R)^n = if n%2=1 then -1 else 1 := by
    rw [show n=2*(n/2)+n%2 by omega,pow_add,pow_mul,neg_sq,one_pow,one_pow,one_mul]
    rcases (show n%2=0 ∨ n%2=1 by omega) with g|g
    · rw [g,pow_zero,if_neg (by omega)]
    · rw [g,pow_one,if_pos (by omega)]
  rw [e]
  split
  · linear_combination (-t)*h
  · linear_combination h

/-- The conditional mean divided by z is the sum of an even
    number of signed monomials with equal coefficient and a multiple
    of two. The lemma is valid in the entire spin group ring. -/
theorem even_square (xs : List R) (sign : ∀ x ∈ xs, x^2=1)
    (he : xs.length%2 = 0) : ∃ c : R, xs.sum^2=2*c := by
  have general (ys : List R) (h : ∀ x ∈ ys, x^2=1) :
      ∃ c : R, ys.sum^2=(ys.length:R)+2*c := by
    induction ys with
    | nil => exact ⟨0,by simp⟩
    | cons x ys ih =>
      obtain ⟨c,hc⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨c+x*ys.sum,?_⟩
      rw [List.sum_cons,add_sq,h _ (List.mem_cons_self _ _),hc,
        List.length_cons,Nat.cast_succ]
      ring
  obtain ⟨c,hc⟩ := general xs sign
  refine ⟨↑(xs.length/2)+c,?_⟩
  have e : (xs.length : R) = 2*↑(xs.length/2) := by
    have t : xs.length=2*(xs.length/2) := by omega
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:R)) t
  rw [hc,e,mul_add]

theorem variance (z a q : R) (xs : List R)
    (sign : ∀ x ∈ xs, x^2=1) (he : xs.length%2=0) :
    ∃ D : R, 1-(z*(a*xs.sum+2*q))^2=1+2*z^2*D := by
  obtain ⟨c,hc⟩ := even_square xs sign he
  refine ⟨-(a^2*c+2*a*xs.sum*q+2*q^2),?_⟩
  linear_combination (-z^2*a^2)*hc

theorem bulk (z b c X Y : R) :
    2*z^3*b*X+16*z^5*c*Y=2*z^2*(z*b*X+8*z^3*c*Y) := by ring

#print axioms contact
#print axioms even_square
#print axioms variance
#print axioms bulk
end Contact210
