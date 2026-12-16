import Digits209

namespace Return209
open Saturate208
variable {R : Type} [CommRing R]

/-- First trace of the two transverse contributions. -/
theorem trace_pow (h8 : (8:R)=0) {X Y t : R}
    (hs : X+Y=t+2*t^2) (hp : X*Y=t^4) (n : ℕ) :
    X^(2^(n+1))+Y^(2^(n+1))=
    (t^(2^n))^2+4*(t^(2^n))^3+2*(t^(2^n))^4 := by
  induction n with
  | zero =>
    simp only [pow_zero,pow_one,show 2^(0+1)=2 by rfl]
    calc
      _ = (X+Y)^2 - 2*(X*Y) := by ring
      _ = _ := by rw [hs,hp];ring
  | succ n ih =>
    rw [pow_succ 2 (n+1),pow_mul X,pow_mul Y]
    have ht : (X^(2^(n+1)))*(Y^(2^(n+1)))=(t^(2^n))^8 := by
      rw [←mul_pow,hp,←pow_mul,←pow_mul,pow_succ 2 n]
      congr 1
      ring
    calc
      _ = (X^(2^(n+1))+Y^(2^(n+1)))^2-2*((X^(2^(n+1)))*(Y^(2^(n+1)))) := by ring
      _ = _ := by
        rw [ih,ht,pow_succ 2 n,pow_mul t]
        generalize t^(2^n) = w
        linear_combination (2*w^7 + 2*w^6 + w^5) * h8

theorem orbit_step (x : R) (n : ℕ) : orbit x (n+1)=orbit x n+x^(2^n) := rfl

theorem trace_sum (h8 : (8:R)=0) {X Y t : R}
    (hs : X+Y=t+2*t^2) (hp : X*Y=t^4) (n : ℕ) :
    orbit X (n+1)+orbit Y (n+1)=
    3*orbit t (n+1) - 2*t +4*orbit (t^3) n +2*t^(2^(n+1)) := by
  induction n with
  | zero =>
    simp only [orbit,pow_zero,pow_one,zero_add,show 2^(0+1)=2 by rfl]
    linear_combination hs
  | succ n ih =>
    rw [orbit_step X (n+1),orbit_step Y (n+1),add_add_add_comm,ih,trace_pow h8 hs hp n]
    rw [orbit_step t (n+1),orbit_step (t^3) n]
    rw [pow_succ 2 (n+1),pow_mul t,pow_succ 2 n,pow_mul t,
      ←pow_mul t 3,mul_comm 3 (2^n),pow_mul t (2^n) 3]
    ring

/-- At modulus eight the binomial row is fixed from power four on,
    up to doubling all exponents. -/
theorem ladder (h8 : (8:R)=0) (v : R) (n : ℕ) :
    (v+v^2)^(2^(n+2))=
    (v^(2^n))^4+4*(v^(2^n))^5+6*(v^(2^n))^6+
    4*(v^(2^n))^7+(v^(2^n))^8 := by
  induction n with
  | zero =>
    simp only [pow_zero,pow_one,show 2^(0+2)=4 by rfl];ring
  | succ n ih =>
    rw [pow_succ 2 (n+2),pow_mul,ih,pow_succ 2 n,pow_mul v]
    generalize v^(2^n) = w
    linear_combination (w^15 + 3*w^14 + 7*w^13 + 8*w^12 + 7*w^11 + 3*w^10 + w^9) * h8

theorem ladder_sum (h8 : (8:R)=0) (v : R) (n : ℕ) :
    orbit (v+v^2) (n+2) =
    v+2*orbit (v^2) (n+1)+6*orbit (v^3) (n+1)-4*v^3+
    4*orbit (v^5) n+4*orbit (v^7) n+v^(2^(n+2)) := by
  induction n with
  | zero =>
    simp only [orbit,pow_zero,pow_one,zero_add,show 2^(0+2)=4 by rfl]
    ring
  | succ n ih =>
    rw [orbit_step _ (n+2),ih,ladder h8,
      orbit_step (v^2) (n+1),orbit_step (v^3) (n+1),
      orbit_step (v^5) n,orbit_step (v^7) n]
    have hh (i m : ℕ) : (v^i)^(2^m)=(v^(2^m))^i := by
      rw [←pow_mul,←pow_mul,mul_comm]
    rw [hh 2,hh 3,hh 5,hh 7]
    have h0 (i : ℕ) : v^(2^(i+1))=(v^(2^i))^2 := by rw [pow_succ,pow_mul]
    rw [h0 (n+2),h0 (n+1),h0 n]
    ring

#print axioms trace_pow
#print axioms trace_sum
#print axioms ladder
#print axioms ladder_sum
end Return209
