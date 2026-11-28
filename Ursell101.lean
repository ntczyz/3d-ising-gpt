import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Ursell101
open BigOperators

-- x records a marked site, used once. The physical chain message is
-- (a+x)/(1+a*x) for a=t*M. The nilpotent reduction is exact for that mark.
theorem message {R : Type*} [CommRing R] (a x : R) (hx : x*x=0) :
    (a+x*(1-a^2))*(1+a*x)=a+x := by
  linear_combination (a-a^3)*hx

-- Linear extraction from an arbitrary power of the message.
theorem power_message {R : Type*} [CommRing R] (a v x : R)
    (hx : x*x=0) (k : ℕ) :
    (a+x*v)^(k+1)=a^(k+1)+((k+1:ℕ):R)*a^k*x*v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a+x*v),ih]
    push_cast
    simp only [pow_succ]
    linear_combination (k+1:R)*a^k*v^2*hx

-- Exponents are read from right to left, from the incoming source toward
-- the first site. The last zero says that no input message survives there.
def coeff : List ℕ → ℕ → ℤ
  | [], k => if k=0 then 1 else 0
  | _::_, 0 => 0
  | e::rest, k+1 => (k+1:ℤ) *
      ((if e=k then coeff rest k else 0) -
       (if e=k+2 then coeff rest (k+2) else 0))

def profile : ℕ → List ℕ
  | 0 => [0]
  | n+1 => 2::1::profile n

theorem profile_coeff (n : ℕ) : coeff (profile n) 1=(-2:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih => simp [profile,coeff,ih,pow_succ]; ring

-- One outside incoming edge always has degree 1. Consecutive cut
-- multiplicities are then 1,2,1,...,2,1 (and the artificial final zero).
theorem profile_degree (n : ℕ) : 1+(profile n).sum=3*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [profile,List.sum_cons]
    omega

theorem cut_bound (k : ℕ) (used : 0<k) (p : ℕ)
    (parity : k%2=p) : (if p=0 then 2 else 1)≤k := by
  split <;> omega

-- If one cut or the transverse budget has any excess, equality in the
-- total lower bound is impossible.
theorem equality_forces_minima (cuts transverse : List ℕ) (extra : ℕ)
    (equal : cuts.sum+transverse.sum+extra=cuts.sum) :
    (∀ j∈transverse, j=0) ∧ extra=0 := by
  have z : transverse.sum=0 := by omega
  refine ⟨?_,by omega⟩
  intro j hj
  have le : j≤transverse.sum := by
    induction transverse with
    | nil => simp at hj
    | cons v vs ih =>
      rcases List.mem_cons.mp hj with rfl|h
      · simp
      · simp only [List.sum_cons]
        have tailzero : vs.sum=0 := by simp only [List.sum_cons] at z; omega
        have := ih (by simp only [List.sum_cons] at equal; omega) tailzero h
        omega
  omega

end Ursell101
