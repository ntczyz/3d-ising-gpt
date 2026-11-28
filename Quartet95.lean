import Fisher94
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Quartet95

def spin (s : Bool) : ℤ := if s then -1 else 1

theorem vertical_sum (a b c d : ℤ) :
    a*b+b*c+c*d+d*a=(a+c)*(b+d) := by ring

-- The four layer vertical phase at i*pi/4.
theorem local_sign (a b c d : Bool) :
    (if (spin a+spin c)*(spin b+spin d)=0 then (1:ℤ) else -1) =
      (if a=c ∧ b=d then -1 else 1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- Unshifted three-state vertical kernel with entries exp(4K),1,exp(-4K).
theorem channels (p q s : ℂ) (hs : s = -1 ∨ s=0 ∨ s=1) :
    (if s=0 then 1 else if s=1 then p else q) =
      1+((p+q)/2-1)*s^2+((p-q)/2)*s := by
  rcases hs with rfl|rfl|rfl <;> norm_num <;> ring

theorem det_channels (p q : ℂ) :
    Matrix.det (!![p,1,q; 1,1,1; q,1,p] : Matrix (Fin 3) (Fin 3) ℂ)
      =(p-q)*(p+q-2) := by
  rw [Matrix.det_fin_three]
  change p*1*p-p*1*1-1*1*p+1*1*q+q*1*1-q*1*q=(p-q)*(p+q-2)
  ring

-- The symmetry acts on the transfer in pairs, in an arbitrary monoid.
theorem doubled_transfer {M : Type*} [Monoid M] (d u : M)
    (four : u^4=1) (central : Commute (u^2) d) (k : ℕ) :
    (d*u)^(4*k)=(d*(u*d*u^3))^(2*k) := by
  have comm : Commute (u^2) (d*u) :=
    central.mul_right ((Commute.refl u).pow_left 2)
  have block : d*(u*d*u^3)=(d*u)^2*u^2 := by simp [pow_succ,mul_assoc]
  have hp : (u^2)^(2*k)=1 := by
    rw [pow_mul]
    have h : (u^2)^2=1 := by simpa only [← pow_mul] using four
    rw [h,one_pow]
  rw [block,(comm.pow_right 2).symm.mul_pow,hp,mul_one,← pow_mul]
  congr 1
  omega

end Quartet95
