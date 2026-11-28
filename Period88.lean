import Harmonic87
import Mathlib.Data.Nat.Choose.Basic

namespace Period88

def central (k : ℕ) := (2*k).choose k

theorem central_step (k : ℕ) :
    (k+1)*central (k+1)=2*(2*k+1)*central k := by
  unfold central
  rw [show 2*(k+1)=(2*k+1)+1 by omega, Nat.choose_succ_succ,
    Nat.choose_symm_half]
  have h := Nat.succ_mul_choose_eq (2*k) k
  rw [Nat.choose_symm_half] at h
  calc
    _ = 2*((2*k+1).choose k*(k+1)) := by ring
    _ = _ := by rw [← h,Nat.succ_eq_add_one]; ring

-- Coefficient form of the Picard-Fuchs equation and the b-insertion.
theorem pf (k : ℕ) :
    (k+1)^2*(central (k+1))^2=4*(2*k+1)^2*(central k)^2 := by
  rw [← mul_pow,central_step]
  ring

theorem insertion (k : ℕ) :
    (k+1)*(4*central k*((2*k).choose (k+1)))=4*k*(central k)^2 := by
  have h := Nat.choose_succ_right_eq (2*k) k
  rw [show 2*k-k=k by omega] at h
  unfold central
  calc
    _ = 4*(2*k).choose k*(((2*k).choose (k+1))*(k+1)) := by ring
    _ = _ := by rw [h]; ring

def traces (p : ℕ) : ℤ :=
  let row := fun x => ((List.range p).filter (fun y => (y*y+4*x)%p=(x*x*x)%p)).length
  (p:ℤ) - (((List.range p).map row).sum : ℕ)

-- w=1/32, lambda=1/2. Integer clearing of 32^m avoids field inverses.
def hasse (p : ℕ) : Bool := Id.run do
  let m := (p-1)/2
  let c : ℕ := ((List.range (m+1)).map (fun k =>
    let bin := (2*k).factorial/(k.factorial^2)
    bin^2*32^(m-k))).sum
  return ((traces p*(32:ℤ)^m-(-1:ℤ)^m*(c:ℤ))%(p:ℤ)==0)

def primes := [3,5,7,11,13,17,19,23,29,31,37,41]
theorem arithmetic_sample : primes.map traces=[0,2,0,0,-6,2,0,0,10,0,2,10] ∧
    primes.all hasse=true := by native_decide

theorem reduce_insertion (k : ℕ) :
    4*central k*((2*k).choose (k+1))+(k+1)*(central (k+1))^2 =
      (4+16*k)*(central k)^2 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ k)
  rw [Nat.mul_add, insertion, ← Nat.mul_assoc, ← pow_two, pf]
  simp only [Nat.succ_eq_add_one]
  ring

-- At lambda=1/2, Legendre's complementary-period relation is
-- 2*K*E-K²=pi/2. Use the reduced insertion with the standard period derivative.
theorem cm_value (k e pi : ℝ) (hk : k ≠ 0) (hp : pi ≠ 0)
    (legendre : 2*k*e-k^2=pi/2) :
    24*k/pi-32*e/pi=4*(2*k/pi)-16/(pi*(2*k/pi)) := by
  field_simp [hk,hp]
  nlinarith [congrArg (fun x : ℝ => x*pi) legendre]

end Period88
