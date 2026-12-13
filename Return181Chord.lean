import Corner180Local
namespace Return181
open Finset
section
variable {R : Type*} [CommRing R]

/-- Even-subgraph numerator on the three internally disjoint arms x,y,z. -/
def theta (x y z : R) := 1+x*y+x*z+y*z

theorem isolate (x y z : R) :
    theta x y z - (1+x*z)*(1+y*z) = x*y*(1-z^2) := by
  unfold theta
  ring

/-- Numerator of the mixed log derivative in the long-arm variables.
The coefficient of z^2 is minus one at x=y=0. -/
theorem mixed (x y z : R) :
    theta x y z - (y+z)*(x+z) = 1-z^2 := by
  unfold theta
  ring

/-- If x and y are square-zero markers, all terms past degree two
of log(1+u) vanish. We clear the denominator 2. -/
theorem theta_log (x y z : R) (a : x^2=0) (b : y^2=0) :
    let u := x*y+x*z+y*z
    u^3=0 ∧ 2*u-u^2=2*(x*z+y*z+x*y*(1-z^2)) := by
  dsimp
  have e : (x*y+x*z+y*z)^2 = 2*x*y*z^2 := by
    calc
      _ = 2*x*y*z^2+x^2*(y+z)^2+y^2*(2*x*z+z^2) := by ring
      _ = _ := by rw [a,b,zero_mul,zero_mul,add_zero,add_zero]
  constructor
  · rw [show 3=2+1 from rfl,pow_succ,e]
    calc
      _ = 2*z^2*(x^2*y^2+x^2*y*z+x*y^2*z) := by ring
      _ = 0 := by simp [a,b]
  · rw [e];ring

theorem feedback (N B : R) :
    16*B+(-16)*(16*N)=16*(B-16*N) := by ring
end

section
variable {R : Type*} [Ring R]
/-- Propagate ordinary paths and one marked step. -/
def mark (T D : R) : ℕ → R
  | 0 => 0
  | n+1 => mark T D n*T+T^n*D

theorem insert_once (T D : R) (n : ℕ) :
    mark T D n = ∑ i ∈ range n,T^i*D*T^(n-1-i) := by
  induction n with
  | zero => simp [mark]
  | succ n ih =>
    rw [mark,ih,sum_mul,sum_range_succ,show n+1-1-n=0 by omega,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [mul_assoc,←pow_succ,show n-1-i+1=n+1-1-i by omega]
end
#print axioms isolate
#print axioms mixed
#print axioms theta_log
#print axioms feedback
#print axioms insert_once
end Return181
