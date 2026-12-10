import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Train144
open scoped BigOperators
noncomputable section

/-- Positions of a length-k interval with a positive-length overlap with [0,n). -/
theorem overlap_count (n k : ℕ) (hn : 1≤n) (hk : 1≤k) :
    (Finset.Icc (1-(k:ℤ)) ((n:ℤ)-1)).card=n+k-1 := by
  rw [Int.card_Icc]
  have he : (n:ℤ)-1+1-(1-(k:ℤ))=((n+k-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega : 1≤n+k),Nat.cast_add,Nat.cast_one]
    ring
  rw [he,Int.toNat_natCast]

/-- The two single-interval eigenvalues have product equal to the subleading
rung transfer eigenvalue divided by the leading eigenvalue. -/
theorem product_of_modes (v w l : ℚ) (hl : l≠0) :
    (v*(1+w)/l)*(v*(1-w)/l)=v^2*(1-w^2)/l^2 := by
  field_simp
  ring

/-- Cleared numerator of twice the scalar part of U: exact cancellation
at every point of the prospective moving subleading spectral pole. -/
theorem scalar_factor (a b z s : ℚ) :
    (1-a^2*z*s)*(1-b*z)*(1-b*s)+(1-b^2*z*s)*(1-a*z)*(1-a*s) =
      (1-a*b*z*s)*(2-(a+b)*(z+s)+2*a*b*z*s) := by ring

theorem difference_factor (a b z s : ℚ) :
    (1-a^2*z*s)*(1-b*z)*(1-b*s)-(1-b^2*z*s)*(1-a*z)*(1-a*s) =
      (a-b)*(a*b*s^2*z+a*b*s*z^2-2*a*s*z-2*b*s*z+s+z) := by ring

/-- Rank-one spectral selection in the two signs. -/
theorem complement_weight (m k l : ℚ) :
    (1+m)/2*(k+l)^2+(1-m)/2*(k-l)^2-(m*k+l)^2=(1-m^2)*k^2 := by ring

theorem poisson_product (a b X : ℚ) :
    a*(1-b^2)*(1-a^2)*(1+b^2-b*X)-b*(1-a^2)*(1-b^2)*(1+a^2-a*X)=
    (a-b)*(1-a*b)*(1-a^2)*(1-b^2) := by ring

/-- Translating the two cross pairings of the boundary Pfaffian yields the
Toeplitz minus Hankel kernel. The finite periodic-index version is purely algebraic. -/
theorem convolution {G : Type*} [AddCommGroup G] [Fintype G] (c : G → ℚ) (n k : G) :
    (∑ d, (c d*c (d+k-n)-c (d+k)*c (d-n)))=
      (∑ d,c d*c (d+(k-n)))-(∑ d,c d*c (d+(n+k))) := by
  rw [Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    rw [add_sub_assoc]
  · have shift := Equiv.sum_comp (Equiv.addRight n) (fun d => c (d+k)*c (d-n))
    calc
      _ = ∑ d, c ((d+n)+k)*c ((d+n)-n) := shift.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        rw [add_sub_cancel_right,add_assoc,mul_comm]

/-- Matrix projector version, valid in any noncommutative ring. -/
theorem projection_cancel {R : Type*} [Ring R] (p z : R) (pp : p*p=p) (zz : z*z=1) :
    p*z*(1-z*p*z)=0 ∧ (1-z*p*z)*z*p=0 := by
  have f : p*z*(z*p*z)=(p*(z*z)*p)*z := by simp only [mul_assoc]
  have g : z*p*z*z*p=z*(p*(z*z)*p) := by simp only [mul_assoc]
  constructor
  · rw [mul_sub,mul_one,f,zz,mul_one,pp,sub_self]
  · rw [sub_mul,sub_mul,one_mul,g,zz,mul_one,pp,sub_self]

/-- The fixed double poles act by the value and Euler derivative of an
arbitrary input polynomial; no coefficient cut-off is built into the result. -/
theorem double_action (a : ℚ) (f : ℕ → ℚ) (N : ℕ) :
    (∑ j∈Finset.range N,((j:ℚ)+1)*a^j*f j) =
      (∑ j∈Finset.range N,a^j*f j)+(∑ j∈Finset.range N,(j:ℚ)*a^j*f j) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem physical_parameters :
    (35/32:ℚ)^2-(1+(1/2:ℚ)^2)*(35/32)+(1/2:ℚ)^2*(1-(9/16:ℚ)^2)=0 ∧
    (1/2:ℚ)*(1+9/16)/(35/32)=5/7 ∧ (1/2:ℚ)*(1-9/16)/(35/32)=1/5 ∧
    ((5/7:ℚ)*(1/5))=1/7 ∧ ((1+(1/2:ℚ)^2)*(9/16))/((35/32)*(1-1/7))=3/4 := by
  norm_num

#print axioms overlap_count
#print axioms scalar_factor
#print axioms complement_weight
#print axioms projection_cancel
#print axioms poisson_product
#print axioms convolution
#print axioms double_action
end
end Train144
