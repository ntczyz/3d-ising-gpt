import Finite228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem axisSquare (z:ℂ) (h:Complex.normSq z=1) : ↑(4*axis z)=(z+1)^2*z⁻¹ := by
  have nz : z≠0 := Complex.normSq_pos.mp (by rw [h];exact zero_lt_one)
  rw [←div_eq_mul_inv,eq_div_iff nz]
  calc
    _ = (z+(starRingEnd ℂ) z+2)*z := by
      rw [Complex.add_conj,axis]
      push_cast
      ring
    _ = _ := by
      rw [add_mul,add_mul,mul_comm ((starRingEnd ℂ) z) z,Complex.mul_conj,h,Complex.ofReal_one]
      ring

theorem inverseMix (z:ℂ) (h:Complex.normSq z=1) (n k:ℕ) :
    (z^k*z⁻¹^n).re=(z⁻¹^(n-k+(k-n))).re := by
  have nz : z≠0 := Complex.normSq_pos.mp (by rw [h];exact zero_lt_one)
  rcases le_total k n with l|l
  · have a : z^k*z⁻¹^n=z⁻¹^(n-k) := by
      calc
        _ = z^k*(z⁻¹^k*z⁻¹^(n-k)) := by rw [pow_mul_pow_sub _ l]
        _ = _ := by rw [←mul_assoc,←mul_pow,mul_inv_cancel nz,one_pow,one_mul]
    rw [a,Nat.sub_eq_zero_of_le l,add_zero]
  · have a : z^k*z⁻¹^n=z^(k-n) := by
      calc
        _ = z^(k-n)*z^n*z⁻¹^n := by rw [←pow_add,Nat.sub_add_cancel l]
        _ = _ := by rw [mul_assoc,←mul_pow,mul_inv_cancel nz,one_pow,mul_one]
    rw [a,Nat.sub_eq_zero_of_le l,zero_add,Complex.inv_def,h,inv_one,
      Complex.ofReal_one,mul_one,←map_pow,Complex.conj_re]

theorem axisPow (z:ℂ) (h:Complex.normSq z=1) (n:ℕ) :
    4^n*axis z^n=∑ k∈range (2*n+1),((2*n).choose k:ℝ)*(z⁻¹^(n-k+(k-n))).re := by
  rw [←mul_pow,←Complex.ofReal_re ((4*axis z)^n),Complex.ofReal_pow,axisSquare z h,
      mul_pow,←pow_mul,add_pow,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro k _
  rw [one_pow,mul_one,←inverseMix z h n k]
  rw [mul_right_comm,mul_comm (z^k*z⁻¹^n),←Complex.ofReal_natCast,Complex.re_ofReal_mul]

theorem pairedSum (n:ℕ) (g:ℕ→ℝ) :
    (∑ k∈range (2*n+1),((2*n).choose k:ℝ)*g (n-k+(k-n)))=
      ((2*n).choose n:ℝ)*g 0+2*∑j∈range n,((2*n).choose (n+j+1):ℝ)*g (j+1) := by
  let f := fun k:ℕ=>((2*n).choose k:ℝ)*g (n-k+(k-n))
  let a := ∑j∈range n,((2*n).choose (n+j+1):ℝ)*g (j+1)
  have lo : ∑k∈range n,f k=a := by
    rw [←sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    dsimp only [f]
    rw [Nat.choose_symm_of_eq_add (n:=2*n) (a:=n-1-j) (b:=n+j+1) (by omega),
      show n-(n-1-j)+(n-1-j-n)=j+1 by omega]
  have hi : ∑k∈range n,f (n+(k+1))=a := by
    apply sum_congr rfl
    intro j _
    dsimp only [f]
    rw [←Nat.add_assoc,show n-(n+j+1)+(n+j+1-n)=j+1 by omega]
  have c : f n=((2*n).choose n:ℝ)*g 0 := by simp [f]
  change (∑k∈range (2*n+1),f k)=_+2*a
  rw [show 2*n+1=n+(n+1) by omega,sum_range_add,lo,sum_range_succ',hi,add_zero,c]
  ring

#print axioms axisSquare
#print axioms inverseMix
#print axioms axisPow
#print axioms pairedSum

end Audit228
end
