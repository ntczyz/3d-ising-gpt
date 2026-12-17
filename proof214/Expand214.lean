import Radial214
namespace Boundary214
open Finset Dirichlet202
open scoped ComplexConjugate
noncomputable section

def tap (r : ℝ) (n j : ℕ) := r^(j+1) * (1-(r^2)^(n-(j+1)))

theorem real_part (z : ℂ) (r : ℝ) (n : ℕ) :
    ((r:ℂ)*z*A ((r:ℂ)*z) n).re = ∑ j ∈ range n, r^(j+1)*(z^(j+1)).re := by
  change Complex.reAddGroupHom ((r:ℂ)*z*A ((r:ℂ)*z) n) = _
  rw [A,mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [← pow_succ',mul_pow,← Complex.ofReal_pow]
  change ((↑(r^(j+1):ℝ):ℂ)*z^(j+1)).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem tap_step (r : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (n+1), tap r (n+1) j * f j) =
      r^2*(∑ j ∈ range n, tap r n j * f j) +
        (1-r^2)* ∑ j ∈ range n, r^(j+1)*f j := by
  rw [sum_range_succ,show tap r (n+1) n=0 by simp [tap],zero_mul,add_zero,
    mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have t := mem_range.mp hj
  unfold tap
  rw [show n+1-(j+1) = (n-(j+1))+1 by omega,pow_succ (r^2)]
  ring

theorem radial_expand (z : ℂ) (r : ℝ) (n : ℕ) (hu : Complex.abs z = 1) :
    radial n r z = 1 - (r^2)^n + 2*∑ j ∈ range n, tap r n j * (z^(j+1)).re := by
  have hz : Complex.normSq z=1 := by rw [← Complex.sq_abs,hu,one_pow]
  induction n with
  | zero => simp [radial,A]
  | succ n ih =>
    have a : radial (n+1) r z = 1-r^2 + r^2*radial n r z +
        2*(1-r^2)*(∑ j ∈ range n, r^(j+1)*(z^(j+1)).re) := by
      rw [radial,geom,Complex.normSq_add,map_one,one_mul,Complex.conj_re,
        Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,hz,real_part,radial]
      ring
    rw [a,ih,tap_step r n (fun j => (z^(j+1)).re),pow_succ (r^2)]
    ring

#print axioms real_part
#print axioms tap_step
#print axioms radial_expand
end
end Boundary214
