import Poisson202
import Mathlib.Data.Complex.Abs
import Mathlib.Algebra.GeomSum
namespace Dirichlet202
open Finset Poisson202
open scoped BigOperators ComplexConjugate
noncomputable section

def A (z : ℂ) (n : ℕ) := ∑ j ∈ range n,z^j
def H (z : ℂ) (n : ℕ) := Complex.normSq (A z n)/(n:ℝ)
def chord (z : ℂ) := Complex.normSq (z-1)

theorem geom (z : ℂ) (n : ℕ) : A z (n+1)=1+z*A z n := by
  rw [A,sum_range_succ',A,mul_sum]
  simp only [pow_succ',pow_zero,add_comm]

theorem expand (z : ℂ) (n : ℕ) (h : Complex.abs z=1) :
    Complex.normSq (A z n) = (n:ℝ)+2*∑ j ∈ range n,((n:ℝ)-(j+1))*(z^(j+1)).re := by
  have hz : Complex.normSq z=1 := by rw [←Complex.sq_abs,h,one_pow]
  induction n with
  | zero => simp [A]
  | succ n ih =>
    have e : (z*A z n).re=∑ j ∈ range n,(z^(j+1)).re := by
      change Complex.reAddGroupHom (z*A z n)=_
      rw [A,mul_sum,map_sum]
      simp only [pow_succ']
      rfl
    rw [geom,Complex.normSq_add,one_mul,Complex.conj_re,Complex.normSq_mul,hz,ih,e,
      sum_range_succ,Nat.cast_succ]
    have l (j : ℕ) : ((n:ℝ)+1-(j+1))*(z^(j+1)).re =
        ((n:ℝ)-(j+1))*(z^(j+1)).re+(z^(j+1)).re := by ring
    simp only [map_one,sub_self,zero_mul,add_zero,l,sum_add_distrib]
    ring

theorem bounds (z : ℂ) (n : ℕ) (h : Complex.abs z=1) (hn : 2≤n) :
    0≤H z n ∧ H z n≤n ∧ chord z*H z n≤4/n := by
  have p : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have a : Complex.abs (A z n)≤(n:ℝ) := by
    apply le_trans (Complex.abs.sum_le (range n) (fun j => z^j))
    simp [Complex.abs_pow,h]
  have b : Complex.abs (z^n-1)≤2 := by
    have q := Complex.abs.sub_le (z^n) 0 1
    simpa [Complex.abs_pow,h,Complex.abs.map_neg,one_add_one_eq_two] using q
  have c : chord z*Complex.normSq (A z n) = Complex.abs (z^n-1)^2 := by
    rw [chord,←Complex.normSq_mul,A,mul_geom_sum,Complex.sq_abs]
  unfold H
  refine ⟨div_nonneg (Complex.normSq_nonneg _) p.le,?_,?_⟩
  · rw [div_le_iff p,←Complex.sq_abs,←sq]
    exact pow_le_pow_left (Complex.abs.nonneg _) a 2
  · rw [←mul_div_assoc,c]
    apply div_le_div_of_nonneg_right _ p.le
    nlinarith [Complex.abs.nonneg (z^n-1)]

theorem poisson_re (z : ℂ) (h : Complex.abs z=1) (r : ℝ) :
    ((1+(r:ℂ)*z)/(1-(r:ℂ)*z)).re=P r (chord z) := by
  have hz : Complex.normSq z=1 := by rw [←Complex.sq_abs,h,one_pow]
  have d : Complex.normSq (1-(r:ℂ)*z)=(1-r)^2+r*chord z := by
    simp only [chord,Complex.normSq_sub,map_one,Complex.normSq_mul,Complex.normSq_ofReal,
      hz,one_mul,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.one_re,Complex.conj_im,Complex.one_im]
    ring
  rw [Complex.div_re,←add_div,d,P]
  congr 1
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  rw [Complex.normSq_apply] at hz
  linarith only [congrArg (fun a => r^2*a) hz]

theorem fejer_average {I : Type*} (E : Finset I) (w : I → ℝ) (z : I → ℂ)
    (n : ℕ) (hn : 2≤n) (hw : ∀ i ∈ E,0≤w i) (h : ∀ i ∈ E,Complex.abs (z i)=1)
    (mag : ∑ i ∈ E,w i*((1+((1-1/(n:ℝ):ℝ):ℂ)*z i)/(1-((1-1/(n:ℝ):ℝ):ℂ)*z i)).re ≤ 1) :
    0≤∑ i ∈ E,w i*H (z i) n ∧ (∑ i ∈ E,w i*H (z i) n)≤5/2 := by
  apply average E w (fun i => chord (z i)) _ n (by exact_mod_cast hn) hw
      (fun i _ => Complex.normSq_nonneg _) (fun i hi => bounds (z i) n (h i hi) hn)
  apply le_trans _ mag
  apply le_of_eq
  exact sum_congr rfl fun i hi => by rw [poisson_re (z i) (h i hi)]

#print axioms geom
#print axioms expand
#print axioms bounds
#print axioms poisson_re
#print axioms fejer_average
end
end Dirichlet202
