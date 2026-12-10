import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Plane147
open scoped BigOperators

def gap (i j : ℕ) := max i j - min i j

/-- Finite free chain pair covariance, including touching or disjoint intervals. -/
theorem interval_minor (v : ℝ) (i j k l : ℕ) (ij : i ≤ j) (kl : k ≤ l) :
    v ^ ((j-i)+(l-k)-2*(min j l-max i k)) - v ^ ((j-i)+(l-k)) =
    v ^ gap i k * v ^ gap j l - v ^ gap i l * v ^ gap j k := by
  rw [←pow_add, ←pow_add]
  unfold gap
  rcases le_total i k with ik|ki
  · rcases le_total j k with jk|kj
    · simp only [min_eq_left (jk.trans kl),max_eq_right ik,max_eq_right (jk.trans kl),
        min_eq_left ik,min_eq_left (ik.trans kl),max_eq_right (ik.trans kl),
        min_eq_left jk,max_eq_right jk]
      rw [show j-k=0 by omega,show k-i+(l-j)=l-i+(k-j) by omega]
      simp
    · rcases le_total j l with jl|lj
      · simp only [min_eq_left jl,max_eq_right ik,min_eq_left ik,max_eq_right jl,
          min_eq_left (ik.trans kl),max_eq_right (ik.trans kl),min_eq_right kj,max_eq_left kj]
        congr 1 <;> congr 1 <;> omega
      · simp only [min_eq_right lj,max_eq_right ik,min_eq_left ik,max_eq_left lj,
          min_eq_left (ik.trans kl),max_eq_right (ik.trans kl),min_eq_right kj,max_eq_left kj]
        congr 1 <;> congr 1 <;> omega
  · rcases le_total l i with li|il
    · simp only [min_eq_right (li.trans ij),max_eq_left ki,min_eq_right ki,max_eq_left (li.trans ij),
        min_eq_right li,max_eq_left li,min_eq_right (ki.trans ij),max_eq_left (ki.trans ij)]
      rw [show l-i=0 by omega,show i-k+(j-l)=i-l+(j-k) by omega]
      simp
    · rcases le_total j l with jl|lj
      · simp only [min_eq_left jl,max_eq_left ki,min_eq_right ki,max_eq_right jl,
          min_eq_left il,max_eq_right il,min_eq_right (ki.trans ij),max_eq_left (ki.trans ij)]
        congr 1 <;> congr 1 <;> omega
      · simp only [min_eq_right lj,max_eq_left ki,min_eq_right ki,max_eq_left lj,
          min_eq_left il,max_eq_right il,min_eq_right (ki.trans ij),max_eq_left (ki.trans ij)]
        congr 1 <;> congr 1 <;> omega

variable {ι : Type*} [Fintype ι]

theorem exterior_sum (a b c d : ι → ℝ) :
    (∑ i, ∑ j, (a i*b j-a j*b i)*(c i*d j-d i*c j)) =
    2*((∑ i,a i*c i)*(∑ i,b i*d i)-(∑ i,a i*d i)*(∑ i,b i*c i)) := by
  classical
  have fact (f g : ι → ℝ) : (∑ i, ∑ j, f i*g j) = (∑ i,f i)*(∑ j,g j) := by
    simp_rw [←Finset.mul_sum, ←Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, ((a i*c i)*(b j*d j) - (a i*d i)*(b j*c j) -
                      (b i*c i)*(a j*d j) + (b i*d i)*(a j*c j)) := by
        apply Finset.sum_congr rfl; intro i _hi
        apply Finset.sum_congr rfl; intro j _hj; ring
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,fact]; ring

/-- Antisymmetric lift in the redundant ordered-pair basis, where the projection
    onto alternating tensors carries a factor one half. -/
noncomputable def alt (A : Matrix ι ι ℝ) : Matrix (ι×ι) (ι×ι) ℝ := fun p q =>
  (A p.1 q.1*A p.2 q.2 - A p.1 q.2*A p.2 q.1)/2

theorem alt_mul (A B : Matrix ι ι ℝ) : alt (A*B) = alt A * alt B := by
  classical
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [alt,Matrix.mul_apply,Fintype.sum_prod_type]
  have h := exterior_sum (A i) (A j) (fun x => B x k) (fun x => B x l)
  have scale (a b : ℝ) : a/2*(b/2) = a*b*(1/4) := by ring
  simp only [scale, ←Finset.sum_mul]
  linarith only [h]

variable [DecidableEq ι]

theorem alt_power (A : Matrix ι ι ℝ) (n : ℕ) : alt (A^(n+1)) = (alt A)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ A (n+1),alt_mul,ih,←pow_succ]

theorem alt_trace (A : Matrix ι ι ℝ) :
    2*Matrix.trace (alt A) = (Matrix.trace A)^2 - Matrix.trace (A*A) := by
  classical
  simp only [Matrix.trace,Matrix.diag,alt,Matrix.mul_apply,Fintype.sum_prod_type]
  have scale (a b : ℝ) : (a-b)/2=(a-b)*(1/2) := by ring
  simp only [scale, ←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem trace_cancel (A : Matrix ι ι ℝ) (n : ℕ) (split : ℝ) :
    Matrix.trace ((alt A)^(n+1)) + split - (Matrix.trace (A^(n+1)))^2/2 =
    split - Matrix.trace (A^((n+1)+(n+1)))/2 := by
  rw [←alt_power,pow_add A (n+1) (n+1)]
  linarith only [alt_trace (A^(n+1))]

theorem legendre_reduce (m x p q r : ℝ)
    (h : (2*m-1)*p = (4*m-3)*x*q - (2*m-2)*r) :
    2*(4*m-3)*(m/2*(-p+2*x*q-r)-p/2) = -((3*m-3)*p+m*r) := by
  linear_combination (2*m) * (show (4*m-3)*x*q-(2*m-2)*r-(2*m-1)*p=0 by linarith)

/-- The two random-current pairing bounds imply entrywise comparison at every span. -/
theorem power_bound (A B : Matrix ι ι ℝ) (h : ∀ i j, |B i j| ≤ A i j)
    (n : ℕ) : ∀ i j, |(B^n) i j| ≤ (A^n) i j := by
  induction n with
  | zero => intro i j; by_cases e : i=j <;> simp [Matrix.one_apply,e]
  | succ n ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro k _hk
    rw [abs_mul]
    exact mul_le_mul (ih i k) (h k j) (abs_nonneg _) ((abs_nonneg _).trans (ih i k))

theorem trace_bound (A B : Matrix ι ι ℝ) (h : ∀ i j, |B i j| ≤ A i j)
    (n : ℕ) : Matrix.trace (B^n) ≤ Matrix.trace (A^n) := by
  apply Finset.sum_le_sum; intro i _hi
  exact (le_abs_self _).trans (power_bound A B h n i i)

theorem face_gap (a w d L : ℝ) (h₁ : L ≤ a-w) (h₂ : L ≤ a+w)
    (hL : 0 ≤ L) (hd : 0 ≤ d) (m : ℕ) : L^2*d^m ≤ (a^2-w^2)*d^m := by
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd _)
  have hh := mul_le_mul h₁ h₂ hL (hL.trans h₁)
  nlinarith only [hh]

noncomputable def leg (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => ((2*(n:ℝ)+3)*x*leg x (n+1)-((n:ℝ)+1)*leg x n)/((n:ℝ)+2)

theorem leg_odd_zero (n : ℕ) : leg 0 (2*n+1) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,leg,ih]
    ring

theorem leg_monotone (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ leg x n ∧ leg x n ≤ leg x (n+1) := by
  induction n with
  | zero => exact ⟨le_refl _,hx⟩
  | succ n ih =>
    refine ⟨ih.1.trans ih.2,?_⟩
    rw [leg, le_div_iff (by positivity : 0 < (n:ℝ)+2)]
    have q : 0 ≤ leg x (n+1) := (by norm_num : (0:ℝ) ≤ 1).trans (ih.1.trans ih.2)
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*(n:ℝ)+3) (sub_nonneg.mpr hx)) q,
      mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (sub_nonneg.mpr ih.2)]

#print axioms interval_minor
#print axioms alt_mul
#print axioms alt_power
#print axioms alt_trace
#print axioms trace_cancel
#print axioms legendre_reduce
#print axioms trace_bound
#print axioms face_gap
#print axioms leg_odd_zero
#print axioms leg_monotone
end Plane147
