import Apply194
/-! Polynomials of the Euler operator over a coefficient extension.
Generalizes the rational, first-order calculation TraceEquation136.coeff_euler. -/
namespace Euler195
open PowerSeries Finset Quotient194
open scoped BigOperators
noncomputable section
variable {B A : Type*} [CommRing B] [CommRing A] (φ : B →+* A)

def act (p : Polynomial B) (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => φ (p.eval (n:B))*coeff A n f

theorem at_n (p : Polynomial B) (f : PowerSeries A) (n : ℕ) :
    coeff A n (act φ p f) = φ (p.eval (n:B))*coeff A n f := by simp [act]

theorem iter_coeff (f : PowerSeries A) (i n : ℕ) :
    coeff A n (iter X f i)=(n:A)^i*coeff A n f := by
  induction i with
  | zero => simp [iter]
  | succ i ih =>
    rw [iter,step,pow_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul,coeff_derivative,ih,Nat.cast_succ]
      ring

theorem on_term (p : Polynomial B) (c : A) (k : ℕ) :
    act φ p (C A c*X^k)=C A (φ (p.eval (k:B)))* (C A c*X^k) := by
  ext n
  rw [at_n,coeff_C_mul_X_pow,coeff_C_mul,coeff_C_mul_X_pow]
  split
  · subst n; rfl
  · simp

theorem translate (p : Polynomial B) (c : A) (k : ℕ) (f : PowerSeries A) :
    act φ p (C A c*X^k*f)=
    C A c*X^k*act φ (p.comp (Polynomial.X+Polynomial.C (k:B))) f := by
  ext n
  rw [at_n,mul_assoc,mul_assoc (C A c),coeff_C_mul,coeff_C_mul,
      coeff_X_pow_mul',coeff_X_pow_mul']
  split
  next h =>
    rw [at_n,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,
        Polynomial.eval_C,Nat.cast_sub h,sub_add_cancel]
    ring
  next => simp

theorem eval_sum {I : Type*} (s : Finset I) (p : Polynomial B) (f : I → PowerSeries A) :
    act φ p (∑ i∈s,f i)=∑ i∈s,act φ p (f i) := by
  ext n
  simp only [at_n,map_sum,mul_sum]

theorem act_sub (p : Polynomial B) (f g : PowerSeries A) :
    act φ p (f-g)=act φ p f-act φ p g := by
  ext n
  simp only [at_n,map_sub,mul_sub]

theorem act_mul (p q : Polynomial B) (f : PowerSeries A) :
    act φ (p*q) f=act φ p (act φ q f) := by
  ext n
  simp only [at_n,Polynomial.eval_mul,map_mul,mul_assoc]

theorem promote (p : Polynomial B) (d : ℕ) (h : p.natDegree≤d) (f : PowerSeries A) :
    act φ p f=∑ i : Fin (d+1), C A (φ (p.coeff i.val))*iter X f i.val := by
  ext n
  have trunc : p.eval (n:B) = ∑ i ∈ range (d+1),p.coeff i*(n:B)^i := by
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  rw [at_n,trunc,map_sum,map_sum,Finset.sum_mul]
  simp only [coeff_C_mul,iter_coeff,map_mul,map_pow,map_natCast,mul_assoc]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => φ (p.coeff i)*((n:A)^i*coeff A n f)) (d+1)).symm

#print axioms at_n
#print axioms iter_coeff
#print axioms on_term
#print axioms translate
#print axioms eval_sum
#print axioms act_sub
#print axioms act_mul
#print axioms promote
end
end Euler195
