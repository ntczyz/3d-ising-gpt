import Cost206
import Mathlib.RingTheory.PowerSeries.Basic

namespace Cubic206
open Finset PowerSeries
open scoped BigOperators
noncomputable section
variable {R : Type} [Field R]

namespace Cost
variable (C : Cost R)

theorem nsmul {j : ℕ} {x : R} (hx : x ∈ C.W j) (a : ℕ) :
    a • x ∈ C.W j := by
  induction a with
  | zero => simpa using C.zero j
  | succ a ih => rw [succ_nsmul]; exact C.add ih hx

theorem sum_mem {j m : ℕ} {u : ℕ → R} (h : ∀ i < m, u i ∈ C.W j) :
    ∑ i ∈ range m, u i ∈ C.W j := by
  induction m with
  | zero => simpa using C.zero j
  | succ m ih =>
    rw [sum_range_succ]
    exact C.add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem pow_coeff {f : PowerSeries R} {n : ℕ}
    (h : ∀ i ≤ n, coeff R i f ∈ C.W i) (a : ℕ) :
    coeff R n (f^a) ∈ C.W n := by
  induction a generalizing n with
  | zero =>
    rw [pow_zero,coeff_one]
    split
    · subst n
      exact C.one
    · exact C.zero n
  | succ a ih =>
    rw [pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff R i (f^a) * coeff R j f)]
    apply C.sum_mem
    intro i hi
    exact C.mono (by omega : i+(n-i) ≤ n)
      (C.mul (ih (fun k hk => h k (by omega))) (h _ (by omega)))

/-- The only appearances of coefficient n in f^a are the a edge terms.
    Everything else is a product of coefficients of strictly lower order. -/
theorem pow_residual {f : PowerSeries R} (hf : constantCoeff R f = 1)
    {n : ℕ} (hn : 0 < n) (h : ∀ i < n, coeff R i f ∈ C.W i) (a : ℕ) :
    coeff R n (f^a) - a • coeff R n f ∈ C.W n := by
  induction a with
  | zero =>
    rw [pow_zero,coeff_one,if_neg (Nat.ne_of_gt hn),zero_smul,sub_zero]
    exact C.zero _
  | succ a ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    let u := fun i => coeff R (i+1) (f^a) * coeff R (m+1-(i+1)) f
    have hu : ∑ i ∈ range m, u i ∈ C.W (m+1) := by
      apply C.sum_mem
      intro i hi
      refine C.mono (by omega : i+1+(m+1-(i+1)) ≤ m+1) (C.mul ?_ ?_)
      · exact C.pow_coeff (fun k hk => h k (by omega)) a
      · exact h _ (by omega)
    have hc : coeff R (m+1) (f^(a+1)) =
        ∑ i ∈ range m, u i + coeff R (m+1) f + coeff R (m+1) (f^a) := by
      rw [pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff R i (f^a) * coeff R j f),sum_range_succ,sum_range_succ']
      simp only [u,Nat.sub_zero,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_pow,
        hf,one_pow,one_mul,mul_one]
    rw [hc,succ_nsmul]
    convert C.add hu ih using 1
    ring

theorem seven_inverse (two : ∀ x : R, x+x=0) {f : PowerSeries R}
    (hf : constantCoeff R f = 1)
    (h : ∀ i, coeff R i (f^7) ∈ C.W i) :
    ∀ i, coeff R i f ∈ C.W i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · subst i
      rw [coeff_zero_eq_constantCoeff_apply,hf]
      exact C.one
    have he : ∀ a : R, (7:ℕ) • a = a := by
      intro a
      have hx : (2:ℕ) • a = 0 := by rw [two_nsmul,two]
      rw [show (7:ℕ) = 3*2+1 by decide,add_smul,mul_smul,hx,smul_zero,one_smul,zero_add]
    have hr := C.pow_residual hf (Nat.pos_of_ne_zero hi) ih 7
    rw [he] at hr
    have hneg (x : R) : -x = x := neg_eq_of_add_eq_zero_left (two x)
    have hh := C.add (h i) hr
    simpa only [sub_eq_add_neg,hneg,←add_assoc,two,zero_add] using hh

#print axioms pow_coeff
#print axioms pow_residual
#print axioms seven_inverse
end Cost
end
end Cubic206
