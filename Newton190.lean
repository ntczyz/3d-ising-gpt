import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Newton expansion over the integers. The first term has strictly
smaller 2-adic valuation than every later term. -/
namespace Newton190
open Finset
open scoped BigOperators

def delta (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,m => f m
  | j+1,m => delta f j (m+1)-delta f j m

theorem formula (f : ℕ → ℤ) (n m : ℕ) :
    f (m+n) = ∑ j ∈ range (n+1), (n.choose j:ℤ)*delta f j m := by
  induction n generalizing m with
  | zero => simp [delta]
  | succ n ih =>
    rw [show m+(n+1)=m+1+n by omega,ih]
    calc
      _ = (∑ j ∈ range (n+1), (n.choose j:ℤ)*delta f j m) +
          ∑ j ∈ range (n+1), (n.choose j:ℤ)*delta f (j+1) m := by
        rw [←sum_add_distrib]
        refine sum_congr rfl ?_
        intro j _
        rw [show delta f (j+1) m=delta f j (m+1)-delta f j m by rfl]
        ring
      _ = _ := by
        have a : (∑ j ∈ range (n+1), (n.choose j:ℤ)*delta f j m)=
            ∑ j ∈ range (n+2), (n.choose j:ℤ)*delta f j m := by
          rw [sum_range_succ (fun j => (n.choose j:ℤ)*delta f j m) (n+1)]
          simp
        rw [a, sum_range_succ' _ (n+1),sum_range_succ'
           (fun j => ((n+1).choose j:ℤ)*delta f j m) (n+1)]
        rw [add_right_comm,←sum_add_distrib]
        congr 1
        · refine sum_congr rfl ?_
          intro j _
          rw [Nat.choose_succ_succ,Nat.cast_add]
          ring
        · simp

theorem split (n : ℕ) (h : 0<n) : ∃ k b : ℕ, n=2^k*(2*b+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n%2=0
    · obtain ⟨k,b,hb⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨k+1,b,by rw [pow_succ',mul_assoc,←hb]; omega⟩
    · exact ⟨0,n/2,by rw [pow_zero,one_mul]; omega⟩

theorem power_help {j s k z : ℕ} (hj : 0<j) (small : j<2^s)
    (dv : 2^k ∣ j*z) : 2^(k+1) ∣ 2^s*z := by
  obtain ⟨l,b,u⟩ := split j hj
  have hl : l<s := by
    by_contra h
    have r := Nat.pow_le_pow_right (show 0<2 by omega) (le_of_not_gt h)
    have p : 2^l≤j := by rw [u]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have co : Nat.Coprime (2^k) (2*b+1) :=
    (Nat.coprime_two_left.mpr (show Odd (2*b+1) from ⟨b,rfl⟩)).pow_left k
  rw [u,mul_right_comm] at dv
  have w : 2^k ∣ 2^l*z := co.dvd_of_dvd_mul_right dv
  have inc : 2^(l+1)*z ∣ 2^s*z := Nat.mul_dvd_mul_right (pow_dvd_pow 2 hl) z
  apply dvd_trans _ inc
  rw [pow_succ',pow_succ',mul_assoc]
  exact Nat.mul_dvd_mul_left _ w

theorem choose_factor (m j : ℕ) (hm : 0<m) (hj : 0<j) :
    m ∣ j*m.choose j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [mul_comm,←Nat.succ_mul_choose_eq]
  exact dvd_mul_right _ _

theorem tall (n : ℕ) : n+3<2^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,pow_succ]
    omega

theorem product {m k j s : ℕ} {b : ℤ} (hm : 0<m) (hj : 0<j)
    (small : j<2^s) (d : 2^k∣m) (f : (2:ℤ)^(s+2)∣b) :
    (2:ℤ)^(k+3) ∣ (m.choose j:ℤ)*b := by
  have u := power_help hj small (d.trans (choose_factor m j hm hj))
  have w : (2:ℤ)^(k+1) ∣ (2:ℤ)^s*(m.choose j:ℤ) := by exact_mod_cast u
  obtain ⟨a,ha⟩ := w
  obtain ⟨c,hc⟩ := f
  refine ⟨a*c,?_⟩
  rw [hc,pow_add,show k+3=k+1+2 by omega,pow_add 2 (k+1)]
  linear_combination 4*c*ha

theorem leading {f : ℕ → ℤ} (zero : f 0=0) (one : delta f 1 0=4)
    (two : (2:ℤ)^4 ∣ delta f 2 0)
    (rest : ∀ j, (2:ℤ)^(j+1) ∣ delta f j 0)
    {m k b : ℕ} (eq : m=2^k*(2*b+1)) :
    ∃ t : ℤ, f m=2^(k+2)*(2*t+1) := by
  have hm : 0<m := by rw [eq]; positivity
  have dv : 2^k∣m := ⟨_,eq⟩
  have high (i : ℕ) :
      (2:ℤ)^(k+3)∣(m.choose (i+1+1):ℤ)*delta f (i+1+1) 0 := by
    cases i with
    | zero => exact product (s:=2) hm (by decide) (by decide) dv two
    | succ j => exact product (s:=j+2) hm (by omega) (tall j) dv (rest _)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have s : (2:ℤ)^(k+3)∣∑ i ∈ range r,
          ((r+1).choose (i+1+1):ℤ)*delta f (i+1+1) 0 :=
    Finset.dvd_sum (fun i _ => high i)
  obtain ⟨a,ha⟩ := s
  have h := formula f (r+1) 0
  rw [zero_add,sum_range_succ',sum_range_succ',ha] at h
  simp only [zero_add,Nat.choose_one_right,Nat.choose_zero_right,
             show delta f 0 0=0 from zero,one,mul_zero,add_zero] at h
  refine ⟨a+b,?_⟩
  rw [h,show r+1=2^k*(2*b+1) from eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
  norm_num
  ring

theorem never_zero {f : ℕ → ℤ} (zero : f 0=0) (one : delta f 1 0=4)
    (two : (2:ℤ)^4 ∣ delta f 2 0)
    (rest : ∀ j, (2:ℤ)^(j+1) ∣ delta f j 0) {m : ℕ} (h : 0<m) :
    f m ≠ 0 := by
  obtain ⟨k,b,e⟩ := split m h
  obtain ⟨t,r⟩ := leading zero one two rest e
  rw [r]
  exact mul_ne_zero (by positivity) (by omega)

#print axioms leading
#print axioms never_zero
#print axioms formula
#print axioms split
#print axioms power_help
#print axioms choose_factor
#print axioms tall
#print axioms product
end Newton190
