import ShellGF188
import Sum189

/-! Coefficient extraction for every radius of the reduced sum. -/
namespace PlaneGF189
open Shell188 ShellGF188 PowerSeries Finset
open scoped BigOperators
noncomputable section

def H : S := mk B

theorem sq (n : ℕ) : coeff ℚ n (H^2) = 4^n := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [H,coeff_mk]
  exact convolution n

theorem stretch : (1-C ℚ 4*X)*H^2=1 := by
  rw [sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [map_sub,coeff_C_mul,coeff_zero_eq_constantCoeff_apply (X*_),
        map_mul,constantCoeff_X,zero_mul,mul_zero,sub_zero,sq,coeff_zero_one,pow_zero]
  | succ n =>
    rw [map_sub,coeff_C_mul,coeff_succ_X_mul,sq,sq,coeff_one,if_neg (by omega)]
    ring

theorem cube (n : ℕ) : coeff ℚ n (H^3) = (2*n+1:ℚ)*B n := by
  have eq : H^3-C ℚ 4*(X*H^3) = H := by
    calc
      _ = ((1-C ℚ 4*X)*H^2)*H := by ring
      _ = _ := by rw [stretch,one_mul]
  induction n with
  | zero =>
    have z := congrArg (coeff ℚ 0) eq
    rw [map_sub,coeff_C_mul,coeff_zero_eq_constantCoeff_apply (X*_),
       map_mul,constantCoeff_X,zero_mul,mul_zero,sub_zero] at z
    rw [z,H,coeff_mk]
    norm_num
  | succ n ih =>
    have z := congrArg (coeff ℚ (n+1)) eq
    rw [map_sub,coeff_C_mul,coeff_succ_X_mul,ih] at z
    conv_rhs at z => rw [H,coeff_mk]
    rw [Nat.cast_succ]
    linarith only [z,central n]

theorem fourth (n : ℕ) : coeff ℚ n (H^4) = (n+1:ℚ)*4^n := by
  rw [show H^4=H^2*H^2 by ring,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ _i ∈ range (n+1), (4:ℚ)^n := by
      refine sum_congr rfl ?_
      intro i hi
      have t := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [sq,sq,← pow_add,Nat.add_sub_of_le t]
    _ = _ := by simp

theorem counts (n : ℕ) :
    coeff ℚ n U = 1 ∧ coeff ℚ n (U^2) = (n:ℚ)+1 ∧
    coeff ℚ n (U^3) = ((n:ℚ)+1)*(n+2)/2 ∧
    coeff ℚ n (U^4) = ((n:ℚ)+1)*(n+2)*(n+3)/6 := by
  have t (k : ℕ) : coeff ℚ n (U^(k+1)) = heights n k := by
    rw [← ladder_pow,ladder,coeff_mk]
  have succ (k : ℕ) :
      ((k:ℚ)+1)*heights n (k+1) = ((k:ℚ)+n+1)*heights n k := by
    unfold heights
    have i := Nat.succ_mul_choose_eq (k+n) k
    rw [show k+1+n=k+n+1 by omega]
    rw [mul_comm ((k:ℚ)+1)]
    exact_mod_cast i.symm
  have h1 : heights n 1 = (n:ℚ)+1 := by
    have h0 : heights n 0 = 1 := by simp [heights]
    have h := succ 0
    rw [h0] at h
    simpa using h
  have h2 := succ 1
  have h3 := succ 2
  norm_num at h2 h3
  rw [show coeff ℚ n (U^2) = _ from t 1,show coeff ℚ n (U^3) = _ from t 2,
      show coeff ℚ n (U^4) = _ from t 3,h1]
  refine ⟨by simp [U,ladder,heights], rfl, ?_, ?_⟩
  · rw [h1] at h2
    linarith
  · have a : heights n 2 = ((n:ℚ)+1)*(n+2)/2 := by rw [h1] at h2; linarith
    rw [a] at h3
    linarith

def expanded : S :=
  X*(X*(C ℚ 8*H^4-C ℚ 4*H^3-C ℚ 4*H-C ℚ 4*U+C ℚ 2*U^2+
        C ℚ 4*U^3-C ℚ 16*U^4)) + X*(C ℚ 16*H-C ℚ 10)+C ℚ 3*(1-H)

def closed (r : ℕ) : ℚ :=
  4*(8*r*4^(r-1)-8*r*B (r-1)+16*B r-3*B (r+1)-
      (8*(r:ℚ)^3+18*(r:ℚ)^2+4*r+12)/3)

theorem extract (n : ℕ) :
    4*coeff ℚ (n+2) expanded = closed (n+1) := by
  obtain ⟨a,b,c,d⟩ := counts n
  simp only [expanded,map_add,map_sub,coeff_succ_X_mul,coeff_C_mul,
        fourth,cube,a,b,c,d,coeff_succ_C,coeff_one,if_neg (by omega : n+2 ≠ 0)]
  simp only [H,coeff_mk,closed,Nat.add_sub_cancel,Nat.cast_succ]
  ring

#print axioms stretch
#print axioms cube
#print axioms fourth
#print axioms counts
#print axioms extract
end
end PlaneGF189
