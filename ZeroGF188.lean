import Zero188
import Resolvent188
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Temperature series of just the outer-shell part of the fourth band.
The full contribution carries an extra factor t^8 and x=t^2.
No assertion about the sum of inner or other-band contributions. -/
namespace ZeroGF188
open Shell188 Cross188 Zero188 PowerSeries Finset
open scoped BigOperators
noncomputable section
abbrev R := PowerSeries ℚ
def L (a : ℚ) : R := Resolvent188.L a
def T : R := mk B
def weighted (a : ℚ) : R := mk (fun i => ((i:ℚ)+1)*a^i)
def cube : R := mk (fun i => (2*(i:ℚ)+1)*B i)
def outer : R := X*mk (fun r => J r 0)

theorem unit (a : ℚ) : (1-C ℚ a*X)*L a = 1 := Resolvent188.simple a

theorem sq : T^2 = L 4 := by
  rw [pow_two]
  apply PowerSeries.ext
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [L,T,Resolvent188.L,coeff_mk]
  exact convolution n

theorem square (a : ℚ) : (L a)^2 = weighted a := by
  rw [pow_two]
  apply PowerSeries.ext
  intro n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [L,Resolvent188.L,weighted,coeff_mk]
  calc
    _ = ∑ _i ∈ range (n+1), a^n := by
      refine sum_congr rfl ?_
      intro i hi
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := by simp

theorem drop : (1-C ℚ 4*X)*cube = T := by
  rw [sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [map_sub,coeff_C_mul,coeff_zero_eq_constantCoeff_apply (X*_),
        map_mul,constantCoeff_X,zero_mul,mul_zero,sub_zero,cube,T,coeff_mk,coeff_mk]
    norm_num
  | succ n =>
    rw [map_sub,coeff_C_mul,coeff_succ_X_mul,cube,T,coeff_mk,coeff_mk,coeff_mk]
    push_cast
    linarith only [central n]

theorem third : T^3 = cube := by
  rw [pow_succ,sq,← drop,← mul_assoc,mul_comm (L 4),unit,one_mul]

theorem root : (1-C ℚ 4*X)*T^2 = 1 := by rw [sq,unit]

theorem closed :
    outer = C ℚ 144*L 4^2 + C ℚ 16*L 4 - C ℚ 96*T^3 - C ℚ 32*T
      - C ℚ 32*L 1^2 + C ℚ 16*L 1 - C ℚ 16 := by
  rw [square,third,square]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [outer, coeff_zero_eq_constantCoeff_apply (X*_),map_mul,constantCoeff_X,zero_mul]
    simp only [map_sub,map_add,coeff_C_mul,coeff_zero_C,L,T,Resolvent188.L,weighted,
       cube,coeff_mk,base]
    norm_num
  | succ n =>
    rw [outer,coeff_succ_X_mul,coeff_mk,at_root]
    simp only [map_sub,map_add,coeff_C_mul,L,T,Resolvent188.L,weighted,cube,
       coeff_mk,coeff_succ_C,one_pow,formula]
    ring

#print axioms unit
#print axioms sq
#print axioms square
#print axioms drop
#print axioms third
#print axioms root
#print axioms closed
end
end ZeroGF188
