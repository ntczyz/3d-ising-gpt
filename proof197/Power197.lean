import LogKernel197
import Mathlib.Tactic.FieldSimp
namespace Power197
open PowerSeries LogKernel197
noncomputable section

theorem differentiated (z : S) (h : 32*((1-X)*derivative ℝ z)=(1-z)^2)
    (k : ℕ) :
    32*((1-X)*derivative ℝ (z^(k+1))) =
    ((k:S)+1)*(z^k-(z^(k+1)+z^(k+1))+z^(k+2)) := by
  rw [Derivation.leibniz_pow,Nat.add_sub_cancel]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  calc
    _ = ((k:S)+1)*z^k*(32*((1-X)*derivative ℝ z)) := by ring
    _ = _ := by rw [h]; ring

theorem transform (z L : S) (h : (L+32)*z=L) (d : (1-X)*derivative ℝ L=1)
    (zero : constantCoeff ℝ z=0) (n k : ℕ) : coeff ℝ n (z^k)=wt n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [wt]
    | succ k => rw [coeff_zero_eq_constantCoeff_apply,map_pow,zero];simp [wt]
  | succ n ih =>
    cases k with
    | zero => simp [wt]
    | succ k =>
      have p := congrArg (coeff ℝ n) (differentiated z (flow z L h d) k)
      have a : (32:S)=C ℝ 32 := by rw [map_ofNat]
      have b : (k:S)+1=C ℝ ((k:ℝ)+1) := by rw [map_add,map_natCast,map_one]
      rw [a,coeff_C_mul,coefficient,b,coeff_C_mul,map_add,map_sub,map_add,
        ih,ih,ih] at p
      rw [wt,eq_div_iff (by positivity)]
      linarith only [p]

#print axioms differentiated
#print axioms transform
end
end Power197
