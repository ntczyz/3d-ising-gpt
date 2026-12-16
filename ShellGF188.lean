import Shell188
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! The two indices are independent formal variables.
S = ℚ[[y]] for the separation, T = S[[x]] for the radius. -/
namespace ShellGF188
open PowerSeries Shell188 Finset
open scoped BigOperators
noncomputable section
abbrev S := PowerSeries ℚ
abbrev T := PowerSeries S
def ladder (k : ℕ) : S := mk (fun n => heights n k)
def U := ladder 0

theorem base_ladder : (1-X)*U = 1 := by
  rw [sub_mul,one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [map_sub,coeff_zero_eq_constantCoeff_apply (X*U),map_mul,constantCoeff_X,
        zero_mul,sub_zero,U,ladder,coeff_mk,heights,coeff_zero_one]
    simp
  | succ n =>
    rw [map_sub,coeff_succ_X_mul,U,ladder,coeff_mk,coeff_mk,coeff_one]
    simp [heights]

theorem next_ladder (k : ℕ) : (1-X)*ladder (k+1) = ladder k := by
  rw [sub_mul,one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [map_sub,coeff_zero_eq_constantCoeff_apply (X*ladder _),map_mul,constantCoeff_X,
        zero_mul,sub_zero,ladder,ladder,coeff_mk,coeff_mk]
    simp [heights]
  | succ n =>
    rw [map_sub,coeff_succ_X_mul]
    simp only [ladder,coeff_mk,heights]
    rw [show k+1+(n+1) = k+1+n+1 by omega,Nat.choose_succ_succ',
        show k+(n+1)=k+1+n by omega,Nat.cast_add,add_sub_cancel_right]

theorem ladder_pow (k : ℕ) : ladder k = U^(k+1) := by
  induction k with
  | zero => rw [pow_one,U]
  | succ k ih =>
    rw [pow_succ,← ih,← next_ladder k]
    calc
      _ = ladder (k+1)*((1-X)*U) := by rw [base_ladder,mul_one]
      _ = _ := by ring

def P (u : S) : T := mk (fun i => C ℚ (B i)*u^(2*i))
def L (u : S) : T := mk (fun i => u^(2*i))
def G : T := mk (fun i => C ℚ (F i))
def D (u : S) : T := 1-C S (u^2)*X
def root : T := 1-X*G

theorem product (a b : T) (n : ℕ) :
    coeff S n (a*b) = ∑ i ∈ range (n+1), coeff S i a * coeff S (n-i) b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem inverse (u : S) : D u * L u = 1 := by
  rw [D,sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [map_sub,coeff_C_mul,coeff_zero_eq_constantCoeff_apply (X*L _),map_mul,
        constantCoeff_X,zero_mul,mul_zero,sub_zero,L,coeff_mk,coeff_zero_one]
    simp
  | succ n =>
    rw [map_sub,coeff_C_mul,coeff_succ_X_mul,L,coeff_mk,coeff_mk,coeff_one,
        if_neg (by omega),show 2*(n+1)=2+2*n by omega,pow_add,sub_self]

theorem square (u : S) : P u ^ 2 = L (2*u) := by
  rw [pow_two]
  apply PowerSeries.ext
  intro n
  rw [product]
  calc
    _ = C ℚ (Shell188.conv n) * u^(2*n) := by
      unfold Shell188.conv
      rw [map_sum,sum_mul]
      refine sum_congr rfl ?_
      intro i hi
      have h := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [P,coeff_mk,map_mul]
      rw [show 2*n=2*i+2*(n-i) by omega,pow_add]
      ring
    _ = _ := by
      rw [convolution,map_pow,L,coeff_mk,mul_pow,pow_mul (2:S)]
      norm_num

theorem base_root : root = D 2 * P 1 := by
  rw [root,D,sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [map_sub,coeff_C_mul,coeff_zero_eq_constantCoeff_apply,map_mul,
      constantCoeff_X,zero_mul,mul_zero,sub_zero,map_one]
    rw [← coeff_zero_eq_constantCoeff_apply,P,coeff_mk,base,map_one,one_pow,mul_one]
  | succ n =>
    rw [map_sub,coeff_one,if_neg (by omega),coeff_succ_X_mul,map_sub,coeff_C_mul,
        coeff_succ_X_mul,P,G,coeff_mk,coeff_mk,coeff_mk]
    simp only [F,one_pow,mul_one,map_sub,map_mul]
    norm_num

theorem roots : root^2 = D 2 ∧ D (2*U) * P U^2 = 1 := by
  constructor
  · rw [base_root,mul_pow,square,mul_one,pow_two,mul_assoc,inverse,mul_one]
  · rw [square,inverse]

#print axioms ladder_pow
#print axioms product
#print axioms inverse
#print axioms square
#print axioms base_root
#print axioms roots

def layer (r : ℕ) : S := mk (shell r)
def H : T := X*mk layer

theorem two_indices (r n : ℕ) :
    coeff ℚ n (coeff S (r+1) H) = shell r n := by
  rw [H,coeff_succ_X_mul,coeff_mk,layer,coeff_mk]

theorem layer_sum (r : ℕ) :
    layer r =
      4*(∑ i ∈ range (r+1), C ℚ (B i*F (r-i))*
        (ladder (2*(r+1))-ladder (2*i+1))) -
      2*(ladder (2*(r+1))-ladder (2*r+1)) := by
  apply PowerSeries.ext
  intro n
  have e4 : (4:S) = C ℚ 4 := by norm_num
  have e2 : (2:S) = C ℚ 2 := by norm_num
  rw [layer,coeff_mk,shell,map_sub,e4,e2,coeff_C_mul,coeff_C_mul,map_sum]
  simp only [coeff_C_mul,map_sub,ladder,coeff_mk]

theorem low (r : ℕ) :
    (∑ i ∈ range (r+1), C ℚ (B i*F (r-i))*ladder (2*i+1)) =
      U^2*coeff S r (P U*G) := by
  rw [product,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [P,G,coeff_mk,coeff_mk,map_mul,ladder_pow,
      show 2*i+1+1=2+2*i by omega,pow_add]
  ring

theorem high (r : ℕ) :
    (∑ i ∈ range (r+1), C ℚ (B i*F (r-i))*ladder (2*(r+1))) =
      C ℚ (B (r+1))*U^(2*(r+1)+1) := by
  rw [← sum_mul,← map_sum,renew,ladder_pow]

theorem evaluate (r : ℕ) :
    layer r = 4*(U*coeff S (r+1) (P U)-U^2*coeff S r (P U*G)) -
      2*((U-1)*coeff S (r+1) (L U)) := by
  rw [layer_sum]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,high,low,P,coeff_mk,L,coeff_mk,ladder_pow,ladder_pow,
      show 2*r+1+1=2*(r+1) by omega,pow_succ U (2*(r+1))]
  ring

theorem expansion :
    H = C S (4*U)*(P U-1) - C S (4*U^2)*(X*(P U*G)) -
      C S (2*(U-1))*(L U-1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have hX (w : T) : coeff S 0 (X*w)=0 := by
      rw [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul]
    simp only [H,hX,map_sub,coeff_C_mul,coeff_zero_one,P,L,coeff_mk,base,
      map_one,Nat.mul_zero,pow_zero,one_mul,sub_self,mul_zero]
  | succ n =>
    rw [H,coeff_succ_X_mul,coeff_mk,evaluate]
    simp only [map_sub,coeff_C_mul,coeff_one,coeff_succ_X_mul,
        if_neg (Nat.succ_ne_zero n)]
    ring

/-- Closed form in the two distinguished roots and one geometric factor. -/
theorem closed :
    H = 4*C S U*(P U*(1-C S U*(1-root))-1) -
      2*(C S U-1)*(L U-1) := by
  rw [expansion,root]
  simp only [map_mul,map_pow,map_sub,map_one,map_ofNat]
  ring

#print axioms two_indices
#print axioms layer_sum
#print axioms evaluate
#print axioms expansion
#print axioms closed
end
end ShellGF188
