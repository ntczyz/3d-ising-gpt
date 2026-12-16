import Joint188
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Reorder the two formal variables. Coefficients of the distance
series are now entire temperature series over ℚ. -/
namespace Scale188
open PowerSeries Shell188 ShellGF188 Joint188 Finset
open scoped BigOperators
noncomputable section

def transpose (p : T) : T := mk fun n => mk fun k => coeff ℚ n (coeff S k p)
theorem read (p : T) (n k : ℕ) :
    coeff ℚ k (coeff S n (transpose p)) = coeff ℚ n (coeff S k p) := by
  rw [transpose,coeff_mk,coeff_mk]

theorem productQ (a b : S) (n : ℕ) :
    coeff ℚ n (a*b) = ∑ i ∈ range (n+1), coeff ℚ i a * coeff ℚ (n-i) b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

def swap : T →+* T where
  toFun := transpose
  map_zero' := by
    apply PowerSeries.ext
    intro n
    apply PowerSeries.ext
    intro k
    simp only [read,map_zero]
  map_one' := by
    apply PowerSeries.ext
    intro n
    apply PowerSeries.ext
    intro k
    rw [read,coeff_one,coeff_one]
    by_cases a : n=0 <;> by_cases b : k=0 <;> simp [a,b,coeff_one]
  map_add' := by
    intro a b
    apply PowerSeries.ext
    intro n
    apply PowerSeries.ext
    intro k
    simp only [map_add,read]
  map_mul' := by
    intro a b
    apply PowerSeries.ext
    intro n
    apply PowerSeries.ext
    intro k
    rw [read,ShellGF188.product,ShellGF188.product]
    simp only [map_sum,productQ,read]
    rw [Finset.sum_comm]

theorem coeff_swap (p : T) (n k : ℕ) :
    coeff ℚ k (coeff S n (swap p)) = coeff ℚ n (coeff S k p) := read p n k

theorem invol (p : T) : swap (swap p) = p := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro k
  rw [coeff_swap,coeff_swap]

theorem X_swap : swap X = Y := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro k
  rw [coeff_swap,Y,coeff_C,coeff_X]
  by_cases a : n=0 <;> by_cases b : k=1 <;> simp [a,b,coeff_one,coeff_X]

theorem Y_swap : swap Y = X := by rw [← X_swap,invol]

def b : S := mk B
theorem P0 : swap (P 1) = C S b := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro k
  rw [coeff_swap,P,coeff_mk,one_pow,mul_one,coeff_C,coeff_C]
  by_cases e : n=0 <;> simp [e,b]

def a : S := (1-4*X)*b
theorem root_swap : swap root = C S a := by
  rw [base_root,D,map_mul,map_sub,map_one,map_mul,X_swap,P0,a,Y]
  norm_num

def spin : T := C S U * P U
def geom : T := L U - 1
def tails : T := C S U * geom
def spinD : T := swap spin
def geomD : T := swap geom
def tailsD : T := swap tails
def shellD : T := swap H

theorem U_inv : (1-Y)*C S U = 1 := by
  rw [Y,← map_one (C S),← map_sub,← map_mul,base_ladder]

theorem spin_eq : ((1-Y)^2 - 4*X)*spin^2=1 := by
  have d : ((1-Y)^2-4*X)*(C S U)^2 = D (2*U) := by
    rw [sub_mul,← mul_pow,U_inv,one_pow,D,map_pow,map_mul,map_ofNat]
    ring
  rw [spin,mul_pow,← mul_assoc,d,roots.2]

theorem geom_eq : ((1-Y)^2-X)*geom=X := by
  have h := ShellGF188.inverse U
  have d : ((1-Y)^2-X) = (1-Y)^2 * D U := by
    rw [D,map_pow,mul_sub,mul_one,← mul_assoc,← mul_pow,U_inv,one_pow,one_mul]
  have p : ((1-Y)^2-X)*L U=(1-Y)^2 := by
    rw [d,mul_assoc,h,mul_one]
  rw [geom,mul_sub,p,mul_one]
  ring

theorem shell_helper (y u p l r : T) (h : (1-y)*u = 1) :
    (1-y)*(4*u*(p*(1-u*(1-r))-1) - 2*(u-1)*(l-1)) =
      4*((r-y)*(u*p)-1) - 2*y*(l-1) := by
  linear_combination (4*p*(u*(r-1))-4-2*(l-1))*h

theorem shell_eq : (1-Y)*H = 4*((root-Y)*spin-1)-2*Y*geom := by
  rw [ShellGF188.closed,spin,geom]
  exact shell_helper _ _ _ _ _ U_inv


/-- Three exact equations in the *distance* power series variable. -/
theorem spinD_eq : ((1-X)^2 - 4*Y)*spinD^2 = 1 := by
  have h := congrArg swap spin_eq
  simp only [map_mul,map_pow,map_sub,map_one,Y_swap,X_swap,map_ofNat] at h
  exact h

theorem geomD_eq : ((1-X)^2-Y)*geomD=Y := by
  have h := congrArg swap geom_eq
  simp only [map_mul,map_pow,map_sub,map_one,Y_swap,X_swap] at h
  exact h

theorem shellD_eq : (1-X)*shellD = 4*((C S a-X)*spinD-1)-2*X*geomD := by
  have h := congrArg swap shell_eq
  simp only [map_mul,map_sub,map_one,Y_swap,root_swap,map_ofNat] at h
  exact h

theorem tailD_eq : (1-X)*tailsD=geomD := by
  have t : (1-Y)*tails=geom := by
    rw [tails,← mul_assoc,U_inv,one_mul]
  have h := congrArg swap t
  simp only [map_mul,map_sub,map_one,Y_swap] at h
  exact h

theorem spin0 : coeff S 0 spinD = b := by
  apply PowerSeries.ext
  intro k
  rw [spinD,coeff_swap,spin,coeff_C_mul,P,coeff_mk,coeff_zero_eq_constantCoeff_apply,
    map_mul,map_mul,map_pow,constantCoeff_C]
  have u : constantCoeff ℚ U=1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,U,ladder,coeff_mk]
    simp [heights]
  rw [u,b,coeff_mk,one_pow,mul_one,one_mul]

theorem base_sq : (1-4*X)*b^2 = 1 := by
  have h := congrArg (constantCoeff S) spinD_eq
  simp only [Y,map_mul,map_sub,map_pow,map_one,map_ofNat,constantCoeff_C,constantCoeff_X,
    ← coeff_zero_eq_constantCoeff_apply spinD,spin0,sub_zero,one_pow] at h
  exact h

theorem base_root : a^2=1-4*X ∧ a*b=1 := by
  rw [a,mul_pow,pow_two (1-4*X:S),mul_assoc,base_sq,mul_one,mul_assoc,← pow_two,base_sq]
  exact ⟨rfl,rfl⟩

#print axioms coeff_swap
#print axioms invol
#print axioms spinD_eq
#print axioms geomD_eq
#print axioms shellD_eq
#print axioms tailD_eq
#print axioms spin0
#print axioms base_root

end
end Scale188
