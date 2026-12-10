import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace TraceThree136

/-- Four determinant-constrained modes at the first nontrivial resonance. -/
theorem trace_factor {F : Type*} [Field F] (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a+b+c+a⁻¹+b⁻¹+c⁻¹+a*b*c+(a*b*c)⁻¹ =
      (1+a*b)*(1+b*c)*(1+c*a)/(a*b*c) := by
  field_simp
  ring

/-- The monomial substitution (a,b,c) ↦ (bc,ca,ab) preserves constant terms. -/
theorem zero_exponents (i j k : ℤ) :
    (j+k=0 ∧ k+i=0 ∧ i+j=0) ↔ i=0 ∧ j=0 ∧ k=0 := by omega

theorem weyl_pair {F : Type*} [Field F] (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (b*c-a*c)*((b*c)⁻¹-(a*c)⁻¹) = (a-b)*(a⁻¹-b⁻¹) := by
  field_simp
  ring

def toeplitz (a b c : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![a,b,c; b,a,b; c,b,a]

def moment (j : ℕ) : ℚ := (toeplitz ((2*j).choose j)
    ((2*j).choose (j+1)) ((2*j).choose (j+2))).det

private theorem two_offsets (j : ℕ) :
    ((2*j).choose (j+1) : ℚ) = (j:ℚ)*j.centralBinom/(j+1) ∧
    ((2*j).choose (j+2) : ℚ) = (j:ℚ)*(j-1)*j.centralBinom/((j+1)*(j+2)) := by
  have h₁ := Nat.choose_succ_right_eq (2*j) j
  rw [show 2*j-j=j by omega] at h₁
  have hb : ((2*j).choose (j+1):ℚ)*((j:ℚ)+1) = (j.centralBinom:ℚ)*j := by
    exact_mod_cast h₁
  have b := (eq_div_iff (show (j:ℚ)+1 ≠ 0 by positivity)).2 (hb.trans (mul_comm _ _))
  refine ⟨b,?_⟩
  cases j with
  | zero => norm_num [Nat.choose, Nat.centralBinom]
  | succ k =>
    have h₂ := Nat.choose_succ_right_eq (2*(k+1)) ((k+1)+1)
    rw [show 2*(k+1)-((k+1)+1)=k by omega] at h₂
    have hc : ((2*(k+1)).choose (k+1+2):ℚ)*((k:ℚ)+1+2) =
        ((2*(k+1)).choose (k+1+1):ℚ)*k := by exact_mod_cast h₂
    rw [b] at hc
    push_cast at hc ⊢
    field_simp at hc ⊢
    linarith only [hc]

private theorem det_form (x a : ℚ) (h1 : x+1 ≠ 0) (h2 : x+2 ≠ 0) :
    (toeplitz a (x*a/(x+1)) (x*(x-1)*a/((x+1)*(x+2)))).det =
      4*(2*x+1)^2*a^3/((x+1)^3*(x+2)^2) := by
  rw [Matrix.det_fin_three]
  simp [toeplitz, Matrix.cons_val_one]
  field_simp
  ring

theorem moment_formula (j : ℕ) :
    moment j = 4*(2*(j:ℚ)+1)^2*(j.centralBinom:ℚ)^3/((j+1)^3*(j+2)^2) := by
  unfold moment
  rw [(two_offsets j).1,(two_offsets j).2]
  exact det_form _ _ (by positivity) (by positivity)

theorem moment_step (j : ℕ) :
    ((j:ℚ)+2)*((j:ℚ)+3)^2*moment (j+1) =
      8*(2*(j:ℚ)+1)*(2*(j:ℚ)+3)^2*moment j := by
  have h : ((j:ℚ)+1)*((j+1).centralBinom:ℚ) = 2*(2*(j:ℚ)+1)*j.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  have next : ((j+1).centralBinom:ℚ) = 2*(2*(j:ℚ)+1)*j.centralBinom/(j+1) :=
    (eq_div_iff (by positivity)).2 ((mul_comm _ _).trans h)
  rw [moment_formula,moment_formula,next]
  push_cast
  field_simp
  ring

theorem moment_zero : moment 0 = 1 := by rw [moment_formula]; norm_num [Nat.centralBinom]

#print axioms trace_factor
#print axioms zero_exponents
#print axioms weyl_pair
#print axioms moment_formula
#print axioms moment_step
#print axioms moment_zero
end TraceThree136
