import Shell186Minimal
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/- Q is the longitudinal weight. The coefficient of V^n is a polynomial
   of degree at most n^2/4 in Q. We measure degree, not coefficient size. -/
namespace Rim204
open Real Filter
open scoped Classical
noncomputable section
variable {F : Type*} [Field F]

def mass (p : Polynomial F) : ℝ :=
  if p = 0 then 0 else exp (4 * p.natDegree)

lemma mass_nonneg (p : Polynomial F) : 0 ≤ mass p := by
  unfold mass
  split
  · exact le_rfl
  · exact (exp_pos _).le

lemma mass_mono {p q : Polynomial F} (hq : q ≠ 0)
    (h : p.natDegree ≤ q.natDegree) : mass p ≤ mass q := by
  unfold mass
  rw [if_neg hq]
  split
  · exact (exp_pos _).le
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))

def gauge (F : Type*) [Field F] : Temp186.Gauge (Polynomial F) where
  w := mass
  pos := mass_nonneg
  zero := by simp [mass]
  one := by simp [mass]
  neg := by intro p; simp [mass]
  mul := by
    intro p q
    by_cases hp : p = 0
    · simp [hp,mass]
    by_cases hq : q = 0
    · simp [hq,mass]
    simp only [mass,if_neg hp,if_neg hq,if_neg (mul_ne_zero hp hq),
      Polynomial.natDegree_mul hp hq, Nat.cast_add, mul_add, exp_add]
  add := by
    intro p q
    by_cases hp : p = 0
    · simp [hp,mass]
    by_cases hq : q = 0
    · simp [hq,mass]
    rcases le_total p.natDegree q.natDegree with h|h
    · exact (mass_mono hq ((Polynomial.natDegree_add_le _ _).trans
        (max_le h le_rfl))).trans (le_add_of_nonneg_left (mass_nonneg p))
    · exact (mass_mono hp ((Polynomial.natDegree_add_le _ _).trans
        (max_le le_rfl h))).trans (le_add_of_nonneg_right (mass_nonneg q))

def weight (n : ℕ) : ℝ := exp ((n:ℝ)^2)

theorem degree_gauge (p : Polynomial F) {n : ℕ} (h : 4*p.natDegree ≤ n^2) :
    (gauge F).w p ≤ weight n := by
  change mass p ≤ exp _
  unfold mass
  split
  · exact (exp_pos _).le
  · apply exp_le_exp.mpr
    exact_mod_cast h

theorem squareMoment : Growth148.Moment weight where
  unit := by simp [weight]
  pos := by intro n; exact exp_pos _
  mono := by
    intro x y h
    exact exp_le_exp.mpr (pow_le_pow_left (by positivity) (Nat.cast_le.mpr h) 2)
  convex := by
    intro i
    simp only [weight,sq,←exp_add, exp_le_exp,Nat.cast_add,Nat.cast_one]
    push_cast
    nlinarith

/-- The gap below the new rim is linear in r. Any fixed deficit survives
    the polynomial factor in the old convolution estimate. -/
theorem gap (C : ℝ) (hC : 0 < C) (D d k : ℕ) :
    ∃ N : ℕ, ∀ r ≥ N,
      C*(2*(r:ℝ))^D*exp ((2*(r:ℝ)-1)^2)*exp (((d:ℝ)+1)^2) <
      exp (4*((r:ℝ)^2-k)) := by
  let A := C*2^D*exp (1+((d:ℝ)+1)^2+4*k)
  have ha : 0 < A := by dsimp only [A]; positivity
  have h := tendsto_pow_const_div_const_pow_of_one_lt D
    (Real.one_lt_exp_iff.mpr (show (0:ℝ)<4 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually
    (gt_mem_nhds (show 0 < 1/A from one_div_pos.mpr ha)))
  refine ⟨N,fun r hr => ?_⟩
  have g : (r:ℝ)^D / exp 4 ^ r < 1/A := hN r hr
  rw [div_lt_div_iff (by positivity) ha,one_mul,←exp_nat_mul] at g
  have L := mul_lt_mul_of_pos_right g
    (exp_pos (4*((r:ℝ)^2-k)-(r:ℝ)*4))
  dsimp only [A] at L
  rw [← exp_add] at L
  calc
    _ = (r:ℝ)^D * (C*2^D*exp (1+((d:ℝ)+1)^2+4*k)) *
          exp (4*((r:ℝ)^2-k)-(r:ℝ)*4) := by
            rw [mul_pow,mul_assoc ((r:ℝ)^D),mul_assoc (C*2^D),← exp_add]
            rw [mul_assoc (C * (2^D * (r:ℝ)^D)),←exp_add]
            rw [show 1+((d:ℝ)+1)^2+4*(k:ℝ) + (4*((r:ℝ)^2-k)-(r:ℝ)*4)
                = (2*(r:ℝ)-1)^2 + ((d:ℝ)+1)^2 by ring]
            ring
    _ < _ := by convert L using 1; ring_nf

#print axioms gauge
#print axioms degree_gauge
#print axioms squareMoment
#print axioms gap
end
end Rim204
