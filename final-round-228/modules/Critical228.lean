import MagFloor228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

/-- The quantitative sharpness bound is an input, not asserted as a new axiom. -/
def sharp (Kc:ℝ) : Prop := ∀K:ℝ,Kc<K → 1-(Kc/K)^2≤zeroFieldRight K^2

def isThreshold (N:ℕ) (K:ℝ) : Prop := 0≤K ∧ window K N^4=(N:ℝ)+1

def thresholdFactor (N:ℕ) := √(1-1/√((N:ℝ)+1))

theorem factorPos (N:ℕ) (hn:0<N) : 0<thresholdFactor N :=
  sqrt_pos.mpr (sub_pos.mpr (tune _ hn).2.1)

theorem tunedMag (K:ℝ) (N:ℕ) (hk:0≤K) (hn:0<N) (e:window K N^4≤(N:ℝ)+1) :
    zeroFieldRight K^2≤1/√((N:ℝ)+1) := by
  have a := sqrt_le_sqrt e
  rw [show window K N^4=(window K N^2)^2 by ring,sqrt_sq (sq_nonneg _)] at a
  have t := pow_le_pow_left (zeroFieldBounds K hk).1 (magnetBound K N hk hn) 2
  rw [mul_pow] at t
  refine t.trans ((mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans_eq ?_)
  field_simp

/-- Equation (8.5), valid up to and including the threshold. -/
theorem criticalBound (K Kc:ℝ) (N:ℕ) (hk:0≤K) (hc:0<Kc) (hn:0<N)
    (sh:sharp Kc) (e:window K N^4≤(N:ℝ)+1) : K*thresholdFactor N≤Kc := by
  rcases le_or_lt K Kc with h|h
  · exact (mul_le_of_le_one_right hk (sqrt_le_one.mpr (sub_le_self _ (tune _ hn).1.le))).trans h
  have kp := hc.trans h
  have a := (sh K h).trans (tunedMag K N hk hn e)
  have t : thresholdFactor N≤Kc/K := by
    have b := sqrt_le_sqrt (show 1-1/√((N:ℝ)+1)≤(Kc/K)^2 by linarith only [a])
    rwa [sqrt_sq (div_nonneg hc.le kp.le)] at b
  rw [mul_comm]
  exact (le_div_iff kp).mp t

theorem fieldFloor (K Kc:ℝ) (r:ℕ) (hc:0<Kc) (h:Kc<K) (hr:0<r) (sh:sharp Kc) :
    exp (-4*Kc)-exp (-4*K)≤4*r*physicalMom K r := by
  have kp := hc.trans h
  have a : 0≤Kc/K := div_nonneg hc.le kp.le
  have b : Kc/K<1 := (div_lt_one kp).mpr h
  have t := convexOn_exp.2 (Set.mem_univ (-4*K)) (Set.mem_univ 0) a
    (sub_nonneg.mpr b.le) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at t
  rw [show Kc/K*(-4*K)= -4*Kc by field_simp;ring] at t
  apply le_trans _ ((sh K h).trans (magneticSquare K r kp.le hr))
  have f := mul_le_of_le_one_left (exp_pos (-4*K)).le b.le
  nlinarith only [t,f,a,b]

#print axioms factorPos
#print axioms tunedMag
#print axioms criticalBound
#print axioms fieldFloor

end Audit228
end
