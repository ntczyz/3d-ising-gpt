import Separation204
import Escape205

namespace Stack205
open Filter Real PowerSeries MovingPole148
open scoped Topology
noncomputable section

def scale (c : ℝ) (n : ℕ) := exp (c*(n:ℝ)^2)
variable {c : ℝ}

theorem gaussianMoment (hc : 0 < c) : Growth148.Moment (scale c) where
  unit := by simp [scale]
  pos := by intro n; exact exp_pos _
  mono := by
    intro x y h
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left (by positivity) (Nat.cast_le.mpr h) 2) hc.le)
  convex := by
    intro i
    simp only [scale,sq,←exp_add,exp_le_exp, Nat.cast_add,Nat.cast_one]
    push_cast
    nlinarith

/-- Unlike the fixed scale in Rim204.gap, the exponent c can be
    arbitrarily small, and we need a limit after division. -/
theorem quadratic_escape (C : ℝ) (hc : 0 < c) (D d : ℕ) :
    Tendsto (fun r : ℕ =>
      C*(2*(r:ℝ))^D*(exp (c*(2*(r:ℝ)-1)^2)*scale c (d+1))/scale c (2*r))
      atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one D
    (exp_pos (-4*c)).le (exp_lt_one_iff.mpr (by linarith))
  have g := h.const_mul (C*2^D*exp c*scale c (d+1))
  rw [mul_zero] at g
  apply g.congr'
  exact eventually_of_forall fun r => by
    dsimp only
    rw [←exp_nat_mul, show scale c (2*r) = exp (c*((2*r:ℕ):ℝ)^2) from rfl,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,
        ←exp_neg,mul_pow]
    have e : exp (c*(2*(r:ℝ)-1)^2) * exp (-(c*(2*(r:ℝ))^2)) =
        exp c * exp ((r:ℝ)*(-4*c)) := by
      rw [←exp_add,←exp_add]
      congr 1
      ring
    calc
      _ = C * 2^D * (r:ℝ)^D * scale c (d+1) * (exp c * exp ((r:ℝ)*(-4*c))) := by ring
      _ = _ := by rw [←e]; ring

def value (F : Type*) [NormedField F] : Temp186.Gauge F where
  w x := ‖x‖
  pos := norm_nonneg
  zero := norm_zero
  one := norm_one
  neg := norm_neg
  mul := norm_mul
  add := norm_add_le

variable {F : Type*} [NormedField F] [CharZero F]

structure Peaks (f : PowerSeries F) (c : ℝ) : Prop where
  positive : 0 < c
  upper : ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧
    ∀ j : ℕ, ‖coeff F j f‖ ≤ C*((j:ℝ)+1)^D*scale c j
  even : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop,
    δ*scale c (2*r) ≤ ‖coeff F (2*r) f‖

def jets (f : PowerSeries F) (n : ℕ) (i : Fin n) : PowerSeries F :=
  PowerSeries.mk fun j => (j:F)^i.val * coeff F j f

lemma controlled_jets {f : PowerSeries F} (g : Peaks f c) (n : ℕ) :
    Temp186.jetBound (value F) (scale c) (jets f n) := by
  obtain ⟨C,D,hC,up⟩ := g.upper
  intro i
  refine ⟨C,D+i.val,hC,fun j => ?_⟩
  change ‖coeff _ _ _‖ ≤ _
  rw [jets,coeff_mk,norm_mul,norm_pow,pow_add]
  have cast (i : ℕ) : ‖(i:F)‖ ≤ (i:ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,Nat.cast_succ]
      exact (norm_add_le _ _).trans (add_le_add ih norm_one.le)
  have u : ‖(j:F)‖ ≤ (j:ℝ)+1 :=
    (cast j).trans (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul (pow_le_pow_left (norm_nonneg _) u i.val) (up j)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms gaussianMoment
#print axioms quadratic_escape
#print axioms controlled_jets
end
end Stack205
