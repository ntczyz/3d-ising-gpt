import Shell186Indicial

namespace Temp186
open Real PowerSeries MovingPole148
noncomputable section
variable {I R : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [Fintype I] [DecidableEq I]

/-- Pole orders of inverse moments. Only the single tree in round 148 is
    needed. No identification of the precise coefficient with the pressure. -/
structure OrderData (D : ℕ → ℕ) : Prop where
  unit : D 0 = 0
  mono : Monotone D
  convex : ∀ n, D (n+1) + D (n+1) ≤ D n + D (n+2)
  tree : ∀ m : ℕ, 3 ≤ m → 4*(m:ℝ)*(m-1)*(m-2) - 12*m ≤ 3*(D (2*m):ℝ)

variable {D : ℕ → ℕ}
def weight (D : ℕ → ℕ) (i : ℕ) := exp (D i)

theorem toMoment (h : OrderData D) : Growth148.Moment (weight D) := by
  refine ⟨by simp [weight,h.unit],fun _ => exp_pos _,?_,?_⟩
  · intro i j hij
    exact exp_le_exp.mpr (Nat.cast_le.mpr (h.mono hij))
  · intro i
    rw [weight,weight,weight,sq,← exp_add,← exp_add,exp_le_exp]
    exact_mod_cast h.convex i

theorem tree_growth (h : OrderData D) (m : ℕ) (hm : 8 ≤ m) :
    (1:ℝ)/2 * (m:ℝ)^3 ≤ log (weight D (2*m)) := by
  rw [weight,log_exp]
  have a : 8 ≤ (m:ℝ) := by exact_mod_cast hm
  have b := mul_nonneg (show 0 ≤ (m:ℝ) - 8 by linarith) (sq_nonneg (m:ℝ))
  have c := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) m)
  linarith only [a,b,c,h.tree m (by omega)]

theorem diverges (h : OrderData D) : ∀ L, ∃ N, ∀ n ≥ N, L ≤ D n := by
  intro L
  let m := L+8
  refine ⟨2*m,?_⟩
  intro n hn
  apply le_trans _ (h.mono hn)
  have b := tree_growth h m (by omega)
  rw [weight,log_exp] at b
  have a : 8 ≤ (m:ℝ) := by exact_mod_cast (show 8 ≤ m by omega)
  have c : (m:ℝ) ≤ (D (2*m):ℝ) := by
    have d := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) m)
    have e := mul_le_mul_of_nonneg_right a (sq_nonneg (m:ℝ))
    linarith only [a,b,d,e]
  exact le_trans (show L ≤ m by omega) (Nat.cast_le.mp c)

theorem temperature_exclusion {v : Gauge R} (w : Readout v)
    (h : OrderData D) {r : I → ℕ} (dist : Function.Injective r)
    (f : I → PowerSeries R)
    (cap : ∀ i n, v.w (coeff R n (f i)) ≤ weight D n)
    (lead : ∀ n, ∃ t : ℝ, t ≠ 0 ∧ ∀ i, w.read (weight D n) (coeff R n (f i)) =
      (-(D n:ℝ))^(r i)*t)
    (p : Relation R I) (hb : bounded v p)
    (witness : ∃ u, ev u p ≠ 0) : ev f p ≠ 0 :=
  free_temperature w dist (toMoment h) (diverges h) (by norm_num : (0:ℝ)<1/2)
    8 (tree_growth h) f cap lead p hb witness

#print axioms toMoment
#print axioms tree_growth
#print axioms diverges
#print axioms temperature_exclusion
end
end Temp186
