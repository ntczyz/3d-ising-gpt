import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CriticalPower99
open BigOperators

theorem geometric (a : ℕ → ℝ) (r : ℝ) (n : ℕ) (hr : 0≤r) (small : r<1)
    (paired : ∀ i<n, a i≤r^i) :
    ∑ i∈Finset.range n, a i ≤ 1/(1-r) := by
  apply le_trans (Finset.sum_le_sum (fun i hi => paired i (Finset.mem_range.mp hi)))
  apply (le_div_iff (by linarith)).2
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hr n]

theorem ratio (N D z L r : ℝ) (zL : 0≤z*L) (hl : z*L≤N)
    (den : 0<D) (small : r<1) (hu : D≤1/(1-r)) : z*L*(1-r)≤N/D := by
  have h := (le_div_iff (by linarith : 0<1-r)).1 hu
  apply (le_div_iff den).2
  have := mul_le_mul_of_nonneg_left h zL
  nlinarith

-- Positive seventh root without any dependence on the real-power API.
noncomputable def seventh (z : ℝ) := Real.exp (Real.log z/7)

theorem seventh_pow (z : ℝ) (hz : 0<z) : (seventh z)^7=z := by
  unfold seventh
  rw [← Real.exp_nat_mul]
  convert Real.exp_log hz using 2
  norm_num
  ring

theorem explicit_smallness (z e : ℝ) (R0 : ℕ) (hz : 0<z) (he : 0<e)
    (small : z ≤ (min 1 (e/((R0:ℝ)+2)))^7) :
    ((R0:ℝ)+2)*(seventh z)^4 ≤ e := by
  have rp : 0 < (R0:ℝ)+2 := by positivity
  have tpos : 0<seventh z := Real.exp_pos _
  have mpos : 0≤min 1 (e/((R0:ℝ)+2)) := le_min (by norm_num) (by positivity)
  have tmax := le_of_pow_le_pow_left (by decide : 7≠0) mpos
    ((seventh_pow z hz).le.trans small)
  have t1 := tmax.trans (min_le_left _ _)
  have te := tmax.trans (min_le_right _ _)
  have p4 : (seventh z)^4≤seventh z := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_right
      (pow_le_one 3 tpos.le t1) tpos.le
  calc
    _ ≤ ((R0:ℝ)+2)*seventh z := mul_le_mul_of_nonneg_left p4 rp.le
    _ ≤ e := by simpa [mul_comm] using (le_div_iff rp).1 te

-- For t=z^(1/7), R=floor(e/t^4). The hypothesis makes R at least R0.
theorem choose_radius (t e : ℝ) (R0 : ℕ) (ht : 0<t)
    (small : ((R0:ℝ)+2)*t^4≤e) :
    let R := ⌊e/t^4⌋₊
    R0≤R ∧ e/2≤(R:ℝ)*t^4 ∧ (R:ℝ)*t^4≤e := by
  have tp : 0<t^4 := by positivity
  have h := (le_div_iff tp).2 small
  have tlo : 0≤e/t^4 := le_trans (by positivity) h
  have a := Nat.floor_le tlo
  have b := Nat.lt_floor_add_one (e/t^4)
  dsimp
  constructor
  · apply Nat.le_floor
    linarith
  constructor
  · have aux : (e/t^4)/2 ≤ (⌊e/t^4⌋₊:ℝ) := by
      linarith
    have := (div_le_iff tp).1 (show (e/2)/t^4 ≤ (⌊e/t^4⌋₊:ℝ) by
      convert aux using 1
      ring)
    linarith
  · exact (le_div_iff tp).1 a

-- Squared estimates L²≥A²R³ and T²≤B²R⁷ encode the positive half powers.
-- c and e may be any positive constants satisfying the two scale budgets.
theorem balanced (t e A B c R L T C : ℝ) (ht : 0<t) (he : 0≤e)
    (hR : 0≤R) (hL : 0≤L)
    (lo : e/2≤R*t^4) (hi : R*t^4≤e)
    (planarLo : A^2*R^3≤L^2) (planarHi : T^2≤B^2*R^7)
    (strength : 32*c^2≤A^2*e^3) (budget : B^2*e^7≤1/4)
    (bound : t^7*L*(1-(t^7)^2*T)≤C) : c*t≤C := by
  have upper := pow_le_pow_left (by positivity : 0≤R*t^4) hi 7
  have ub₁ := mul_le_mul_of_nonneg_left upper (sq_nonneg B)
  have ub₂ := mul_le_mul_of_nonneg_left planarHi (by positivity : 0≤t^28)
  have crit : (t^7)^2*T≤1/2 := by
    apply le_of_pow_le_pow_left (by decide : 2≠0) (by norm_num)
    calc
      ((t^7)^2*T)^2 = t^28*T^2 := by ring
      _ ≤ t^28*(B^2*R^7) := ub₂
      _ = B^2*(R*t^4)^7 := by ring
      _ ≤ B^2*e^7 := ub₁
      _ ≤ (1/2)^2 := by norm_num at budget ⊢; exact budget
  have lower := pow_le_pow_left (by positivity : 0≤e/2) lo 3
  have lb₁ := mul_le_mul_of_nonneg_left lower (sq_nonneg A)
  have lb₂ := mul_le_mul_of_nonneg_left planarLo (by positivity : 0≤t^12)
  have squared : (2*c)^2≤(t^6*L)^2 := by
    calc
      (2*c)^2 ≤ A^2*(e/2)^3 := by linarith only [strength]
      _ ≤ A^2*(R*t^4)^3 := lb₁
      _ = t^12*(A^2*R^3) := by ring
      _ ≤ t^12*L^2 := lb₂
      _ = (t^6*L)^2 := by ring
  have good : 2*c≤t^6*L := by
    have pos : 0≤t^6*L := by positivity
    exact le_of_pow_le_pow_left (by decide : 2≠0) pos squared
  have b₁ := mul_le_mul_of_nonneg_left good ht.le
  have b₂ := mul_le_mul_of_nonneg_left (show 1/2≤1-(t^7)^2*T by linarith)
    (by positivity : 0≤t^7*L)
  nlinarith only [b₁,b₂,bound]

theorem small_field_lower (z e A B c C : ℝ) (R0 : ℕ) (L T : ℕ → ℝ)
    (hz : 0<z) (he : 0<e) (small : z≤(min 1 (e/((R0:ℝ)+2)))^7)
    (lpos : ∀ R, R0≤R → 0≤L R)
    (planarLo : ∀ R, R0≤R → A^2*(R:ℝ)^3≤(L R)^2)
    (planarHi : ∀ R, R0≤R → (T R)^2≤B^2*(R:ℝ)^7)
    (strength : 32*c^2≤A^2*e^3) (budget : B^2*e^7≤1/4)
    (comparison : ∀ R, R0≤R → z^2*T R≤1/2 →
      z*L R*(1-z^2*T R)≤C) : c*seventh z≤C := by
  let t := seventh z
  let R := ⌊e/t^4⌋₊
  have tp : 0<t := Real.exp_pos _
  have tx : t^7=z := seventh_pow z hz
  obtain ⟨rmin,lo,hi⟩ := choose_radius t e R0 tp (explicit_smallness z e R0 hz he small)
  have Tbound := planarHi R rmin
  have upr := mul_le_mul_of_nonneg_left
    (pow_le_pow_left (by positivity : 0≤(R:ℝ)*t^4) hi 7) (sq_nonneg B)
  have crit : z^2*T R≤1/2 := by
    apply le_of_pow_le_pow_left (by decide : 2≠0) (by norm_num)
    calc
      (z^2*T R)^2 = t^28*(T R)^2 := by rw [←tx]; ring
      _ ≤ t^28*(B^2*(R:ℝ)^7) := mul_le_mul_of_nonneg_left Tbound (by positivity)
      _ = B^2*((R:ℝ)*t^4)^7 := by ring
      _ ≤ B^2*e^7 := upr
      _ ≤ (1/2)^2 := by norm_num at budget ⊢; exact budget
  apply balanced t e A B c R (L R) (T R) C tp he.le (Nat.cast_nonneg _) (lpos R rmin)
    lo hi (planarLo R rmin) Tbound strength budget
  simpa [tx] using comparison R rmin crit

end CriticalPower99
