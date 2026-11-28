import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace TiltedSeamRate
open Filter
open scoped Topology

-- For two couplings interpolated from the same cut graph, bound a completed
-- surgery by integrating the difference of the two normalized seam energies.
theorem integrate_surgery (f g : ℝ → ℝ) (K rate : ℝ) (hK : 0 ≤ K)
    (sameCut : f 0 = g 0) (df dg : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc 0 K, HasDerivWithinAt f (df t) (Set.Icc 0 K) t)
    (hg : ∀ t ∈ Set.Icc 0 K, HasDerivWithinAt g (dg t) (Set.Icc 0 K) t)
    (hd : ∀ t ∈ Set.Ico 0 K, |df t - dg t| ≤ rate) :
    |f K - g K| ≤ rate*K := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hf t ht).sub (hg t ht))
    (fun t ht => show ‖df t - dg t‖ ≤ rate by simpa [Real.norm_eq_abs] using hd t ht)
    K (Set.right_mem_Icc.mpr hK)
  simpa [sameCut, Real.norm_eq_abs] using h

-- No ordering of the strip pressures and no positivity of the spectrum.
theorem dyadic_tail (p : ℕ → ℝ) (bulk B : ℝ)
    (limit : Tendsto p atTop (𝓝 bulk))
    (step : ∀ j : ℕ, |p j - p (j+1)| ≤ B/(2:ℝ)^j) :
    |p 0 - bulk| ≤ 2*B := by
  have nonneg : 0 ≤ B := le_trans (abs_nonneg _) (by simpa using step 0)
  have partialBound (j : ℕ) :
      |p 0 - p j| ≤ 2*B - 2*B/(2:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc |p 0 - p (j+1)| ≤ |p 0-p j| + |p j-p (j+1)| := abs_sub_le _ _ _
           _ ≤ (2*B - 2*B/(2:ℝ)^j) + B/(2:ℝ)^j := add_le_add ih (step j)
           _ = 2*B - 2*B/(2:ℝ)^(j+1) := by rw [pow_succ]; ring
  apply le_of_tendsto ((tendsto_const_nhds.sub limit).abs)
  exact Filter.eventually_of_forall (fun j => (partialBound j).trans
    (sub_le_self _ (div_nonneg (by linarith) (by positivity))))

-- Width L and temperature K can follow arbitrary sequences. L*p_j denotes
-- only scaling of the error, not an extra spatial direction. esc n R is
-- the combined local seam-energy discrepancy of both transverse surgeries.
theorem fixed_radius_rate (width : ℕ → ℝ) (strips : ℕ → ℕ → ℝ)
    (bulk : ℕ → ℝ) (esc : ℕ → ℕ → ℝ) (atCritical : ℕ → ℝ)
    (hp : ∀ n, 0 < width n)
    (thermo : ∀ n, Tendsto (strips n) atTop (𝓝 (bulk n)))
    (seams : ∀ R, ∀ᶠ n in atTop, ∀ j : ℕ,
      |strips n j - strips n (j+1)| ≤ (esc n R / width n)/(2:ℝ)^j)
    (localLimit : ∀ R, Tendsto (fun n => esc n R) atTop (𝓝 (atCritical R)))
    (vanishes : Tendsto atCritical atTop (𝓝 0)) :
    Tendsto (fun n => width n * |strips n 0 - bulk n|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR⟩ := ((tendsto_order.mp vanishes).2 (ε/4) (by linarith)).exists
  filter_upwards [seams R, (tendsto_order.mp (localLimit R)).2 (ε/2) (by linarith)] with n hn hεn
  have b := dyadic_tail (strips n) (bulk n) (esc n R / width n) (thermo n) hn
  have w := mul_le_mul_of_nonneg_left b (hp n).le
  have id : width n * (2*(esc n R/width n)) = 2*esc n R := by
    field_simp [(hp n).ne']
  rw [id] at w
  simpa [Real.dist_eq, abs_of_pos (hp n), abs_of_nonneg (mul_nonneg (hp n).le (abs_nonneg _))] using
    (show width n * |strips n 0 - bulk n| < ε by linarith)

-- Matching arbitrarily prescribed finitely many powers at t=0 alone
-- does not make a surface correction small at t=1.
theorem finite_order_surface (r : ℕ) (L : ℝ) (hL : L ≠ 0) :
    L * ((1:ℝ)^(r+1) / L) = 1 := by simp [hL]

-- Define a positive real power for L>0 with the exp/log convention;
-- this uses only the log/exp mathlib dependency already in this project.
noncomputable def scale (L exponent : ℝ) : ℝ :=
  Real.exp (exponent * Real.log L)

theorem scale_add_one {L : ℝ} (hL : 0<L) (a : ℝ) :
    scale L (1+a) = L*scale L a := by
  simp only [scale, add_mul, one_mul, Real.exp_add, Real.exp_log hL]

-- Use a single local box of radius comparable to L on *all* larger
-- dyadic widths. Constants converting physical box radius to L can
-- be absorbed into C. This does not assume a power law in temperature.
theorem critical_power (p : ℕ → ℝ) (bulk L K C a mag : ℝ)
    (hL : 0<L) (hK : 0≤K)
    (limit : Tendsto p atTop (𝓝 bulk))
    (step : ∀ j : ℕ, |p j-p (j+1)| ≤ (8*K*mag/L)/(2:ℝ)^j)
    (arm : mag ≤ C/scale L a) :
    |p 0-bulk| ≤ 16*K*C/scale L (1+a) := by
  have tail := dyadic_tail p bulk _ limit step
  have hs : 0 < scale L a := Real.exp_pos _
  rw [scale_add_one hL]
  calc |p 0-bulk| ≤ 2*(8*K*mag/L) := tail
       _ ≤ 2*(8*K*(C/scale L a)/L) := by
         apply mul_le_mul_of_nonneg_left _ (by norm_num)
         exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left arm (by linarith)) hL.le
       _ = _ := by field_simp [hL.ne', hs.ne']; ring

theorem explicit_exponent : (0:ℝ) < 1/100000 ∧ (1:ℝ)/100000 < 1/88128 := by norm_num

-- A plus-box magnetization has slope at most the number of incident
-- bonds: differentiate to a covariance and sum. The next theorem
-- propagates *that input* through a critical window. Here delta is
-- |K-Kc|, and D*L^3 bounds the number of bonds.
theorem critical_window (L a C D delta m mc : ℝ) (hL : 0<L)
    (hD : 0≤D) (critical : mc ≤ C/scale L a)
    (slope : m ≤ mc + (D*L^3)*delta)
    (window : delta ≤ 1/(L^3*scale L a)) :
    m ≤ (C+D)/scale L a := by
  have hs : 0 < scale L a := Real.exp_pos _
  have h := mul_le_mul_of_nonneg_left window (mul_nonneg hD (pow_nonneg hL.le 3))
  have id : D*L^3*(1/(L^3*scale L a)) = D/scale L a := by
    field_simp [hL.ne',hs.ne']; ring
  rw [id] at h
  rw [add_div]
  linarith

-- The covariance of a spin with one bond bounds each term in the
-- finite-box temperature derivative. A direct proof for any finite
-- probability law avoids assumptions on independence.
theorem spin_covariance {S : Type*} [Fintype S] (p X Y : S → ℝ)
    (prob : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1)
    (spin : ∀ i, X i = 1 ∨ X i = -1) (bond : ∀ i, |Y i| ≤ 1) :
    |(∑ i, p i * (X i * Y i)) -
      (∑ i, p i * X i) * (∑ i, p i * Y i)| ≤ 1 := by
  let m := ∑ i, p i * X i
  have signAbs (i : S) : |X i| = 1 := by rcases spin i with h|h <;> simp [h]
  have hm : |m| ≤ 1 := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simp [abs_mul, abs_of_nonneg (prob _), signAbs, unit]
  have term (i : S) : |X i - m| = 1 - X i * m := by
    obtain ⟨lo,hi⟩ := abs_le.mp hm
    rcases spin i with h|h
    · simp [h, abs_of_nonneg (sub_nonneg.mpr hi)]
    · simp [h, abs_of_nonpos (show -1-m ≤ 0 by linarith), add_comm]
  have eq : (∑ i, p i * (X i * Y i)) - m * (∑ i, p i * Y i) =
      ∑ i, p i * (X i - m) * Y i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  change |(∑ i, p i * (X i * Y i)) - m * (∑ i, p i * Y i)| ≤ 1
  rw [eq]
  calc _ ≤ ∑ i, |p i * (X i - m) * Y i| := Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ i, p i * (1 - X i * m) := by
         apply Finset.sum_le_sum
         intro i _
         simp only [abs_mul, abs_of_nonneg (prob i)]
         have h := mul_le_mul_of_nonneg_left (bond i) (mul_nonneg (prob i) (abs_nonneg (X i-m)))
         simpa [term] using h
       _ = 1-m*m := by
         simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, unit, m]
       _ ≤ 1 := by nlinarith [sq_nonneg m]

#print axioms spin_covariance
#print axioms critical_power
#print axioms critical_window
#print axioms integrate_surgery
#print axioms dyadic_tail
#print axioms fixed_radius_rate

-- Connect a finite-section positive-vector interval to the bulk error.
-- The input B can be the dyadic tail 16 K m_R^+(K) / L.
theorem midpoint_bulk (a b strip bulk B : ℝ) (lo : a ≤ strip) (hi : strip ≤ b)
    (tail : |strip-bulk| ≤ B) : |(a+b)/2-bulk| ≤ (b-a)/2 + B := by
  have mid : |(a+b)/2-strip| ≤ (b-a)/2 := by
    apply abs_le.mpr; constructor <;> linarith
  exact (abs_sub_le _ strip _).trans (add_le_add mid tail)
#print axioms midpoint_bulk

-- Each pressure is 3-Lipschitz in K (three bonds per site). Transport
-- the already obtained critical pressure bound to nearby temperatures.
theorem pressure_window (p b pc bc eps d : ℝ)
    (local_move : |p-pc| ≤ 3*d) (bulk_move : |b-bc| ≤ 3*d)
    (critical : |pc-bc| ≤ eps) : |p-b| ≤ eps+6*d := by
  have h := abs_sub_le p pc b
  have g := abs_sub_le pc bc b
  rw [abs_sub_comm bc b] at g
  linarith
#print axioms pressure_window
end TiltedSeamRate







