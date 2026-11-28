import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SizeFlow
open scoped BigOperators
open Finset

-- Spectral moments, including possible zero eigenvalues at K=0.
def moment {d : ℕ} (w : Fin d → ℝ) (k : ℕ) := ∑ i, w i ^ k

theorem trace_floor {d : ℕ} (w : Fin d → ℝ) (j : Fin d)
    (hw : ∀ i, 0 ≤ w i) (hj : 0 < w j) (k : ℕ) :
    (k : ℝ)*Real.log (w j) ≤ Real.log (moment w k) := by
  have h : w j ^ k ≤ moment w k :=
    Finset.single_le_sum (fun i _ => pow_nonneg (hw i) k) (Finset.mem_univ j)
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos hj k) h

-- At height H, trace T^H <= dim(T)*rho^H. For dim=2^(a*b) this
-- bounds the finite-height pressure error by log 2 / H at every K.
theorem trace_ceiling {d : ℕ} (w : Fin d → ℝ) (j : Fin d) (hw : ∀ i, 0≤w i)
    (hj : 0<w j) (hm : ∀ i, w i ≤ w j) (k : ℕ) :
    Real.log (moment w k) ≤ Real.log d + (k:ℝ)*Real.log (w j) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hlo : 0 < moment w k := lt_of_lt_of_le (pow_pos hj k)
    (Finset.single_le_sum (fun i _ => pow_nonneg (hw i) k) (Finset.mem_univ j))
  have h : moment w k ≤ d * w j ^ k := by
    calc
      moment w k ≤ ∑ _i : Fin d, w j ^ k :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left (hw i) (hm i) k)
      _ = _ := by simp
  simpa only [Real.log_mul (ne_of_gt hd) (ne_of_gt (pow_pos hj k)), Real.log_pow]
    using Real.log_le_log hlo h

theorem trace_increment {d : ℕ} (w : Fin d → ℝ) (j : Fin d)
    (hw : ∀ i, 0 ≤ w i) (hj : 0 < w j) (hm : ∀ i, w i ≤ w j) (a k : ℕ) :
    Real.log (moment w (a+k)) ≤ Real.log (moment w a) + (k : ℝ)*Real.log (w j) := by
  have lower (n : ℕ) : 0 < moment w n :=
    lt_of_lt_of_le (pow_pos hj n)
      (Finset.single_le_sum (fun i _ => pow_nonneg (hw i) n) (Finset.mem_univ j))
  have h : moment w (a+k) ≤ moment w a * w j ^ k := by
    unfold moment
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left (hw i) (hm i) k) (pow_nonneg (hw i) a)
  simpa only [Real.log_mul (ne_of_gt (lower a)) (ne_of_gt (pow_pos hj k)), Real.log_pow]
    using Real.log_le_log (lower (a+k)) h

-- A constructive PSD check on the actual Ising plane interaction. A
-- diagonal factor at each endpoint allows arbitrary internal plane bonds.
section IsingKernel
variable {S : Type} [Fintype S]

def form (W : S → S → ℝ) (v : S → ℝ) :=
  ∑ x, ∑ y, v x * W x y * v y

noncomputable def layerKernel (K : ℝ) : List (S → ℝ) → S → S → ℝ
  | [], _, _ => 1
  | s::ss, x, y => (Real.cosh K + Real.sinh K*s x*s y)*layerKernel K ss x y

theorem local_boltzmann (K u : ℝ) (sign : u=1 ∨ u= -1) :
    Real.cosh K + Real.sinh K*u = Real.exp (K*u) := by
  rcases sign with h|h <;> subst u <;> rw [Real.cosh_eq, Real.sinh_eq] <;> simp <;> ring

theorem layer_form_nonneg (K : ℝ) (hk : 0≤K) (ss : List (S → ℝ)) (v : S → ℝ) :
    0 ≤ form (layerKernel K ss) v := by
  have hc : 0 ≤ Real.cosh K := (Real.cosh_pos K).le
  have hs : 0 ≤ Real.sinh K := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  induction ss generalizing v with
  | nil =>
    have eq : form (layerKernel K []) v = (∑ x, v x)^2 := by
      rw [pow_two, Finset.sum_mul]
      simp [form, layerKernel, Finset.mul_sum]
    rw [eq]
    exact sq_nonneg _
  | cons s ss ih =>
    have eq : form (layerKernel K (s::ss)) v =
        Real.cosh K * form (layerKernel K ss) v +
        Real.sinh K * form (layerKernel K ss) (fun x => v x*s x) := by
      unfold form
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [layerKernel]
      ring
    rw [eq]
    exact add_nonneg (mul_nonneg hc (ih _)) (mul_nonneg hs (ih _))

theorem ising_transfer_psd (K : ℝ) (hk : 0≤K) (ss : List (S → ℝ)) (D v : S → ℝ) :
    0 ≤ form (fun x y => D x * layerKernel K ss x y * D y) v := by
  have h := layer_form_nonneg K hk ss (fun x => v x * D x)
  convert h using 1
  unfold form
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring
end IsingKernel

-- A finite-torus pressure row: n*u(n)=c*log(trace T^n).
structure Row (u : ℕ → ℝ) where
  dim : ℕ
  w : Fin dim → ℝ
  top : Fin dim
  nonneg : ∀ i, 0 ≤ w i
  pos : 0 < w top
  largest : ∀ i, w i ≤ w top
  scale : ℝ
  scale_nonneg : 0 ≤ scale
  repr : ∀ n : ℕ, 0 < n → (n : ℝ)*u n = scale * Real.log (moment w n)

theorem row_step {u : ℕ → ℝ} (s : Row u) {a b n : ℕ}
    (ha : 0<a) (hab : a<b) (hbn : b≤n) :
    (b:ℝ)*u b - (a:ℝ)*u a ≤ ((b:ℝ)-a)*u n ∧ u n ≤ u b := by
  let t := s.scale * Real.log (s.w s.top)
  have floor (k : ℕ) (hk : 0<k) : t ≤ u k := by
    have h := mul_le_mul_of_nonneg_left (trace_floor s.w s.top s.nonneg s.pos k) s.scale_nonneg
    rw [← s.repr k hk] at h
    have hk' : (0:ℝ)<k := by exact_mod_cast hk
    apply le_of_mul_le_mul_left (a := (k:ℝ)) _ hk'
    dsimp [t]
    linarith only [h]
  have inc (i j : ℕ) (hi : 0<i) (hij : i≤j) :
      (j:ℝ)*u j ≤ (i:ℝ)*u i + ((j:ℝ)-i)*t := by
    have h := mul_le_mul_of_nonneg_left
      (trace_increment s.w s.top s.nonneg s.pos s.largest i (j-i)) s.scale_nonneg
    rw [Nat.add_sub_of_le hij, Nat.cast_sub hij, mul_add, ← s.repr i hi, ← s.repr j (lt_of_lt_of_le hi hij)] at h
    dsimp [t]
    linarith only [h]
  have hb := lt_trans ha hab
  have bma : (0:ℝ) ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab.le)
  have nmb : (0:ℝ) ≤ (n:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast hbn)
  constructor
  · linarith only [inc a b ha hab.le,
                   mul_le_mul_of_nonneg_left (floor n (lt_of_lt_of_le hb hbn)) bma]
  · have hn : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le hb hbn)
    apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hn
    linarith only [inc b n hb hbn, mul_le_mul_of_nonneg_left (floor b hb) nmb]

-- Normalize by the volume before applying this result; b-a is positive.
theorem box_mixed {U : ℕ → ℕ → ℝ} (symm : ∀ i j, U i j = U j i)
    (rows : ∀ y, 0<y → Row (fun x => U x y)) {a b c n : ℕ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcn : c≤n) :
    ((b:ℝ)-a)^2 * (U b b - U n n) ≤
      (a:ℝ)*b*(U a b-U b b) + (a:ℝ)*(b-a)*(U a c-U b b) ∧ U n n ≤ U b b := by
  have hbn := le_trans hbc hcn
  have hb := lt_trans ha hab
  have hn := lt_of_lt_of_le hb hbn
  obtain ⟨h1,h2⟩ := row_step (rows b hb) ha hab hbn
  obtain ⟨_,h3⟩ := row_step (rows a ha) ha (lt_of_lt_of_le hab hbc) hcn
  obtain ⟨h4,h5⟩ := row_step (rows n hn) ha hab hbn

  rw [symm c a] at h3
  rw [symm b n, symm a n] at h4
  rw [symm b n] at h5
  have b0 : (0:ℝ) ≤ b := by positivity
  have a0 : (0:ℝ) ≤ a := by positivity
  have diff : (0:ℝ) ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab.le)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h1 b0,
        mul_le_mul_of_nonneg_left h4 diff,
        mul_le_mul_of_nonneg_left h3 (mul_nonneg a0 diff)]
  · exact le_trans h5 h2

theorem box_bracket {U : ℕ → ℕ → ℝ} (symm : ∀ i j, U i j = U j i)
    (rows : ∀ y, 0<y → Row (fun x => U x y)) {a b n : ℕ}
    (ha : 0<a) (hab : a<b) (hbn : b≤n) :
    ((b:ℝ)-a)^2 * (U b b - U n n) ≤
      (a:ℝ)*(2*b-a)*(U a b-U b b) ∧ U n n ≤ U b b := by
  obtain ⟨lo,hi⟩ := box_mixed symm rows ha hab (le_refl b) hbn
  exact ⟨by linarith only [lo],hi⟩

-- Squaring the linear cross section: e=U_L-p, f=U_2L-p.
theorem dyadic_contraction (old mid new bulk : ℝ)
    (h : new-bulk ≤ 3*(mid-new)) (hm : mid≤old) :
    new-bulk ≤ (3/4:ℝ)*(old-bulk) := by linarith

namespace Bonds
open scoped BigOperators
open Finset
variable {n : ℕ}

-- An incidence vector e for a nearest-neighbor bond has ones at its
-- endpoints. The proof also works for arbitrary spin monomials.
abbrev Inc (n : ℕ) := Fin n → ℕ
abbrev Spin (n : ℕ) := Fin n → Bool

def mon (e : Inc n) (s : Spin n) : ℝ := ∏ i, (-1:ℝ)^(if s i then e i else 0)

theorem mon_sign (e : Inc n) (s : Spin n) : mon e s=1 ∨ mon e s= -1 := by
  rw [mon, Finset.prod_pow_eq_pow_sum]
  exact neg_one_pow_eq_or _ _

theorem mon_add (d e : Inc n) (s : Spin n) : mon (d+e) s = mon d s*mon e s := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : s i <;> simp [h,pow_add]

noncomputable def weight (K : ℝ) (es : List (Inc n)) (s : Spin n) : ℝ :=
  (es.map (fun e => Real.exp (K*mon e s))).prod

noncomputable def numerator (K : ℝ) (es : List (Inc n)) (d : Inc n) :=
  ∑ s : Spin n, mon d s * weight K es s

theorem insert_formula (K : ℝ) (es : List (Inc n)) (d e : Inc n) :
    numerator K (e::es) d =
      Real.cosh K*numerator K es d + Real.sinh K*numerator K es (d+e) := by
  unfold numerator
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [mon_add]
  simp only [weight, List.map_cons, List.prod_cons]
  rcases mon_sign e s with h|h <;> rw [h,Real.cosh_eq,Real.sinh_eq] <;> simp <;> ring

theorem numerator_nonneg (K : ℝ) (hk : 0≤K) (es : List (Inc n)) (d : Inc n) :
    0 ≤ numerator K es d := by
  induction es generalizing d with
  | nil =>
    simp only [numerator,weight,List.map_nil,List.prod_nil,mul_one,mon]
    have eq := Finset.sum_prod_piFinset (univ : Finset Bool)
      (fun (i : Fin n) (b : Bool) => (-1:ℝ)^(if b then d i else 0))
    simp only [Fintype.piFinset_univ] at eq
    rw [eq]
    apply Finset.prod_nonneg
    intro i _
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, if_false, if_true, pow_zero]
    rcases neg_one_pow_eq_or ℝ (d i) with h|h <;> rw [h] <;> norm_num
  | cons e es ih =>
    rw [insert_formula]
    have hs : 0≤Real.sinh K := by
      rw [Real.sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
    exact add_nonneg (mul_nonneg (Real.cosh_pos K).le (ih d)) (mul_nonneg hs (ih _))

noncomputable def Z (K : ℝ) (es : List (Inc n)) := ∑ s : Spin n, weight K es s

theorem insert_bounds (K : ℝ) (hk : 0≤K) (es : List (Inc n)) (e : Inc n) :
    Real.cosh K * Z K es ≤ Z K (e::es) ∧ Z K (e::es) ≤ Real.exp K * Z K es := by
  constructor
  · have h := insert_formula K es (0 : Inc n) e
    have m0 (s : Spin n) : mon 0 s = 1 := by simp [mon]
    have h0 (xs : List (Inc n)) : numerator K xs 0 = Z K xs := by simp [numerator,Z,m0]
    rw [h0,h0,zero_add] at h
    rw [h]
    have hs : 0≤Real.sinh K := by
      rw [Real.sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
    exact le_add_of_nonneg_right (mul_nonneg hs (numerator_nonneg K hk es e))
  · unfold Z
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    rw [show weight K (e::es) s = Real.exp (K*mon e s)*weight K es s by simp [weight]]
    have hpos : 0≤weight K es s := by
      have pos (xs : List (Inc n)) : 0 ≤ weight K xs s := by
        induction xs with
        | nil => simp [weight]
        | cons head tail ih =>
          rw [show weight K (head::tail) s = Real.exp (K*mon head s)*weight K tail s by simp [weight]]
          exact mul_nonneg (Real.exp_pos _).le ih
      exact pos es
    apply mul_le_mul_of_nonneg_right _ hpos
    apply Real.exp_le_exp.mpr
    rcases mon_sign e s with h|h <;> rw [h] <;> linarith




theorem seam_factors (K : ℝ) (hk : 0≤K) (extra es : List (Inc n)) :
    Real.cosh K ^ extra.length * Z K es ≤ Z K (extra++es) ∧
    Z K (extra++es) ≤ Real.exp K ^ extra.length * Z K es := by
  induction extra with
  | nil => simp
  | cons e tail ih =>
    obtain ⟨lo,hi⟩ := insert_bounds K hk (tail++es) e
    simp only [List.cons_append, List.length_cons, pow_succ', mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 (Real.cosh_pos K).le).trans lo,
      hi.trans (mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos K).le)⟩

end Bonds

theorem seam_width (K L free per bulk : ℝ) (hL : 0<L)
    (hp : per ≤ free+2*K/L)
    (hb : free+2*Real.log (Real.cosh K)/L ≤ bulk) :
    per-bulk ≤ 2*(K-Real.log (Real.cosh K))/L := by
  rw [le_div_iff hL]
  have h1 : (per-free)*L ≤ 2*K := by
    apply (le_div_iff hL).mp
    linarith
  have h2 : 2*Real.log (Real.cosh K) ≤ (bulk-free)*L := by
    apply (div_le_iff hL).mp
    linarith
  linarith

theorem disagreement_decay (q : ℝ) (hq : 0≤q) (d : ℕ → ℝ)
    (h0 : d 0 ≤ 1) (step : ∀ n, d (n+1) ≤ q*d n) (n : ℕ) : d n ≤ q^n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ, mul_comm]
    exact (step n).trans (mul_le_mul_of_nonneg_left ih hq)

-- H indexes positive longitudinal periods (e.g. period H+1).
-- First take the longitudinal limit for each fixed rectangular section,
-- then the limit of the square-section strip pressures.
open Filter
-- Existence of the square-strip limit follows from the trace rows,
-- the longitudinal limits and a lower bound (one aligned state suffices).
theorem square_limit (F : ℕ → ℕ → ℕ → ℝ) (U : ℕ → ℕ → ℝ)
    (symm : ∀ H i j, F H i j = F H j i)
    (rows : ∀ H y, 0<y → Row (fun x => F H x y))
    (strip : ∀ i j, 0<i → 0<j → Tendsto (fun H => F H i j) atTop (nhds (U i j)))
    (lower : BddBelow (Set.range (fun n : ℕ => U (n+2) (n+2)))) :
    Tendsto (fun n => U n n) atTop (nhds (⨅ n : ℕ, U (n+2) (n+2))) := by
  apply (tendsto_add_atTop_iff_nat 2).1
  apply tendsto_atTop_ciInf _ lower
  intro m n hmn
  have hm : 1<m+2 := by omega
  have hmn' : m+2 ≤ n+2 := by omega
  exact le_of_tendsto_of_tendsto' (strip _ _ (by omega : 0<n+2) (by omega))
    (strip _ _ (by omega : 0<m+2) (by omega))
    (fun H => (box_bracket (symm H) (rows H) (by decide : 0<1) hm hmn').2)

theorem bulk_mixed (F : ℕ → ℕ → ℕ → ℝ) (U : ℕ → ℕ → ℝ) (p : ℝ)
    (symm : ∀ H i j, F H i j = F H j i)
    (rows : ∀ H y, 0<y → Row (fun x => F H x y))
    (strip : ∀ i j, 0<i → 0<j → Tendsto (fun H => F H i j) atTop (nhds (U i j)))
    (bulk : Tendsto (fun n => U n n) atTop (nhds p))
    {a b c : ℕ} (ha : 0<a) (hab : a<b) (hbc : b≤c) :
    ((b:ℝ)-a)^2*(U b b-p) ≤ (a:ℝ)*b*(U a b-U b b) + (a:ℝ)*(b-a)*(U a c-U b b) ∧ p ≤ U b b := by
  have hb := lt_trans ha hab
  have limB := strip b b hb hb
  have limR := strip a b ha hb
  have limC := strip a c ha (lt_of_lt_of_le hb hbc)
  have each (n : ℕ) (hn : c≤n) :
      ((b:ℝ)-a)^2*(U b b-U n n) ≤ (a:ℝ)*b*(U a b-U b b) + (a:ℝ)*(b-a)*(U a c-U b b) ∧ U n n ≤ U b b := by
    have pos := lt_of_lt_of_le hb (le_trans hbc hn)
    have limN := strip n n pos pos
    have h (H : ℕ) := box_mixed (symm H) (rows H) ha hab hbc hn
    exact ⟨le_of_tendsto_of_tendsto' ((limB.sub limN).const_mul _) (((limR.sub limB).const_mul _).add ((limC.sub limB).const_mul _))
             (fun H => (h H).1),
           le_of_tendsto_of_tendsto' limN limB (fun H => (h H).2)⟩
  exact ⟨le_of_tendsto ((bulk.const_sub _).const_mul _)
           ((eventually_ge_atTop c).mono (fun n hn => (each n hn).1)),
         le_of_tendsto bulk ((eventually_ge_atTop c).mono (fun n hn => (each n hn).2))⟩

theorem bulk_bracket (F : ℕ → ℕ → ℕ → ℝ) (U : ℕ → ℕ → ℝ) (p : ℝ)
    (symm : ∀ H i j, F H i j = F H j i)
    (rows : ∀ H y, 0<y → Row (fun x => F H x y))
    (strip : ∀ i j, 0<i → 0<j → Tendsto (fun H => F H i j) atTop (nhds (U i j)))
    (bulk : Tendsto (fun n => U n n) atTop (nhds p))
    {a b : ℕ} (ha : 0<a) (hab : a<b) :
    ((b:ℝ)-a)^2*(U b b-p) ≤ (a:ℝ)*(2*b-a)*(U a b-U b b) ∧ p ≤ U b b := by
  obtain ⟨lo,hi⟩ := bulk_mixed F U p symm rows strip bulk ha hab (le_refl b)
  exact ⟨by linarith only [lo],hi⟩

-- Direct a posteriori estimate, with no fit parameters.
theorem dyadic_bulk (F : ℕ → ℕ → ℕ → ℝ) (U : ℕ → ℕ → ℝ) (p : ℝ)
    (symm : ∀ H i j, F H i j = F H j i)
    (rows : ∀ H y, 0<y → Row (fun x => F H x y))
    (strip : ∀ i j, 0<i → 0<j → Tendsto (fun H => F H i j) atTop (nhds (U i j)))
    (bulk : Tendsto (fun n => U n n) atTop (nhds p))
    (L : ℕ) (hL : 1<L) :
    let new := U (2*L) (2*L)
    0 ≤ new-p ∧ new-p ≤ 3*(U L (2*L)-new) ∧ new-p ≤ (3/4:ℝ)*(U L L-p) := by
  dsimp only
  have pos : 0<L := by omega
  have step : L<2*L := by omega
  obtain ⟨h,hi⟩ := bulk_bracket F U p symm rows strip bulk pos step
  push_cast at h
  have hsq : 0<(L:ℝ)^2 := by positivity
  have gap : U (2*L) (2*L)-p ≤ 3*(U L (2*L)-U (2*L) (2*L)) := by
    apply le_of_mul_le_mul_left (a := (L:ℝ)^2) _ hsq
    linarith only [h]
  have cmp : U L (2*L) ≤ U L L := by
    apply le_of_tendsto_of_tendsto' (strip _ _ pos (lt_trans pos step)) (strip _ _ pos pos)
    intro H
    rw [symm H L (2*L)]
    exact (row_step (rows H L pos) (by decide : 0<1) hL step.le).2
  exact ⟨sub_nonneg.mpr hi, gap, dyadic_contraction _ _ _ _ gap cmp⟩

theorem surface_constant (K : ℝ) :
    K-Real.log (Real.cosh K) ≤ Real.log 2 := by
  have he : 0 < Real.exp K/2 := by positivity
  have le : Real.exp K/2 ≤ Real.cosh K := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-K)]
  have h := Real.log_le_log he le
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at h
  linarith

-- A single changed neighbor changes plus-spin probability by at most
-- (t-1)/(t+1)=tanh K, with t=exp(2K), r=exp(2*other local field).
theorem heatbath_influence (r t : ℝ) (hr : 0<r) (ht : 1≤t) :
    r*t/(1+r*t)-r/(r+t) ≤ (t-1)/(t+1) := by
  have h1 : 0<1+r*t := by positivity
  have h2 : 0<r+t := by linarith
  have h3 : 0<t+1 := by linarith
  rw [sub_le_iff_le_add, div_le_iff h1]
  field_simp [ne_of_gt h2, ne_of_gt h3]
  rw [le_div_iff (mul_pos h3 h2)]
  nlinarith [mul_nonneg (mul_nonneg (show 0≤t by linarith) (sub_nonneg.mpr ht))
                          (sq_nonneg (r-1))]

-- Apply the mean value bound before taking limits, to avoid ever
-- differentiating the infinite-volume pressure at a phase transition.
theorem integrate_edge_bound (K q : ℝ) (hK : 0≤K) (r : ℕ)
    (gap slope : ℝ → ℝ) (hz : gap 0=0)
    (hd : ∀ x ∈ Set.Icc 0 K, HasDerivWithinAt gap (slope x) (Set.Icc 0 K) x)
    (hs : ∀ x ∈ Set.Ico 0 K, ‖slope x‖ ≤ 12*q^r) :
    |gap K| ≤ 12*K*q^r := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hs K (Set.right_mem_Icc.mpr hK)
  rw [hz, sub_zero, sub_zero, Real.norm_eq_abs] at h
  linarith only [h]

#print axioms integrate_edge_bound
#print axioms trace_ceiling
#print axioms dyadic_bulk
#print axioms square_limit
#print axioms bulk_mixed
#print axioms bulk_bracket
#print axioms surface_constant
#print axioms heatbath_influence
#print axioms ising_transfer_psd
#print axioms box_bracket
#print axioms Bonds.seam_factors
#print axioms seam_width
#print axioms disagreement_decay
end SizeFlow









