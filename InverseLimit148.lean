import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators Topology
open Filter

namespace InverseLimit148
noncomputable section

/-- Finite spectral measure. Numbering the atoms by naturals permits the
number of atoms to vary along a sequence. -/
structure Spectrum where
  atoms : Finset ℕ
  val : ℕ → ℝ
  wt : ℕ → ℝ
  pos : ∀ i ∈ atoms, 0 < val i
  unit : ∀ i ∈ atoms, val i ≤ 1
  nonneg : ∀ i ∈ atoms, 0 ≤ wt i
  mass : ∑ i ∈ atoms, wt i ≤ 1

def avg (s : Spectrum) (f : ℝ → ℝ) := ∑ i ∈ s.atoms, s.wt i * f (s.val i)
def invMoment (s : Spectrum) (r : ℕ) := avg s (fun x => (x⁻¹)^r)
def moment (s : Spectrum) (k : ℕ) := avg s (fun x => x^k)

-- Polynomial 1 + (1-x) + ... + (1-x)^(d-1).
def geo : ℕ → ℝ → ℝ
  | 0, _ => 0
  | d+1, x => 1 + (1-x)*geo d x

theorem geo_id (d : ℕ) (x : ℝ) : x * geo d x = 1 - (1-x)^d := by
  induction d with
  | zero => simp [geo]
  | succ d ih =>
    rw [geo, pow_succ]
    calc
      _ = x + (1-x)*(x*geo d x) := by ring
      _ = _ := by rw [ih]; ring

theorem geom_tail (d : ℕ) (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) :
    (d:ℝ)*x*(1-x)^d + (1-x)^d ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hn := sub_nonneg.mpr hu
    calc
      _ = ((d:ℝ)*x*(1-x)^d + (1-x)^d)*(1-x) + x*(1-x)^(d+1) := by
        rw [Nat.cast_succ, pow_succ]
        ring
      _ ≤ 1*(1-x) + x*1 := add_le_add (mul_le_mul_of_nonneg_right ih hn)
        (mul_le_mul_of_nonneg_left (pow_le_one _ hn (by linarith)) hx.le)
      _ = _ := by ring

theorem one_minus_pow (r : ℕ) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) :
    1-(1-z)^r ≤ (r:ℝ)*z := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp := pow_le_one r (sub_nonneg.mpr hu) (show 1-z ≤ 1 by linarith)
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right hp hz]

theorem pointwise (d r : ℕ) (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) :
    0 ≤ (x⁻¹)^r - (geo d x)^r ∧
    (d:ℝ)*((x⁻¹)^r - (geo d x)^r) ≤ (r:ℝ)*(x⁻¹)^(r+1) := by
  have he : geo d x = x⁻¹ * (1-(1-x)^d) := by
    rw [← geo_id, ← mul_assoc, inv_mul_cancel hx.ne', one_mul]
  let z := (1-x)^d
  have hz : 0 ≤ z := pow_nonneg (sub_nonneg.mpr hu) _
  have hz' : z ≤ 1 := pow_le_one d (sub_nonneg.mpr hu) (by linarith)
  have hb : (d:ℝ)*z ≤ x⁻¹ := by
    rw [← one_div, le_div_iff hx]
    have ht : (d:ℝ)*x*z+z ≤ 1 := geom_tail d x hx hu
    nlinarith
  rw [he, mul_pow, ← mul_one_sub]
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (pow_le_one _ (sub_nonneg.mpr hz') (by linarith)))
  · calc
      _ ≤ (d:ℝ)*((x⁻¹)^r*((r:ℝ)*z)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (one_minus_pow r z hz hz') (by positivity)) (by positivity)
      _ = ((r:ℝ)*(x⁻¹)^r)*((d:ℝ)*z) := by ring
      _ ≤ ((r:ℝ)*(x⁻¹)^r)*x⁻¹ := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by rw [pow_succ, mul_assoc]

def approx (s : Spectrum) (d r : ℕ) := avg s (fun x => (geo d x)^r)

theorem uniform_error (s : Spectrum) (d r : ℕ) :
    0 ≤ invMoment s r - approx s d r ∧
    (d:ℝ)*(invMoment s r - approx s d r) ≤ (r:ℝ)*invMoment s (r+1) := by
  simp only [invMoment, approx, avg, ← Finset.sum_sub_distrib, ← mul_sub]
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (s.nonneg i hi) (pointwise d r _ (s.pos i hi) (s.unit i hi)).1
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm, mul_left_comm (r:ℝ)]
    exact mul_le_mul_of_nonneg_left (pointwise d r _ (s.pos i hi) (s.unit i hi)).2
      (s.nonneg i hi)

variable (μ : ℕ → Spectrum)

def Good (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ c : ℝ,
    Tendsto (fun n => avg (μ n) (fun x => x^k * f x)) atTop (𝓝 c)

theorem geo_good (d : ℕ) (f : ℝ → ℝ) (hf : Good μ f) :
    Good μ (fun x => geo d x * f x) := by
  induction d with
  | zero =>
    intro k
    exact ⟨0,by simp [geo,avg]⟩
  | succ d ih =>
    intro k
    obtain ⟨a,ha⟩ := hf k
    obtain ⟨b,hb⟩ := ih k
    obtain ⟨c,hc⟩ := ih (k+1)
    refine ⟨a+b-c, ?_⟩
    suffices he : (fun n => avg (μ n) (fun x => x^k * (geo (d+1) x * f x))) =
        (fun n => avg (μ n) (fun x => x^k*f x) +
          avg (μ n) (fun x => x^k*(geo d x*f x)) -
          avg (μ n) (fun x => x^(k+1)*(geo d x*f x))) by
      rw [he]
      exact (ha.add hb).sub hc
    funext n
    simp only [avg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [geo, pow_succ]
    ring

def ordinary_limits := ∀ k : ℕ, ∃ c : ℝ, Tendsto (fun n => moment (μ n) k) atTop (𝓝 c)
def inverse_bounds := ∀ k : ℕ, ∃ C : ℝ, ∀ n, invMoment (μ n) k ≤ C

theorem approx_limit (h : ordinary_limits μ) (d r : ℕ) :
    ∃ c : ℝ, Tendsto (fun n => approx (μ n) d r) atTop (𝓝 c) := by
  have hg : Good μ (fun x => (geo d x)^r) := by
    induction r with
    | zero =>
      intro k
      simpa [moment] using h k
    | succ r ih =>
      simp only [pow_succ']
      exact geo_good μ d _ ih
  simpa [approx] using hg 0

theorem inv_nonneg (s : Spectrum) (r : ℕ) : 0 ≤ invMoment s r := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (s.nonneg i hi) (pow_nonneg (inv_nonneg.mpr (s.pos i hi).le) r)

theorem inv_monotone (s : Spectrum) : Monotone (invMoment s) := by
  apply monotone_nat_of_le_succ
  intro r
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (s.nonneg i hi)
  change (s.val i)⁻¹ ^ r ≤ (s.val i)⁻¹ ^ (r+1)
  rw [pow_succ]
  apply le_mul_of_one_le_right (pow_nonneg (inv_pos.mpr (s.pos i hi)).le _)
  rw [← one_div, le_div_iff (s.pos i hi), one_mul]
  exact s.unit i hi

theorem inv_logconvex (s : Spectrum) (r : ℕ) :
    invMoment s (r+1) ^ 2 ≤ invMoment s r * invMoment s (r+2) := by
  let a := fun i => Real.sqrt (s.wt i * ((s.val i)⁻¹)^r)
  let b := fun i => a i * (s.val i)⁻¹
  have ha : ∀ i ∈ s.atoms, a i^2 = s.wt i * ((s.val i)⁻¹)^r := by
    intro i hi
    exact Real.sq_sqrt (mul_nonneg (s.nonneg i hi)
      (pow_nonneg (_root_.inv_nonneg.mpr (s.pos i hi).le) _))
  have h0 : invMoment s r = ∑ i ∈ s.atoms, a i^2 := by
    exact Finset.sum_congr rfl (fun i hi => (ha i hi).symm)
  have h1 : invMoment s (r+1) = ∑ i ∈ s.atoms, a i*b i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [b,← mul_assoc,← sq,ha i hi,pow_succ]
  have h2 : invMoment s (r+2) = ∑ i ∈ s.atoms, b i^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [b,mul_pow,ha i hi,pow_add]
    ring
  rw [h0,h1,h2]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ a b

theorem inv_cauchy (h : ordinary_limits μ) (b : inverse_bounds μ) (r : ℕ) :
    CauchySeq (fun n => invMoment (μ n) r) := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨C,hC⟩ := b (r+1)
  have hC0 : 0 ≤ C := (inv_nonneg _ _).trans (hC 0)
  obtain ⟨d,hd⟩ := exists_nat_gt (((r:ℝ)*C)/(ε/3))
  have hd0 : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hd
  have he3 : 0 < ε/3 := by positivity
  have de := (div_lt_iff he3).mp hd
  have err : ∀ n, dist (invMoment (μ n) r) (approx (μ n) d r) < ε/3 := by
    intro n
    obtain ⟨hpos,hb⟩ := uniform_error (μ n) d r
    rw [Real.dist_eq, abs_of_nonneg hpos]
    apply lt_of_mul_lt_mul_left _ hd0.le
    exact (hb.trans (mul_le_mul_of_nonneg_left (hC n) (Nat.cast_nonneg r))).trans_lt de
  obtain ⟨c,hc⟩ := approx_limit μ h d r
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε/3) he3
  refine ⟨N,fun m hm n hn => ?_⟩
  calc
    _ ≤ dist (invMoment (μ m) r) (approx (μ m) d r) +
        dist (approx (μ m) d r) (invMoment (μ n) r) := dist_triangle _ _ _
    _ ≤ dist (invMoment (μ m) r) (approx (μ m) d r) +
        (dist (approx (μ m) d r) (approx (μ n) d r) +
        dist (approx (μ n) d r) (invMoment (μ n) r)) := by
          exact add_le_add_left (dist_triangle _ _ _) _
    _ < ε := by
      rw [dist_comm (approx (μ n) d r)]
      linarith [err m,err n,hN m hm n hn]

theorem inverse_limit (h : ordinary_limits μ) (b : inverse_bounds μ) (r : ℕ) :
    ∃ c : ℝ, Tendsto (fun n => invMoment (μ n) r) atTop (𝓝 c) :=
  cauchySeq_tendsto_of_complete (inv_cauchy μ h b r)

theorem limit_properties (h : ordinary_limits μ) (b : inverse_bounds μ) :
    ∃ m : ℕ → ℝ,
      (∀ r, Tendsto (fun n => invMoment (μ n) r) atTop (𝓝 (m r))) ∧
      0 ≤ m 0 ∧ m 0 ≤ 1 ∧ Monotone m ∧
      (∀ r, m (r+1)^2 ≤ m r * m (r+2)) := by
  choose m hm using inverse_limit μ h b
  refine ⟨m,hm,?_,?_,?_,?_⟩
  · exact ge_of_tendsto' (hm 0) (fun n => inv_nonneg _ _)
  · apply le_of_tendsto' (hm 0)
    intro n
    simpa [invMoment,avg] using (μ n).mass
  · intro i j hij
    exact le_of_tendsto_of_tendsto' (hm i) (hm j) (fun n => inv_monotone _ hij)
  · intro r
    exact le_of_tendsto_of_tendsto' ((hm (r+1)).pow 2) ((hm r).mul (hm (r+2)))
      (fun n => inv_logconvex _ r)

/-- Even orders alone suffice for the cone bound. The bounds may hold
only past a size depending on the order. -/
theorem even_bounds (h : ∀ m : ℕ, ∃ C : ℝ, ∃ N : ℕ,
    ∀ n ≥ N, invMoment (μ n) (2*m) ≤ C) : inverse_bounds μ := by
  intro r
  obtain ⟨C,N,hC⟩ := h r
  refine ⟨max C (∑ n ∈ Finset.range N, invMoment (μ n) r),?_⟩
  intro n
  by_cases hn : n < N
  · apply le_max_of_le_right
    exact Finset.single_le_sum (fun i _ => inv_nonneg (μ i) r) (Finset.mem_range.mpr hn)
  · apply le_max_of_le_left
    exact (inv_monotone _ (show r ≤ 2*r by omega)).trans (hC n (by omega))

theorem eventual_lower {m : ℕ → ℝ}
    (h : ∀ r, Tendsto (fun n => invMoment (μ n) r) atTop (𝓝 (m r)))
    (r : ℕ) (C : ℝ) (hl : ∃ N : ℕ, ∀ n ≥ N, C ≤ invMoment (μ n) r) : C ≤ m r := by
  obtain ⟨N,hN⟩ := hl
  exact ge_of_tendsto (h r) (eventually_atTop.2 ⟨N,hN⟩)

theorem eventual_upper {m : ℕ → ℝ}
    (h : ∀ r, Tendsto (fun n => invMoment (μ n) r) atTop (𝓝 (m r)))
    (r : ℕ) (C : ℝ) (hl : ∃ N : ℕ, ∀ n ≥ N, invMoment (μ n) r ≤ C) : m r ≤ C := by
  obtain ⟨N,hN⟩ := hl
  exact le_of_tendsto (h r) (eventually_atTop.2 ⟨N,hN⟩)

theorem shifted_normalized (m : ℕ → ℝ) (hp : 0 < m 1)
    (hm : Monotone m) (hc : ∀ i, m (i+1)^2 ≤ m i*m (i+2)) :
    let a := fun i => m (i+1)/m 1
    a 0 = 1 ∧ (∀ i, 0 < a i) ∧ Monotone a ∧ (∀ i, a (i+1)^2 ≤ a i*a (i+2)) := by
  dsimp
  refine ⟨div_self hp.ne',?_,?_,?_⟩
  · intro i
    exact div_pos (hp.trans_le (hm (by omega))) hp
  · intro i j hij
    exact div_le_div_of_nonneg_right (hm (by omega)) hp.le
  · intro i
    rw [div_pow,div_mul_div_comm,← sq]
    exact div_le_div_of_nonneg_right (hc (i+1)) (sq_nonneg (m 1))

#print axioms even_bounds
#print axioms eventual_lower
#print axioms eventual_upper
#print axioms shifted_normalized
#print axioms pointwise
#print axioms uniform_error
#print axioms approx_limit
#print axioms inv_nonneg
#print axioms inv_monotone
#print axioms inv_logconvex
#print axioms inv_cauchy
#print axioms inverse_limit
#print axioms limit_properties
end
end InverseLimit148
