import InverseLimit148

namespace Scale177
open InverseLimit148 Finset Filter
open scoped BigOperators Topology
noncomputable section

def stretch (d : ℕ) (s : Spectrum) : Spectrum where
  atoms := s.atoms
  val := fun i => s.val i ^ d
  wt := s.wt
  pos := fun i hi => pow_pos (s.pos i hi) d
  unit := fun i hi => pow_le_one d (s.pos i hi).le (s.unit i hi)
  nonneg := s.nonneg
  mass := s.mass

theorem pos_stretch (d k : ℕ) (s : Spectrum) :
    moment (stretch d s) k = moment s (d*k) := by
  simp only [moment,avg,stretch,pow_mul]

theorem inv_stretch (d k : ℕ) (s : Spectrum) :
    invMoment (stretch d s) k = invMoment s (d*k) := by
  simp only [invMoment,avg,stretch,pow_mul,inv_pow]

/-- The scaled difference of two sequences of spectral integrals. -/
def subavg (s t : Spectrum) (A : ℝ) (f : ℝ → ℝ) := avg s f - A*avg t f

def agrees (μ ν : ℕ → Spectrum) (A : ℝ) (N : ℕ) (f : ℝ → ℝ) :=
  ∀ k ≥ N, Tendsto (fun l => subavg (μ l) (ν l) A (fun x => x^k*f x)) atTop (𝓝 0)

theorem geo_sub (s t : Spectrum) (A : ℝ) (k j : ℕ) (f : ℝ → ℝ) :
    subavg s t A (fun x => x^k*(geo (j+1) x*f x)) =
      subavg s t A (fun x => x^k*f x) +
      subavg s t A (fun x => x^k*(geo j x*f x)) -
      subavg s t A (fun x => x^(k+1)*(geo j x*f x)) := by
  have aux (u : Spectrum) :
      avg u (fun x => x^k*(geo (j+1) x*f x)) =
      avg u (fun x => x^k*f x) + avg u (fun x => x^k*(geo j x*f x)) -
      avg u (fun x => x^(k+1)*(geo j x*f x)) := by
    simp only [avg,←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by rw [geo,pow_succ];ring)
  unfold subavg
  rw [aux,aux]
  ring

theorem geo_agree {μ ν : ℕ → Spectrum} {A : ℝ} {N : ℕ} {f : ℝ → ℝ}
    (h : agrees μ ν A N f) (j : ℕ) : agrees μ ν A N (fun x => geo j x*f x) := by
  induction j with
  | zero =>
    intro k _
    simp [geo,subavg,avg]
  | succ j ih =>
    intro k hk
    simp only [geo_sub]
    simpa only [add_zero,sub_zero] using ((h k hk).add (ih k hk)).sub (ih (k+1) (by omega))

theorem power_agree {μ ν : ℕ → Spectrum} {A : ℝ} {N : ℕ}
    (tailEq : ∀ k ≥ N,Tendsto (fun l => moment (μ l) k - A*moment (ν l) k) atTop (𝓝 0))
    (j r : ℕ) : agrees μ ν A N (fun x => (geo j x)^r) := by
  induction r with
  | zero =>
    intro k hk
    simpa only [pow_zero,mul_one,subavg,moment] using tailEq k hk
  | succ r ih =>
    simp only [pow_succ']
    exact geo_agree ih j

def actual (s : Spectrum) (k r : ℕ) := avg s (fun x => x^k*(x⁻¹)^r)
def trial (s : Spectrum) (N j k r : ℕ) := avg s (fun x => x^(N+k)*(geo j x)^(N+r))

theorem bound (s : Spectrum) (N j k r : ℕ) :
    0 ≤ actual s k r - trial s N j k r ∧
    (j:ℝ)*(actual s k r - trial s N j k r) ≤ ((N+r:ℕ):ℝ)*invMoment s (N+r+1) := by
  have eq : actual s k r = avg s (fun x => x^(N+k)*(x⁻¹)^(N+r)) := by
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [pow_add,pow_add,mul_mul_mul_comm]
    simp only [inv_pow,mul_inv_cancel (pow_pos (s.pos _ hi) N).ne',one_mul]
  rw [eq,trial,avg,avg,←sum_sub_distrib]
  have one (x : ℝ) (p : 0<x) (u : x≤1) :
      0 ≤ x^(N+k)*(x⁻¹)^(N+r)-x^(N+k)*(geo j x)^(N+r) ∧
      (j:ℝ)*(x^(N+k)*(x⁻¹)^(N+r)-x^(N+k)*(geo j x)^(N+r)) ≤
        ((N+r:ℕ):ℝ)*(x⁻¹)^(N+r+1) := by
    rw [←mul_sub]
    obtain ⟨lo,hi⟩ := pointwise j (N+r) x p u
    exact ⟨mul_nonneg (pow_pos p _).le lo,
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left lo (pow_le_one _ p.le u))
        (Nat.cast_nonneg j)).trans hi⟩
  constructor
  · apply sum_nonneg
    intro i hi
    rw [←mul_sub]
    exact mul_nonneg (s.nonneg _ hi) (one _ (s.pos _ hi) (s.unit _ hi)).1
  · rw [invMoment,avg,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [←mul_sub,mul_left_comm,mul_left_comm ((N+r:ℕ):ℝ)]
    exact mul_le_mul_of_nonneg_left (one _ (s.pos _ hi) (s.unit _ hi)).2 (s.nonneg _ hi)

#print axioms power_agree
#print axioms bound
end
end Scale177
