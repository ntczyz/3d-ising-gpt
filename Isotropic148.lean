import Minimal148
import Witness148
import InverseLimit148
import KernelJet148

/-! Assemble the finite spectra, the checkerboard lower bound, the
nonconvergent boundary jet, and the algebraic obstruction in one theorem. -/
namespace Isotropic148
open InverseLimit148 BoundaryJet148 KernelJet148 MovingPole148
open Filter Finset
open scoped BigOperators Topology
noncomputable section

def obs (s : Spectrum) (r n k : ℕ) :=
  avg s (fun u => u⁻¹ * KernelJet148.tail n r k u⁻¹)

theorem sample_step (s : Spectrum) (r n k : ℕ) :
    obs s r n k = (n:ℝ)^r * invMoment s (n+1) + x k * obs s r (n+1) k := by
  unfold obs invMoment avg
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [kernel_step n r k _ (inv_nonneg.mpr (s.pos i hi).le), pow_succ]
  ring

theorem sample_bound (s : Spectrum) (r n k : ℕ) :
    |obs s r n k| ≤ liftOp (envelope n) r 0 * invMoment s (n+1) := by
  unfold obs invMoment avg
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hn := s.nonneg i hi
  have h := inv_nonneg.mpr (s.pos i hi).le
  dsimp only
  rw [abs_mul,abs_of_nonneg hn,abs_mul,abs_of_nonneg h,pow_succ]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (kernel_estimate n r k _ h) h) hn).trans ?_
  exact le_of_eq (by ring)

def rest (b : ℕ → ℝ) (g : DataSeq) (r : ℕ) : ℕ → DataSeq
  | 0 => g
  | n+1 => fun k => (rest b g r n k - (n:ℝ)^r * b (n+1)) / x k

theorem xne (k : ℕ) : x k ≠ 0 :=
  div_ne_zero (by norm_num) (by positivity)

theorem rest_limit (μ : ℕ → Spectrum) (b : ℕ → ℝ)
    (h : ∀ n, Tendsto (fun l => invMoment (μ l) n) atTop (𝓝 (b n)))
    (r : ℕ) (g : DataSeq)
    (hg : ∀ k, Tendsto (fun l => obs (μ l) r 0 k) atTop (𝓝 (g k))) (n k : ℕ) :
    Tendsto (fun l => obs (μ l) r n k) atTop (𝓝 (rest b g r n k)) := by
  induction n with
  | zero => exact hg k
  | succ n ih =>
    rw [rest]
    refine ((ih.sub ((h (n+1)).const_mul ((n:ℝ)^r))).div_const (x k)).congr' ?_
    filter_upwards with l
    rw [sample_step (μ l) r n k,add_sub_cancel_left,mul_div_cancel_left₀ _ (xne k)]

theorem sample_jet (μ : ℕ → Spectrum) (b : ℕ → ℝ)
    (h : ∀ n, Tendsto (fun l => invMoment (μ l) n) atTop (𝓝 (b n)))
    (pos : 0 < b 1) (r : ℕ) (g : DataSeq)
    (hg : ∀ k, Tendsto (fun l => obs (μ l) r 0 k) atTop (𝓝 (g k))) :
    Jet (fun k => g k / b 1)
      (PowerSeries.mk (fun n => (n:ℝ)^r * ThermoTail148.normalized b n)) := by
  refine ⟨fun n k => rest b g r n k / b 1, rfl, ?_, ?_⟩
  · intro n
    refine ⟨liftOp (envelope n) r 0 * b (n+1) / b 1,fun k => ?_⟩
    rw [abs_div,abs_of_pos pos]
    apply div_le_div_of_nonneg_right _ pos.le
    exact le_of_tendsto_of_tendsto' (rest_limit μ b h r g hg n k).abs
      ((h (n+1)).const_mul _) (fun l => sample_bound (μ l) r n k)
  · intro n k
    dsimp only
    rw [rest,PowerSeries.coeff_mk,ThermoTail148.normalized]
    have := xne k
    field_simp
    ring

/-- Target of the physical reduction. No relation nonzero on some
assignment can vanish on all samples of the normalized Euler derivatives.
The witness for a nonzero real polynomial can be a tuple of constants. -/
theorem no_relation {I : Type*} [Fintype I] [DecidableEq I]
    (t P R : ℝ) (ht : 0<t) (lt : t<1) (hP : 0<P) (hR : 0<R)
    (μ : ℕ → Spectrum) (limits : ordinary_limits μ)
    (mass : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l in atTop, δ ≤ invMoment (μ l) 0)
    (up : ∀ m : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ l ≥ N, invMoment (μ l) (2*m) ≤ C)
    (low : ∀ m ≥ 3, ∀ᶠ l in atTop,
      Nonempty (Witness148.Board t P R (invMoment (μ l) (2*m)) m))
    (r : I → ℕ) (distinct : Function.Injective r) (g : I → DataSeq)
    (samples : ∀ i k, Tendsto (fun l => obs (μ l) (r i) 0 k) atTop (𝓝 (g i k)))
    (norm : ℝ) (hn : Tendsto (fun l => invMoment (μ l) 1) atTop (𝓝 norm))
    (p : Growth148.Relation I) (hb : Growth148.bounded p)
    (witness : ∃ w : I → Series, ev w p ≠ 0)
    (c : Series → DataSeq) (hc : coeffOK c p) :
    ¬ ∀ k, value c (fun i k => g i k / norm) p k = 0 := by
  obtain ⟨b,hb',_,_,mono,convex⟩ := limit_properties μ limits (even_bounds μ up)
  have he : norm = b 1 := tendsto_nhds_unique hn (hb' 1)
  subst norm
  obtain ⟨δ,hδ,hδ'⟩ := mass
  have h0 := hδ.trans_le (ge_of_tendsto (hb' 0) hδ')
  have pos (n : ℕ) : 0 < b n := h0.trans_le (mono (Nat.zero_le n))
  have ex : Witness148.Exhaustion t P R b :=
    fun m hm => ⟨fun l => invMoment (μ l) (2*m),hb' _,low m hm⟩
  have sp := Real.log_pos (Diagonal148.persistent t ht lt)
  obtain ⟨N,fast⟩ := ThermoTail148.tilted_lower b pos mono _ _ sp
    (Witness148.lower_limit t P R b ht lt hP hR ex)
  intro rel
  apply Minimal148.euler_free (ThermoTail148.tilted_moment b pos mono convex)
    r distinct (div_pos sp (by norm_num : (0:ℝ)<3)) N fast p hb witness
  exact formal_relation c _ _ (fun i => sample_jet μ b hb' (pos 1) (r i) (g i) (samples i))
    p hc rel

#print axioms sample_step
#print axioms sample_bound
#print axioms rest_limit
#print axioms sample_jet
#print axioms no_relation
end
end Isotropic148
