import WitnessPoly148
import Mathlib.Analysis.Complex.Basic

/-! Pure-kernel formalization of the differential-algebraic transformation
    from any nonzero complex algebraic ODE P(z, G, G', ..., G^(r)) = 0
    on the negative real axis z = 1/x (x < 0) to a nonzero REAL polynomial
    Q(x, H, θH, ..., θ^r H) = 0, connecting directly to WitnessPoly148.separation_mvpoly. -/
namespace DiffTransform148
open InverseLimit148 BoundaryJet148 WitnessPoly148
open Filter Finset
open scoped BigOperators Topology
noncomputable section

/-! ### 1. Splitting any nonzero complex MvPolynomial into real and imaginary parts -/

def rePoly {α : Type*} (P : MvPolynomial α ℂ) : MvPolynomial α ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).re

def imPoly {α : Type*} (P : MvPolynomial α ℂ) : MvPolynomial α ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).im

theorem coeff_rePoly {α : Type*} (P : MvPolynomial α ℂ) (m : α →₀ ℕ) :
    (rePoly P).coeff m = (P.coeff m).re := by
  classical
  unfold rePoly
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [sum_eq_single m]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro k _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
    · intro h; exact absurd hm h
  · rw [sum_eq_zero]
    · have h0 : P.coeff m = 0 := MvPolynomial.not_mem_support_iff.mp hm
      simp [h0]
    · intro k hk
      have hne : k ≠ m := fun h => hm (h ▸ hk)
      rw [MvPolynomial.coeff_monomial, if_neg hne]

theorem coeff_imPoly {α : Type*} (P : MvPolynomial α ℂ) (m : α →₀ ℕ) :
    (imPoly P).coeff m = (P.coeff m).im := by
  classical
  unfold imPoly
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [sum_eq_single m]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro k _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
    · intro h; exact absurd hm h
  · rw [sum_eq_zero]
    · have h0 : P.coeff m = 0 := MvPolynomial.not_mem_support_iff.mp hm
      simp [h0]
    · intro k hk
      have hne : k ≠ m := fun h => hm (h ▸ hk)
      rw [MvPolynomial.coeff_monomial, if_neg hne]

theorem complex_nonzero_split {α : Type*} (P : MvPolynomial α ℂ) (hP : P ≠ 0) :
    rePoly P ≠ 0 ∨ imPoly P ≠ 0 := by
  by_contra h
  push_neg at h
  apply hP
  ext m
  apply Complex.ext
  · have := congrArg (MvPolynomial.coeff m) h.1
    simpa [coeff_rePoly] using this
  · have := congrArg (MvPolynomial.coeff m) h.2
    simpa [coeff_imPoly] using this

theorem eval_complex_split {α : Type*} (P : MvPolynomial α ℂ) (v : α → ℝ) :
    MvPolynomial.eval (fun a => (v a : ℂ)) P =
      ((MvPolynomial.eval v (rePoly P) : ℝ) : ℂ) +
        Complex.I * ((MvPolynomial.eval v (imPoly P) : ℝ) : ℂ) := by
  have hP : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) :=
    MvPolynomial.as_sum P
  conv_lhs => rw [hP]
  unfold rePoly imPoly
  simp only [map_sum, MvPolynomial.eval_monomial, Complex.ofReal_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  have hprod : (∏ i ∈ m.support, (v i : ℂ) ^ m i) = ((∏ i ∈ m.support, v i ^ m i : ℝ) : ℂ) := by
    simp [Complex.ofReal_prod, Complex.ofReal_pow]
  simp only [Finsupp.prod, hprod, Complex.ofReal_mul]
  have hdecomp : P.coeff m = ((P.coeff m).re : ℂ) + Complex.I * ((P.coeff m).im : ℂ) := by
    rw [mul_comm, Complex.re_add_im]
  conv_lhs => rw [hdecomp]
  ring

theorem complex_vanish_implies_real {α : Type*} (P : MvPolynomial α ℂ) (v : α → ℝ)
    (h : MvPolynomial.eval (fun a => (v a : ℂ)) P = 0) :
    MvPolynomial.eval v (rePoly P) = 0 ∧ MvPolynomial.eval v (imPoly P) = 0 := by
  rw [eval_complex_split] at h
  constructor
  · have hre := congrArg Complex.re h
    simpa using hre
  · have him := congrArg Complex.im h
    simpa using him

/-! ### 2. Exact triangular ordinary-to-Euler & inversion-shift algebra -/

/-- Signed Stirling numbers of the first kind s(k, j), satisfying
    z^k ∂_z^k = ∑_{j=0}^k s(k, j) θ_z^j with unit diagonal s(k, k) = 1. -/
def stirling1 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | k + 1, j + 1 => stirling1 k j - (k : ℤ) * stirling1 k (j + 1)

theorem stirling1_diag (k : ℕ) : stirling1 k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ a b, a < b → stirling1 a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b =>
          simp only [stirling1, iha b (by omega), iha (b + 1) (by omega), mul_zero, sub_self]
    simp [stirling1, ih, hgt k (k + 1) (Nat.lt_succ_self k)]

theorem stirling1_gt (a b : ℕ) (h : a < b) : stirling1 a b = 0 := by
  induction a generalizing b with
  | zero => cases b with | zero => omega | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [stirling1, ih b (by omega), ih (b + 1) (by omega), mul_zero, sub_self]

/-- Exact ordinary-to-Euler matrix entries:
    Under z = 1/x and G(1/x) = -b₁ x H(x),
    G^(k)(1/x) = x^k * (z^k G^(k))(1/x)
               = x^k * ∑_{m=0}^k s(k, m) * (-1)^{m+1} b₁ x ∑_{j=0}^m binom(m, j) (θ_x^j H)(x)
               = b₁ x^{k+1} * ∑_{j=0}^k T(k, j) (θ_x^j H)(x),
    where T is lower triangular with nonzero diagonal T(k, k) = (-1)^{k+1}. -/
def transEntry (k j : ℕ) : ℝ :=
  ∑ m ∈ range (k + 1), (stirling1 k m : ℝ) * ((-1 : ℝ) ^ (m + 1)) * (m.choose j : ℝ)

theorem transEntry_gt {k j : ℕ} (h : k < j) : transEntry k j = 0 := by
  unfold transEntry
  apply sum_eq_zero
  intro m hm
  have hmj : m < j := lt_of_lt_of_le (mem_range.mp hm) h
  rw [Nat.choose_eq_zero_of_lt hmj, Nat.cast_zero, mul_zero]

theorem transEntry_diag (k : ℕ) : transEntry k k = (-1 : ℝ) ^ (k + 1) := by
  unfold transEntry
  rw [sum_eq_single k]
  · simp [stirling1_diag]
  · intro m hm hne
    have hmk : m < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hm)) hne
    rw [Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self k)) h

/-- A lower-triangular linear map with diagonal (-1)^{k+1} is injective on Fin (r+1) → ℝ. -/
theorem trans_injective (r : ℕ) (u v : Fin (r + 1) → ℝ)
    (h : ∀ k : Fin (r + 1),
      (∑ j : Fin (r + 1), transEntry k.val j.val * u j) =
      (∑ j : Fin (r + 1), transEntry k.val j.val * v j)) : u = v := by
  funext k
  obtain ⟨k, hk⟩ := k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hEq := h ⟨k, hk⟩
    have hdiff : ∑ j : Fin (r + 1), transEntry k j.val * (u j - v j) = 0 := by
      simp_rw [mul_sub, sum_sub_distrib]
      linarith
    have hsingle : ∑ j : Fin (r + 1), transEntry k j.val * (u j - v j) =
        transEntry k k * (u ⟨k, hk⟩ - v ⟨k, hk⟩) := by
      rw [sum_eq_single ⟨k, hk⟩]
      · intro j _ hne
        by_cases hlt : j.val < k
        · have hj := ih j.val hlt (lt_trans hlt hk)
          have : u j = v j := by
            have : j = ⟨j.val, lt_trans hlt hk⟩ := Fin.ext rfl
            rw [this]; exact hj
          rw [this, sub_self, mul_zero]
        · have hgt : k < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (fun e => hne (Fin.ext e.symm))
          rw [transEntry_gt hgt, zero_mul]
      · intro hnot; exact absurd (mem_univ _) hnot
    rw [hsingle, transEntry_diag] at hdiff
    have hne : (-1 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsub : u ⟨k, hk⟩ - v ⟨k, hk⟩ = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
    linarith

/-- Any lower-triangular linear map with nonzero diagonal is also surjective on Fin (r+1) → ℝ. -/
theorem trans_surjective (r : ℕ) (w : Fin (r + 1) → ℝ) :
    ∃ u : Fin (r + 1) → ℝ, ∀ k : Fin (r + 1),
      ∑ j : Fin (r + 1), transEntry k.val j.val * u j = w k := by
  have hrec : ∀ n : ℕ, n ≤ r + 1 →
      ∃ u : Fin (r + 1) → ℝ, ∀ k : Fin (r + 1), k.val < n →
        ∑ j : Fin (r + 1), transEntry k.val j.val * u j = w k := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => 0, fun _ hk => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨u₀, hu₀⟩ := ih (by omega)
      let kn : Fin (r + 1) := ⟨n, by omega⟩
      let S : ℝ := ∑ j ∈ univ.filter (fun j : Fin (r + 1) => j.val < n),
        transEntry n j.val * u₀ j
      let val : ℝ := (-1 : ℝ) ^ (n + 1) * (w kn - S)
      let u : Fin (r + 1) → ℝ := fun j => if j.val < n then u₀ j else if j = kn then val else 0
      refine ⟨u, fun k hk => ?_⟩
      by_cases hlt : k.val < n
      · have hsame : ∑ j : Fin (r + 1), transEntry k.val j.val * u j =
            ∑ j : Fin (r + 1), transEntry k.val j.val * u₀ j := by
          apply sum_congr rfl
          intro j _
          by_cases hj : j.val < n
          · simp [u, hj]
          · have hgt : k.val < j.val := by omega
            rw [transEntry_gt hgt, zero_mul, zero_mul]
        rw [hsame]
        exact hu₀ k hlt
      · have hkeq : k = kn := Fin.ext (by dsimp [kn]; omega)
        subst hkeq
        have hsplit : ∑ j : Fin (r + 1), transEntry n j.val * u j =
            S + transEntry n n * val := by
          have h1 := (sum_filter_add_sum_filter_not (univ : Finset (Fin (r + 1)))
            (fun j => j.val < n) (fun j => transEntry n j.val * u j)).symm
          rw [h1]
          congr 1
          · apply sum_congr rfl
            intro j hj
            simp [u, (mem_filter.mp hj).2]
          · rw [sum_eq_single kn]
            · simp [u, kn]
            · intro j hj hne
              have hge : ¬(j.val < n) := (mem_filter.mp hj).2
              have hgt : n < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hge)
                (fun e => hne (Fin.ext e.symm))
              rw [transEntry_gt hgt, zero_mul]
            · intro hnot
              exact absurd (mem_filter.mpr ⟨mem_univ kn, by simp [kn]⟩) hnot
        rw [hsplit, transEntry_diag]
        dsimp [val]
        have hsq : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          S + (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * (w kn - S))
              = S + ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) * (w kn - S) := by ring
          _ = w kn := by rw [hsq, one_mul]; ring
  obtain ⟨u, hu⟩ := hrec (r + 1) le_rfl
  exact ⟨u, fun k => hu k k.isLt⟩

/-- Clearing denominators in z = 1/x and substituting G^(k)(1/x) = b₁ x^{k+1} ∑ T(k,j) θ^j H:
    given any polynomial P(z, Y₀, ..., Yᵣ) ∈ ℝ[z, Y], define its pulled-back polynomial
    Q(x, W₀, ..., Wᵣ) ∈ ℝ[x, W] of denominator power D ≥ deg_z P. -/
def pullbackPoly (r D : ℕ) (b₁ : ℝ) (P : MvPolynomial (Option (Fin (r + 1))) ℝ) :
    MvPolynomial (Option (Fin (r + 1))) ℝ :=
  ∑ m ∈ P.support,
    MvPolynomial.C (P.coeff m) *
      (MvPolynomial.X none) ^ (D - m none) *
      ∏ k : Fin (r + 1),
        (MvPolynomial.C b₁ * (MvPolynomial.X none) ^ (k.val + 1) *
          ∑ j : Fin (r + 1), MvPolynomial.C (transEntry k.val j.val) * MvPolynomial.X (some j)) ^
          (m (some k))

theorem pullbackPoly_eval (r D : ℕ) (b₁ : ℝ)
    (P : MvPolynomial (Option (Fin (r + 1))) ℝ)
    (hD : ∀ m ∈ P.support, m none ≤ D)
    (x₀ : ℝ) (hx₀ : x₀ ≠ 0) (W : Fin (r + 1) → ℝ) :
    MvPolynomial.eval (Option.elim' x₀ W) (pullbackPoly r D b₁ P) =
      x₀ ^ D * MvPolynomial.eval
        (Option.elim' x₀⁻¹ (fun k : Fin (r + 1) =>
          b₁ * x₀ ^ (k.val + 1) * ∑ j : Fin (r + 1), transEntry k.val j.val * W j)) P := by
  unfold pullbackPoly
  conv_rhs => rw [MvPolynomial.as_sum P]
  simp only [map_sum, map_mul, map_pow, map_prod, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Option.elim'_none, Option.elim'_some, MvPolynomial.eval_monomial]
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have hpow : x₀ ^ (D - m none) = x₀ ^ D * (x₀⁻¹) ^ (m none) := by
    have hle : m none ≤ D := hD m hm
    have hadd : D - m none + m none = D := Nat.sub_add_cancel hle
    have hne : x₀ ^ (m none) ≠ 0 := pow_ne_zero _ hx₀
    rw [inv_pow]
    apply (eq_mul_inv_iff_mul_eq₀ hne).mpr
    rw [← pow_add, hadd]
  have hprod : (m.prod fun a e =>
      (Option.elim' x₀⁻¹ (fun k : Fin (r + 1) =>
        b₁ * x₀ ^ (k.val + 1) * ∑ j : Fin (r + 1), transEntry k.val j.val * W j) a) ^ e) =
      (x₀⁻¹) ^ (m none) * ∏ k : Fin (r + 1),
        (b₁ * x₀ ^ (k.val + 1) * ∑ j : Fin (r + 1), transEntry k.val j.val * W j) ^ (m (some k)) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
    rfl
  rw [hprod, hpow]
  ring

/-- Nonzeroness preservation: if P ∈ ℝ[z, Y₀, ..., Yᵣ] is nonzero and b₁ ≠ 0,
    then its pulled-back polynomial Q ∈ ℝ[x, W₀, ..., Wᵣ] is ALSO nonzero! -/
theorem pullbackPoly_ne_zero (r D : ℕ) (b₁ : ℝ) (hb₁ : b₁ ≠ 0)
    (P : MvPolynomial (Option (Fin (r + 1))) ℝ) (hP : P ≠ 0)
    (hD : ∀ m ∈ P.support, m none ≤ D) :
    pullbackPoly r D b₁ P ≠ 0 := by
  -- Find a real point (z₀, Y₀) with z₀ ≠ 0 where P(z₀, Y₀) ≠ 0:
  -- Multiply P by X_none so any non-root has z₀ ≠ 0!
  let P' : MvPolynomial (Option (Fin (r + 1))) ℝ := MvPolynomial.X none * P
  have hP' : P' ≠ 0 := by
    intro h0
    apply hP
    ext m
    have hc := congrArg (MvPolynomial.coeff (m + Finsupp.single none 1)) h0
    dsimp [P'] at hc
    rw [mul_comm, MvPolynomial.coeff_mul_X'] at hc
    have hmem : (none : Option (Fin (r + 1))) ∈ (m + Finsupp.single none 1).support := by
      simp [Finsupp.mem_support_iff]
    rw [if_pos hmem, add_tsub_cancel_right] at hc
    rw [MvPolynomial.coeff_zero]
    exact hc
  obtain ⟨v, hv⟩ := exists_real_eval_ne_zero P' hP'
  simp only [P', map_mul, MvPolynomial.eval_X] at hv
  have hz₀ : v none ≠ 0 := left_ne_zero_of_mul hv
  have hPv : MvPolynomial.eval v P ≠ 0 := right_ne_zero_of_mul hv
  let x₀ : ℝ := (v none)⁻¹
  have hx₀ : x₀ ≠ 0 := inv_ne_zero hz₀
  let target : Fin (r + 1) → ℝ := fun k => v (some k) / (b₁ * x₀ ^ (k.val + 1))
  obtain ⟨W, hW⟩ := trans_surjective r target
  intro hQ0
  have hev := pullbackPoly_eval r D b₁ P hD x₀ hx₀ W
  rw [hQ0, map_zero] at hev
  have harg : Option.elim' x₀⁻¹ (fun k : Fin (r + 1) =>
      b₁ * x₀ ^ (k.val + 1) * ∑ j : Fin (r + 1), transEntry k.val j.val * W j) = v := by
    funext u
    cases u with
    | none => simp [x₀]
    | some k =>
      simp only [Option.elim'_some, hW k, target]
      have hne : b₁ * x₀ ^ (k.val + 1) ≠ 0 := mul_ne_zero hb₁ (pow_ne_zero _ hx₀)
      exact mul_div_cancel₀ _ hne
  rw [harg] at hev
  exact mul_ne_zero (pow_ne_zero D hx₀) hPv hev.symm

/-- Top-level complex algebraic ODE separation theorem on the negative real axis:
    Under ONLY (μ, limits, up, low), NO nonzero complex algebraic ODE polynomial
    P ∈ ℂ[z, Y₀, ..., Yᵣ] can vanish on (1/x_k, G(1/x_k), G'(1/x_k), ..., G^(r)(1/x_k))
    for all negative-axis sample points x_k = -1/(k+1). -/
theorem no_complex_ode_samples (r : ℕ)
    (t P₀ R : ℝ) (ht : 0 < t) (lt : t < 1) (hP₀ : 0 < P₀) (hR : 0 < R)
    (μ : ℕ → Spectrum) (limits : ordinary_limits μ)
    (up : ∀ m : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ l ≥ N, invMoment (μ l) (2 * m) ≤ C)
    (low : ∀ m ≥ 3, ∀ᶠ l in atTop,
      Nonempty (Witness148.Board t P₀ R (invMoment (μ l) (2 * m)) m)) :
    ∃ (b₁ : ℝ) (g : Fin (r + 1) → DataSeq), 0 < b₁ ∧
      Tendsto (fun l => invMoment (μ l) 1) atTop (𝓝 b₁) ∧
      (∀ i k, Tendsto (fun l => Isotropic148.obs (μ l) i.val 0 k) atTop (𝓝 (g i k))) ∧
      ∀ P : MvPolynomial (Option (Fin (r + 1))) ℂ, P ≠ 0 →
        ∃ k : ℕ,
          let z_k : ℂ := ((x k)⁻¹ : ℝ)
          let Gderiv (j : Fin (r + 1)) : ℂ :=
            ((b₁ * (x k) ^ (j.val + 1) *
              ∑ m : Fin (r + 1), transEntry j.val m.val * (g m k / b₁) : ℝ) : ℂ)
          MvPolynomial.eval (Option.elim' z_k Gderiv) P ≠ 0 := by
  obtain ⟨b₁, g, hb₁, hnorm, hsamples, hsep⟩ :=
    separation_mvpoly t P₀ R ht lt hP₀ hR μ limits up low
      (fun i : Fin (r + 1) => i.val) Fin.val_injective
  refine ⟨b₁, g, hb₁, hnorm, hsamples, ?_⟩
  intro P hP
  rcases complex_nonzero_split P hP with hre | him
  · let D : ℕ := (rePoly P).support.sup (fun m => m none)
    have hD : ∀ m ∈ (rePoly P).support, m none ≤ D :=
      fun m hm => Finset.le_sup (f := fun m : Option (Fin (r + 1)) →₀ ℕ => m none) hm
    let Q := pullbackPoly r D b₁ (rePoly P)
    have hQ : Q ≠ 0 := pullbackPoly_ne_zero r D b₁ hb₁.ne' (rePoly P) hre hD
    obtain ⟨k, hk⟩ := hsep Q hQ
    refine ⟨k, fun h0 => hk ?_⟩
    have hxne : x k ≠ 0 := Isotropic148.xne k
    let vk : Option (Fin (r + 1)) → ℝ :=
      Option.elim' (x k)⁻¹ (fun j : Fin (r + 1) =>
        b₁ * (x k) ^ (j.val + 1) * ∑ m : Fin (r + 1), transEntry j.val m.val * (g m k / b₁))
    have hfun : (fun a => (vk a : ℂ)) =
        Option.elim' (((x k)⁻¹ : ℝ) : ℂ) (fun j : Fin (r + 1) =>
        ((b₁ * (x k) ^ (j.val + 1) * ∑ m : Fin (r + 1), transEntry j.val m.val * (g m k / b₁) : ℝ) : ℂ)) :=
      funext fun u => by cases u <;> rfl
    have hreal := (complex_vanish_implies_real P vk (by rw [hfun]; exact h0)).1
    rw [pullbackPoly_eval r D b₁ (rePoly P) hD (x k) hxne (fun m => g m k / b₁)]
    exact mul_eq_zero_of_right _ hreal
  · let D : ℕ := (imPoly P).support.sup (fun m => m none)
    have hD : ∀ m ∈ (imPoly P).support, m none ≤ D :=
      fun m hm => Finset.le_sup (f := fun m : Option (Fin (r + 1)) →₀ ℕ => m none) hm
    let Q := pullbackPoly r D b₁ (imPoly P)
    have hQ : Q ≠ 0 := pullbackPoly_ne_zero r D b₁ hb₁.ne' (imPoly P) him hD
    obtain ⟨k, hk⟩ := hsep Q hQ
    refine ⟨k, fun h0 => hk ?_⟩
    have hxne : x k ≠ 0 := Isotropic148.xne k
    let vk : Option (Fin (r + 1)) → ℝ :=
      Option.elim' (x k)⁻¹ (fun j : Fin (r + 1) =>
        b₁ * (x k) ^ (j.val + 1) * ∑ m : Fin (r + 1), transEntry j.val m.val * (g m k / b₁))
    have hfun : (fun a => (vk a : ℂ)) =
        Option.elim' (((x k)⁻¹ : ℝ) : ℂ) (fun j : Fin (r + 1) =>
        ((b₁ * (x k) ^ (j.val + 1) * ∑ m : Fin (r + 1), transEntry j.val m.val * (g m k / b₁) : ℝ) : ℂ)) :=
      funext fun u => by cases u <;> rfl
    have himag := (complex_vanish_implies_real P vk (by rw [hfun]; exact h0)).2
    rw [pullbackPoly_eval r D b₁ (imPoly P) hD (x k) hxne (fun m => g m k / b₁)]
    exact mul_eq_zero_of_right _ himag

#print axioms complex_nonzero_split
#print axioms pullbackPoly_ne_zero
#print axioms no_complex_ode_samples
end
end DiffTransform148
