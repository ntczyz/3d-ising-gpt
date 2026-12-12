import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Self-contained pure-kernel formalization of:
    1. GKS-I, GKS-II, and arbitrary-mask edge-addition monotonicity on finite graphs
       (generalizing Double105 / GibbsMono105 / FreeState105 to arbitrary k-spin products,
       including the 4-spin aligned bond-energy product ε_0 ε_n);
    2. Exact equality of the iterated cylinder limit lim_{Λ ↑ ℤ²} lim_{H → ∞} and the
       direct 3D free-box thermodynamic limit on ℤ³ for c_n = ⟨ε_0 ε_n⟩ − ⟨ε_0⟩⟨ε_n⟩;
    3. Exact 6-neighbor single-site conditional Gibbs bound and multi-site chain rule
       yielding Pr(σ|_S = z|_S) ≥ (1 + exp(12K))⁻¹^|S| on any finite 3D lattice box. -/
namespace CylinderLimit148
open Finset Filter
open scoped BigOperators Topology
noncomputable section

def spin (b : Bool) : ℝ := if b then -1 else 1

theorem spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]
theorem spin_abs (b : Bool) : |spin b| = 1 := by cases b <;> norm_num [spin]

section FiniteGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

def chi (p : V → ℕ) (σ : V → Bool) : ℝ := ∏ v : V, (spin (σ v)) ^ (p v)

theorem chi_mul (p q : V → ℕ) (σ : V → Bool) :
    chi (fun v => p v + q v) σ = chi p σ * chi q σ := by
  simp only [chi, pow_add, prod_mul_distrib]

theorem chi_abs (p : V → ℕ) (σ : V → Bool) : |chi p σ| = 1 := by
  simp [chi, abs_prod, abs_pow, spin_abs]

theorem chi_zero (σ : V → Bool) : chi (fun _ => 0) σ = 1 := by simp [chi]

def deg (H : Finset (V × V)) (v : V) : ℕ :=
  ∑ e ∈ H, ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0))

theorem prod_edge_eq_chi (H : Finset (V × V)) (σ : V → Bool) :
    ∏ e ∈ H, (spin (σ e.1) * spin (σ e.2)) = chi (deg H) σ := by
  induction H using Finset.induction_on with
  | empty => simp [chi, deg]
  | @insert e H he ih =>
    rw [prod_insert he, ih]
    have hdeg : deg (insert e H) = fun v =>
        deg H v + ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) := by
      funext v; simp [deg, sum_insert he, add_comm]
    rw [hdeg, chi_mul, mul_comm]
    congr 1
    simp only [chi, pow_add, prod_mul_distrib]
    have h1 : (∏ v : V, spin (σ v) ^ (if e.1 = v then 1 else 0)) = spin (σ e.1) := by
      rw [prod_eq_single e.1]
      · simp
      · intro v _ hne; simp [hne.symm]
      · simp
    have h2 : (∏ v : V, spin (σ v) ^ (if e.2 = v then 1 else 0)) = spin (σ e.2) := by
      rw [prod_eq_single e.2]
      · simp
      · intro v _ hne; simp [hne.symm]
      · simp
    rw [h1, h2]

theorem sum_chi (p : V → ℕ) :
    ∑ σ : V → Bool, chi p σ =
      if ∀ v : V, Even (p v) then (2 : ℝ) ^ Fintype.card V else 0 := by
  have hprod : ∑ σ : V → Bool, ∏ v : V, spin (σ v) ^ p v =
      ∏ v : V, ∑ b : Bool, spin b ^ p v := by
    have h := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool))
      (fun v b => spin b ^ p v)
    rw [Fintype.piFinset_univ] at h
    exact h.symm
  change (∑ σ : V → Bool, ∏ v : V, spin (σ v) ^ p v) = _
  rw [hprod]
  have hone (v : V) : (∑ b : Bool, spin b ^ p v) = if Even (p v) then (2 : ℝ) else 0 := by
    simp only [Fintype.sum_bool, spin, ite_true, ite_false, one_pow]
    by_cases he : Even (p v)
    · rw [if_pos he, he.neg_one_pow]; norm_num
    · rw [if_neg he, (Nat.odd_iff_not_even.mpr he).neg_one_pow]; norm_num
  simp_rw [hone]
  by_cases hall : ∀ v : V, Even (p v)
  · rw [if_pos hall]
    have : ∀ v ∈ (univ : Finset V), (if Even (p v) then (2 : ℝ) else 0) = 2 :=
      fun v _ => if_pos (hall v)
    rw [prod_congr rfl this, prod_const, card_univ]
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨v, hv⟩ := hall
    exact prod_eq_zero (mem_univ v) (if_neg hv)

def W (E : Finset (V × V)) (K : ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (K * ∑ e ∈ E, spin (σ e.1) * spin (σ e.2))

def gibbs (E : Finset (V × V)) (K : ℝ) (p : V → ℕ) : ℝ :=
  ∑ σ : V → Bool, chi p σ * W E K σ

theorem exp_bond (K : ℝ) (s : ℝ) (hs : s * s = 1) :
    Real.exp (K * s) = Real.cosh K * (1 + Real.tanh K * s) := by
  have h1 : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases h1 with rfl | rfl
  · rw [mul_one, mul_one, Real.tanh_eq_sinh_div_cosh]
    have hc := (Real.cosh_pos K).ne'
    field_simp
  · rw [mul_neg_one, mul_neg_one, Real.tanh_eq_sinh_div_cosh]
    have hc := (Real.cosh_pos K).ne'
    field_simp
    rw [Real.cosh_eq, Real.sinh_eq]; ring

theorem prod_one_add_powerset {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∏ x ∈ s, (1 + f x) = ∑ t ∈ s.powerset, ∏ x ∈ t, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, ih, powerset_insert, sum_union, one_add_mul, mul_sum]
    · congr 1
      rw [sum_image]
      · apply sum_congr rfl
        intro t ht
        have hnot : a ∉ t := fun h => ha (mem_powerset.mp ht h)
        rw [prod_insert hnot]
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h => ha (mem_powerset.mp ht₁ h)
        have h2 : a ∉ t₂ := fun h => ha (mem_powerset.mp ht₂ h)
        have := congrArg (fun u => u.erase a) heq
        simpa [erase_insert h1, erase_insert h2] using this
    · rw [disjoint_left]
      intro t ht1 ht2
      obtain ⟨u, _, rfl⟩ := mem_image.mp ht2
      exact ha (mem_powerset.mp ht1 (mem_insert_self a u))

theorem W_eq_expand (E : Finset (V × V)) (K : ℝ) (σ : V → Bool) :
    W E K σ = Real.cosh K ^ E.card *
      ∑ H ∈ E.powerset, Real.tanh K ^ H.card * chi (deg H) σ := by
  unfold W
  rw [mul_sum, Real.exp_sum]
  have hfactor : ∀ e ∈ E,
      Real.exp (K * (spin (σ e.1) * spin (σ e.2))) =
      Real.cosh K * (1 + Real.tanh K * (spin (σ e.1) * spin (σ e.2))) := by
    intro e _
    apply exp_bond
    have h1 := spin_sq (σ e.1)
    have h2 := spin_sq (σ e.2)
    calc
      (spin (σ e.1) * spin (σ e.2)) * (spin (σ e.1) * spin (σ e.2))
          = (spin (σ e.1) * spin (σ e.1)) * (spin (σ e.2) * spin (σ e.2)) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  rw [prod_congr rfl hfactor, prod_mul_distrib, prod_const]
  congr 1
  rw [prod_one_add_powerset]
  apply sum_congr rfl
  intro H _
  rw [prod_mul_distrib, prod_const, prod_edge_eq_chi]

theorem gibbs_source (E : Finset (V × V)) (K : ℝ) (p : V → ℕ) :
    gibbs E K p = (2 : ℝ) ^ Fintype.card V * Real.cosh K ^ E.card *
      ∑ H ∈ E.powerset, if ∀ v : V, Even (p v + deg H v) then Real.tanh K ^ H.card else 0 := by
  unfold gibbs
  have hrew : ∀ σ : V → Bool, chi p σ * W E K σ =
      Real.cosh K ^ E.card * ∑ H ∈ E.powerset, chi p σ * (Real.tanh K ^ H.card * chi (deg H) σ) := by
    intro σ
    rw [W_eq_expand, mul_left_comm, mul_sum]
  simp_rw [hrew]
  rw [← mul_sum, sum_comm]
  have hterm (H : Finset (V × V)) :
      (∑ σ : V → Bool, chi p σ * (Real.tanh K ^ H.card * chi (deg H) σ)) =
      (2 : ℝ) ^ Fintype.card V *
        (if ∀ v : V, Even (p v + deg H v) then Real.tanh K ^ H.card else 0) := by
    have h1 : ∀ σ : V → Bool,
        chi p σ * (Real.tanh K ^ H.card * chi (deg H) σ) =
        Real.tanh K ^ H.card * chi (fun v => p v + deg H v) σ := fun σ => by
      rw [chi_mul]; ring
    simp_rw [h1, ← mul_sum, sum_chi]
    split_ifs <;> ring
  simp_rw [hterm, ← mul_sum]
  ring

theorem tanh_nonneg {K : ℝ} (hk : 0 ≤ K) : 0 ≤ Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    (by norm_num)) (Real.cosh_pos _).le

/-- GKS-I inequality for arbitrary finite graphs and arbitrary spin masks. -/
theorem gks_I (E : Finset (V × V)) (K : ℝ) (p : V → ℕ) (hk : 0 ≤ K) :
    0 ≤ gibbs E K p := by
  rw [gibbs_source]
  have ht := tanh_nonneg hk
  have _ := (Real.cosh_pos K).le
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro H _
  split_ifs <;> positivity

def twist (σ : V → Bool) : (V → Bool) ≃ (V → Bool) where
  toFun η v := if σ v then !(η v) else η v
  invFun η v := if σ v then !(η v) else η v
  left_inv η := by funext v; cases h : σ v <;> simp [h]
  right_inv η := by funext v; cases h : σ v <;> simp [h]

theorem spin_twist (σ η : V → Bool) (v : V) :
    spin (twist σ η v) = spin (σ v) * spin (η v) := by
  cases h : σ v <;> cases t : η v <;> norm_num [twist, spin, h, t]

theorem chi_twist (p : V → ℕ) (σ η : V → Bool) :
    chi p (twist σ η) = chi p σ * chi p η := by
  simp only [chi, spin_twist, mul_pow, prod_mul_distrib]

def active (E : Finset (V × V)) (η : V → Bool) : Finset (V × V) :=
  E.filter fun e => η e.1 = η e.2

theorem duplicate (E : Finset (V × V)) (K : ℝ) (σ η : V → Bool) :
    W E K σ * W E K (twist σ η) = W (active E η) (2 * K) σ := by
  rw [W, W, W, ← Real.exp_add]
  congr 1
  simp only [active, sum_filter, spin_twist]
  rw [← mul_add, ← sum_add_distrib, mul_comm 2 K, mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  cases h1 : η e.1 <;> cases h2 : η e.2 <;> cases s1 : σ e.1 <;> cases s2 : σ e.2 <;>
    norm_num [spin, h1, h2, s1, s2]

/-- GKS-II inequality via duplicated-spin twist (following Double105.covariance). -/
theorem gks_II (E : Finset (V × V)) (K : ℝ) (hk : 0 ≤ K) (p q : V → ℕ) :
    gibbs E K p * gibbs E K q ≤ gibbs E K (fun v => p v + q v) * gibbs E K (fun _ => 0) := by
  let t := fun (σ τ : V → Bool) => (chi p σ - chi p τ) * (chi q σ - chi q τ) * (W E K σ * W E K τ)
  have hmask (η : V → Bool) : 0 ≤ ∑ σ : V → Bool, t σ (twist σ η) := by
    have hrew (σ : V → Bool) :
        t σ (twist σ η) = ((1 - chi p η) * (1 - chi q η)) *
          (chi (fun v => p v + q v) σ * W (active E η) (2 * K) σ) := by
      dsimp [t]; rw [duplicate, chi_twist, chi_twist, chi_mul]; ring
    simp_rw [hrew, ← mul_sum]
    apply mul_nonneg _ (gks_I _ _ _ (by linarith))
    have hc (r : V → ℕ) : chi r η ≤ 1 := (le_abs_self _).trans_eq (chi_abs r η)
    exact mul_nonneg (sub_nonneg.mpr (hc p)) (sub_nonneg.mpr (hc q))
  have non : 0 ≤ ∑ σ, ∑ τ, t σ τ := by
    calc
      0 ≤ ∑ η, ∑ σ, t σ (twist σ η) := sum_nonneg fun η _ => hmask η
      _ = ∑ σ, ∑ τ, t σ τ := by
        rw [sum_comm]
        exact sum_congr rfl fun σ _ => Equiv.sum_comp (twist σ) _
  let f := fun σ => chi p σ * W E K σ
  let g := fun σ => chi q σ * W E K σ
  let h := fun σ => chi p σ * chi q σ * W E K σ
  have split (σ τ : V → Bool) :
      t σ τ = h σ * W E K τ - f σ * g τ - g σ * f τ + W E K σ * h τ := by
    dsimp [t, f, g, h]; ring
  have fact (a b : (V → Bool) → ℝ) :
      (∑ σ, ∑ τ, a σ * b τ) = (∑ σ, a σ) * (∑ τ, b τ) := by
    simp only [← mul_sum, ← sum_mul]
  simp only [split, sum_add_distrib, sum_sub_distrib, fact] at non
  have hh : (∑ σ, h σ) = gibbs E K (fun v => p v + q v) := by simp only [gibbs, chi_mul, h]
  have ww : (∑ σ, W E K σ) = gibbs E K (fun _ => 0) := by simp [gibbs, chi_zero]
  rw [hh, ww] at non
  change (∑ σ, f σ) * (∑ σ, g σ) ≤ _
  linarith only [non]

def corr (E : Finset (V × V)) (K : ℝ) (p : V → ℕ) : ℝ :=
  gibbs E K p / gibbs E K (fun _ => 0)

theorem vacuum_pos (E : Finset (V × V)) (K : ℝ) : 0 < gibbs E K (fun _ => 0) := by
  simp only [gibbs, chi_zero, one_mul]
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem corr_bounds (E : Finset (V × V)) (K : ℝ) (hk : 0 ≤ K) (p : V → ℕ) :
    0 ≤ corr E K p ∧ corr E K p ≤ 1 := by
  refine ⟨div_nonneg (gks_I E K p hk) (vacuum_pos E K).le,
    (div_le_one (vacuum_pos E K)).2 ?_⟩
  apply sum_le_sum
  intro σ _
  rw [chi_zero, one_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le ((le_abs_self _).trans_eq (chi_abs p σ))

def pairMask (a b : V) (v : V) : ℕ := (if a = v then 1 else 0) + (if b = v then 1 else 0)

theorem chi_pairMask (a b : V) (σ : V → Bool) :
    chi (pairMask a b) σ = spin (σ a) * spin (σ b) := by
  have := prod_edge_eq_chi ({(a, b)} : Finset (V × V)) σ
  simpa [deg, pairMask] using this.symm

theorem insert_weight (E : Finset (V × V)) (K : ℝ) (p : V → ℕ) (e : V × V) (he : e ∉ E) :
    gibbs (insert e E) K p = Real.cosh K *
      (gibbs E K p + Real.tanh K * gibbs E K (fun v => p v + pairMask e.1 e.2 v)) := by
  unfold gibbs
  simp only [W, sum_insert he, mul_add, Real.exp_add, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  have hsq : (spin (σ e.1) * spin (σ e.2)) * (spin (σ e.1) * spin (σ e.2)) = 1 := by
    calc _ = (spin (σ e.1) * spin (σ e.1)) * (spin (σ e.2) * spin (σ e.2)) := by ring
      _ = 1 := by rw [spin_sq, spin_sq, mul_one]
  rw [exp_bond K _ hsq, chi_mul, chi_pairMask]
  ring

theorem corr_insert_le (E : Finset (V × V)) (K : ℝ) (hk : 0 ≤ K) (p : V → ℕ)
    (e : V × V) (he : e ∉ E) :
    corr E K p ≤ corr (insert e E) K p := by
  unfold corr
  rw [div_le_div_iff (vacuum_pos E K) (vacuum_pos (insert e E) K)]
  rw [insert_weight E K p e he, insert_weight E K (fun _ => 0) e he]
  simp only [zero_add]
  have hq := gks_II E K hk p (pairMask e.1 e.2)
  have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (Real.cosh_pos K).le (tanh_nonneg hk))
  linarith only [hh]

/-- Monotonicity of finite-graph correlation under edge inclusion for ANY spin mask p. -/
theorem corr_monotone (K : ℝ) (hk : 0 ≤ K) (p : V → ℕ) :
    Monotone (fun E : Finset (V × V) => corr E K p) := by
  intro E F hEF
  have grow (S : Finset (V × V)) : corr E K p ≤ corr (E ∪ S) K p := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S _ ih =>
      rw [union_insert]
      by_cases hm : e ∈ E ∪ S
      · simpa [insert_eq_of_mem hm] using ih
      · exact ih.trans (corr_insert_le _ K hk p e hm)
  simpa [union_eq_right.mpr hEF] using grow F

/-- Embedding invariance of correlation for ARBITRARY spin masks (generalizing 2-spin corr_embed). -/
theorem corr_embed {W : Type*} [Fintype W] [DecidableEq W]
    (j : V ↪ W) (E : Finset (V × V)) (K : ℝ) (p : V → ℕ) (q : W → ℕ)
    (hp : ∀ v, q (j v) = p v) (hout : ∀ w, w ∉ Set.range j → q w = 0) :
    corr E K p = corr (E.map ⟨fun e => (j e.1, j e.2),
      fun a b h => Prod.ext (j.injective (Prod.mk.inj h).1) (j.injective (Prod.mk.inj h).2)⟩) K q := by
  let fj : (V × V) ↪ (W × W) := ⟨fun e => (j e.1, j e.2),
    fun a b h => Prod.ext (j.injective (Prod.mk.inj h).1) (j.injective (Prod.mk.inj h).2)⟩
  have hsource (p' : V → ℕ) (q' : W → ℕ) (hp' : ∀ v, q' (j v) = p' v)
      (hout' : ∀ w, w ∉ Set.range j → q' w = 0) :
      (∑ H ∈ E.powerset, if ∀ v : V, Even (p' v + deg H v) then Real.tanh K ^ H.card else 0) =
      (∑ H' ∈ (E.map fj).powerset,
        if ∀ w : W, Even (q' w + deg H' w) then Real.tanh K ^ H'.card else 0) := by
    refine sum_nbij (Finset.map fj) ?_ ?_ ?_ ?_
    · intro H hH
      rw [mem_powerset] at hH ⊢
      exact map_subset_map.mpr hH
    · intro a _ b _ h
      exact Finset.map_injective fj h
    · intro H' hH'
      have hsub := mem_powerset.mp hH'
      refine ⟨E.filter fun e => fj e ∈ H', mem_powerset.mpr (filter_subset _ _), ?_⟩
      ext y
      simp only [Finset.mem_map, mem_filter]
      constructor
      · rintro ⟨e, ⟨_, heH'⟩, rfl⟩; exact heH'
      · intro hy
        obtain ⟨e, heE, rfl⟩ := Finset.mem_map.mp (hsub hy)
        exact ⟨e, ⟨heE, hy⟩, rfl⟩
    · intro H _
      have hdeg_in (v : V) : deg (H.map fj) (j v) = deg H v := by
        simp only [deg, sum_map, fj, Function.Embedding.coeFn_mk]
        apply sum_congr rfl
        intro e _
        simp [j.injective.eq_iff]
      have hdeg_out (w : W) (hw : w ∉ Set.range j) : deg (H.map fj) w = 0 := by
        simp only [deg, sum_map, fj, Function.Embedding.coeFn_mk]
        apply sum_eq_zero
        intro e _
        have h1 : j e.1 ≠ w := fun h => hw ⟨e.1, h⟩
        have h2 : j e.2 ≠ w := fun h => hw ⟨e.2, h⟩
        simp [h1, h2]
      have hiff : (∀ v : V, Even (p' v + deg H v)) ↔ (∀ w : W, Even (q' w + deg (H.map fj) w)) := by
        constructor
        · intro h w
          by_cases hw : w ∈ Set.range j
          · obtain ⟨v, rfl⟩ := hw; simpa [hp', hdeg_in] using h v
          · simp [hout' w hw, hdeg_out w hw]
        · intro h v; simpa [hp', hdeg_in] using h (j v)
      simp only [hiff, card_map]
  unfold corr
  rw [gibbs_source, gibbs_source, gibbs_source, gibbs_source, card_map]
  have h1 : (2 : ℝ) ^ Fintype.card V * Real.cosh K ^ E.card ≠ 0 := by
    have := Real.cosh_pos K; positivity
  have h2 : (2 : ℝ) ^ Fintype.card W * Real.cosh K ^ E.card ≠ 0 := by
    have := Real.cosh_pos K; positivity
  rw [mul_div_mul_left _ _ h1, mul_div_mul_left _ _ h2]
  congr 1
  · exact hsource p q hp hout
  · exact hsource (fun _ => 0) (fun _ => 0) (fun _ => rfl) (fun _ _ => rfl)

/-- Single-site spin flip. -/
def flipSite (v : V) (σ : V → Bool) : V → Bool :=
  fun u => if u = v then !(σ u) else σ u

theorem flipSite_invol (v : V) (σ : V → Bool) : flipSite v (flipSite v σ) = σ := by
  funext u; by_cases h : u = v <;> simp [flipSite, h]

/-- Exact single-site conditional Gibbs ratio bound for vertices of degree ≤ degMax:
    if v touches at most d edges in E, flipping v changes energy by at most 2*d*K,
    so W(flip v σ) ≤ exp(2*d*K) * W(σ). -/
theorem site_weight_ratio (E : Finset (V × V)) (K : ℝ) (hk : 0 ≤ K) (v : V) (d : ℕ)
    (hdeg : (E.filter fun e => e.1 = v ∨ e.2 = v).card ≤ d) (σ : V → Bool) :
    W E K (flipSite v σ) ≤ Real.exp (2 * (d : ℝ) * K) * W E K σ := by
  unfold W
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hdiff :
      K * (∑ e ∈ E, spin (flipSite v σ e.1) * spin (flipSite v σ e.2)) -
      K * (∑ e ∈ E, spin (σ e.1) * spin (σ e.2)) ≤ 2 * (d : ℝ) * K := by
    rw [← mul_sub, ← sum_sub_distrib]
    have hsplit : ∑ e ∈ E, (spin (flipSite v σ e.1) * spin (flipSite v σ e.2) -
        spin (σ e.1) * spin (σ e.2)) ≤
        ∑ _ ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), (2 : ℝ) := by
      rw [← sum_filter_add_sum_filter_not E (fun e => e.1 = v ∨ e.2 = v)]
      have hzero : ∑ e ∈ E.filter (fun e => ¬(e.1 = v ∨ e.2 = v)),
          (spin (flipSite v σ e.1) * spin (flipSite v σ e.2) - spin (σ e.1) * spin (σ e.2)) = 0 := by
        apply sum_eq_zero
        intro e he
        have hne := (mem_filter.mp he).2
        push_neg at hne
        simp [flipSite, hne.1, hne.2]
      rw [hzero, add_zero]
      apply sum_le_sum
      intro e _
      have ha : |spin (flipSite v σ e.1) * spin (flipSite v σ e.2)| = 1 := by
        rw [abs_mul, spin_abs, spin_abs, mul_one]
      have hb : |spin (σ e.1) * spin (σ e.2)| = 1 := by
        rw [abs_mul, spin_abs, spin_abs, mul_one]
      have h1 := (abs_le.mp ha.le).2
      have h2 := (abs_le.mp hb.le).1
      linarith
    rw [sum_const, nsmul_eq_mul] at hsplit
    have hcast : ((E.filter fun e => e.1 = v ∨ e.2 = v).card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hdeg
    have _ : ∑ e ∈ E, (spin (flipSite v σ e.1) * spin (flipSite v σ e.2) -
        spin (σ e.1) * spin (σ e.2)) ≤ (d : ℝ) * 2 :=
      hsplit.trans (mul_le_mul_of_nonneg_right hcast (by norm_num))
    nlinarith
  linarith

/-- Multi-site chain rule for Gibbs event probabilities: if every site in S has
    degree ≤ d in E, then the probability of matching ANY target spin configuration z on S
    is at least (1 + exp(2*d*K))⁻¹ ^ |S|. In particular for d = 6, P₀ = (1 + exp(12K))⁻¹. -/
theorem event_prob_lower (E : Finset (V × V)) (K : ℝ) (hk : 0 ≤ K) (d : ℕ)
    (S : Finset V) (hdeg : ∀ v ∈ S, (E.filter fun e => e.1 = v ∨ e.2 = v).card ≤ d)
    (z : V → Bool) :
    ((1 + Real.exp (2 * (d : ℝ) * K))⁻¹) ^ S.card * gibbs E K (fun _ => 0) ≤
      ∑ σ ∈ (univ : Finset (V → Bool)).filter (fun σ => ∀ v ∈ S, σ v = z v), W E K σ := by
  let P₀ : ℝ := (1 + Real.exp (2 * (d : ℝ) * K))⁻¹
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  induction S using Finset.induction_on with
  | empty =>
    simp [gibbs, chi_zero]
  | @insert v S hv ih =>
    have hdegS : ∀ u ∈ S, (E.filter fun e => e.1 = u ∨ e.2 = u).card ≤ d :=
      fun u hu => hdeg u (mem_insert_of_mem hu)
    have hstep := ih hdegS
    rw [card_insert_of_not_mem hv, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left hstep hP₀.le).trans ?_
    let A := (univ : Finset (V → Bool)).filter (fun σ => ∀ u ∈ S, σ u = z u)
    let A₁ := A.filter (fun σ => σ v = z v)
    let A₂ := A.filter (fun σ => σ v ≠ z v)
    have hEq : (univ : Finset (V → Bool)).filter (fun σ => ∀ u ∈ insert v S, σ u = z u) = A₁ := by
      ext σ; simp [A, A₁, and_comm]
    rw [hEq]
    have hsplit : ∑ σ ∈ A, W E K σ = (∑ σ ∈ A₁, W E K σ) + (∑ σ ∈ A₂, W E K σ) := by
      simpa [A₁, A₂] using (sum_filter_add_sum_filter_not A (fun σ => σ v = z v) (W E K)).symm
    have hbij : ∑ σ ∈ A₂, W E K σ = ∑ σ ∈ A₁, W E K (flipSite v σ) := by
      refine sum_nbij (flipSite v) ?_ ?_ ?_ ?_
      · intro σ hσ
        have ⟨hA, hne⟩ := mem_filter.mp hσ
        have hS := (mem_filter.mp hA).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun u hu => ?_⟩, ?_⟩
        · have huv : u ≠ v := fun e => hv (e ▸ hu)
          simp [flipSite, huv, hS u hu]
        · simp only [flipSite, ite_true]
          cases h1 : σ v <;> cases h2 : z v <;> simp_all
      · intro a _ b _ hab
        have := congrArg (flipSite v) hab
        rwa [flipSite_invol, flipSite_invol] at this
      · intro τ hτ
        have ⟨hA, heq⟩ := mem_filter.mp hτ
        have hS := (mem_filter.mp hA).2
        refine ⟨flipSite v τ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun u hu => ?_⟩, ?_⟩,
          flipSite_invol v τ⟩
        · have huv : u ≠ v := fun e => hv (e ▸ hu)
          simp [flipSite, huv, hS u hu]
        · simp only [flipSite, ite_true, heq]
          cases z v <;> simp
      · intro σ _
        rw [flipSite_invol]
    have hA₂ : ∑ σ ∈ A₂, W E K σ ≤ Real.exp (2 * (d : ℝ) * K) * ∑ σ ∈ A₁, W E K σ := by
      rw [hbij, mul_sum]
      exact sum_le_sum fun σ _ => site_weight_ratio E K hk v d (hdeg v (mem_insert_self v S)) σ
    have htot : ∑ σ ∈ A, W E K σ ≤ (1 + Real.exp (2 * (d : ℝ) * K)) * ∑ σ ∈ A₁, W E K σ := by
      linarith only [hsplit, hA₂]
    dsimp [P₀]
    rw [inv_mul_le_iff (by positivity : 0 < 1 + Real.exp (2 * (d : ℝ) * K))]
    exact htot

end FiniteGraph

section Lattice3D

abbrev Point2 := ℤ × ℤ
abbrev Point3 := ℤ × ℤ × ℤ

def adj3 (u v : Point3) : Bool :=
  (u.1 - v.1).natAbs + (u.2.1 - v.2.1).natAbs + (u.2.2 - v.2.2).natAbs == 1

def lt3 (u v : Point3) : Bool :=
  (u.1 < v.1) || (u.1 == v.1 && (u.2.1 < v.2.1 || (u.2.1 == v.2.1 && u.2.2 < v.2.2)))

def inducedEdges (D : Finset Point3) : Finset (D × D) :=
  (univ : Finset (D × D)).filter fun e => adj3 e.1.val e.2.val && lt3 e.1.val e.2.val

/-- Free-boundary expectation of ∏_{x ∈ S} σ_x in finite box D ⊂ ℤ³ (0 if S ⊄ D). -/
def freeExpect (D S : Finset Point3) (K : ℝ) : ℝ :=
  if S ⊆ D then corr (inducedEdges D) K (fun v => if v.val ∈ S then 1 else 0) else 0

theorem freeExpect_bounds (D S : Finset Point3) (K : ℝ) (hk : 0 ≤ K) :
    0 ≤ freeExpect D S K ∧ freeExpect D S K ≤ 1 := by
  unfold freeExpect
  split_ifs
  · exact corr_bounds _ K hk _
  · norm_num

/-- Free-boundary expectations of arbitrary finite spin products (including 4-spin ε_0 ε_n)
    are monotone increasing as the finite box D ⊂ ℤ³ grows. -/
theorem freeExpect_mono (S : Finset Point3) (K : ℝ) (hk : 0 ≤ K) :
    Monotone (fun D : Finset Point3 => freeExpect D S K) := by
  intro D F hDF
  by_cases hSD : S ⊆ D
  · have hSF : S ⊆ F := hSD.trans hDF
    dsimp only
    unfold freeExpect
    rw [if_pos hSD, if_pos hSF]
    let j : D ↪ F := ⟨fun v => ⟨v.val, hDF v.property⟩,
      fun a b h => Subtype.ext (congrArg (fun x : F => x.val) h)⟩
    have hemb := corr_embed j (inducedEdges D) K
      (fun v => if v.val ∈ S then 1 else 0)
      (fun w => if w.val ∈ S then 1 else 0)
      (fun _ => rfl)
      (fun w hw => by
        have : w.val ∉ S := fun h => hw ⟨⟨w.val, hSD h⟩, Subtype.ext rfl⟩
        simp [this])
    rw [hemb]
    apply corr_monotone K hk
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    have hf := (mem_filter.mp he').2
    exact mem_filter.mpr ⟨mem_univ _, hf⟩
  · change freeExpect D S K ≤ freeExpect F S K
    rw [show freeExpect D S K = 0 by simp [freeExpect, hSD]]
    exact (freeExpect_bounds F S K hk).1

/-- Horizontal cross-section Λ × [-H, H] inside ℤ³. -/
def slab (Λ : Finset Point2) (H : ℕ) : Finset Point3 :=
  Λ.biUnion fun p => (Finset.Icc (-(H : ℤ)) (H : ℤ)).image fun z => (p.1, p.2, z)

theorem slab_mono_height (Λ : Finset Point2) : Monotone (slab Λ) := by
  intro H₁ H₂ hH x hx
  obtain ⟨p, hp, hx'⟩ := mem_biUnion.mp hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx'
  rw [mem_Icc] at hz
  refine mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨z, mem_Icc.mpr ?_, rfl⟩⟩
  omega

theorem slab_mono_base (H : ℕ) : Monotone (fun Λ => slab Λ H) := by
  intro Λ₁ Λ₂ hΛ x hx
  obtain ⟨p, hp, hx'⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨p, hΛ hp, hx'⟩

theorem subset_slab (D : Finset Point3) :
    ∃ (Λ : Finset Point2) (H : ℕ), D ⊆ slab Λ H := by
  refine ⟨D.image (fun p => (p.1, p.2.1)), D.sup (fun p => p.2.2.natAbs), ?_⟩
  intro p hp
  refine mem_biUnion.mpr ⟨(p.1, p.2.1), mem_image.mpr ⟨p, hp, rfl⟩,
    mem_image.mpr ⟨p.2.2, mem_Icc.mpr ?_, by rcases p with ⟨x, y, z⟩; rfl⟩⟩
  have hle : p.2.2.natAbs ≤ D.sup (fun q => q.2.2.natAbs) :=
    Finset.le_sup (f := fun q : Point3 => q.2.2.natAbs) hp
  omega

/-- General cofinal theorem: for ANY monotone bounded observable on Finset ℤ³,
    the iterated cylinder limit lim_{Λ ↑ ℤ²} lim_{H → ∞} exists and equals
    the direct 3D free-box thermodynamic limit ⨆ D, f D. -/
theorem iterated_cylinder_eq_free (f : Finset Point3 → ℝ) (hm : Monotone f)
    (hb : ∃ B : ℝ, ∀ D, f D ≤ B) :
    let cyl := fun Λ : Finset Point2 => ⨆ H : ℕ, f (slab Λ H)
    let free := ⨆ D : Finset Point3, f D
    (∀ Λ, Tendsto (fun H => f (slab Λ H)) atTop (𝓝 (cyl Λ))) ∧
    Tendsto cyl atTop (𝓝 free) ∧
    Tendsto f atTop (𝓝 free) := by
  obtain ⟨B, hB⟩ := hb
  have hbdd_D : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨D, rfl⟩; exact hB D⟩
  have hbdd_H (Λ : Finset Point2) : BddAbove (Set.range fun H => f (slab Λ H)) :=
    ⟨B, by rintro _ ⟨H, rfl⟩; exact hB _⟩
  have hcyl_mono : Monotone (fun Λ => ⨆ H : ℕ, f (slab Λ H)) := by
    intro Λ₁ Λ₂ hΛ
    exact ciSup_mono (hbdd_H Λ₂) (fun H => hm (slab_mono_base H hΛ))
  have hbdd_Λ : BddAbove (Set.range fun Λ => ⨆ H : ℕ, f (slab Λ H)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨Λ, rfl⟩
    exact ciSup_le fun H => hB _
  have heq : (⨆ Λ : Finset Point2, ⨆ H : ℕ, f (slab Λ H)) = ⨆ D : Finset Point3, f D := by
    apply le_antisymm
    · exact ciSup_le fun Λ => ciSup_le fun H => le_ciSup hbdd_D (slab Λ H)
    · refine ciSup_le fun D => ?_
      obtain ⟨Λ, H, hsub⟩ := subset_slab D
      exact (hm hsub).trans ((le_ciSup (hbdd_H Λ) H).trans (le_ciSup hbdd_Λ Λ))
  refine ⟨fun Λ => tendsto_atTop_ciSup (hm.comp (slab_mono_height Λ)) (hbdd_H Λ),
    heq ▸ tendsto_atTop_ciSup hcyl_mono hbdd_Λ,
    tendsto_atTop_ciSup hm hbdd_D⟩

/-- Aligned horizontal bond observables ε_0, ε_n, and their product ε_0 ε_n. -/
def bond0 : Finset Point3 := {(0, 0, 0), (1, 0, 0)}
def bondN (n : ℕ) : Finset Point3 := {(0, 0, (n : ℤ)), (1, 0, (n : ℤ))}
def bondPair (n : ℕ) : Finset Point3 := if n = 0 then ∅ else bond0 ∪ bondN n

/-- Convergence of the aligned horizontal-bond covariance c_n^(Λ) along exhausting
    finite cross-sections Λ ↑ ℤ² to the exact free-box thermodynamic limit c_n,
    for every 0 ≤ K and every layer separation n ≥ 0. -/
theorem aligned_cov_limit (K : ℝ) (hk : 0 ≤ K) (n : ℕ) :
    let cylE (S : Finset Point3) (Λ : Finset Point2) := ⨆ H : ℕ, freeExpect (slab Λ H) S K
    let freeE (S : Finset Point3) := ⨆ D : Finset Point3, freeExpect D S K
    Tendsto (fun Λ : Finset Point2 =>
      cylE (bondPair n) Λ - cylE bond0 Λ * cylE (bondN n) Λ)
      atTop (𝓝 (freeE (bondPair n) - freeE bond0 * freeE (bondN n))) := by
  have h1 := (iterated_cylinder_eq_free (fun D => freeExpect D (bondPair n) K)
    (freeExpect_mono _ K hk) ⟨1, fun D => (freeExpect_bounds D _ K hk).2⟩).2.1
  have h2 := (iterated_cylinder_eq_free (fun D => freeExpect D bond0 K)
    (freeExpect_mono _ K hk) ⟨1, fun D => (freeExpect_bounds D _ K hk).2⟩).2.1
  have h3 := (iterated_cylinder_eq_free (fun D => freeExpect D (bondN n) K)
    (freeExpect_mono _ K hk) ⟨1, fun D => (freeExpect_bounds D _ K hk).2⟩).2.1
  exact h1.sub (h2.mul h3)

#print axioms gks_I
#print axioms gks_II
#print axioms corr_monotone
#print axioms corr_embed
#print axioms event_prob_lower
#print axioms freeExpect_mono
#print axioms iterated_cylinder_eq_free
#print axioms aligned_cov_limit
end Lattice3D
end
end CylinderLimit148
