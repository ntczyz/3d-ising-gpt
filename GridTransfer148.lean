import Tile148
import Witness148
import RibFill148

/-! Concrete finite-grid transfer-matrix bridge for Part I:
    1. Walsh diagonalization and strict positive definiteness of V(t);
    2. Exact conjugation identity (T/α)^{-m} q = (D^{1/2} O_m D^{-1/2} - μ) Ω cancelling α^m;
    3. Exact Perron eigenvector flip-ratio bounds R₀^|F| ≤ η(σ^F)/η(σ) ≤ R₀^{-|F|};
    4. Exact one-step matrix conjugation of Pauli operators χ_S P_F under both V(t) and D = boltzmann(q, E);
    5. Cross-section-uniform even-order inverse-moment upper bound independent of |Λ| and α. -/
namespace GridTransfer148
open Tile148 Finset
open scoped BigOperators Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### 1. Walsh basis, diagonalization of V(t), and positive definiteness -/

def walsh (S : Finset I) (σ : Config I) : ℝ := ∏ i ∈ S, spin (σ i)

theorem walsh_sq (S : Finset I) (σ : Config I) : walsh S σ * walsh S σ = 1 := by
  unfold walsh
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  cases σ i <;> norm_num [spin]

theorem walsh_abs (S : Finset I) (σ : Config I) : |walsh S σ| = 1 := by
  unfold walsh
  rw [abs_prod]
  apply prod_eq_one
  intro i _
  cases σ i <;> norm_num [spin]

theorem walsh_mul_symmDiff (S T : Finset I) (σ : Config I) :
    walsh S σ * walsh T σ = walsh (symmDiff S T) σ := by
  have hrew (A : Finset I) : walsh A σ = ∏ i : I, if i ∈ A then spin (σ i) else 1 := by
    unfold walsh; rw [← prod_filter, filter_mem_eq_inter, univ_inter]
  rw [hrew S, hrew T, hrew (symmDiff S T), ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [Finset.mem_symmDiff]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
  cases σ i <;> norm_num [spin]

theorem one_site_walsh (t : ℝ) (s : Bool) (x : Bool) :
    (∑ y : Bool, Tile148.edge t x y * (if s then spin y else 1)) =
      (if s then t * spin x else 1) := by
  cases s <;> cases x <;> norm_num [Fintype.sum_bool, Tile148.edge, spin] <;> ring

/-- Exact Walsh eigenfunction identity: V(t) χ_S = t^{|S|} χ_S. -/
theorem V_mulVec_walsh (t : ℝ) (S : Finset I) (σ : Config I) :
    (V t).mulVec (walsh S) σ = t ^ S.card * walsh S σ := by
  simp only [Matrix.mulVec, Matrix.dotProduct, V, Matrix.of_apply, walsh]
  have hrew (τ : Config I) :
      (∏ i : I, Tile148.edge t (σ i) (τ i)) * (∏ i ∈ S, spin (τ i)) =
      ∏ i : I, Tile148.edge t (σ i) (τ i) * (if i ∈ S then spin (τ i) else 1) := by
    rw [prod_mul_distrib]
    congr 1
    rw [← prod_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [hrew]
  have hprod := Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i y => Tile148.edge t (σ i) y * (if i ∈ S then spin y else 1))
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod]
  have heval : ∀ i : I,
      (∑ y : Bool, Tile148.edge t (σ i) y * (if i ∈ S then spin y else 1)) =
      (if i ∈ S then t else 1) * (if i ∈ S then spin (σ i) else 1) := by
    intro i
    by_cases hi : i ∈ S
    · simpa [hi] using one_site_walsh t true (σ i)
    · simpa [hi] using one_site_walsh t false (σ i)
  simp_rw [heval, prod_mul_distrib]
  congr 1
  · rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]
  · rw [← prod_filter, filter_mem_eq_inter, univ_inter]

theorem walsh_orthog (S T : Finset I) :
    ∑ σ : Config I, walsh S σ * walsh T σ =
      if S = T then (2 : ℝ) ^ Fintype.card I else 0 := by
  have hrew (σ : Config I) :
      walsh S σ * walsh T σ =
      ∏ i : I, (if i ∈ S then spin (σ i) else 1) * (if i ∈ T then spin (σ i) else 1) := by
    rw [prod_mul_distrib, ← prod_filter, ← prod_filter, filter_mem_eq_inter,
        filter_mem_eq_inter, univ_inter, univ_inter]; rfl
  simp_rw [hrew]
  have hprod := Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i b => (if i ∈ S then spin b else 1) * (if i ∈ T then spin b else 1))
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod]
  have h1 (i : I) :
      (∑ b : Bool, (if i ∈ S then spin b else 1) * (if i ∈ T then spin b else 1)) =
      if (i ∈ S ↔ i ∈ T) then (2 : ℝ) else 0 := by
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      (simp [hs, ht, Fintype.sum_bool, spin]; try norm_num)
  simp_rw [h1]
  by_cases hST : S = T
  · subst hST
    simp [prod_const]
  · rw [if_neg hST]
    have hne : ∃ i : I, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra hall
      push_neg at hall
      exact hST (Finset.ext hall)
    obtain ⟨i, hi⟩ := hne
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem prod_add_powerset {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ) :
    ∏ x ∈ s, (f x + g x) =
      ∑ t ∈ s.powerset, (∏ x ∈ s \ t, f x) * (∏ x ∈ t, g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, ih, powerset_insert, sum_union, add_mul, mul_sum, mul_sum]
    · congr 1
      · apply sum_congr rfl
        intro t ht
        have hnot : a ∉ t := fun h => ha (mem_powerset.mp ht h)
        have hsd : insert a s \ t = insert a (s \ t) := insert_sdiff_of_not_mem _ hnot
        rw [hsd, prod_insert (fun h => ha (mem_sdiff.mp h).1), mul_assoc]
      · rw [sum_image]
        · apply sum_congr rfl
          intro t ht
          have hnot : a ∉ t := fun h => ha (mem_powerset.mp ht h)
          have hsd : insert a s \ insert a t = s \ t := by
            ext x; simp only [mem_sdiff, mem_insert]
            by_cases hx : x = a
            · subst hx; simp [ha]
            · simp [hx]
          rw [hsd, prod_insert hnot]
          ring
        · intro t₁ ht₁ t₂ ht₂ heq
          have h1 : a ∉ t₁ := fun h => ha (mem_powerset.mp ht₁ h)
          have h2 : a ∉ t₂ := fun h => ha (mem_powerset.mp ht₂ h)
          simpa [erase_insert h1, erase_insert h2] using congrArg (fun u => u.erase a) heq
    · rw [disjoint_left]
      intro t ht1 ht2
      obtain ⟨u, _, rfl⟩ := mem_image.mp ht2
      exact ha (mem_powerset.mp ht1 (mem_insert_self a u))

theorem walsh_expand (v : Config I → ℝ) (σ : Config I) :
    ((2 : ℝ) ^ Fintype.card I) * v σ =
      ∑ S : Finset I, (∑ τ : Config I, v τ * walsh S τ) * walsh S σ := by
  have hsum : ∑ S : Finset I, (∑ τ : Config I, v τ * walsh S τ) * walsh S σ =
      ∑ τ : Config I, v τ * (∑ S : Finset I, walsh S τ * walsh S σ) := by
    simp_rw [sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  rw [hsum]
  have hdual (τ : Config I) :
      ∑ S : Finset I, walsh S τ * walsh S σ =
        if τ = σ then (2 : ℝ) ^ Fintype.card I else 0 := by
    have hprod : ∏ i : I, (1 + spin (τ i) * spin (σ i)) =
        ∑ S : Finset I, walsh S τ * walsh S σ := by
      have hp := prod_add_powerset (univ : Finset I) (fun _ => (1 : ℝ)) (fun i => spin (τ i) * spin (σ i))
      simp only [prod_const_one, one_mul, powerset_univ] at hp
      rw [hp]
      apply sum_congr rfl
      intro S _
      unfold walsh
      rw [prod_mul_distrib]
    rw [← hprod]
    by_cases hts : τ = σ
    · subst hts
      have heach : ∀ i : I, 1 + spin (τ i) * spin (τ i) = 2 := fun i => by
        cases τ i <;> norm_num [spin]
      simp [heach, prod_const]
    · rw [if_neg hts]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hts
      refine prod_eq_zero (mem_univ i) ?_
      cases h1 : τ i <;> cases h2 : σ i <;> simp_all [spin]
  simp_rw [hdual]
  simp [mul_comm]

/-- Spectral quadratic form of V(t): strictly positive definite for all t > 0. -/
theorem V_quadratic_walsh (t : ℝ) (v : Config I → ℝ) :
    ((2 : ℝ) ^ Fintype.card I) * (∑ σ : Config I, ∑ τ : Config I, v σ * V t σ τ * v τ) =
      ∑ S : Finset I, t ^ S.card * (∑ σ : Config I, v σ * walsh S σ) ^ 2 := by
  have hL : ∀ S : Finset I,
      t ^ S.card * (∑ σ : Config I, v σ * walsh S σ) ^ 2 =
      (∑ σ : Config I, v σ * walsh S σ) * (∑ τ : Config I, v τ * ((V t).mulVec (walsh S) τ)) := by
    intro S
    have h1 : ∀ τ : Config I, v τ * (V t).mulVec (walsh S) τ = t ^ S.card * (v τ * walsh S τ) := by
      intro τ; rw [V_mulVec_walsh]; ring
    simp_rw [h1, ← mul_sum]
    ring
  simp_rw [hL]
  have hRHS :
      ∑ S : Finset I, (∑ σ, v σ * walsh S σ) * (∑ τ, v τ * (V t).mulVec (walsh S) τ) =
      ∑ σ : Config I, ∑ τ : Config I, v σ *
        (∑ ρ : Config I, V t τ ρ * (∑ S : Finset I, walsh S σ * walsh S ρ)) * v τ := by
    simp_rw [Matrix.mulVec, Matrix.dotProduct, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro σ _
    rw [sum_comm]
    apply sum_congr rfl
    intro τ _
    rw [sum_comm]
    rw [sum_mul]
    apply sum_congr rfl
    intro ρ _
    rw [sum_mul]
    apply sum_congr rfl
    intro S _
    ring
  rw [hRHS, mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [mul_sum]
  apply sum_congr rfl
  intro τ _
  have hinner :
      ∑ ρ : Config I, V t τ ρ * (∑ S : Finset I, walsh S σ * walsh S ρ) =
      ((2 : ℝ) ^ Fintype.card I) * V t σ τ := by
    have h1 := walsh_expand (fun ρ => V t τ ρ) σ
    have h2 : V t τ σ = V t σ τ := by
      have := congrArg (fun M : Matrix (Config I) (Config I) ℝ => M σ τ) (V_symm (I := I) t)
      simpa using this
    rw [← h2, h1]
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro ρ _
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    ring
  rw [hinner]
  ring

theorem V_pos_def (t : ℝ) (ht : 0 < t) (v : Config I → ℝ) (hv : ∃ σ, v σ ≠ 0) :
    0 < ∑ σ : Config I, ∑ τ : Config I, v σ * V t σ τ * v τ := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Fintype.card I := by positivity
  apply pos_of_mul_pos_right _ hpow.le
  rw [V_quadratic_walsh]
  obtain ⟨σ₀, hσ₀⟩ := hv
  have hne : ∃ S : Finset I, ∑ σ : Config I, v σ * walsh S σ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hex := walsh_expand v σ₀
    simp_rw [hall, zero_mul, sum_const_zero] at hex
    exact mul_ne_zero hpow.ne' hσ₀ hex
  obtain ⟨S₀, hS₀⟩ := hne
  have hposS₀ : 0 < t ^ S₀.card * (∑ σ : Config I, v σ * walsh S₀ σ) ^ 2 :=
    mul_pos (pow_pos ht _) (sq_pos_of_ne_zero hS₀)
  exact lt_of_lt_of_le hposS₀ (single_le_sum (f := fun S : Finset I =>
    t ^ S.card * (∑ σ : Config I, v σ * walsh S σ) ^ 2)
    (fun S _ => mul_nonneg (pow_nonneg ht.le _) (sq_nonneg _)) (mem_univ S₀))

/-! ### 2. Exact conjugation identity cancelling α^m -/

theorem inv_conj_identity (t α μ : ℝ) (ht : t ≠ 0) (hα : α ≠ 0)
    (d η : Config I → ℝ) (hd : ∀ σ, 0 < d σ) (hη : ∀ σ, 0 < η σ)
    (χ : Config I → ℝ)
    (heig : (V t * Matrix.diagonal d).mulVec η = α • η) (m : ℕ) :
    let L := V t * Matrix.diagonal d
    let L_inv := Matrix.diagonal (fun σ => (d σ)⁻¹) * V t⁻¹
    let Dhalf := Matrix.diagonal (fun σ => Real.sqrt (d σ))
    let Dhalf_inv := Matrix.diagonal (fun σ => (Real.sqrt (d σ))⁻¹)
    let T_inv := Dhalf * L_inv * Dhalf_inv
    let Ω := fun σ => Real.sqrt (d σ) * η σ
    let O_m := L_inv ^ m * Matrix.diagonal χ * L ^ m
    ((α • T_inv) ^ m).mulVec (fun σ => (χ σ - μ) * Ω σ) =
      fun σ => ((O_m.mulVec η) σ / η σ - μ) * Ω σ := by
  intro L L_inv Dhalf Dhalf_inv T_inv Ω O_m
  have hD_cancel : Dhalf_inv * Dhalf = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext σ τ
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split
    · rename_i h; subst h; exact inv_mul_cancel (Real.sqrt_pos.mpr (hd σ)).ne'
    · rfl
  have hD_cancel' : Dhalf * Dhalf_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext σ τ
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split
    · rename_i h; subst h; exact mul_inv_cancel (Real.sqrt_pos.mpr (hd σ)).ne'
    · rfl
  have hL_pow : ∀ k : ℕ, (L ^ k).mulVec η = (α ^ k) • η := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ', mul_comm]
  have hLinv_eig : L_inv.mulVec η = α⁻¹ • η := by
    have hinv : L_inv * L = 1 := full_inverse t ht d (fun σ => (hd σ).ne')
    have h1 : (L_inv * L).mulVec η = (1 : Matrix (Config I) (Config I) ℝ).mulVec η :=
      congrArg (fun M => M.mulVec η) hinv
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul] at h1
    have h2 : α⁻¹ • (α • L_inv.mulVec η) = α⁻¹ • η := congrArg (fun v => α⁻¹ • v) h1
    rw [smul_smul, inv_mul_cancel hα, one_smul] at h2
    exact h2
  have hT_pow : ∀ k : ℕ, T_inv ^ k = Dhalf * L_inv ^ k * Dhalf_inv := by
    intro k
    induction k with
    | zero => simp [hD_cancel']
    | succ k ih =>
      rw [pow_succ, ih]
      change Dhalf * L_inv ^ k * Dhalf_inv * (Dhalf * L_inv * Dhalf_inv) = _
      calc
        Dhalf * L_inv ^ k * Dhalf_inv * (Dhalf * L_inv * Dhalf_inv)
            = Dhalf * L_inv ^ k * ((Dhalf_inv * Dhalf) * L_inv) * Dhalf_inv := by
              simp only [Matrix.mul_assoc]
        _ = Dhalf * (L_inv ^ k * L_inv) * Dhalf_inv := by
              rw [hD_cancel, one_mul]; simp only [Matrix.mul_assoc]
        _ = Dhalf * L_inv ^ (k + 1) * Dhalf_inv := by rw [← pow_succ]
  have hαT_pow : (α • T_inv) ^ m = (α ^ m) • (Dhalf * L_inv ^ m * Dhalf_inv) := by
    rw [smul_pow, hT_pow]
  have h1 : (fun σ => (χ σ - μ) * Ω σ) = (fun σ => χ σ * Ω σ) - μ • Ω := by
    funext σ; simp [sub_mul]
  rw [hαT_pow, h1, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec_assoc,
      Matrix.smul_mulVec_assoc]
  have hpart1 : (α ^ m) • (Dhalf * L_inv ^ m * Dhalf_inv).mulVec (fun σ => χ σ * Ω σ) =
      fun σ => (O_m.mulVec η) σ / η σ * Ω σ := by
    have hstep1 : Dhalf_inv.mulVec (fun σ => χ σ * Ω σ) = (Matrix.diagonal χ).mulVec η := by
      funext σ
      simp only [Dhalf_inv, Ω, Matrix.mulVec_diagonal]
      have hsq := (Real.sqrt_pos.mpr (hd σ)).ne'
      field_simp
      ring
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep1]
    have hαη : (α ^ m) • (L_inv ^ m).mulVec ((Matrix.diagonal χ).mulVec η) = O_m.mulVec η := by
      dsimp only [O_m]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL_pow m, Matrix.mulVec_smul,
          Matrix.mulVec_smul]
    rw [← Matrix.mulVec_smul, hαη]
    funext σ
    simp only [Dhalf, Ω, Matrix.mulVec_diagonal]
    have hηne := (hη σ).ne'
    field_simp
    ring
  have hpart2 : (α ^ m) • (Dhalf * L_inv ^ m * Dhalf_inv).mulVec Ω = Ω := by
    have hstep1 : Dhalf_inv.mulVec Ω = η := by
      funext σ
      simp only [Dhalf_inv, Ω, Matrix.mulVec_diagonal]
      exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hd σ)).ne' _
    have hLinv_pow : ∀ k : ℕ, (L_inv ^ k).mulVec η = (α⁻¹ ^ k) • η := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hLinv_eig, smul_smul, pow_succ', mul_comm]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep1, hLinv_pow m, Matrix.mulVec_smul,
        smul_smul, ← mul_pow, mul_inv_cancel hα, one_pow, one_smul]
    funext σ
    simp [Dhalf, Ω, Matrix.mulVec_diagonal]
  rw [hpart1, hpart2]
  funext σ
  simp [sub_mul]

/-! ### 3. Exact Perron eigenvector flip-ratio bounds -/

def R0 (t : ℝ) : ℝ := (1 - t) / (1 + t)

theorem R0_pos {t : ℝ} (ht : 0 < t) (lt : t < 1) : 0 < R0 t := by
  unfold R0
  exact div_pos (by linarith) (by linarith)

theorem one_site_ratio {t : ℝ} (ht : 0 < t) (lt : t < 1) (b x y : Bool) :
    (if b then R0 t else 1) * Tile148.edge t x y ≤ Tile148.edge t (if b then !x else x) y ∧
    Tile148.edge t (if b then !x else x) y ≤ (if b then (R0 t)⁻¹ else 1) * Tile148.edge t x y := by
  have h1 : 0 < 1 - t := by linarith
  have _ : 0 < 1 + t := by linarith
  cases b
  · simp [Tile148.edge]
  · cases x <;> cases y <;>
      simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Tile148.edge, spin, R0]
    · constructor
      · rw [div_mul_div_comm, div_le_div_iff (by positivity) (by positivity)]; nlinarith
      · rw [inv_div, div_mul_div_comm, div_le_div_iff (by positivity) (by positivity)]; nlinarith
    · constructor
      · rw [div_mul_div_comm, div_le_div_iff (by positivity) (by positivity)]; nlinarith
      · rw [inv_div, div_mul_div_comm, div_le_div_iff (by positivity) (by positivity)]; nlinarith
    · constructor
      · rw [div_mul_div_comm, div_le_div_iff (by positivity) (by positivity)]; nlinarith
      · rw [inv_div, div_mul_div_comm, div_le_div_iff (by positivity) (by positivity)]; nlinarith
    · constructor
      · rw [div_mul_div_comm, div_le_div_iff (by positivity) (by positivity)]; nlinarith
      · rw [inv_div, div_mul_div_comm, div_le_div_iff (by positivity) (by positivity)]; nlinarith

/-- Exact Perron eigenvector flip ratio: for any F and any σ,
    R₀^|F| η(σ) ≤ η(σ^F) ≤ R₀^{-|F|} η(σ), independent of |Λ| and α. -/
theorem eta_flip_bounds {t α : ℝ} (ht : 0 < t) (lt : t < 1) (hα : 0 < α)
    (d η : Config I → ℝ) (hd : ∀ σ, 0 ≤ d σ) (hη : ∀ σ, 0 ≤ η σ)
    (heig : (V t * Matrix.diagonal d).mulVec η = α • η)
    (F : Config I) (σ : Config I) :
    let k := (univ.filter fun i : I => F i = true).card
    R0 t ^ k * η σ ≤ η (Tile148.flip F σ) ∧
    η (Tile148.flip F σ) ≤ (R0 t)⁻¹ ^ k * η σ := by
  intro k
  have hR := R0_pos ht lt
  have hV_ratio (τ : Config I) :
      R0 t ^ k * V t σ τ ≤ V t (Tile148.flip F σ) τ ∧
      V t (Tile148.flip F σ) τ ≤ (R0 t)⁻¹ ^ k * V t σ τ := by
    have hk_lo : R0 t ^ k = ∏ i : I, if F i then R0 t else 1 := by
      rw [← prod_filter, prod_const]
    have hk_hi : (R0 t)⁻¹ ^ k = ∏ i : I, if F i then (R0 t)⁻¹ else 1 := by
      rw [← prod_filter, prod_const]
    have hedge_nn (i : I) : 0 ≤ Tile148.edge t (σ i) (τ i) := by
      cases σ i <;> cases τ i <;> simp [Tile148.edge, spin] <;> linarith
    have hedge_flip_nn (i : I) : 0 ≤ Tile148.edge t (Tile148.flip F σ i) (τ i) := by
      cases Tile148.flip F σ i <;> cases τ i <;> simp [Tile148.edge, spin] <;> linarith
    constructor
    · rw [hk_lo]; unfold V; simp only [Matrix.of_apply, ← prod_mul_distrib]
      exact prod_le_prod (fun i _ => mul_nonneg (by split <;> positivity) (hedge_nn i))
        (fun i _ => (one_site_ratio ht lt (F i) (σ i) (τ i)).1)
    · rw [hk_hi]; unfold V; simp only [Matrix.of_apply, ← prod_mul_distrib]
      exact prod_le_prod (fun i _ => hedge_flip_nn i)
        (fun i _ => (one_site_ratio ht lt (F i) (σ i) (τ i)).2)
  have heig_at (x : Config I) : ∑ τ : Config I, V t x τ * (d τ * η τ) = α * η x := by
    have h := congrFun heig x
    simpa [Matrix.mulVec, Matrix.dotProduct, Matrix.mul_diagonal, mul_assoc] using h
  constructor
  · apply le_of_mul_le_mul_left _ hα
    rw [mul_left_comm, ← heig_at σ, ← heig_at (Tile148.flip F σ), mul_sum]
    refine sum_le_sum fun τ _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hV_ratio τ).1 (mul_nonneg (hd τ) (hη τ))
  · apply le_of_mul_le_mul_left _ hα
    rw [mul_left_comm, ← heig_at σ, ← heig_at (Tile148.flip F σ), mul_sum]
    refine sum_le_sum fun τ _ => ?_
    calc
      V t (Tile148.flip F σ) τ * (d τ * η τ)
          ≤ ((R0 t)⁻¹ ^ k * V t σ τ) * (d τ * η τ) :=
        mul_le_mul_of_nonneg_right (hV_ratio τ).2 (mul_nonneg (hd τ) (hη τ))
      _ = (R0 t)⁻¹ ^ k * (V t σ τ * (d τ * η τ)) := by ring

/-! ### 4. Exact one-step Pauli operator conjugation under V and D -/

def maskOf (F : Finset I) : Config I := fun i => decide (i ∈ F)

def pauli (S F : Finset I) : Matrix (Config I) (Config I) ℝ :=
  Matrix.of fun σ τ => if τ = Tile148.flip (maskOf F) σ then walsh S σ else 0

theorem one_site_V_conj (t : ℝ) (ht : t ≠ 0) (x y : Bool) :
    (∑ r : Bool, Tile148.edge t⁻¹ x r * spin r * Tile148.edge t r y) =
      spin x * (if x = y then Witness148.stay t else Witness148.flip t) := by
  cases x <;> cases y <;>
    norm_num [Fintype.sum_bool, Tile148.edge, spin, Witness148.stay, Witness148.flip] <;>
    field_simp <;> ring

/-- Exact vertical-step conjugation on the full Boolean matrix algebra:
    V(t)⁻¹ (χ_S P_F) V(t) = ∑_{G ⊆ S} stay(t)^{|S\G|} flip(t)^{|G|} χ_S P_{F △ G}. -/
theorem V_conj_pauli (t : ℝ) (ht : t ≠ 0) (S F : Finset I) :
    V t⁻¹ * pauli S F * V t =
      ∑ G ∈ S.powerset,
        (Witness148.stay t ^ (S.card - G.card) * Witness148.flip t ^ G.card) •
          pauli S (symmDiff F G) := by
  ext σ τ
  have hLHS : ((V t⁻¹ * pauli S F * V t : Matrix (Config I) (Config I) ℝ) σ τ) =
      ∑ ρ : Config I, V t⁻¹ σ ρ * walsh S ρ * V t (Tile148.flip (maskOf F) ρ) τ := by
    simp only [Matrix.mul_apply, pauli, Matrix.of_apply]
    have hmid (ρ : Config I) :
        ∑ μ : Config I, V t⁻¹ σ ρ * (if μ = Tile148.flip (maskOf F) ρ then walsh S ρ else 0) * V t μ τ =
        V t⁻¹ σ ρ * walsh S ρ * V t (Tile148.flip (maskOf F) ρ) τ := by
      rw [sum_eq_single (Tile148.flip (maskOf F) ρ)]
      · simp
      · intro μ _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro ρ _
    exact hmid ρ
  rw [hLHS]
  let τ' : Config I := Tile148.flip (maskOf F) τ
  have hV_flip (ρ : Config I) : V t (Tile148.flip (maskOf F) ρ) τ = V t ρ τ' := by
    unfold V; simp only [Matrix.of_apply]
    apply prod_congr rfl
    intro i _
    dsimp [τ', Tile148.flip]
    by_cases hi : maskOf F i = true
    · simp only [hi, ite_true]
      cases ρ i <;> cases τ i <;> norm_num [Tile148.edge, spin]
    · simp [hi]
  simp_rw [hV_flip]
  have hfactor (ρ : Config I) :
      V t⁻¹ σ ρ * walsh S ρ * V t ρ τ' =
      ∏ i : I, Tile148.edge t⁻¹ (σ i) (ρ i) * (if i ∈ S then spin (ρ i) else 1) * Tile148.edge t (ρ i) (τ' i) := by
    unfold V walsh; simp only [Matrix.of_apply]
    rw [prod_mul_distrib, prod_mul_distrib]
    congr 1; congr 1
    rw [← prod_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [hfactor]
  have hprod := Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i r => Tile148.edge t⁻¹ (σ i) r * (if i ∈ S then spin r else 1) * Tile148.edge t r (τ' i))
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod]
  have hsite (i : I) :
      (∑ r : Bool, Tile148.edge t⁻¹ (σ i) r * (if i ∈ S then spin r else 1) * Tile148.edge t r (τ' i)) =
      if i ∈ S then spin (σ i) * (if σ i = τ' i then Witness148.stay t else Witness148.flip t)
      else if σ i = τ' i then 1 else 0 := by
    by_cases hi : i ∈ S
    · simpa [hi] using one_site_V_conj t ht (σ i) (τ' i)
    · simpa [hi, mul_one] using edge_sum t ht (σ i) (τ' i)
  simp_rw [hsite]
  let D : Finset I := univ.filter fun i => σ i ≠ τ' i
  have hmatch (G : Finset I) : (τ = Tile148.flip (maskOf (symmDiff F G)) σ) ↔ G = D := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      dsimp [D, τ', Tile148.flip, maskOf] at hi ⊢
      simp only [mem_filter, mem_univ, true_and, Finset.mem_symmDiff] at hi ⊢
      by_cases hF : i ∈ F <;> by_cases hG : i ∈ G <;> cases hσ : σ i <;> cases hτ : τ i <;>
        simp_all
    · intro h
      subst h
      funext i
      dsimp [D, τ', Tile148.flip, maskOf]
      simp only [mem_filter, mem_univ, true_and, Finset.mem_symmDiff]
      by_cases hF : i ∈ F <;> cases σ i <;> cases τ i <;> simp_all
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli, Matrix.of_apply, hmatch]
  by_cases hDS : D ⊆ S
  · rw [sum_eq_single D]
    · rw [if_pos rfl]
      have hout : ∀ i : I, i ∉ S → σ i = τ' i := by
        intro i hi
        by_contra hne
        exact hi (hDS (mem_filter.mpr ⟨mem_univ i, hne⟩))
      have hrew : (∏ i : I, if i ∈ S then spin (σ i) * (if σ i = τ' i then Witness148.stay t else Witness148.flip t)
          else if σ i = τ' i then 1 else 0) =
          ∏ i ∈ S, spin (σ i) * (if i ∈ D then Witness148.flip t else Witness148.stay t) := by
        calc
          _ = ∏ i : I, if i ∈ S then spin (σ i) * (if i ∈ D then Witness148.flip t else Witness148.stay t) else 1 := by
            apply prod_congr rfl
            intro i _
            by_cases hi : i ∈ S
            · simp only [hi, ite_true, D, mem_filter, mem_univ, true_and]
              by_cases he : σ i = τ' i <;> simp [he]
            · simp [hi, hout i hi]
          _ = ∏ i ∈ S, spin (σ i) * (if i ∈ D then Witness148.flip t else Witness148.stay t) := by
            rw [← prod_filter, filter_mem_eq_inter, univ_inter]
      rw [hrew, prod_mul_distrib]
      have hsplit : (∏ i ∈ S, if i ∈ D then Witness148.flip t else Witness148.stay t) =
          Witness148.flip t ^ D.card * Witness148.stay t ^ (S.card - D.card) := by
        rw [prod_ite, prod_const, prod_const]
        have h1 : (S.filter fun i => i ∈ D) = D := by
          ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hDS h, h⟩⟩
        have h2 : (S.filter fun i => i ∉ D) = S \ D := by ext i; simp [mem_sdiff]
        rw [h1, h2, card_sdiff hDS]
      rw [hsplit]
      unfold walsh
      ring
    · intro G _ hne; rw [if_neg hne, mul_zero]
    · intro hnot; exact absurd (mem_powerset.mpr hDS) hnot
  · have hRHS0 : ∑ G ∈ S.powerset,
        Witness148.stay t ^ (S.card - G.card) * Witness148.flip t ^ G.card *
          (if G = D then walsh S σ else 0) = 0 := by
      apply sum_eq_zero
      intro G hG
      have hne : G ≠ D := fun h => hDS (h ▸ mem_powerset.mp hG)
      rw [if_neg hne, mul_zero]
    rw [hRHS0]
    have hex : ∃ i ∈ D, i ∉ S := by
      by_contra hall; push_neg at hall; exact hDS hall
    obtain ⟨i, hiD, hiS⟩ := hex
    have hne : σ i ≠ τ' i := (mem_filter.mp hiD).2
    exact prod_eq_zero (mem_univ i) (by simp [hiS, hne])

/-- Boundary edges δF' of a flip set F' inside an edge set E. -/
def edgeBoundary (E : Finset (I × I)) (F : Finset I) : Finset (I × I) :=
  E.filter fun e => (e.1 ∈ F) ≠ (e.2 ∈ F)

/-- Odd-degree endpoints ∂A of a horizontal edge subset A. -/
def oddEnds (A : Finset (I × I)) : Finset I :=
  univ.filter fun i : I => Odd (∑ e ∈ A, ((if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0)))

theorem prod_edge_walsh (A : Finset (I × I)) (σ : Config I) :
    ∏ e ∈ A, (spin (σ e.1) * spin (σ e.2)) = walsh (oddEnds A) σ := by
  have hdeg (i : I) :
      spin (σ i) ^ (∑ e ∈ A, ((if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0))) =
      if i ∈ oddEnds A then spin (σ i) else 1 := by
    simp only [oddEnds, mem_filter, mem_univ, true_and]
    cases σ i
    · simp [spin]
    · simp only [spin, ite_true]
      by_cases ho : Odd (∑ e ∈ A, ((if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0)))
      · rw [if_pos ho, ho.neg_one_pow]
      · rw [if_neg ho, (Nat.even_iff_not_odd.mpr ho).neg_one_pow]
  have h1 : walsh (oddEnds A) σ = ∏ i : I,
      spin (σ i) ^ (∑ e ∈ A, ((if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0))) := by
    calc
      walsh (oddEnds A) σ = ∏ i : I, if i ∈ oddEnds A then spin (σ i) else 1 := by
        unfold walsh; rw [← prod_filter, filter_mem_eq_inter, univ_inter]
      _ = _ := prod_congr rfl fun i _ => (hdeg i).symm
  rw [h1]
  clear h1 hdeg
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A he ih =>
    rw [prod_insert he, ih]
    have hsplit : ∀ i : I,
        spin (σ i) ^ (∑ e' ∈ insert e A, ((if e'.1 = i then 1 else 0) + (if e'.2 = i then 1 else 0))) =
        (spin (σ i) ^ ((if e.1 = i then 1 else 0) + (if e.2 = i then 1 else 0))) *
        (spin (σ i) ^ (∑ e' ∈ A, ((if e'.1 = i then 1 else 0) + (if e'.2 = i then 1 else 0)))) := by
      intro i; rw [sum_insert he, pow_add]
    simp_rw [hsplit, prod_mul_distrib]
    congr 1
    simp_rw [pow_add, prod_mul_distrib]
    have ha : (∏ i : I, spin (σ i) ^ (if e.1 = i then 1 else 0)) = spin (σ e.1) := by
      rw [prod_eq_single e.1]; simp; intro i _ hne; simp [hne.symm]; simp
    have hb : (∏ i : I, spin (σ i) ^ (if e.2 = i then 1 else 0)) = spin (σ e.2) := by
      rw [prod_eq_single e.2]; simp; intro i _ hne; simp [hne.symm]; simp
    rw [ha, hb]

theorem one_edge_boltzmann_ratio (q t : ℝ) (hq : 0 < q)
    (htq : t = (q ^ 2 - 1) / (q ^ 2 + 1)) (x y : Bool) :
    (if x = y then q⁻¹ else q) / (if x = y then q else q⁻¹) =
      Witness148.unused t - Witness148.edge t * (spin x * spin y) := by
  have _ : q ^ 2 + 1 ≠ 0 := by positivity
  have h1t : 1 - t ^ 2 = 4 * q ^ 2 / (q ^ 2 + 1) ^ 2 := by
    rw [htq]; field_simp; ring
  have h1tp : 1 + t ^ 2 = (2 * q ^ 4 + 2) / (q ^ 2 + 1) ^ 2 := by
    rw [htq]; field_simp; ring
  have hu : Witness148.unused t = (q ^ 2 + (q ^ 2)⁻¹) / 2 := by
    unfold Witness148.unused
    rw [h1tp, h1t]
    have _ := hq.ne'
    field_simp; ring
  have he : Witness148.edge t = (q ^ 2 - (q ^ 2)⁻¹) / 2 := by
    unfold Witness148.edge
    rw [h1t, htq]
    have _ := hq.ne'
    field_simp; ring
  rw [hu, he]
  have _ := hq.ne'
  cases x <;> cases y <;> norm_num [spin] <;> field_simp <;> ring

/-- Exact horizontal-step conjugation on the full Boolean matrix algebra:
    D⁻¹ (χ_S P_F) D = ∑_{A ⊆ δF} unused(t)^{|δF\A|} (-edge(t))^{|A|} χ_{S △ ∂A} P_F. -/
theorem D_conj_pauli (q t : ℝ) (hq : 0 < q) (htq : t = (q ^ 2 - 1) / (q ^ 2 + 1))
    (E : Finset (I × I)) (S F : Finset I) :
    Matrix.diagonal (fun σ => (boltzmann q E σ)⁻¹) * pauli S F *
      Matrix.diagonal (boltzmann q E) =
      ∑ A ∈ (edgeBoundary E F).powerset,
        (Witness148.unused t ^ ((edgeBoundary E F).card - A.card) *
          (-Witness148.edge t) ^ A.card) •
          pauli (symmDiff S (oddEnds A)) F := by
  ext σ τ
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, pauli, Matrix.of_apply]
  by_cases hτ : τ = Tile148.flip (maskOf F) σ
  · subst hτ
    simp only [ite_true]
    have hratio : (boltzmann q E σ)⁻¹ * walsh S σ * boltzmann q E (Tile148.flip (maskOf F) σ) =
        walsh S σ * ∏ e ∈ edgeBoundary E F,
          (Witness148.unused t + (-Witness148.edge t) * (spin (σ e.1) * spin (σ e.2))) := by
      have hdiv : (boltzmann q E σ)⁻¹ * boltzmann q E (Tile148.flip (maskOf F) σ) =
          ∏ e ∈ edgeBoundary E F,
            (Witness148.unused t + (-Witness148.edge t) * (spin (σ e.1) * spin (σ e.2))) := by
        unfold boltzmann
        rw [← prod_inv_distrib, ← prod_mul_distrib]
        rw [← prod_filter_mul_prod_filter_not E (fun e => (e.1 ∈ F) ≠ (e.2 ∈ F))]
        have hout : ∏ e ∈ E.filter (fun e => ¬((e.1 ∈ F) ≠ (e.2 ∈ F))),
            (if σ e.1 = σ e.2 then q else q⁻¹)⁻¹ *
            (if Tile148.flip (maskOf F) σ e.1 = Tile148.flip (maskOf F) σ e.2 then q else q⁻¹) = 1 := by
          apply prod_eq_one
          intro e he
          have hsame : (e.1 ∈ F) ↔ (e.2 ∈ F) := by
            have := (mem_filter.mp he).2
            push_neg at this
            exact eq_iff_iff.mp this
          have hfeq : (Tile148.flip (maskOf F) σ e.1 = Tile148.flip (maskOf F) σ e.2) ↔
              (σ e.1 = σ e.2) := by
            dsimp [Tile148.flip, maskOf]
            by_cases h1 : e.1 ∈ F
            · have h2 : e.2 ∈ F := hsame.mp h1
              simp only [h1, h2, decide_True, ite_true]
              cases σ e.1 <;> cases σ e.2 <;> simp
            · have h2 : e.2 ∉ F := fun h => h1 (hsame.mpr h)
              simp [h1, h2]
          simp only [hfeq]
          by_cases hxy : σ e.1 = σ e.2
          · simp [hxy, hq.ne']
          · simp [hxy, hq.ne']
        rw [hout, mul_one]
        apply prod_congr rfl
        intro e he
        have hdiff : (e.1 ∈ F) ≠ (e.2 ∈ F) := (mem_filter.mp he).2
        have hflip : (Tile148.flip (maskOf F) σ e.1 = Tile148.flip (maskOf F) σ e.2) ↔
            ¬(σ e.1 = σ e.2) := by
          dsimp [Tile148.flip, maskOf]
          by_cases h1 : e.1 ∈ F
          · have h2 : e.2 ∉ F := fun h => hdiff (by simp [h1, h])
            simp only [h1, h2, decide_True, decide_False, ite_true, ite_false]
            cases σ e.1 <;> cases σ e.2 <;> simp
          · have h2 : e.2 ∈ F := by by_contra h2; exact hdiff (by simp [h1, h2])
            simp only [h1, h2, decide_True, decide_False, ite_true, ite_false]
            cases σ e.1 <;> cases σ e.2 <;> simp
        have h1 : (if Tile148.flip (maskOf F) σ e.1 = Tile148.flip (maskOf F) σ e.2 then q else q⁻¹) =
            (if σ e.1 = σ e.2 then q⁻¹ else q) := by
          by_cases hxy : σ e.1 = σ e.2
          · rw [if_pos hxy, if_neg (fun h => (hflip.mp h) hxy)]
          · rw [if_neg hxy, if_pos (hflip.mpr hxy)]
        rw [h1, ← div_eq_inv_mul, one_edge_boltzmann_ratio q t hq htq (σ e.1) (σ e.2)]
        ring
      calc
        (boltzmann q E σ)⁻¹ * walsh S σ * boltzmann q E (Tile148.flip (maskOf F) σ)
            = walsh S σ * ((boltzmann q E σ)⁻¹ * boltzmann q E (Tile148.flip (maskOf F) σ)) := by ring
        _ = _ := by rw [hdiv]
    rw [hratio, prod_add_powerset, mul_sum]
    apply sum_congr rfl
    intro A hA
    have hsub : A ⊆ edgeBoundary E F := mem_powerset.mp hA
    rw [prod_const, card_sdiff hsub, prod_mul_distrib, prod_const, prod_edge_walsh,
        ← walsh_mul_symmDiff]
    ring
  · simp [hτ]

/-! ### 5. Cross-section-uniform upper bound from operator ℓ¹ norm -/

theorem uniform_upper_from_l1 {t α μ W_tot : ℝ} (ht : 0 < t) (lt : t < 1) (hα : 0 < α)
    (N : ℕ) (hμ : |μ| ≤ 1)
    (d η Ω : Config I → ℝ) (hd : ∀ σ, 0 ≤ d σ) (hη : ∀ σ, 0 < η σ)
    (heig : (V t * Matrix.diagonal d).mulVec η = α • η)
    (hΩ_prob : ∑ σ : Config I, Ω σ ^ 2 = 1)
    (O_m : Matrix (Config I) (Config I) ℝ)
    (terms : Finset (Finset I × Finset I)) (wt : Finset I × Finset I → ℝ)
    (hexp : O_m = ∑ p ∈ terms, wt p • pauli p.1 p.2)
    (hF_size : ∀ p ∈ terms, p.2.card ≤ N)
    (hl1 : ∑ p ∈ terms, |wt p| ≤ W_tot) :
    ∑ σ : Config I, Ω σ ^ 2 * ((O_m.mulVec η) σ / η σ - μ) ^ 2 ≤
      (1 + (R0 t)⁻¹ ^ N * W_tot) ^ 2 := by
  have hR := R0_pos ht lt
  have hR1 : R0 t ≤ 1 := by
    unfold R0; rw [div_le_one (by linarith)]; linarith
  have hRinv1 : 1 ≤ (R0 t)⁻¹ := one_le_inv hR hR1
  have hpt (σ : Config I) : |(O_m.mulVec η) σ / η σ - μ| ≤ 1 + (R0 t)⁻¹ ^ N * W_tot := by
    have hpauli (p : Finset I × Finset I) :
        (pauli p.1 p.2).mulVec η σ = walsh p.1 σ * η (Tile148.flip (maskOf p.2) σ) := by
      simp only [Matrix.mulVec, Matrix.dotProduct, pauli, Matrix.of_apply]
      rw [sum_eq_single (Tile148.flip (maskOf p.2) σ)]
      · simp
      · intro τ _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    have hO : (O_m.mulVec η) σ = ∑ p ∈ terms, wt p * (walsh p.1 σ * η (Tile148.flip (maskOf p.2) σ)) := by
      rw [hexp]
      simp only [Matrix.mulVec, Matrix.dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      have hp := hpauli p
      simp only [Matrix.mulVec, Matrix.dotProduct] at hp
      rw [← hp, mul_sum]
      apply sum_congr rfl
      intro τ _
      ring
    have hdiv : |(O_m.mulVec η) σ / η σ| ≤ (R0 t)⁻¹ ^ N * W_tot := by
      rw [abs_div, abs_of_pos (hη σ), div_le_iff (hη σ), hO]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ p ∈ terms, |wt p * (walsh p.1 σ * η (Tile148.flip (maskOf p.2) σ))|
            ≤ ∑ p ∈ terms, |wt p| * ((R0 t)⁻¹ ^ N * η σ) := by
          apply sum_le_sum
          intro p hp
          rw [abs_mul, abs_mul, walsh_abs, one_mul,
              abs_of_pos (hη (Tile148.flip (maskOf p.2) σ))]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hcard : (univ.filter fun i : I => maskOf p.2 i = true).card = p.2.card := by
            have : (univ.filter fun i : I => maskOf p.2 i = true) = p.2 := by
              ext i; simp [maskOf]
            rw [this]
          have hflip := (eta_flip_bounds ht lt hα d η hd (fun x => (hη x).le) heig (maskOf p.2) σ).2
          rw [hcard] at hflip
          exact hflip.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right hRinv1 (hF_size p hp)) (hη σ).le)
        _ = (∑ p ∈ terms, |wt p|) * ((R0 t)⁻¹ ^ N * η σ) := (sum_mul _ _ _).symm
        _ ≤ W_tot * ((R0 t)⁻¹ ^ N * η σ) :=
          mul_le_mul_of_nonneg_right hl1 (mul_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) _) (hη σ).le)
        _ = (R0 t)⁻¹ ^ N * W_tot * η σ := by ring
    calc
      |(O_m.mulVec η) σ / η σ - μ|
          ≤ |(O_m.mulVec η) σ / η σ| + |μ| := abs_sub _ _
      _ ≤ (R0 t)⁻¹ ^ N * W_tot + 1 := add_le_add hdiv hμ
      _ = 1 + (R0 t)⁻¹ ^ N * W_tot := add_comm _ _
  calc
    ∑ σ : Config I, Ω σ ^ 2 * ((O_m.mulVec η) σ / η σ - μ) ^ 2
        ≤ ∑ σ : Config I, Ω σ ^ 2 * (1 + (R0 t)⁻¹ ^ N * W_tot) ^ 2 := by
      apply sum_le_sum
      intro σ _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left (abs_nonneg _) (hpt σ) 2
    _ = (∑ σ : Config I, Ω σ ^ 2) * (1 + (R0 t)⁻¹ ^ N * W_tot) ^ 2 := (sum_mul _ _ _).symm
    _ = (1 + (R0 t)⁻¹ ^ N * W_tot) ^ 2 := by rw [hΩ_prob, one_mul]

#print axioms V_mulVec_walsh
#print axioms V_pos_def
#print axioms inv_conj_identity
#print axioms eta_flip_bounds
#print axioms V_conj_pauli
#print axioms D_conj_pauli
#print axioms uniform_upper_from_l1
end
end GridTransfer148
