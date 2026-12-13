import Shell183Bridge
namespace Shell184
open Finset
noncomputable section

/-- A generating function bound on survival after truncating short returns. -/
theorem survival {I : Type} (s : Finset I) (p r : I → ℝ) (a b ε : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, 1 - r i ≤ ε)
    (hε : 0 ≤ ε) (mass : (∑ i ∈ s, p i) ≤ 1)
    (h : 1 - a = (∑ i ∈ s, p i) + b)
    :
    1 - (∑ i ∈ s, p i*r i) ≤ a + b + ε := by
  have u : (∑ i ∈ s, p i) - ∑ i ∈ s, p i*r i ≤ (∑ i ∈ s, p i)*ε := by
    rw [← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro i hi
    simpa [mul_sub] using mul_le_mul_of_nonneg_left (hr i hi) (hp i hi)
  linarith only [h,u,mul_le_mul_of_nonneg_right mass hε]

/-- Finite second-moment and collision argument on the difference lattice.
S is the surviving mass.  The ball is represented by the test cost W. -/
theorem collision {I : Type} (s : Finset I) (g W : I → ℝ) (b : Finset I)
    (sub : b ⊆ s) (R : ℝ) (pos : 0 < R)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hw : ∀ i ∈ s, 0 ≤ W i)
    (outside : ∀ i ∈ s, i ∉ b → R ≤ W i)
    (moment : 2*(∑ i ∈ s, W i*g i) ≤ R*(∑ i ∈ s, g i)) :
    (∑ i ∈ s, g i)^2 ≤ 4*(b.card:ℝ)*(∑ i ∈ s, g i^2) := by
  classical
  have t : R*(∑ i ∈ s \ b, g i) ≤ ∑ i ∈ s, W i*g i := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset s b)
      (fun i hi _ => mul_nonneg (hw i hi) (hg i hi)))
    apply sum_le_sum
    intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    exact mul_le_mul_of_nonneg_right (outside i u v) (hg i u)
  have h : (∑ i ∈ s, g i) ≤ 2*(∑ i ∈ b, g i) := by
    apply le_of_mul_le_mul_left _ pos
    have u := congrArg (fun z : ℝ => R*z) (sum_sdiff sub (f := g))
    dsimp only at u
    linarith only [u,t,moment]
  have cs : (∑ i ∈ b, g i)^2 ≤ (b.card:ℝ)*(∑ i ∈ b, g i^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq b (fun _ => (1:ℝ)) g
  have sm := sum_le_sum_of_subset_of_nonneg sub (f := fun i => g i^2)
    (fun i _ _ => sq_nonneg _)
  have a := pow_le_pow_left (sum_nonneg hg) h 2
  have c := mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg (α := ℝ) b.card)
  linarith only [a,cs,c]

theorem damping (x : ℝ) (p : 0 ≤ x) (b : x ≤ 1) (n : ℕ) :
    ((n:ℝ)+1)*(1-x)*x^n ≤ 1-x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih p
    have q := mul_le_mul_of_nonneg_left (pow_le_one (n+1) p b) (sub_nonneg.mpr b)
    rw [Nat.cast_succ]
    simp only [pow_succ] at q h ⊢
    linarith only [h,q]

/-- Apply in the eigenbasis of the finite killed transition. -/
theorem spectral {I : Type} (s : Finset I) (f g x : I → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) (n : ℕ) :
    2*((n:ℝ)+1)*|∑ i ∈ s, f i*g i*((1-x i)*x i^n)| ≤
       (∑ i ∈ s, f i^2) + ∑ i ∈ s, g i^2 := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨a,b⟩ := hx i hi
  have d := (damping _ a b n).trans (sub_le_self _ (pow_nonneg a (n+1)))
  rw [abs_mul,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr b) (pow_nonneg a n)),abs_mul]
  have h := mul_le_mul_of_nonneg_left d (mul_nonneg (abs_nonneg (f i)) (abs_nonneg (g i)))
  have z := sq_nonneg (|f i|-|g i|)
  rw [sub_sq,sq_abs,sq_abs] at z
  linarith only [h,z]

end
#print axioms survival
#print axioms collision
#print axioms damping
#print axioms spectral
end Shell184
