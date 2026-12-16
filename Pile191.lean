import Root191

/-! Propagation through a product of smaller vertex ratios. The charge
for a factor counts only sites not already covered by the parent graph. -/
namespace Pile191
open Charge191 Green191 Finset
open scoped BigOperators
noncomputable section
variable {M : Type*} [Fintype M] (join : M → M → M) (ok : M → M → Prop)
    (w : M → ℝ)

inductive Product : ℕ → ℝ → (M → ℝ) → Prop where
  | start (A : M → ℝ) (e : mass A=1) (z : mark w A=0) : Product 0 0 A
  | merge {k : ℕ} {r s : ℝ} {P Q : M → ℝ} (h : Product k r P)
      (v : 0≤s) (a : mass Q ≤ beta) (c : mark w Q ≤ 25*s) :
      Product (k+1) (r+s) (conv join ok P Q)

theorem pile (pos : ∀ i, 0≤w i) (sub : ∀ i j, w (join i j)≤w i+w j)
    {k : ℕ} {r : ℝ} {P : M → ℝ} (h : Product join ok w k r P) :
    0≤r ∧ mass P ≤ beta^k ∧ mark w P ≤ beta^k*(25/beta)*r := by
  have bp : 0<beta := by norm_num [beta]
  induction h with
  | start A e z => simp [e,z]
  | @merge k r s P Q _ v a c ih =>
    refine ⟨add_nonneg ih.1 v, ?_, ?_⟩
    · rw [pow_succ]
      exact le_trans (mass_mul _ _ _ _)
        (mul_le_mul ih.2.1 a (mass_nonneg Q) (pow_nonneg bp.le _))
    · apply le_trans (convolution join ok pos sub P Q)
      have r0 := ih.1
      have x := mul_le_mul ih.2.2 a (mass_nonneg Q) (by positivity)
      have y := mul_le_mul ih.2.1 c (mark_nonneg pos Q) (by positivity)
      apply le_trans (add_le_add x y)
      rw [pow_succ]
      exact le_of_eq (by field_simp; ring)

theorem restrict {z : M → ℝ} (u : ℝ) (pu : 0≤u) (e : ∀ m, w m ≤ u*z m)
    {P : M → ℝ} (h : mark z P ≤ 25) : mark w P ≤ 25*u := by
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left h pu)
  rw [mark,mark,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (e i) (abs_nonneg _)

theorem attach {m r R : ℝ} (hm : 0≤m) (hr : 0≤r) {k : ℕ}
    (raw : m*beta^k ≤ R)
    (P : M → ℝ) (norm : mass P ≤ beta^k) (extra : mark w P ≤ beta^k*(25/beta)*r)
    (B : M → ℝ) (inside : mass B ≤ m*mass P)
    (v : M → ℝ) (outside : mark v B ≤ m*(r*mass P+mark w P)) :
    mass B ≤ R ∧ mark v B ≤ (1+25/beta)*(R*r) := by
  have u : 0<beta := by norm_num [beta]
  refine ⟨inside.trans ((mul_le_mul_of_nonneg_left norm hm).trans raw), ?_⟩
  apply le_trans outside
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left norm hr) extra) hm)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right raw hr)
    (show 0≤1+25/beta by positivity)
  linarith only [h]

theorem bundle {I : Type*} (S : Finset I) (P : I → M → ℝ)
    (pos : ∀ i, 0≤w i) :
    mark w (fun i => ∑ j ∈ S, P j i) ≤ ∑ j ∈ S, mark w (P j) := by
  unfold mark
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pos i)

theorem powers {m k : ℕ} (h : k+1≤m) {u : ℝ} (a : 0≤u) :
    u^m*beta^k ≤ (u*beta)^m/beta := by
  have b : 1≤beta := by norm_num [beta]
  rw [le_div_iff (by norm_num [beta] : 0<beta),mul_pow,mul_assoc,←pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right b h) (pow_nonneg a _)

#print axioms pile
#print axioms restrict
#print axioms attach
#print axioms bundle
#print axioms powers
end
end Pile191
