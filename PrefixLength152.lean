import PrefixOrder152
open Finset Mirror150 Tile148 Return150 Restart151
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace PrefixRoot152
variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {A B C D : Sq J} {x y : ℝ}

structure Scaled (A B : Sq J) (x : ℝ) : Prop where
  nn : Positive A
  nn' : Positive B
  ge : 1≤x
  le : ∀ i j, B i j ≤ x * A i j

theorem Scaled.base (nn : Positive A) : Scaled A A 1 :=
  ⟨nn,nn,le_rfl,fun _ _ => (one_mul _).symm.le⟩

theorem Scaled.prod (u : Scaled A B x) (v : Scaled C D y) : Scaled (A*C) (B*D) (x*y) := by
  refine ⟨positive_mul u.nn v.nn,positive_mul u.nn' v.nn',one_le_mul_of_one_le_of_one_le u.ge v.ge,?_⟩
  intro i j
  simp only [Matrix.mul_apply,mul_sum]
  apply sum_le_sum
  intro k _
  exact (mul_le_mul (u.le i k) (v.le k j) (v.nn' k j) ((u.nn' i k).trans (u.le i k))).trans_eq
    (by ring)

theorem Scaled.visit_bound (u : Scaled A B x) (p : J → Bool) (r : ℕ) :
    Scaled (visit A p r) (visit B p r) (x^r) := by
  induction r with
  | zero =>
    simp only [visit,range_zero,sum_empty,pow_zero]
    exact Scaled.base (fun _ _ => le_rfl)
  | succ r ih =>
    rw [step,step]
    have a := u.prod (Scaled.base (positive_gate p))
    have b := (u.prod (Scaled.base (positive_gate (off p)))).prod ih
    rw [mul_one] at a
    rw [mul_one,←pow_succ'] at b
    refine ⟨fun i j => add_nonneg (a.nn i j) (b.nn i j),
      fun i j => add_nonneg (a.nn' i j) (b.nn' i j),b.ge,?_⟩
    intro i j
    rw [Matrix.add_apply,Matrix.add_apply,mul_add]
    refine add_le_add ((a.le _ _).trans (mul_le_mul_of_nonneg_right ?_ (a.nn _ _))) (b.le _ _)
    rw [pow_succ]
    exact le_mul_of_one_le_left (zero_le_one.trans u.ge) (one_le_pow_of_one_le u.ge _)

theorem Scaled.cut_bound (u : Scaled A B x) (p : J → Bool) (r : ℕ) :
    Scaled (cut A p r) (cut B p r) (x^r) := by
  simpa only [one_mul,cut] using (Scaled.base (positive_gate p)).prod (u.visit_bound p r)

theorem Scaled.iterate {M U : Mat I} (u : Scaled M U x) (l : List I) (R : ℕ) :
    Scaled (process R M l) (process R U l) (x^(R^l.length)) := by
  induction l generalizing M U x with
  | nil => simpa [process]
  | cons i l ih =>
    rw [List.length_cons,pow_succ',pow_mul,process,process]
    exact ih (u.cut_bound _ R)

theorem length_bound (M : Mat I) (h : Positive M) (l : List I) (R : ℕ)
    (hx : 0<x) (hy : x≤y) (i j : Config I) :
    process R (y • M) l i j ≤ (y/x)^(R^l.length)*process R (x • M) l i j := by
  have a : Scaled (x • M) (y • M) (y/x) := by
    refine ⟨fun i j => mul_nonneg hx.le (h i j),fun i j => mul_nonneg (hx.le.trans hy) (h i j),
      (one_le_div hx).mpr hy,?_⟩
    intro i j
    rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,←mul_assoc,
      div_mul_cancel₀ _ hx.ne']
  exact (a.iterate l R).le i j

#print axioms Scaled.visit_bound
#print axioms length_bound
end PrefixRoot152
