import Mirror150Physical
open scoped BigOperators Matrix
open Finset Pauli149 Tile148
noncomputable section
namespace Mirror150.Anchor
variable {I : Type*} [Fintype I] [DecidableEq I]

def mismatches (E : Finset (I × I)) (i : I) (x : Config I) :=
  ((cut (mask {i}) E).filter (fun e => x e.1 ≠ x e.2)).card

def pinned (E : Finset (I × I)) (i : I) (J : Finset I) :=
  ((cut (mask {i}) E).filter (fun e => e.1 ∈ J ∨ e.2 ∈ J)).card

theorem forced (E : Finset (I × I)) (i : I) (J : Finset I) (x : Config I)
    (hu : x i=true) (hj : ∀ j ∈ J, x j=false) :
    pinned E i J ≤ mismatches E i x := by
  apply card_le_card
  intro e he
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨ha,?_⟩
  have hc : e.1=i ∨ e.2=i := by
    by_contra h
    push_neg at h
    have hz := (mem_filter.mp ha).2
    simp [mask,h.1,h.2] at hz
  rcases hc with h|h <;> rcases hb with k|k
  · exact False.elim (by have z := hj _ k; rw [h,hu] at z; contradiction)
  · rw [h,hu,hj _ k]; decide
  · rw [h,hu,hj _ k]; decide
  · exact False.elim (by have z := hj _ k; rw [h,hu] at z; contradiction)

theorem local_balance (q : ℝ) (hq : 0 < q) (a b x y : Bool) :
    (if a ≠ b then (if x ≠ y then q^4 else 1) else 1) * (if x=y then q else q⁻¹) =
    (if a ≠ b then q^2 else 1) *
      (if (if a then !x else x) = (if b then !y else y) then q else q⁻¹) := by
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp <;> field_simp <;> ring

theorem balance (q : ℝ) (hq : 0 < q) (E : Finset (I × I)) (i : I) (x : Config I) :
    (q^4)^mismatches E i x * boltzmann q E x =
      (q^2)^degree E i * boltzmann q E (changeAt i x) := by
  unfold mismatches degree boltzmann cut
  rw [←prod_const,←prod_const,prod_filter,prod_filter,prod_filter,←prod_mul_distrib,
      ←prod_mul_distrib]
  exact prod_congr rfl (fun e _ => local_balance _ hq _ _ _ _)

theorem half_balance (q : ℝ) (hq : 0 < q) (E : Finset (I × I)) (i : I) (x : Config I) :
    q^(2*mismatches E i x) * half q E x = q^degree E i * half q E (changeAt i x) := by
  have h : (q^(2*mismatches E i x) * half q E x)^2 =
      (q^degree E i * half q E (changeAt i x))^2 := by
    rw [mul_pow,mul_pow,half_square _ hq,half_square _ hq,←pow_mul,←pow_mul,
      show 2*mismatches E i x*2=4*mismatches E i x by ring,mul_comm (degree E i) 2,
      pow_mul,pow_mul]
    exact balance q hq E i x
  have l : 0 < q^(2*mismatches E i x)*half q E x := mul_pos (by positivity) (half_pos q hq _ _)
  have r : 0 < q^degree E i*half q E (changeAt i x) := mul_pos (by positivity) (half_pos q hq _ _)
  apply (mul_right_cancel₀ (add_pos l r).ne')
  nlinarith only [h]

theorem favorable (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (i : I) (x y : Config I) {d : ℕ}
    (hd : degree E i + 2 ≤ d + 2*mismatches E i y) :
    T t q E x y ≤ q^d * T t q E x (changeAt i y) := by
  have hq' : 0 < q := by linarith
  have hv := vertical_change t q ht lt hq hc i y x
  have sy (a b : Config I) : T t q E a b = T t q E b a :=
    congrArg (fun X : Mat I => X b a) (symmetric t q E)
  rw [sy x y,sy x (changeAt i y)]
  apply le_of_mul_le_mul_left _ (show 0 < q^(2*mismatches E i y) by positivity)
  calc
    _ ≤ q^(degree E i + 2) * T t q E (changeAt i y) x := by
      rw [T,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_mul,
        ←mul_assoc,←mul_assoc,half_balance q hq',pow_add]
      have k := mul_le_mul_of_nonneg_left hv
        (mul_nonneg (by positivity : 0 ≤ q ^ degree E i) (half_pos q hq' E (changeAt i y)).le)
      refine le_trans (mul_le_mul_of_nonneg_right k (half_pos q hq' E x).le) (le_of_eq ?_)
      ring
    _ ≤ _ := by
      rw [←mul_assoc,mul_comm (q ^ (2*mismatches E i y)),←pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right hq hd) (entry_pos t q ht lt hq _ _ _).le

theorem endpoint (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (i : I) (J : Finset I) {d : ℕ}
    (hd : degree E i + 2 ≤ d + 2*pinned E i J)
    (x y : Config I) (hu : y i=true) (hj : ∀ j ∈ J, y j=false) :
    T t q E x y ≤ q^d * T t q E x (changeAt i y) := by
  apply favorable _ _ ht lt hq hc
  have h := forced E i J y hu hj
  omega

#print axioms forced
#print axioms half_balance
#print axioms endpoint
end Mirror150.Anchor
