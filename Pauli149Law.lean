import Pauli149Route
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def ratio (t : ℝ) := (1-t)/(1+t)
def mark (F : Config I) := univ.filter (fun i => F i)
def mask (B : Finset I) : Config I := fun i => decide (i ∈ B)

theorem mark_mask (B : Finset I) : mark (mask B) = B := by
  ext i; simp [mark, mask]

theorem ratio_pos (t : ℝ) (ht : 0<t) (lt : t<1) :
    0 < ratio t ∧ ratio t ≤ 1 := by
  unfold ratio
  refine ⟨div_pos (sub_pos.mpr lt) (by positivity), ?_⟩
  rw [div_le_iff (by positivity : 0 < 1+t)]
  linarith

theorem pair_bound (t : ℝ) (ht : 0<t) (x y : Bool) :
    1-t ≤ 1+t*spin x*spin y ∧ 1+t*spin x*spin y ≤ 1+t := by
  cases x <;> cases y <;> norm_num [spin] <;> linarith

theorem pair_range (t : ℝ) (ht : 0<t) (lt : t<1) (x y : Bool) :
    0 < 1+t*spin x*spin y := (sub_pos.mpr lt).trans_le (pair_bound t ht x y).1

theorem ratio_step (t : ℝ) (ht : 0<t) (lt : t<1) (x y z w : Bool) :
    ratio t*(1+t*spin x*spin y) ≤ 1+t*spin z*spin w := by
  have h := mul_le_mul_of_nonneg_left (pair_bound t ht x y).2 (ratio_pos t ht lt).1.le
  rw [ratio,div_mul_cancel₀ _ (show 1+t≠0 by positivity)] at h
  exact h.trans (pair_bound t ht z w).1

theorem plane_pos (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (x : Config I) :
    0 < plane t E x := by
  exact prod_pos (fun e _ => by rw [pair,←mul_assoc]; exact pair_range t ht lt _ _)

theorem plane_ratio (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (F x : Config I) :
    ratio t ^ (cut F E).card * plane t E x ≤ plane t E (Tile148.flip F x) := by
  unfold cut plane
  rw [←prod_const,prod_filter,←prod_mul_distrib]
  apply prod_le_prod
  · intro e _
    have rp := (ratio_pos t ht lt).1
    have h : 0 < 1+t*pair x e := by rw [pair,←mul_assoc]; exact pair_range t ht lt _ _
    split <;> positivity
  · intro e _
    split
    · simp only [pair,← mul_assoc]
      exact ratio_step t ht lt _ _ _ _
    · rename_i h
      rw [one_mul,flip_pair,if_neg h]

theorem vertical_ratio (t : ℝ) (ht : 0<t) (lt : t<1) (F x y : Config I) :
    ratio t ^ (mark F).card * V t x y ≤ V t (Tile148.flip F x) y := by
  simp only [mark, V, Matrix.of_apply, ←prod_const,prod_filter, ←prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    have rp := (ratio_pos t ht lt).1
    have hp := pair_range t ht lt (x i) (y i)
    unfold edge
    split <;> positivity
  · intro i _
    split
    · rw [edge,edge,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (ratio_step t ht lt _ _ _ _) (by norm_num)
    · rename_i h
      simp [Tile148.flip,h]

def eigen (t : ℝ) (E : Finset (I × I)) (η : Config I → ℝ) (α : ℝ) : Prop :=
    ∀ x, act x η (forward t E) = α*η x

theorem eigen_ratio (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (η : Config I → ℝ) (α : ℝ) (hα : 0<α) (hη : ∀ x, 0 < η x)
    (eig : eigen t E η α) (F x : Config I) :
    ratio t ^ (mark F).card * η x ≤ η (Tile148.flip F x) := by
  apply le_of_mul_le_mul_left _ hα
  rw [mul_left_comm,←eig,←eig]
  simp only [act,forward,Matrix.mul_diagonal,mul_sum]
  apply sum_le_sum
  intro y _
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (vertical_ratio t ht lt F x y) (plane_pos t ht lt E y).le)
    (hη y).le

def law (t : ℝ) (E : Finset (I × I)) (η : Config I → ℝ) (x : Config I) :=
    plane t E x * η x ^ 2

def boundedCut (E : Finset (I × I)) : Prop :=
    ∀ F, (cut F E).card ≤ 4*(mark F).card

theorem law_ratio (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (η : Config I → ℝ) (α : ℝ) (hα : 0<α) (hη : ∀ x, 0 < η x)
    (eig : eigen t E η α) (deg : boundedCut E)
    (F x : Config I) (n : ℕ) (hn : (mark F).card≤n) :
    (ratio t^6)^n * law t E η x ≤ law t E η (Tile148.flip F x) := by
  obtain ⟨rp,ru⟩ := ratio_pos t ht lt
  have h := eigen_ratio t ht lt E η α hα hη eig F x
  have hp := plane_pos t ht lt E x
  have he := hη x
  have h1 := mul_le_mul (plane_ratio t ht lt E F x)
    (pow_le_pow_left (by positivity) h 2) (sq_nonneg _) (plane_pos t ht lt E _).le
  unfold law
  refine le_trans ?_ h1
  rw [←pow_mul, mul_pow, ←pow_mul, mul_mul_mul_comm (ratio t ^ (cut F E).card),
    ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one rp.le ru (by have := deg F; omega))
    (by positivity)

#print axioms vertical_ratio
#print axioms plane_ratio
#print axioms eigen_ratio
#print axioms law_ratio
end
end Pauli149
