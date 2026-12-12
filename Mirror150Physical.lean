import Mirror150Trunc
open scoped BigOperators Matrix
open Finset Tile148 Pauli149
noncomputable section
namespace Mirror150
variable {I : Type*} [Fintype I] [DecidableEq I]

def changeAt (i : I) : Config I → Config I := Tile148.flip (mask {i})
def pin (i : I) (x : Config I) := !(x i)
def degree (E : Finset (I × I)) (i : I) := (cut (mask {i}) E).card

theorem change_twice (i : I) : Function.Involutive (changeAt i) :=
  flip_twice (mask {i})
theorem pin_self (i : I) (x : Config I) : pin i (changeAt i x) = !(pin i x) := by
  simp [pin,changeAt,Tile148.flip,mask]
theorem pin_other {i j : I} (h : i ≠ j) (x : Config I) : pin j (changeAt i x) = pin j x := by
  simp [pin,changeAt,Tile148.flip,mask,Ne.symm h]
theorem degree_four (E : Finset (I × I)) (he : boundedCut E) (i : I) : degree E i ≤ 4 := by
  simpa only [degree,mark_mask,card_singleton,Nat.mul_one] using he (mask {i})

theorem physical_ratio (t q : ℝ) (ht : 0<t) (hq : 1≤q) (hc : compatible q t) :
    ratio t = (q^2)⁻¹ := by
  have u := hc
  unfold compatible at u
  field_simp at u
  unfold ratio
  field_simp
  nlinarith only [u]

theorem half_change (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (i : I) (x : Config I) :
    half q E x ≤ q ^ degree E i * half q E (changeAt i x) := by
  have hq' : 0 < q := by linarith
  have hp := plane_ratio t ht lt E (mask {i}) x
  rw [physical_ratio _ _ ht hq hc,inv_pow,inv_mul_le_iff (by positivity)] at hp
  have h : half q E x ^ 2 ≤ (q ^ degree E i * half q E (changeAt i x)) ^ 2 := by
    rw [mul_pow,half_square _ hq',half_square _ hq',plane_scale _ _ hc,plane_scale _ _ hc,
      ←pow_mul,mul_comm (degree E i) 2,pow_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp (by unfold scale; positivity)
  have tr : 0 < q ^ degree E i * half q E (changeAt i x) :=
    mul_pos (by positivity) (half_pos q hq' _ _)
  by_contra k
  have l := mul_pos (sub_pos.mpr (lt_of_not_ge k)) (add_pos (half_pos q hq' E x) tr)
  nlinarith only [l,h]

theorem vertical_change (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (i : I) (x y : Config I) :
    V t x y ≤ q ^ 2 * V t (changeAt i x) y := by
  have h := vertical_ratio t ht lt (mask {i}) x y
  rw [mark_mask,card_singleton,pow_one,physical_ratio _ _ ht hq hc,
      inv_mul_le_iff (by positivity)] at h
  exact h

theorem vertical_pos (t : ℝ) (ht : 0<t) (lt : t<1) (x y : Config I) : 0 < V t x y :=
  prod_pos (fun i _ => div_pos (pair_range t ht lt (x i) (y i)) (by norm_num))

theorem entry_pos (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (E : Finset (I × I))
    (x y : Config I) : 0 < T t q E x y := by
  have hq' : 0 < q := by linarith
  rw [T,Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact mul_pos (mul_pos (half_pos q hq' _ _) (vertical_pos t ht lt _ _)) (half_pos q hq' _ _)

theorem symmetric (t q : ℝ) (E : Finset (I × I)) : (T t q E)ᵀ=T t q E := by
  rw [T,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,V_symm,mul_assoc]

theorem actual (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (i : I) {d : ℕ} (hd : degree E i ≤ d) :
    Stable (T t q E) (changeAt i) (q^(d+2)) := by
  have hq' : 0 < q := by linarith
  have left (x y : Config I) : T t q E x y ≤ q^(d+2) * T t q E (changeAt i x) y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right hq
      (Nat.add_le_add_right hd 2)) (entry_pos _ _ ht lt hq E (changeAt i x) y).le)
    have hc' := half_change t q ht lt hq hc E i x
    have hv := vertical_change t q ht lt hq hc i x y
    have h := mul_le_mul hc' hv (vertical_pos t ht lt _ _).le
      (le_trans (half_pos q hq' E x).le hc')
    rw [T,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_mul,pow_add]
    refine le_trans (mul_le_mul_of_nonneg_right h (half_pos q hq' E y).le) (le_of_eq ?_)
    ring
  refine ⟨fun x y => (entry_pos _ _ ht lt hq E x y).le, ?_, left⟩
  intro x y
  have symm (a b : Config I) : T t q E a b = T t q E b a :=
    congrArg (fun X : Mat I => X b a) (symmetric t q E)
  rw [symm x y,symm x (changeAt i y)]
  exact left _ _

#print axioms physical_ratio
#print axioms half_change
#print axioms entry_pos
#print axioms actual
end Mirror150
