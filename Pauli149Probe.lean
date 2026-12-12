import Pauli149Peak
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def sector (z : Config I) (w : Label I → ℝ) (k : ℝ × ℝ) :=
    ∀ i, w i ≠ 0 → grade z i = k

theorem inv_global (q : ℝ) (E : Finset (I × I)) (x : Config I) :
    halfInv q E (Tile148.flip opp x) = halfInv q E x := by
  have h : boltzmann q E (Tile148.flip opp x)=boltzmann q E x := by
    apply prod_congr rfl
    intro e _
    cases a : x e.1 <;> cases b : x e.2 <;> simp [Tile148.flip,opp,a,b]
  rw [halfInv,halfInv,half,half,h]

theorem sector_transpose (q : ℝ) (E : Finset (I × I)) (z : Config I)
    (w : Label I → ℝ) (k : ℝ × ℝ) (hk : sector z w k) :
    (Y q E z (mixture z w))ᵀ = (parity z * k.2) • Y q E z (mixture z w) := by
  rw [y_mixture, Matrix.transpose_sum,smul_sum]
  apply sum_congr rfl
  intro i _
  by_cases a : w i=0
  · simp [a]
  · rw [Matrix.transpose_smul,dressedColor, Matrix.transpose_smul,dressed_transpose,hk i a]
    simp only [smul_smul]
    congr 1
    ring

theorem sector_flip (q : ℝ) (E : Finset (I × I)) (z : Config I)
    (w : Label I → ℝ) (k : ℝ × ℝ) (hk : sector z w k) (x y : Config I) :
    Y q E z (mixture z w) (Tile148.flip opp x) (Tile148.flip opp y) =
      (parity (opp : Config I)*k.1)*Y q E z (mixture z w) x y := by
  rw [y_mixture,Matrix.sum_apply,Matrix.sum_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases a : w i=0
  · simp [a]
  · simp only [Matrix.smul_apply,smul_eq_mul,dressedColor,dressed_flip _ _ _ (inv_global q E),
      hk i a]
    ring

theorem probe_parity (q : ℝ) (E : Finset (I × I)) (z : Config I)
    (w : Label I → ℝ) (k : ℝ × ℝ) (hk : sector z w k) (Ω : Config I → ℝ)
    (symm : ∀ x, Ω (Tile148.flip opp x)=Ω x) (x : Config I) :
    probe q E z w Ω (Tile148.flip opp x) =
      (parity (opp : Config I)*k.1)*probe q E z w Ω x := by
  unfold probe act
  rw [←flip_sum opp (fun y => Y q E z (mixture z w) (Tile148.flip opp x) y * Ω y)]
  simp_rw [sector_flip q E z w k hk,symm,mul_assoc]
  simp only [mul_sum]

theorem skew_orthogonal (A : Mat I) (Ω : Config I → ℝ) (hA : Aᵀ = (-1:ℝ) • A) :
    (∑ x, Ω x * act x Ω A)=0 := by
  have k (x y : Config I) : A y x = - A x y := by
    have h := congrArg (fun M : Mat I => M x y) hA
    simpa using h
  have inv : (∑ x, Ω x * act x Ω A) = -(∑ x, Ω x * act x Ω A) := by
    simp only [act,mul_sum]

    conv_lhs => rw [sum_comm]
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    rw [k y x]
    ring
  linarith

theorem probe_skew (q : ℝ) (E : Finset (I × I)) (z : Config I)
    (w : Label I → ℝ) (k : ℝ × ℝ) (hk : sector z w k) (Ω : Config I → ℝ)
    (skew : parity z*k.2 = -1) :
    (∑ x, Ω x * probe q E z w Ω x) = 0 :=
  skew_orthogonal _ Ω (by rw [sector_transpose q E z w k hk,skew])

#print axioms sector_transpose
#print axioms sector_flip
#print axioms probe_parity
#print axioms probe_skew
end
end Pauli149
