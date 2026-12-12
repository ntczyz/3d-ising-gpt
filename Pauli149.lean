import Pauli149Site
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem delta_prod (x y : Config I) :
    (∏ i, delta (x i) (y i)) = if x=y then 1 else 0 := by
  by_cases h : x=y
  · subst y; simp [delta]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem assemble (F x y : Config I) (S G : Finset I) (hg : G ⊆ S) :
    (∏ i ∈ univ \ S, delta (Tile148.flip F x i) (y i)) *
    (∏ i ∈ G, delta (!(Tile148.flip F x i)) (y i)) *
    (∏ i ∈ S \ G, delta (Tile148.flip F x i) (y i)) =
      if Tile148.flip (turn F G) x=y then 1 else 0 := by
  let d (i : I) := delta (Tile148.flip (turn F G) x i) (y i)
  have keep (i : I) (h : i ∉ G) : delta (Tile148.flip F x i) (y i) = d i := by
    simp [d,Tile148.flip,turn,h]
  have swap (i : I) (h : i ∈ G) : delta (!(Tile148.flip F x i)) (y i) = d i := by
    simp [d,Tile148.flip,turn,h]
    cases F i <;> simp
  rw [prod_congr rfl (fun i hi => keep i (fun h => (mem_sdiff.mp hi).2 (hg h))),
      prod_congr rfl (fun i hi => swap i hi),
      prod_congr rfl (fun i hi => keep i (mem_sdiff.mp hi).2),
      mul_assoc, mul_comm (∏ i ∈ G,d i), prod_sdiff hg, prod_sdiff (subset_univ S)]
  exact delta_prod _ _

theorem left_word (S : Finset I) (F x y : Config I) (X : Mat I) :
    (word S F * X) x y = chi S x * X (Tile148.flip F x) y := by
  simp [word, Matrix.mul_apply]

def verticalWeight (t : ℝ) (S G : Finset I) :=
  Witness148.stay t ^ (S \ G).card * Witness148.flip t ^ G.card

theorem vertical (t : ℝ) (ht : t ≠ 0) (S : Finset I) (F : Config I) :
    V t⁻¹ * (word S F * V t) =
      ∑ G ∈ S.powerset, verticalWeight t S G • word S (turn F G) := by
  ext x y
  let f (i : I) (z : Bool) :=
    edge t⁻¹ (x i) z * ((if i ∈ S then spin z else 1) *
      edge t (if F i then !z else z) (y i))
  have fac (z : Config I) :
      V t⁻¹ x z * (word S F * (V t : Mat I)) z y = ∏ i, f i (z i) := by
    rw [left_word]
    simp only [f, V, Matrix.of_apply, chi, color, prod_mul_distrib,Tile148.flip]
    rw [←prod_filter]
    simp
  have plain (i : I) (hi : i ∉ S) :
      (∑ z, f i z) = delta (Tile148.flip F x i) (y i) := by
    simp only [f,if_neg hi,one_mul]
    exact local_plain _ ht _ _ _
  have signed (i : I) (hi : i ∈ S) :
      (∑ z, f i z) = spin (x i) *
        (Witness148.flip t * delta (!(Tile148.flip F x i)) (y i) +
         Witness148.stay t * delta (Tile148.flip F x i) (y i)) := by
    simp only [f,if_pos hi]
    exact local_signed _ ht _ _ _
  have h := prod_univ_sum (fun _ : I => (univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  rw [Matrix.mul_apply, sum_congr rfl (fun z _ => fac z), ←h,
    ← prod_sdiff (subset_univ S),
    prod_congr rfl (fun i hi => plain i (mem_sdiff.mp hi).2),
    prod_congr rfl (fun i hi => signed i hi), prod_mul_distrib,
    prod_add (fun i => Witness148.flip t * delta (!(Tile148.flip F x i)) (y i))
      (fun i => Witness148.stay t * delta (Tile148.flip F x i) (y i)),
    mul_sum, mul_sum, Matrix.sum_apply]
  apply sum_congr rfl
  intro G hg
  rw [Matrix.smul_apply, smul_eq_mul, prod_mul_distrib,prod_mul_distrib,prod_const,prod_const]
  change _ = verticalWeight t S G * (if Tile148.flip (turn F G) x=y then chi S x else 0)
  rw [show (if Tile148.flip (turn F G) x=y then chi S x else 0) =
     (if Tile148.flip (turn F G) x=y then (1:ℝ) else 0)*chi S x by split <;> simp,
     ←assemble F x y S G (mem_powerset.mp hg)]
  unfold verticalWeight chi color
  ring

#print axioms vertical
end
end Pauli149
