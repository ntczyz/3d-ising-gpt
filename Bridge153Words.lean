import Bridge153Order
import Words151
open scoped Matrix BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151
noncomputable section
namespace Bridge153
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J

def series (B : Mat I) (X : Mat J) (A : Lang U) (i j : U) : Mat J :=
  ∑ w ∈ A i j, (weight B j i w) • X^travel w

def glue (a : U → U → Mat J) : Mat (I ⊕ J) :=
  fun x y => a (x ∘ Sum.inl) (y ∘ Sum.inl) (x ∘ Sum.inr) (y ∘ Sum.inr)

theorem glue_mul (a b : U → U → Mat J) :
    glue a * glue b = glue (fun x y => ∑ z, a x z * b z y) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [glue,Matrix.sum_apply,Matrix.mul_apply]
  let f := fun u : U => fun v : W =>
    a (x ∘ Sum.inl) u (x ∘ Sum.inr) v * b u (y ∘ Sum.inl) v (y ∘ Sum.inr)
  have e := Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I J Bool)
    (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type] at e
  exact e

theorem series_atom (B : Mat I) (X : Mat J) :
    series B X atom = (fun i j => B i j • X) := by
  funext i j
  simp [series,atom,weight,travel]

theorem series_via {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : Mat I) (X : Mat J) (C : Lang U) (i x j : U) :
    ∑ w ∈ via (A i x) (C x j) x, (weight B j i w) • X^travel w =
      series B X A i x * series B X C x j := by
  rw [via,sum_image]
  · rw [sum_product,series,series,Finset.sum_mul]
    simp only [weight_join,travel_join,pow_add,Finset.mul_sum,
      smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (weight B j x _) (weight B x i _)]
  · intro u hu v hv eq
    obtain ⟨_,sx,sa,_⟩ := ok _ _ _ (mem_product.mp hu).1
    obtain ⟨_,sy,sb,_⟩ := ok _ _ _ (mem_product.mp hv).1
    obtain ⟨h,_,k⟩ := split_first sa sb sx sy eq
    exact Prod.ext h k

theorem series_seek {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : Mat I) (X : Mat J) (p : U → Bool) (n : ℕ) (i j : U) :
    series B X (seek A p (n+1)) i j =
      (if p j then series B X A i j else 0) +
      ∑ x, (if p x then 0 else series B X A i x) * series B X (seek A p n) x j := by
  unfold series
  rw [seek,sum_union (direct_disjoint ok _ _ _ _),sum_biUnion (cross ok _ _ _ _)]
  simp only [series_via ok]
  congr 1
  · cases p j <;> simp
  · rw [misses,sum_filter]
    apply sum_congr rfl
    intro x _
    cases p x <;> simp [series]

theorem glue_right (a : U → U → Mat J) (p : U → Bool) :
    glue a * gate (fun x => p (x ∘ Sum.inl)) =
      glue (fun i j => if p j then a i j else 0) := by
  ext x y
  rw [gate,Matrix.mul_diagonal]
  cases h : p (y ∘ Sum.inl) <;> simp [glue,h]

theorem glue_seek {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : Mat I) (X : Mat J) (p : U → Bool) (n : ℕ) :
    glue (series B X (seek A p n)) =
      visit (glue (series B X A)) (fun x => p (x ∘ Sum.inl)) n := by
  induction n with
  | zero => ext; simp [series,glue,seek,visit]
  | succ n ih =>
    rw [Return150.step,←ih,glue_right,show off (fun x : Config (I ⊕ J) => p (x ∘ Sum.inl)) =
      (fun x => off p (x ∘ Sum.inl)) from rfl,glue_right,glue_mul]
    ext x y
    simp only [glue,series_seek ok,Matrix.add_apply]
    have flip (i : U) (M : Mat J) : (if off p i then M else 0) = (if p i then 0 else M) := by
      cases h : p i <;> simp [off,h]
    simp only [flip]

theorem glue_narrow {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : Mat I) (X : Mat J) (p : U → Bool) (n : ℕ) :
    glue (series B X (narrow A p n)) =
      Return150.cut (glue (series B X A)) (fun x => p (x ∘ Sum.inl)) n := by
  rw [Return150.cut,←glue_seek ok B X p n]
  ext x y
  rw [gate,Matrix.diagonal_mul]
  cases h : p (x ∘ Sum.inl) <;> simp [glue,series,narrow,h]

theorem glue_run {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : Mat I) (X : Mat J) (n : ℕ) (u : List I) :
    glue (series B X (run n A u)) =
      process n (glue (series B X A)) (u.map Sum.inl) := by
  induction u generalizing A d s with
  | nil => rfl
  | cons i u ih =>
    rw [run,List.map_cons,process,ih (valid_narrow ok _ _),glue_narrow ok]
    rfl

#print axioms glue_mul
#print axioms series_via
#print axioms glue_run
end Bridge153
