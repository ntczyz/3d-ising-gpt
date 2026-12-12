import Bridge153Step
open scoped Matrix BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151
noncomputable section
namespace Bridge154
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => J

def flag (i : I) (x : U × J) := pin i x.1
def chain (n : ℕ) (M : Sq (U × J)) : List I → Sq (U × J)
  | [] => M
  | i::l => chain n (Return150.cut M (flag i) n) l

theorem chain_append (n : ℕ) (M : Sq (U × J)) (l w : List I) :
    chain n M (l++w) = chain n (chain n M l) w := by
  induction l generalizing M with
  | nil => rfl
  | cons _ _ ih => exact ih _

def route (B : U → U → Sq J) (j : U) : U → List U → Sq J
  | i, [] => B i j
  | i, x::w => B i x * route B j x w

theorem route_join (B : U → U → Sq J) (i x j : U) (a b : List U) :
    route B j i (a ++ x::b) = route B x i a * route B j x b := by
  induction a generalizing i with
  | nil => rfl
  | cons u r ih =>
    change B i u * route B j u (r ++ x::b) = _
    rw [ih,route,mul_assoc]

def series (B : U → U → Sq J) (A : Lang U) (i j : U) : Sq J :=
  ∑ w ∈ A i j, route B j i w

def glue (a : U → U → Sq J) : Sq (U × J) :=
  fun x y => a x.1 y.1 x.2 y.2

theorem glue_mul (a b : U → U → Sq J) :
    glue a * glue b = glue (fun x y => ∑ z, a x z * b z y) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [glue,Matrix.sum_apply,Matrix.mul_apply]
  rw [Fintype.sum_prod_type]

theorem series_atom (B : U → U → Sq J) :
    series B atom = B := by
  funext i j
  simp [series,atom,route]

theorem series_via {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : U → U → Sq J) (C : Lang U) (i x j : U) :
    ∑ w ∈ via (A i x) (C x j) x, route B j i w =
      series B A i x * series B C x j := by
  rw [via,sum_image]
  · rw [sum_product,series,series,Finset.sum_mul]
    simp only [route_join,Finset.mul_sum]
  · intro u hu v hv eq
    obtain ⟨_,sx,sa,_⟩ := ok _ _ _ (mem_product.mp hu).1
    obtain ⟨_,sy,sb,_⟩ := ok _ _ _ (mem_product.mp hv).1
    obtain ⟨h,_,k⟩ := split_first sa sb sx sy eq
    exact Prod.ext h k

theorem series_seek {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : U → U → Sq J) (p : U → Bool) (n : ℕ) (i j : U) :
    series B (seek A p (n+1)) i j =
      (if p j then series B A i j else 0) +
      ∑ x, (if p x then 0 else series B A i x) * series B (seek A p n) x j := by
  unfold series
  rw [seek,sum_union (direct_disjoint ok _ _ _ _),sum_biUnion (cross ok _ _ _ _)]
  simp only [series_via ok]
  congr 1
  · cases p j <;> simp
  · rw [misses,sum_filter]
    apply sum_congr rfl
    intro x _
    cases p x <;> simp [series]

theorem glue_right (a : U → U → Sq J) (p : U → Bool) :
    glue a * gate (fun x => p x.1) =
      glue (fun i j => if p j then a i j else 0) := by
  ext x y
  rw [gate,Matrix.mul_diagonal]
  cases h : p y.1 <;> simp [glue,h]

theorem glue_seek {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : U → U → Sq J) (p : U → Bool) (n : ℕ) :
    glue (series B (seek A p n)) =
      visit (glue (series B A)) (fun x => p x.1) n := by
  induction n with
  | zero => ext; simp [series,glue,seek,visit]
  | succ n ih =>
    rw [Return150.step,←ih,glue_right,show off (fun x : U × J => p x.1) =
      (fun x => off p x.1) from rfl,glue_right,glue_mul]
    ext x y
    simp only [glue,series_seek ok,Matrix.add_apply]
    have flip (i : U) (M : Sq J) : (if off p i then M else 0) = (if p i then 0 else M) := by
      cases h : p i <;> simp [off,h]
    simp only [flip]

theorem glue_narrow {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : U → U → Sq J) (p : U → Bool) (n : ℕ) :
    glue (series B (narrow A p n)) =
      Return150.cut (glue (series B A)) (fun x => p x.1) n := by
  rw [Return150.cut,←glue_seek ok B p n]
  ext x y
  rw [gate,Matrix.diagonal_mul]
  cases h : p x.1 <;> simp [glue,series,narrow,h]

theorem glue_run {A : Lang U} {s : U → Bool} {d : ℕ} (ok : valid A s d)
    (B : U → U → Sq J) (n : ℕ) (u : List I) :
    glue (series B (run n A u)) =
      chain n (glue (series B A)) u := by
  induction u generalizing A d s with
  | nil => rfl
  | cons i u ih =>
    rw [run,chain,ih (valid_narrow ok _ _),glue_narrow ok]
    rfl

def port (M : Sq (U × J)) : Sq J := fun i j => M (plus,i) (plus,j)

theorem chain_words (n : ℕ) (l : List I) (B : U → U → Sq J) :
    port (chain n (glue B) l) = ∑ w ∈ words n l, route B plus plus w := by
  have e := glue_run valid_atom B n l
  rw [series_atom] at e
  rw [←e]
  rfl

#print axioms chain_words
#print axioms glue_mul
#print axioms series_via
#print axioms glue_run
end Bridge154
