import PrefixRoot152
open Finset Mirror150 Tile148 Return150 Restart151
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace PrefixRoot152
variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {X Y : Sq J} {o : J} {v w : J → ℝ}

theorem impossible (sy : Xᵀ=X) (le : ∀ i j, X i j≤Y i j)
    (less : X o o < Y o o) (nv : ∀ i, 0≤v i) (nw : ∀ i, 0≤w i)
    (vp : 0<v o) (wp : 0<w o) (ev : X *ᵥ v=v) (ew : Major Y w) : False := by
  have b (i j : J) : X i j * w j ≤ Y i j * w j := mul_le_mul_of_nonneg_right (le i j) (nw j)
  have k (i : J) : (X *ᵥ w) i ≤ w i :=
    (sum_le_sum (fun j _ => b i j)).trans (ew i)
  have h : (X *ᵥ w) o < w o :=
    (sum_lt_sum (fun j _ => b o j) ⟨o,mem_univ _,mul_lt_mul_of_pos_right less wp⟩).trans_le (ew o)
  have severe : Matrix.dotProduct v (X *ᵥ w) < Matrix.dotProduct v w :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (k i) (nv i))
      ⟨o,mem_univ _,mul_lt_mul_of_pos_left h vp⟩
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,sy,ev] at severe
  exact lt_irrefl _ severe

variable {t q x y : ℝ} {E : Finset (I × I)} {l : List I} {r : ℕ}

theorem compare (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (root : Root (r+1) l (T t q E) x)
    {u : Config I → ℝ} (nu : ∀ i, 0≤u i) (up : 0<u plus)
    (hu : Major (process (r+1) (y • T t q E) l) u) : y ≤ x := by
  by_contra! d
  obtain ⟨xp,v,nv,vp,hv⟩ := root
  have a : Below (x • T t q E) (y • T t q E) :=
    ⟨fun i j => mul_nonneg xp.le (entry_pos t q ht lt hq E i j).le,
     fun i j => mul_le_mul_of_nonneg_right d.le (entry_pos t q ht lt hq E i j).le⟩
  have sy := (still_valid t q x ht lt hq xp E l (Nat.succ_pos r)).symm
  have strong := strict_test (T t q E) (entry_pos t q ht lt hq E) r l xp.le d
  have b (l : List I) {A B : Mat I} (k : Below A B) :
      Below (process (r+1) A l) (process (r+1) B l) := by
    induction l generalizing A B with
    | nil => exact k
    | cons i _ ih =>
      exact ih (cmp_mul (self (positive_gate (pin i))) (cmp_visit k (pin i) (r+1)))
  exact impossible sy (b l a).le strong nv nu vp up hv hu

theorem prefix_mono (ht : 0<t) (lt : t<1) (hq : 1≤q) {u : List I}
    (early : Root (r+1) l (T t q E) x) (late : Root (r+1) (l++u) (T t q E) y) :
    x ≤ y := by
  obtain ⟨xp,v,nv,vp,ev⟩ := early
  apply compare ht lt hq late nv vp
  rw [process_append]
  have nn := (still_valid _ _ _ ht lt hq xp E l (Nat.succ_pos r)).nn
  exact pass_major _ nn nv (fun i => (congrFun ev i).le) _

theorem unique (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (a : Root (r+1) l (T t q E) x) (b : Root (r+1) l (T t q E) y) : x=y := by
  exact le_antisymm (prefix_mono ht lt hq a (u:=[]) (by simpa using b))
    (prefix_mono ht lt hq b (u:=[]) (by simpa using a))

theorem unique_existence (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (E : Finset (I × I)) (l : List I) (r : ℕ) :
    ∃! z, Root (r+1) l (T t q E) z := by
  obtain ⟨z,r⟩ := exists_root ht lt hq E l r
  exact ⟨z,r,fun _ h => unique ht lt hq h r⟩

theorem terminal (all : ∀ i, i∈l) {M : Mat I} (root : Root r l M x) : IsRoot M l r x := by
  obtain ⟨p,v,_,pos,k⟩ := root
  have e := congrFun k plus
  rw [scalar_read _ _ l all v] at e
  refine ⟨p,mul_right_cancel₀ pos.ne' ?_⟩
  rw [one_mul]
  exact e

theorem empty {α : ℝ} {h : Config I → ℝ} (eig : IsingPair150.PositivePair t q E α h) :
    Root r [] (T t q E) α⁻¹ := by
  refine ⟨inv_pos.mpr eig.root,h,fun i => (eig.positive i).le,eig.positive plus,?_⟩
  funext i
  rw [process,vector_scale eig,inv_mul_cancel eig.root.ne',one_mul]

#print axioms prefix_mono
#print axioms unique_existence
#print axioms terminal
#print axioms empty
end PrefixRoot152
