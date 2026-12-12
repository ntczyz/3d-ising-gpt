import Bridge154Cut
import Fold151RankMean
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank
open Pauli149 (Mat plus T half)
noncomputable section
namespace Bridge154
variable {I J β α : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Fintype β] [DecidableEq β]
local notation "U" => Config I
local notation "W" => Config J

def walk (C : α → Sq β) : List α → Sq β
  | [] => 1
  | x::w => C x * walk C w

theorem walk_append (C : α → Sq β) (u v : List α) :
    walk C (u++v) = walk C u * walk C v := by
  induction u with
  | nil => simp [walk]
  | cons x u ih => rw [List.cons_append,walk,walk,ih,mul_assoc]

def mark (M : Mat I) (z : ℝ) (C : U → Sq β) := fun a b => (z * M a b) • C b

theorem route_mark (M : Mat I) (z : ℝ) (C : U → Sq β) (a b : U) (v : List U) :
    route (mark M z C) b a v =
      (z^(v++[b]).length * productPath M a (v++[b])) • walk C (v++[b]) := by
  induction v generalizing a with
  | nil => simp [route,walk,mark,productPath]
  | cons x v ih =>
    rw [List.cons_append,route,ih,walk,productPath,List.length_cons,pow_succ]
    simp only [mark,smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    ring

def register (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (C : U → Sq β) :=
  ∑ a ∈ words R l, law M z (a++[plus]) • walk C (a++[plus])

theorem register_eq (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (C : U → Sq β) :
    register M z R l C = port (chain R (glue (mark M z C)) l) := by
  rw [chain_words]
  simp only [route_mark,register,law]

def target (R m : ℕ) (t : ℝ) (X : Mat J) (z : ℝ) (w : List J) (C : W → Sq β) :=
  port (chain R (Bridge153.iterate t R m (glue (mark X z C))) w)

theorem mark_start (I : Type*) [Fintype I] [DecidableEq I]
    (t q z : ℝ) (hq : 0<q) (G : Finset (J × J)) (C : W → Sq β) :
    glue (mark (T t q (Bridge153.union ∅ G)) z (fun x : Config (I⊕J) => C (x ∘ Sum.inr))) =
      base I t (glue (mark (T t q G) z C)) := by
  ext x y
  simp only [base,glue,mark,Matrix.smul_apply,smul_eq_mul,Bridge153.tensor t q hq]
  have empty (a b : Config I) : T t q ∅ a b=V t a b := by
    simp [T,half,boltzmann]
  rw [empty]
  ring

theorem transfer (R : ℕ) (u : List I) (all : ∀ i,i∈u) (nd : u.Nodup)
    (w : List J) (t q z : ℝ) (hq : 0<q) (G : Finset (J × J)) (C : W → Sq β) :
    register (T t q (Bridge153.union ∅ G)) z R (Bridge153.order u w)
      (fun x => C (x ∘ Sum.inr)) = target R u.length t (T t q G) z w C := by
  rw [register_eq,mark_start I t q z hq G C,compress R u all nd]
  rfl

#print axioms route_mark
#print axioms register_eq
#print axioms transfer
end Bridge154
