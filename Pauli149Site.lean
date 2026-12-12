import Tile148
import Witness148

open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section

abbrev Mat (I : Type*) := Matrix (Config I) (Config I) ℝ

variable {I : Type*} [Fintype I] [DecidableEq I]

def chi (S : Finset I) (x : Config I) := color (fun i => spin (x i)) S
def word (S : Finset I) (F : Config I) : Mat I :=
  Matrix.of fun x y => if Tile148.flip F x=y then chi S x else 0
def turn (F : Config I) (G : Finset I) : Config I :=
  fun i => if i ∈ G then !(F i) else F i

def delta (x y : Bool) : ℝ := if x=y then 1 else 0

theorem local_signed (t : ℝ) (ht : t ≠ 0) (b x y : Bool) :
    (∑ z : Bool, edge t⁻¹ x z * (spin z * edge t (if b then !z else z) y)) =
      spin x * (Witness148.flip t * delta (!(if b then !x else x)) y +
                Witness148.stay t * delta (if b then !x else x) y) := by
  cases b <;> cases x <;> cases y <;>
    norm_num [Fintype.sum_bool, edge, spin, delta, Witness148.flip,Witness148.stay] <;>
    field_simp <;> ring

theorem local_plain (t : ℝ) (ht : t ≠ 0) (b x y : Bool) :
    (∑ z : Bool, edge t⁻¹ x z * edge t (if b then !z else z) y) =
      delta (if b then !x else x) y := by
  cases b <;> cases x <;> cases y <;>
    norm_num [Fintype.sum_bool, edge, spin, delta] <;> field_simp <;> ring

#print axioms local_signed
#print axioms local_plain
end
end Pauli149
