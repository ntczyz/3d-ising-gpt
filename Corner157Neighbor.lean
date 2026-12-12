import Corner157
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner157
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ}
local notation "U" => Config I

def visible (t : ℝ) (c x y : U) :=
  V t c x * V t c y ≠ V t (opp c) x * V t (opp c) y

theorem next_left (ht : 0<t) (lt : t<1) (i : I) {c x y : U}
    (z : ¬visible t c x y) : visible t c (toggle i x) y := by
  unfold visible at *
  rw [vis ht lt] at z ⊢
  rw [←not_not.mp z]
  exact (mul_left_inj' ((Bridge157.ready ht lt (∅ : Finset (I×I))).v c y).ne').not.mpr
    (unequal ht lt i c x)

theorem next_right (ht : 0<t) (lt : t<1) (i : I) {c x y : U}
    (z : ¬visible t c x y) : visible t c x (toggle i y) := by
  have e (x y : U) : visible t c x y ↔ visible t c y x := by
    unfold visible
    rw [mul_comm (V t c x),mul_comm (V t (opp c) x)]
  exact (e _ _).mpr (next_left ht lt i ((e _ _).not.mp z))

theorem both (ht : 0<t) (lt : t<1) (i : I) {c x y : U}
    (z : ¬visible t c x y) (same : x i=y i) :
    visible t c (toggle i x) (toggle i y) := by
  unfold visible at *
  rw [vis ht lt] at z ⊢
  rw [←not_not.mp z]
  have k : V t c (toggle i x)*V t c y=V t c x*V t c (toggle i y) := by
    rw [switch_right,switch_right,head i t c x,head i t c y,same]
    ring
  have p := (Bridge157.ready ht lt (∅ : Finset (I×I))).v
  intro e
  have h : V t c (toggle i x)*V t c (toggle i x) = V t c x*V t c x := by
    apply mul_right_cancel₀ (p c y).ne'
    rw [mul_assoc,k,←mul_assoc,mul_comm (V t c (toggle i x)) (V t c x),mul_assoc,e,
      ←mul_assoc]
  exact unequal ht lt i c x (by nlinarith only [p c (toggle i x),p c x,h])

theorem local_pair (t : ℝ) (i : I) (x y z : U) (same : x i=y i) :
    (1-t^2)*(V t x z*V t y z + V t (toggle i x) z*V t (toggle i y) z) =
      (2*(1+t^2))*(V t x z*V t (toggle i y) z) := by
  rw [switch_left,switch_left,head i t x z,head i t y z,same]
  have f (a b : Bool) :
      (1-t^2)*(edge t a b*edge t a b+edge t (!a) b*edge t (!a) b) =
        (2*(1+t^2))*(edge t a b*edge t (!a) b) := by
    cases a <;> cases b <;> simp [edge,spin] <;> ring
  linear_combination rest i t x z * rest i t y z * f (y i) (z i)

#print axioms next_left
#print axioms next_right
#print axioms both
#print axioms local_pair
end Corner157
