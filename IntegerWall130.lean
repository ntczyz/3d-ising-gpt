import JetDisk130

namespace IntegerWall130
open scoped BigOperators
open WallGas130
noncomputable section
variable {B : Type} [DecidableEq B] (G : Grid B)

abbrev ISeries := PowerSeries ℤ
def weight (_ : B) : ISeries := PowerSeries.X
def castSeries : ISeries →+* JetDisk130.Series := PowerSeries.map (Int.castRingHom ℝ)

theorem cast_Z (u : Finset B) :
    castSeries (G.Z weight u) = G.Z JetDisk130.weights u := by
  simp [Grid.Z,castSeries,weight,JetDisk130.weights]

theorem constant_one (u : Finset B) :
    PowerSeries.constantCoeff ℤ (G.Z weight u) = 1 := by
  classical
  let q : G.Config u := ⟨∅,Finset.empty_subset _,by intro f _; simp⟩
  unfold Grid.Z
  rw [map_sum,Finset.sum_eq_single q]
  · simp [q]
  · intro d _ h
    have emp : d.val≠∅ := fun e => h (Subtype.ext e)
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    rw [map_prod,Finset.prod_eq_zero hx]
    simp [weight]
  · simp

def inverse (u : Finset B) := PowerSeries.invOfUnit (G.Z weight u) 1
theorem inv_identity (u : Finset B) : G.Z weight u * inverse G u=1 :=
  PowerSeries.mul_invOfUnit _ 1 (constant_one G u)

theorem cast_inverse (u : Finset B) :
    castSeries (inverse G u) = (G.Z JetDisk130.weights u)⁻¹ := by
  have hr := JetDisk130.inverse_identity G u
  have hi := congrArg castSeries (inv_identity G u)
  rw [map_mul,map_one,cast_Z] at hi
  calc
    _ = ((G.Z JetDisk130.weights u)⁻¹ * G.Z JetDisk130.weights u) * castSeries (inverse G u) := by rw [hr,one_mul]
    _ = _ := by rw [mul_assoc,hi,mul_one]

def half (u : Finset B) (a : B) : ISeries := 1-inverse G u*G.Z weight (u.erase a)
def defect (u : Finset B) (a : B) : ISeries := half G u a + half G u a

theorem cast_defect (u : Finset B) (a : B) :
    castSeries (defect G u a)=JetDisk130.defectSeries G u a := by
  simp only [defect,half,map_add,map_sub,map_one,map_mul,cast_inverse,cast_Z,JetDisk130.defectSeries]

theorem coefficient_integer (u : Finset B) (a : B) (k : Nat) :
    JetDisk130.c (JetDisk130.defectSeries G u a) k=(PowerSeries.coeff ℤ k (defect G u a) : ℤ) := by
  rw [←cast_defect]
  rfl

theorem coefficient_even (u : Finset B) (a : B) (k : Nat) :
    ∃ z : ℤ, JetDisk130.c (JetDisk130.defectSeries G u a) k=((2*z : ℤ) : ℝ) := by
  use PowerSeries.coeff ℤ k (half G u a)
  rw [coefficient_integer G]
  simp [defect,two_mul]

open RectGas130

-- The integer series multiplies the actual free-spin partition function, with its
-- factor of two intact. There is no step dividing the full partition function in ℤ[[X]].
theorem free_spin_identity (X Y Z : Nat) (a : Bond) (ha : a∈sites X Y Z) :
    let Q := ∑ s : vertices X Y Z → Bool,spinWt X Y Z weight s
    defect (grid X Y Z) (sites X Y Z) a * Q =
      Q - ∑ s : vertices X Y Z → Bool,observable X Y Z weight a s := by
  dsimp only
  let G := grid X Y Z
  let u := sites X Y Z
  have idn : defect G u a*G.Z weight u=G.Z weight u-(2*G.Z weight (u.erase a)-G.Z weight u) := by
    calc
      _ = 2 * G.Z weight u-2*(G.Z weight (u.erase a))*(G.Z weight u*inverse G u) := by
        unfold defect half
        ring
      _ = _ := by rw [inv_identity]; ring
  simp only [observable_eq weight ha,spinWt,physical,signed_free]
  rw [mul_left_comm,idn]
  ring

end
end IntegerWall130
