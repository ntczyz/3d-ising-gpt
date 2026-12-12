import Weight164Cube
open Classical
namespace Weight164

/- Differences of two binary edge selections on an oriented cube. -/
abbrev Plane := Bool → Bool → Bool
abbrev Fibre := Bool → Bool → Bool → Bool

def pathZero (f : Fibre) :=
  (∀ y z, f false y z = f true y z) ∧
  (∀ z, f true false z = f true true z) ∧
  f true true false = f true true true

theorem external (f : Fibre) (zero : pathZero f)
    (missing : ∃ x y z, f x y z = false) : ∀ x y z, f x y z = false := by
  have eq (x y z : Bool) : f x y z = f true true true := by
    calc
      _ = f true y z := by cases x; exact zero.1 y z; rfl
      _ = f true true z := by cases y; exact zero.2.1 z; rfl
      _ = f true true true := by cases z; exact zero.2.2; rfl
  obtain ⟨a,b,c,h⟩ := missing
  intro x y z
  rw [eq x y z,←eq a b c,h]

def localZero (X Y Z : Plane) :=
  (∀ z, Y false z = Y true z) ∧
  (∀ y, Z false y = Z true y) ∧ Z true false = Z true true ∧
  (∀ x y z, xor (xor (X y z) (Y x z)) (Z x y) = false)

theorem internal (X Y Z : Plane) :
    localZero X Y Z ↔ ∃ a : Bool → Bool, ∃ c : Bool,
      (∀ y z, X y z = xor (a z) c) ∧
      (∀ x z, Y x z = a z) ∧ (∀ x y, Z x y = c) := by
  constructor
  · rintro ⟨p,q,r,h⟩
    have u (x z : Bool) : Y x z = Y true z := by cases x; exact p z; rfl
    have v (x y : Bool) : Z x y = Z true true := by
      calc
        _ = Z true y := by cases x; exact q y; rfl
        _ = Z true true := by cases y; exact r; rfl
    refine ⟨Y true,Z true true,?_,u,v⟩
    intro y z
    have w := h true y z
    rw [v true y] at w
    simpa using w
  · rintro ⟨a,c,i,j,k⟩
    refine ⟨fun z => by rw [j,j],fun y => by rw [k,k],by rw [k,k],?_⟩
    intro x y z
    rw [i,j,k]
    cases a z <;> cases c <;> rfl

#print axioms external
#print axioms internal
end Weight164

