import PrefixRev229Axes
open IsingPort
noncomputable section
namespace Rev229

def FastAxial (F : Line) (S : F.Moments) : Prop :=
  ∃ p H : F.R, F.lt F.o p ∧ ∀ j : Nat, 1 ≤ j → ∀ x : F.R, F.exp x = F.natural j →
    F.le (F.mul (F.exp (F.mul x p)) (F.A S j)) H

def SharpSupply : Prop :=
  ∃ F : Line, F.Laws ∧ ∃ S : F.Moments, F.Free S ∧ F.Separated S ∧
    AxisControl F S ∧ FastAxial F S

theorem sharpToGrid : SharpSupply → GridSupply := by
  rintro ⟨F,hf,S,fr,h,a,_⟩
  exact ⟨F,hf,S,fr,h,a⟩

#print axioms sharpToGrid

end Rev229
