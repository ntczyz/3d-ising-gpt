import IsingPort.Order
open IsingPort
noncomputable section
namespace Rev229

def offset (u : Fin 3 → Nat) : Site := fun i => Int.ofNat (u i)
def walkLength (u : Fin 3 → Nat) := u 0 + u 1 + u 2
def sites2 (u : Fin 3 → Nat) : Fin 2 → Site :=
  fun i => if i.val = 0 then origin else offset u

theorem offsetInj : Function.Injective offset := by
  intro u v e
  funext i
  exact Int.ofNat.inj (congrFun e i)

def AxisControl (F : Line) (S : F.Moments) : Prop :=
  (∀ i j : Nat, i ≤ j → F.le (F.A S j) (F.A S i)) ∧
  (∀ u, F.le (F.A S (walkLength u)) (S 2 (sites2 u))) ∧
  ∃ (m : Nat → F.R) (C : F.R), F.le F.o C ∧
    (∀ j : Nat, F.lt F.z (m j) ∧ F.mul (m j) (m j) = F.A S j) ∧
    (∀ r : Nat, F.le (F.average r F.critical true (fun σ => F.spin true σ origin))
      (F.mul C (m (r+1)))) ∧
    (∀ a j : Nat, 1 ≤ a → a ≤ j →
      F.le F.o (F.div (F.natural j) (F.natural a)) →
      ∃ b : F.R, F.le b (F.div (F.natural j) (F.natural a)) ∧
        F.le (m a) (F.mul (F.mul C b) (m j)))

def GridSupply : Prop :=
  ∃ F : Line, F.Laws ∧ ∃ S : F.Moments, F.Free S ∧ F.Separated S ∧ AxisControl F S

#print axioms offsetInj

end Rev229
