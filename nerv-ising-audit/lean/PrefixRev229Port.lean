import CubicArchive.Power
noncomputable section
open IsingPort
namespace Rev229

def pinMean (F : Line) (r : Nat) :=
  F.average r F.critical true (fun σ => F.spin true σ origin)

def CentralPower (F : Line) : Prop :=
  ∃ C H : F.R, ∀ r : Nat, F.le F.o (F.natural (r+1)) → ∃ m j : F.R,
    F.le (pinMean F r) (F.mul C m) ∧
    F.le (F.natural (r+1)) j ∧ F.le (F.mul j (F.mul m m)) H

local notation "L" => CLMX437.CubicInput.Port.line

theorem originalIndex (n : Nat) :
    (L).natural n = @CLMX437.Nat.cast CLMX437.Real CLMX437.Real.instNatCast n :=
  CLMX437.IsingPort.Reading.natural CLMX437.CubicInput.Port.standard n

set_option maxHeartbeats 2800000 in
theorem originalCenter (r : Nat) :
    pinMean L r = CLMX437.Cubic.Plus.central CLMX437.Cubic.onset (L).z r := by
  have e := CLMX437.IsingPort.Reading.center CLMX437.CubicInput.Port.standard
    CLMX437.CubicInput.Port.laws (L).critical r
  have t : (L).critical = CLMX437.Cubic.onset :=
    Eq.trans (CLMX437.IsingPort.Reading.critical CLMX437.CubicInput.Port.standard
      CLMX437.CubicInput.Port.laws) CLMX437.CubicInput.Collar.at_onset
  refine Eq.trans ?_ (CLMX437.Cubic.Plus.central_zero CLMX437.Cubic.onset r).symm
  exact e.trans (congrArg (fun a => CLMX437.Cubic.Plus.boxExpectation r a
    CLMX437.Cubic.Plus.Boundary.plus
    (fun τ => CLMX437.Cubic.Plus.localSpin CLMX437.Cubic.Plus.Boundary.plus τ (fun _ => 0))) t)

#print axioms originalIndex
#print axioms originalCenter

end Rev229
