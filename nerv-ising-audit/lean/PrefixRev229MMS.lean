import PrefixRev229Axes
import PrefixRev229Offer
import CubicArchive.Ratio
open IsingPort
noncomputable section
namespace Rev229

local notation "L" => CLMX437.CubicInput.Port.line
local notation "R" => CLMX437.Real
local notation "ST" => CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
local notation "moment" => CLMX437.CubicInput.criticalMoments
local notation "ax" => CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.axialCorrelation
local notation "sc" => CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.spinCorrelation
local notation "prof" => CLMX437.CubicInput.Collar.m
local notation "readStd" => CLMX437.CubicInput.Port.standard

set_option maxHeartbeats 3500000

theorem realAxial (ν : ST) (j : Nat) : (L).A (moment ν) j = ax ν j :=
  (CLMX437.IsingPort.Reading.axial readStd (moment ν) j).trans (CLMX437.CubicInput.axial_eq ν j)

theorem realAnti (ν : ST) (i j : Nat) (h : i ≤ j) :
    (L).le ((L).A (moment ν) j) ((L).A (moment ν) i) := by
  rw [realAxial,realAxial]
  exact CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.axial_antitone ν h

theorem realPair (ν : ST) (u : Fin 3 → Nat) :
    moment ν 2 (sites2 u) = sc ν (offset u) := by
  unfold CLMX437.CubicInput.criticalMoments CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.spinCorrelation
  congr 1
  funext σ
  exact @CLMX437.Fin.prod_univ_two R CLMX437.Real.instCommMonoid
    (fun i => CLMX437.QFTModel.Ising3D.spinValue σ (sites2 u i))

theorem realMMS (ν : ST) (u : Fin 3 → Nat) :
    (L).le ((L).A (moment ν) (walkLength u)) (moment ν 2 (sites2 u)) := by
  have c := CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.axial_le_spinCorrelation ν (offset u)
  have e := @CLMX437.Fin.sum_univ_three Nat CLMX437.Nat.instAddCommMonoid
    (fun i => CLMX437.Int.natAbs (offset u i))
  rw [realAxial,realPair]
  exact Eq.subst (motive:=fun z => (L).le (ax ν z) (sc ν (offset u))) e c

#print axioms realAxial
#print axioms realAnti
#print axioms realPair
#print axioms realMMS

end Rev229
