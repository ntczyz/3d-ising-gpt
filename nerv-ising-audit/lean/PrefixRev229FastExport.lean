import PrefixRev229Control
import PrefixRev229FastAxis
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

theorem exportFast (ν : ST) : FastAxial L (moment ν) := by
  obtain ⟨p,v,H,g⟩ := CLMX437.Cubic.Spatial.Static.fast (CLMX437.CubicInput.Collar.static_input ν)
  refine ⟨p,H,@CLMX437.not_le_of_gt R CLMX437.Real.instPreorder _ _ v,?_⟩
  intro j hj x hx
  have a := g j hj
  have e := congrArg (fun y : R =>
    @CLMX437.HPow.hPow R R R (@CLMX437.instHPow R R CLMX437.Real.instPow) y p)
    (hx.trans (originalIndex j))
  have k := (CLMX437.Real.exp_mul x p).trans e
  have w := (@CLMX437.pow_two R CLMX437.Real.instMonoid (prof ν j)).trans (positiveSquare ν j).2
  have b := Eq.subst (motive:=fun d => (L).le ((L).mul
    (@CLMX437.HPow.hPow R R R (@CLMX437.instHPow R R CLMX437.Real.instPow)
      (@CLMX437.Nat.cast R CLMX437.Real.instNatCast j) p) d) H) w a
  exact Eq.subst (motive:=fun t => (L).le ((L).mul t ((L).A (moment ν) j)) H) k.symm b

theorem sendSharp : SharpSupply := by
  obtain ⟨ν⟩ := CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalState_nonempty
  exact ⟨L,CLMX437.CubicInput.Port.laws,moment ν,
    (CLMX437.IsingPort.Reading.free readStd CLMX437.CubicInput.Port.laws (moment ν)).mpr
      (CLMX437.CubicInput.free_limits ν),
    (CLMX437.IsingPort.Reading.separated readStd (moment ν)).mpr
      (CLMX437.CubicInput.direct ν),actualAxis ν,exportFast ν⟩

#print axioms exportFast
#print axioms sendSharp

end Rev229
