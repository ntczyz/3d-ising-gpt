import PrefixRev229MMS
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

theorem positiveSquare (ν : ST) (j : Nat) :
    (L).lt (L).z (prof ν j) ∧ (L).mul (prof ν j) (prof ν j) = (L).A (moment ν) j := by
  have p := CLMX437.CubicInput.Collar.m_pos ν j
  have k := CLMX437.Real.sqrt_pos.mp p
  have w := @CLMX437.le_of_lt R CLMX437.Real.instPreorder _ _ k
  exact ⟨@CLMX437.not_le_of_gt R CLMX437.Real.instPreorder _ _ p,
    (CLMX437.Real.mul_self_sqrt w).trans (realAxial ν j).symm⟩

theorem linearScale (j a : Nat) (p : R)
    (hp : @CLMX437.LE.le R CLMX437.Real.instLE p (L).o)
    (h : (L).le (L).o ((L).div ((L).natural j) ((L).natural a))) :
    (L).le (CLMX437.Cubic.Window.q j a p) ((L).div ((L).natural j) ((L).natural a)) := by
  let t := (L).div ((L).natural j) ((L).natural a)
  have d := CLMX437.IsingPort.Reading.div readStd ((L).natural j) ((L).natural a)
  have l : @CLMX437.LE.le R CLMX437.Real.instLE (L).o t := h
  have s := CLMX437.Real.rpow_le_rpow_of_exponent_le l hp
  have e := CLMX437.Real.rpow_one t
  have w := Eq.subst (motive:=fun v => (L).le
    (@CLMX437.HPow.hPow R R R (@CLMX437.instHPow R R CLMX437.Real.instPow) t p) v) e s
  conv at d => rhs; rw [originalIndex,originalIndex]
  exact Eq.subst (motive:=fun x => (L).le
    (@CLMX437.HPow.hPow R R R (@CLMX437.instHPow R R CLMX437.Real.instPow) x p) t) d
    (show (L).le (@CLMX437.HPow.hPow R R R (@CLMX437.instHPow R R CLMX437.Real.instPow) t p) t from w)

theorem actualAxis (ν : ST) : AxisControl L (moment ν) := by
  obtain ⟨_,_,_,_,z⟩ := CLMX437.CubicInput.Collar.transmission ν
  have ht := CLMX437.CubicInput.Collar.static_input ν
  obtain ⟨_,_,p,_,_,C,u⟩ := CLMX437.Cubic.Spatial.Static.actual ht
    (CLMX437.CubicInput.Collar.limits ν)
    (fun _ => CLMX437.CubicInput.Collar.true_annulus z)
  refine ⟨realAnti ν,realMMS ν,prof ν,C,u.hC,positiveSquare ν,readWindow u,?_⟩
  intro a j ha haj h
  have hp := @CLMX437.le_of_lt R CLMX437.Real.instPreorder _ _ u.hp
  exact ⟨CLMX437.Cubic.Window.q j a p,linearScale j a p hp h,u.mRatio a j ha haj⟩

theorem sendGrid : GridSupply := by
  obtain ⟨ν⟩ := CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalState_nonempty
  exact ⟨L,CLMX437.CubicInput.Port.laws,moment ν,
    (CLMX437.IsingPort.Reading.free readStd CLMX437.CubicInput.Port.laws (moment ν)).mpr
      (CLMX437.CubicInput.free_limits ν),
    (CLMX437.IsingPort.Reading.separated readStd (moment ν)).mpr
      (CLMX437.CubicInput.direct ν),actualAxis ν⟩

#print axioms positiveSquare
#print axioms linearScale
#print axioms actualAxis
#print axioms sendGrid

end Rev229
