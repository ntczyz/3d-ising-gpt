import PrefixRev229Port
noncomputable section
open IsingPort
namespace Rev229

local notation "L" => CLMX437.CubicInput.Port.line
local notation "R" => CLMX437.Real

set_option maxHeartbeats 4000000 in
theorem readWindow {m d : CLMX437.Cubic.Window.Profile}
    {p a k C : R}
    (h : CLMX437.Cubic.Window.Inputs CLMX437.Cubic.onset m d p a k C)
    (r : Nat) : (L).le (pinMean L r) ((L).mul C (m (r+1))) := by
  have i := CLMX437.Cubic.Window.Inputs.spin h (r+1) (by exact Nat.succ_pos r)
  have b := i (fun _ => 0) CLMX437.Cubic.Window.up
  have t := @CLMX437.le_trans R CLMX437.Real.instPreorder _ _ _
    (@CLMX437.le_abs_self R CLMX437.Real.lattice CLMX437.Real.instAddGroup _) b
  exact Eq.subst (motive := fun x => (L).le x ((L).mul C (m (r+1))))
    ((CLMX437.Cubic.Window.plus_mean CLMX437.Cubic.onset r).trans (originalCenter r).symm) t

set_option maxHeartbeats 4000000 in
theorem exportedCentral : CentralPower L := by
  obtain ⟨ν⟩ := CLMX437.ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalState_nonempty
  obtain ⟨_,_,_,_,z⟩ := CLMX437.CubicInput.Collar.transmission ν
  have ht := CLMX437.CubicInput.Collar.static_input ν
  obtain ⟨_,_,_,_,_,C,u⟩ := CLMX437.Cubic.Spatial.Static.actual ht
    (CLMX437.CubicInput.Collar.limits ν)
    (fun _ => CLMX437.CubicInput.Collar.true_annulus z)
  obtain ⟨p,v,H,g⟩ := CLMX437.Cubic.Spatial.Static.fast ht
  refine ⟨C,H,?_⟩
  intro r hr
  have e := originalIndex (r+1)
  have hp := @CLMX437.le_of_lt R CLMX437.Real.instPreorder _ _ v
  have hcast : (L).le (L).o (@CLMX437.Nat.cast R CLMX437.Real.instNatCast (r+1)) :=
    Eq.subst (motive:=fun x => (L).le (L).o x) e hr
  have w := CLMX437.Real.self_le_rpow_of_one_le hcast hp
  have q := g (r+1) (by exact Nat.succ_pos r)
  let m := CLMX437.CubicInput.Collar.m ν (r+1)
  have eq := @CLMX437.pow_two R CLMX437.Real.instMonoid m
  have t := readWindow u r
  let y := @CLMX437.HPow.hPow R R R (@CLMX437.instHPow R R CLMX437.Real.instPow)
    (@CLMX437.Nat.cast R CLMX437.Real.instNatCast (r+1)) p
  refine ⟨m,y,t,?_,?_⟩
  · exact Eq.subst (motive:=fun x => (L).le x y) e.symm w
  · exact Eq.subst (motive:=fun x => (L).le ((L).mul y x) H) eq q

#print axioms readWindow
#print axioms exportedCentral

end Rev229
