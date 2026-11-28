import BrickPair131

namespace BrickTwentyEight131

theorem computed : BrickPair131.pair 26 28 8=(3*129740,3*(-420644)) := by native_decide

theorem physical : CubicBranch130.coeff 26=129740 ∧ CubicBranch130.coeff 28= -420644 := by
  have eqn := (BrickPair131.physical 26 28 8 (by decide) (by decide)).symm.trans computed
  obtain ⟨lo,hi⟩ := Prod.mk.inj eqn
  omega

end BrickTwentyEight131
