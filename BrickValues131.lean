import BrickAlgorithm131

namespace BrickValues131

theorem computed : BrickAlgorithm131.coefficient 18=1252 ∧
    BrickAlgorithm131.coefficient 20= -3740 ∧
    BrickAlgorithm131.coefficient 22=12452 ∧
    BrickAlgorithm131.coefficient 24= -39388 := by native_decide

theorem physical : CubicBranch130.coeff 18=1252 ∧
    CubicBranch130.coeff 20= -3740 ∧
    CubicBranch130.coeff 22=12452 ∧
    CubicBranch130.coeff 24= -39388 := by
  simpa only [BrickAlgorithm131.coefficient_correct] using computed

end BrickValues131
