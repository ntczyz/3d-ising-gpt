import SevenCube131
import Inscribed131
namespace SevenGap131
open SlabOrder131 MinimalSector131

theorem exact_gap (n : Nat) (hn : 6≤n) :
    (CubicBranch130.coeff 30 : ℝ)-
      slabs 2 n (LowerDim131.project (RodCorrection131.energy 30))/3=48020 := by
  calc
    _ = ((objects 2).card:ℝ)*(2*(order 2:ℝ))/3 := Inscribed131.residual 2 n (by decide)
      (by change 30<4*n+10; omega)
    _ = _ := by rw [SevenCube131.geometric_count]; norm_num [order]

end SevenGap131
