import Harmonic87

namespace Extend88
open Harmonic87

def longer (s b : ℤ) := band s b ++
  [56*b*s^2+400*b+s^10-252*s^6+931*s^4-785*s^2-8852,
   72*b*s^3+552*b*s+s^11+5*s^9-368*s^7+1482*s^5-407*s^3-9279*s]

-- After multiplying the shell equation by E, tX=1/E+t²E.
-- The new mass is 17952 at degree ten. The I3 and I2 coefficients gain
-- 208*t^11 and 5608*t^12, respectively.
theorem shell (s b : ℤ) :
    let e := longer s b
    let mass := [1,0,5,0,16,0,136,0,1400,0,17952]
    times e e 8+s*e.getD 9 0+32*s^2+16*b*s^2+472*b=times mass e 10 ∧
    times e e 9+s*e.getD 10 0+48*s^3+5800*s+16*b*s^3+224*b*s=times mass e 11 := by
  dsimp only
  constructor <;> norm_num [longer,band,times,List.range_succ,List.getD] <;> ring
end Extend88
