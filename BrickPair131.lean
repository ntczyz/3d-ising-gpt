import BrickAlgorithm131

namespace BrickPair131
open scoped BigOperators

def pair (k l H : Nat) : ℤ × ℤ :=
  ∑ d∈Finset.antidiagonal H, (BrickSum131.signedWeight d.1,BrickSum131.signedWeight d.1)*
    ∑ c∈Finset.antidiagonal d.2,∑ b∈Finset.antidiagonal c.1,
      let row := SmallBox131.table (Place131.brick b.1 b.2 c.2) l
      (row.getD k 0,row.getD l 0)

theorem physical (k l H : Nat) (kle : k≤l) (size : (l+6)/4≤H) :
    pair k l H=(3*CubicBranch130.coeff k,3*CubicBranch130.coeff l) := by
  rw [←BrickAlgorithm131.physical k l H kle (by omega),←BrickAlgorithm131.physical l l H (le_refl _) size]
  apply Prod.ext
  · simp only [pair,BrickAlgorithm131.numerator,SmallBox131.energyBox,Prod.fst_sum,Prod.fst_mul]
  · simp only [pair,BrickAlgorithm131.numerator,SmallBox131.energyBox,Prod.snd_sum,Prod.snd_mul]

end BrickPair131
