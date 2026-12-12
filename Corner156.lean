import Flip155Dual
open Corner155 Bridge155 Mirror150 Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Corner156
variable {I : Type*} [Fintype I] [DecidableEq I]

def dressed (t : ℝ) (F : Finset (I×I)) (c : Config I) (n : ℕ) :
    Sq (Line (Config I) n) :=
  fun u v => wire (plane t F) (V t) c u * square (plane t F) (V t) n u v

end Corner156
