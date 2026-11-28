import LocalPhysical35
namespace Jet36Mode
open LocalPhysical35
-- No new dense excess or sparse mark. Only the upper/lower cuts and
-- the weight y^{number of covered sites} are recorded.
def crossed (r b : Nat) : List (Nat × Nat × Nat × Int) :=
  (collect (signed (0,[]) [(r,0,0)])).bind fun ((endR,rr),v) =>
    (collect (signed (0,[]) [(b,0,0)])).filterMap fun ((endB,bb),w) =>
      if endR=endB then some (rr.head!.1,bb.head!.1,two endR,v*w) else none
theorem crossed_cut : crossed 1 2=[(2,1,2,1)] ∧ crossed 2 1=[(1,2,2,1)] := by native_decide
def propagate (x : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := (x*s.2,x*s.1)
theorem positive_mode (x : ℝ) (w : Nat) :
    (propagate x)^[w] (1,1)=(x^w,x^w) := by
  induction w with
  | zero => simp
  | succ w ih => simp [Function.iterate_succ_apply',ih,propagate,pow_succ,mul_comm]
end Jet36Mode
