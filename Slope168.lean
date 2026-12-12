import Gate167Column
open Gate165 Grid166 Grid167 Vacuum166 Hyper167 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Slope168

/-- The shift tuple used in code has order (constant, z, y, x). -/
def charge (r : Tag) (a : Shift) : ℝ :=
  spin a.2.2.2 * h r.1 1 r.2 + spin a.2.2.1 * h r.1 3 r.2 + spin a.2.1 * h r.1 7 r.2

def orient (t : ℝ) (b : Bool) := if b then -t else t

theorem row (t : ℝ) (r : Tag) (a : Shift) :
    walsh (cube t) (code (r,a)) =
      G (orient t a.2.2.2) r.1 1 r.2 * G (orient t a.2.2.1) r.1 3 r.2 *
      G (orient t a.2.1) r.1 7 r.2 := by
  obtain ⟨c,z,y,x⟩ := a
  cases c <;> cases z <;> cases y <;> cases x <;>
    simp only [on_cube,code,move,Bool.false_eq_true,if_true,if_false,alongAll,
      alongZ,alongY,alongX,rowX,rowY,rowZ,orient]

theorem polar (K : ℝ) (b s : Bool) (i j : Port) :
    cosh K ^ 4 * G (orient (tanh K) b) s i j = exp (K*(spin b*h s i j)) := by
  cases b
  · simpa [orient,spin,mul_comm K] using powered K s i j
  · simpa [orient,spin,tanh_neg,cosh_neg,mul_comm K] using powered (-K) s i j

theorem boltz_code (K : ℝ) (r : Tag) (a : Shift) :
    boltz K (code (r,a)) = exp (K*charge r a) := by
  have w : cube (tanh K)=fromPairs (tanh K) := funext (two_sectors _)
  rw [boltz,cube_physical,←w,row,charge,mul_add,mul_add,exp_add,exp_add,
    ←polar,←polar,←polar]
  ring

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

theorem lifted (K : ℝ) (r : B → Tag) (a : B → Shift) :
    body K (lift r a) = exp (K * ∑ b,charge (r b) (a b)) := by
  rw [body,mul_sum,Real.exp_sum]
  exact prod_congr rfl (fun b _ => boltz_code K (r b) (a b))

def columnZ (K : ℝ) (L : Layout B V) (r : B → Tag) :=
  ∑ a ∈ matching L r,exp (K * ∑ b,charge (r b) (a b))

theorem from_column (K : ℝ) (L : Layout B V) {r : B → Tag}
    (q : survives L mask r) (w : Fintype.card V=4*Fintype.card B) :
    (∑ l ∈ words L,value K L l r) * ((kernel (record L)).card:ℝ) = columnZ K L r := by
  rw [Grid167.column K L q w,columnZ]
  exact sum_congr rfl (fun a _ => lifted K r a)

theorem fixed (K : ℝ) (L : Layout B V) {r : B → Tag} {x : State V} (q : read L x=r) :
    (∏ b,boltz K (x ∘ L b)) =
      exp (K * ∑ b,charge (r b) (shift (x ∘ L b))) := by
  subst r
  rw [←lifted]
  exact prod_congr rfl (fun b _ => congrArg (boltz K) (write_back (x ∘ L b)).symm)

open Grid165
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

theorem original (e : Motion I J H) (K : ℝ) (m : Block I J H → Axis) :
    Z e K = ∑ r ∈ words (layout e m),columnZ K (layout e m) r := by
  rw [ising e K m,bothWords,sum_comm,sum_mul]
  refine sum_congr rfl (fun r q => ?_)
  exact from_column K (layout e m) ((allowed (frame e m) r).mpr q) Hyper167.site_count

#print axioms row
#print axioms boltz_code
#print axioms lifted
#print axioms from_column
#print axioms fixed
#print axioms original
end Slope168
