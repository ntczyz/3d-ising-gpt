import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TetrahedralPeel
noncomputable section

abbrev Site := ℤ × ℤ × ℤ
def nn : Site → List Site
  | (x,y,z) => [(x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1)]
def height : Site → ℤ
  | (x,y,z) => |x|+|y|+|z|
def onLevel (p : Site) (h : ℤ) := (nn p).filter (fun q => decide (height q = h))

-- All six incident edges and the parent lists of all four outer centers.
-- Reflection in z=0 gives the other center with three parents.
theorem octa_ridge (x y : ℤ) (hx : 0<x) (hy : 0<y) :
    onLevel (x,y,0) (x+y-1) = [(x-1,y,0),(x,y-1,0)] ∧
    onLevel (x,y,0) (x+y+1) = [(x+1,y,0),(x,y+1,0),(x,y,1),(x,y,-1)] ∧
    onLevel (x+1,y,0) (x+y) = [(x,y,0),(x+1,y-1,0)] ∧
    onLevel (x,y+1,0) (x+y) = [(x-1,y+1,0),(x,y,0)] ∧
    onLevel (x,y,1) (x+y) = [(x-1,y,1),(x,y-1,1),(x,y,0)] ∧
    onLevel (x,y,-1) (x+y) = [(x-1,y,-1),(x,y-1,-1),(x,y,0)] := by
  simp (disch := omega) [onLevel,nn,height,List.filter,decide_eq_true,decide_eq_false,
    abs_of_nonneg (show 0≤x by omega),
    abs_of_nonneg (show 0≤y by omega), abs_of_nonneg (show 0≤x-1 by omega),
    abs_of_nonneg (show 0≤y-1 by omega),abs_of_nonneg (show 0≤x+1 by omega),
    abs_of_nonneg (show 0≤y+1 by omega),
    abs_of_nonneg (show 0≤x+1+1 by omega),abs_of_nonneg (show 0≤y+1+1 by omega)]

-- Each bond has been divided by cosh K and the eliminated spin averaged.
def star3 (t a b c : ℝ) :=
  ((1+t*a)*(1+t*b)*(1+t*c)+(1-t*a)*(1-t*b)*(1-t*c))/2

theorem outer_triangle (t a b c : ℝ) :
    star3 t a b c = 1+t^2*(a*b+b*c+c*a) := by unfold star3; ring

theorem outer_edge (t a b : ℝ) :
    ((1+t*a)*(1+t*b)+(1-t*a)*(1-t*b))/2 = 1+t^2*a*b := by ring

-- The two pinned neighbors on the inward side of the triangular face
-- have opposite signs and equal induced coupling.
theorem pins_cancel (j s : ℝ) (hs : s^2=1) :
    (1+j*s)*(1-j*s)=1-j^2 := by nlinarith [congrArg (j^2 * ·) hs]

def kernel (t w a b c d : ℝ) :=
  ((1+t*a)*(1+t*b)*(1+w*c)*(1+w*d)+
   (1-t*a)*(1-t*b)*(1-w*c)*(1-w*d))/2
def A (t w : ℝ) := (1+t^2)*(1+w^2)
def B (t w : ℝ) := (1-t^2)*(1-w^2)
def C (t w : ℝ) := (1+t^2)*(1-w^2)
def D (t w : ℝ) := (1-t^2)*(1+w^2)
def signR (x : Bool) : ℝ := if x then -1 else 1

-- This table checks every possible assignment of the four remaining spins.
theorem local_table (t w : ℝ) (a b c d : Bool) :
    kernel t w (signR a) (signR b) (signR c) (signR d) =
    if a=b then
      if c=d then (if a=c then A t w+4*t*w else A t w-4*t*w)
      else C t w
    else if c=d then D t w else B t w := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [kernel,signR,A,B,C,D] <;> ring

-- The products over positive/negative four-spin parity are the squares
-- of evenRoot and oddRoot respectively (multiplicities in local_table).
def evenRoot (t w : ℝ) := (A t w+4*t*w)*(A t w-4*t*w)*(B t w)^2
def oddRoot (t w : ℝ) := (C t w * D t w)^2

theorem product_ratio (t w : ℝ) :
    evenRoot t w * (A t w)^2 =
    oddRoot t w * ((A t w)^2-(4*t*w)^2) := by
  unfold evenRoot oddRoot A B C D
  ring

theorem quartic_strict (t w : ℝ) (ht : 0<t) (ht' : t<1)
    (hw : 0<w) (hw' : w<1) :
    0 < evenRoot t w ∧ evenRoot t w < oddRoot t w := by
  have ht2 : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht') (show 0<1+t by linarith)]
  have hw2 : 0 < 1-w^2 := by nlinarith [mul_pos (sub_pos.mpr hw') (show 0<1+w by linarith)]
  have hgap : 0 < A t w-4*t*w := by
    have h : A t w-4*t*w=(1-t)^2*(1+w^2)+2*t*(1-w)^2 := by unfold A; ring
    have hs : 0 < (1-t)^2 := pow_pos (sub_pos.mpr ht') _
    rw [h]; positivity
  have ha : 0 < A t w := by unfold A; positivity
  have hb : 0 < B t w := mul_pos ht2 hw2
  have ho : 0 < oddRoot t w := by unfold oddRoot C D; positivity
  constructor
  · unfold evenRoot; positivity
  · apply lt_of_mul_lt_mul_right (a := (A t w)^2) _ (by positivity)
    rw [product_ratio]
    nlinarith [mul_pos ho (show 0 < (4*t*w)^2 by positivity)]

def parityProduct (even : Bool) (f : Bool → Bool → Bool → Bool → ℝ) :=
  ([false,true].map fun a => ([false,true].map fun b =>
    ([false,true].map fun c =>
      f a b c (if even then xor (xor a b) c else !(xor (xor a b) c))).prod).prod).prod

theorem parity_products (t w : ℝ) :
    let f := fun a b c d => kernel t w (signR a) (signR b) (signR c) (signR d)
    parityProduct true f = (evenRoot t w)^2 ∧
    parityProduct false f = (oddRoot t w)^2 := by
  dsimp only
  simp [parityProduct,local_table,evenRoot,oddRoot]
  constructor <;> ring

theorem quartic_log (t w : ℝ) (ht : 0<t) (ht' : t<1)
    (hw : 0<w) (hw' : w<1) :
    Real.log ((evenRoot t w)^2/(oddRoot t w)^2)/16 =
      Real.log (1-(4*t*w/A t w)^2)/8 ∧
    Real.log (1-(4*t*w/A t w)^2)/8 < 0 := by
  obtain ⟨he,hlt⟩ := quartic_strict t w ht ht' hw hw'
  have ho := lt_trans he hlt
  have ha : 0 < A t w := by unfold A; positivity
  have ratio : evenRoot t w / oddRoot t w = 1-(4*t*w/A t w)^2 := by
    rw [div_pow]
    field_simp [ne_of_gt ha, ne_of_gt ho]
    nlinarith only [product_ratio t w]
  rw [← ratio, ← div_pow, Real.log_pow]
  constructor
  · ring
  · exact div_neg_of_neg_of_pos (Real.log_neg (div_pos he ho) ((div_lt_one ho).mpr hlt)) (by norm_num)

-- At a face-interior point there are three original and six induced
-- neighbors. Fix one original spin to + and balance four induced spins.
def faceKernel (t w : ℝ) (a b c d : Bool) :=
  let x := signR a
  let y := signR b
  let z := signR c
  let u := signR d
  ((1+t)*(1+t*x)*(1+t*y)*(1+w*z)*(1+w*u)+
   (1-t)*(1-t*x)*(1-t*y)*(1-w*z)*(1-w*u))/2

theorem face_difference (t w : ℝ) :
    parityProduct true (faceKernel t w) - parityProduct false (faceKernel t w) =
    -(32*t^2*w^2*(1-t^2)^7*(1+t^2)*(1-w^2)^4*
       ((1+w^2)^2-(2*t*w)^2)) := by
  simp [parityProduct,faceKernel,signR]
  ring

theorem face_strict (t w : ℝ) (ht : 0<t) (ht' : t<1) (hw : 0<w) (hw' : w<1) :
    parityProduct true (faceKernel t w) < parityProduct false (faceKernel t w) := by
  apply sub_neg.mp
  rw [face_difference]
  have ht2 : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht') (show 0<1+t by linarith)]
  have hw2 : 0 < 1-w^2 := by nlinarith [mul_pos (sub_pos.mpr hw') (show 0<1+w by linarith)]
  have h : 0 < 1+w^2-2*t*w := by nlinarith [sq_nonneg (1-w),mul_pos (sub_pos.mpr ht') hw]
  have hh : 0 < (1+w^2)^2-(2*t*w)^2 := by
    nlinarith [mul_pos h (show 0<1+w^2+2*t*w by positivity)]
  exact neg_neg_of_pos (by positivity)

end
end TetrahedralPeel
