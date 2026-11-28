import Hidden31
namespace Crossing32
open Hidden31 (sourceSize)
def tab (f : Nat → Nat → Int) := Array.ofFn fun i : Fin (43*512) => f (i.val/512) (i.val%512)
def coeff (v : Array Int) (k m : Nat) := v[k*512+m]!
def seed := tab fun k m => if k=0 ∧ m=0 then 1 else 0
def edge (v : Array Int) (e : Nat) := tab fun k m =>
  coeff v k m + (if k=0 then 0 else coeff v (k-1) (m ^^^ e))
def layer (v : Array Int) :=
  let a := Hidden31.edges.foldl edge v
  tab fun k m => if sourceSize m ≤ k then coeff a (k-sourceSize m) m else 0
def graph := layer (layer seed)
def row (m : Nat) := (List.range 43).map fun k => coeff graph k m
-- Classes: all equal, 3 to 1, adjacent 2 to 2, alternating.
def z (a b c d : ℝ) := a+4*b+2*c+d
def four (a b c d : ℝ) := a-4*b+2*c+d
def adj (a d : ℝ) := a-d
def opp (a c d : ℝ) := a-2*c+d
theorem class_defect (a b c d : ℝ) :
    z a b c d*four a b c d-2*(adj a d)^2+(opp a c d)^2 =
    8*(a*d-2*b^2+c^2) := by unfold z four adj opp; ring
theorem wheel_zero (j k : ℝ) (hj : j≠0) :
    (j*(2*k^2-1))*(1/j)-2*k^2+1=0 := by field_simp
theorem independent_legs (n o f e : ℝ) :
    e^4*f-2*(e^2*n)^2+(e^2*o)^2=e^4*(f-2*n^2+o^2) := by ring
def polyZ (t : ℝ) := 1*t^0+20*t^4+78*t^6+402*t^8+1640*t^10+4909*t^12+11636*t^14+17685*t^16+16840*t^18+9374*t^20+2542*t^22+376*t^24+32*t^26+1*t^28
theorem srcZ : row 0 = [1, 0, 0, 0, 20, 0, 78, 0, 402, 0, 1640, 0, 4909, 0, 11636, 0, 17685, 0, 16840, 0, 9374, 0, 2542, 0, 376, 0, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by native_decide
theorem evalZ (t : ℝ) : Hidden31.poly (row 0) t=polyZ t := by
  rw [srcZ]
  simp only [Hidden31.poly,polyZ, Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring
def polyF (t : ℝ) := 7*t^8+50*t^10+407*t^12+1720*t^14+5134*t^16+11276*t^18+17702*t^20+16888*t^22+9227*t^24+2834*t^26+291*t^28
theorem srcF : row 170 = [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 50, 0, 407, 0, 1720, 0, 5134, 0, 11276, 0, 17702, 0, 16888, 0, 9227, 0, 2834, 0, 291, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by native_decide
theorem evalF (t : ℝ) : Hidden31.poly (row 170) t=polyF t := by
  rw [srcF]
  simp only [Hidden31.poly,polyF, Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring
def polyA (t : ℝ) := 2*t^4+8*t^6+76*t^8+406*t^10+1612*t^12+5144*t^14+11408*t^16+17604*t^18+16978*t^20+9264*t^22+2676*t^24+342*t^26+16*t^28
theorem srcA : row 34 = [0, 0, 0, 0, 2, 0, 8, 0, 76, 0, 406, 0, 1612, 0, 5144, 0, 11408, 0, 17604, 0, 16978, 0, 9264, 0, 2676, 0, 342, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by native_decide
theorem evalA (t : ℝ) : Hidden31.poly (row 34) t=polyA t := by
  rw [srcA]
  simp only [Hidden31.poly,polyA, Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring
def polyB (t : ℝ) := 1*t^4+9*t^6+88*t^8+369*t^10+1667*t^12+5042*t^14+11632*t^16+17290*t^18+17215*t^20+9189*t^22+2664*t^24+357*t^26+13*t^28
theorem srcB : row 130 = [0, 0, 0, 0, 1, 0, 9, 0, 88, 0, 369, 0, 1667, 0, 5042, 0, 11632, 0, 17290, 0, 17215, 0, 9189, 0, 2664, 0, 357, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by native_decide
theorem evalB (t : ℝ) : Hidden31.poly (row 130) t=polyB t := by
  rw [srcB]
  simp only [Hidden31.poly,polyB, Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring
def positiveFactor (t : ℝ) := 1*t^0+26*t^2+175*t^4+790*t^6+2337*t^8+4768*t^10+6963*t^12+9104*t^14+12367*t^16+13902*t^18+9249*t^20+4202*t^22+1407*t^24+232*t^26+13*t^28
theorem factorization (t : ℝ) :
    polyZ t*polyF t-2*(polyA t)^2+(polyB t)^2=4*t^10*(1-t^2)^9*positiveFactor t := by
  unfold polyZ polyF polyA polyB positiveFactor
  ring
theorem two_layers_strict (t : ℝ) (h : 0<t) (hl : t<1) :
    0 < Hidden31.poly (row 0) t * Hidden31.poly (row 170) t -
      2*(Hidden31.poly (row 34) t)^2 + (Hidden31.poly (row 130) t)^2 := by
  rw [evalZ,evalF,evalA,evalB,factorization]
  have hpos : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hl) (show 0<1+t by linarith)]
  unfold positiveFactor
  positivity
end Crossing32

