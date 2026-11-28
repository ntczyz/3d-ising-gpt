import Crossing32
namespace Memory32
open Crossing32
-- X is center spin times the sum of the four arms.
def perturb := tab fun k m =>
  if k=0 ∧ m ∈ ([18,24,48,144] : List Nat) then 1 else 0
def read (v : Array Int) (m : Nat) := (List.range 22).map fun k => coeff v k m
def before := layer seed
def response := layer perturb
theorem invisible (v : Fin 512) (h : (v.val &&& 170)=v.val) :
    coeff perturb 0 v.val=0 := by
  revert h v
  native_decide
def z (t : ℝ) := 1*t^0+4*t^4+4*t^6+7*t^8
theorem z_graph (t : ℝ) : Hidden31.poly (read before 0) t=z t := by
  have h : read before 0 = [1, 0, 0, 0, 4, 0, 4, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by native_decide
  rw [h]
  simp only [Hidden31.poly,z,Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring
def a (t : ℝ) := 2*t^4+2*t^6+8*t^8+2*t^10+2*t^12
theorem a_graph (t : ℝ) : Hidden31.poly (read before 34) t=a t := by
  have h : read before 34 = [0, 0, 0, 0, 2, 0, 2, 0, 8, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by native_decide
  rw [h]
  simp only [Hidden31.poly,a,Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring
def dz (t : ℝ) := 4*t^1+8*t^3+16*t^5+24*t^7+12*t^9
theorem dz_graph (t : ℝ) : Hidden31.poly (read response 0) t=dz t := by
  have h : read response 0 = [0, 4, 0, 8, 0, 16, 0, 24, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by native_decide
  rw [h]
  simp only [Hidden31.poly,dz,Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring
def da (t : ℝ) := 2*t^3+10*t^5+20*t^7+20*t^9+10*t^11+2*t^13
theorem da_graph (t : ℝ) : Hidden31.poly (read response 34) t=da t := by
  have h : read response 34 = [0, 0, 0, 2, 0, 10, 0, 20, 0, 20, 0, 10, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] := by native_decide
  rw [h]
  simp only [Hidden31.poly,da,Int.cast_ofNat,Int.cast_zero,Int.cast_one]
  ring
theorem determinant (t : ℝ) :
    z t*da t-a t*dz t = 2*t^3*(1-t^2)^3*(1+t^2)^2*(1+t^4)*(1+2*t^2+5*t^4) := by
  unfold z da a dz
  ring
theorem distinguish (t e : ℝ) (h : 0<t) (h1 : t<1) (he : 0<e) :
    a t*(z t+e*dz t) < (a t+e*da t)*z t := by
  have ht : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+t by linarith)]
  have hh : 0<z t*da t-a t*dz t := by rw [determinant]; positivity
  nlinarith [mul_pos he hh]
end Memory32
