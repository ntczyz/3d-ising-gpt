import Numerator36
import Bands34
namespace Pole36
def terms := Numerator36.numerator.toList.enum.bind fun (i,p) =>
  p.toList.enum.map fun (j,c) => (10-i+j,c)
def reversedCoeffs := (List.range 21).map fun k =>
  ((terms.map fun (h,c) => if h=k then c else 0).sum : ℤ)
theorem coefficients : (terms.all fun (k,_) => k≤20)=true ∧ reversedCoeffs =
    [0,0,0,0,0,0,0,-64,-128,-64,0,0,0,0,0,0,0,0,0,0,0] := by native_decide
def reversed (x : ℝ) := reversedCoeffs.foldr (fun c a => (c:ℝ)+x*a) 0
theorem pole (x : ℝ) : reversed x = -64*x^7*(1+x)^2 := by
  unfold reversed
  rw [coefficients.2]
  norm_num
  ring
def revD (x : ℝ) := x^3-(1+2*x)*x^2-(x+2*x^2)*x+x^3
theorem evaluated_D (x : ℝ) : revD x= -2*x^2*(1+x) := by unfold revD; ring
theorem amplitude (x : ℝ) :
    (1+x)*reversed x = 8*x*(revD x)^3 := by rw [pole,evaluated_D]; ring
end Pole36

