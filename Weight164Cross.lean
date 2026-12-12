import Weight164Cube
open Classical
noncomputable section
namespace Weight164

def w (i : Fin 21) (t : ℝ) := decode (code i) t

/- Two leaves on two adjacent cubes. -/
theorem crossing (t : ℝ) :
    t^2 * w 1 t ^ 2 - w 17 t ^ 2 =
      (t^2)^2 * (1+t^2)^4 * (2*t^2-1) * (t^2-1) * (2*(t^2)^2+t^2+1) := by
  change t^2 * (8 * t^1 * ((t^2+1)/2) * ((t^2+1)/2) * ((2*t^4-t^2+1)/2))^2 -
    (8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * 1)^2 = _
  ring

theorem coincide {t : ℝ} (h : t^2=1/2) :
    t^2 * w 1 t ^ 2 = w 17 t ^ 2 := by
  apply sub_eq_zero.mp
  rw [crossing,h]
  norm_num

/- Two additional equalities when summing all four local cosets per boundary. -/
theorem boundary23 (t : ℝ) :
    w 10 t + 2*w 12 t + w 18 t = w 9 t + 2*w 12 t + w 19 t := by
  change 8*t^3*((3*t^4+1)/4)*1*1 + 2*w 12 t + 8*t^5*((t^4+3)/4)*1*1 =
    8*t^3*((t^2+1)/2)*((t^4+1)/2)*1 + 2*w 12 t + 8*t^5*((t^2+1)/2)*1*1
  ring

theorem boundary27 (t : ℝ) :
    w 6 t + w 16 t + 2*w 17 t = w 5 t + w 15 t + w 17 t + w 20 t := by
  change 8*t^2*((t^2+1)/2)*((3*t^4+1)/4)*1 + 8*t^4*((t^2+1)/2)*((t^4+3)/4)*1 +
    2*(8*t^4*((t^2+1)/2)*((t^2+1)/2)*1) =
    8*t^2*((t^2+1)/2)*((t^2+1)/2)*((t^4+1)/2) + 8*t^4*((t^4+1)/2)*1*1 +
    8*t^4*((t^2+1)/2)*((t^2+1)/2)*1 + 8*t^6*1*1*1
  ring

#print axioms crossing
#print axioms coincide
#print axioms boundary23
#print axioms boundary27
end Weight164
