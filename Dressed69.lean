import Layer68
namespace Dressed69

-- The pair insertion intersecting both endpoints of itself squares to u².
theorem inverse_factor {R : Type*} [CommRing R] (w z : R) :
    (1+w*z)*(1-w*z)=1-w^2*z^2 := by ring
theorem branch_span (u a b X : ℝ) :
    (1+u*b*X)-(1+u*a*X) = u*(b-a)*X := by ring
theorem centered (joint e f a b : ℝ) :
    joint-a*f-b*e+a*b = (joint-e*f)+(a-e)*(b-f) := by ring
theorem three_signs (x y z : ℝ) : 0 ≤ x*y ∨ 0 ≤ x*z ∨ 0 ≤ y*z := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    rcases le_total 0 z with hz|hz <;>
    first | exact Or.inl (mul_nonneg hx hy) | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hy)
          | exact Or.inr (Or.inl (mul_nonneg hx hz))
          | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hz))
          | exact Or.inr (Or.inr (mul_nonneg hy hz))
          | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hy hz))

def edges := #[3,6,24,48,9,18,36]
def bins (a : Nat) := (List.range 8).map (fun n => ((List.range 128).filter (fun k =>
  let ids := (List.range 7).filter (fun j => k.testBit j)
  ids.length == n && ids.foldl (fun s j => s ^^^ edges[j]!) 0 == a)).length)
theorem graph_data : [0,9,18,36,27,45,54].map bins =
    [[1,0,0,0,2,0,1,0],[0,1,0,1,0,2,0,0],[0,1,0,2,0,0,0,1],[0,1,0,1,0,2,0,0],
    [0,0,2,0,1,0,1,0],[0,0,1,0,3,0,0,0],[0,0,2,0,1,0,1,0]] := by native_decide
def Z (t : ℝ) := 1+2*t^4+t^6
def side (t : ℝ) := t+t^3+2*t^5
def middle (t : ℝ) := t+2*t^3+t^7
theorem factors (t : ℝ) :
    (2*t^2+t^4+t^6)*Z t-side t*middle t = t^2*(1-t^2)^3*(1+t^2+t^4) ∧
    (t^2+3*t^4)*Z t-side t^2 = t^4*(1-t^2)^3 := by
  unfold Z side middle
  constructor <;> ring

theorem tuned_square (t : ℝ) :
    (2*t^2)*(1+t^4) - (2*t+2*t^3)*(t+t^3) + (2*t)*(2*t^3)=0 := by ring
end Dressed69
