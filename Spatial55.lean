import Quintic53
namespace Spatial55

structure Two where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Two.det (x : Two) := x.a*x.d-x.b*x.c
def Two.mul (x y : Two) : Two :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
theorem det_mul (x y : Two) : (x.mul y).det=x.det*y.det := by simp [Two.mul,Two.det]; ring
def D (w : ℝ) : Two := ⟨1,0,0,w⟩
def edge (g : ℝ) : Two := ⟨1,1,1,g⟩
def extend (g : ℝ) : List ℝ → Two → Two
  | [], x => x
  | w::ws, x => extend g ws ((x.mul (edge g)).mul (D w))
theorem path_det (g : ℝ) (ws : List ℝ) (x : Two) :
    (extend g ws x).det=x.det*(g-1)^ws.length*ws.prod := by
  induction ws generalizing x with
  | nil => simp [extend]
  | cons w ws ih =>
    rw [extend,ih,det_mul,det_mul]
    simp [edge,D,Two.det,pow_succ]
    ring

theorem binary_cov (x : Two) (z : ℝ) (hz : z≠0) (h : z=x.a+x.b+x.c+x.d) :
    x.d/z-(x.c+x.d)/z*((x.b+x.d)/z)=x.det/z^2 := by
  field_simp [hz]
  rw [h]
  simp [Two.det]
  ring

-- An adjacent transposition in the determinant assignment; ordered increments
-- of log lambda force strict domination by the identity matching.
theorem swap_gain (a b c d : ℝ) (incr : b-a<d-c) : a+d>b+c := by linarith

-- The identical leaf histories are summed independently.
theorem twins {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i*f j)=(∑ i ∈ s,f i)^2 := by
  simp only [← Finset.mul_sum,← Finset.sum_mul,pow_two]
end Spatial55
