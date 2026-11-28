import Walk98

namespace Bypass102
open Sparse57 (Point)


/-- Indices 0 and r+3 are the two axis endpoints. -/
def site (r i : ℤ) : Point :=
  if i=0 then (0,0,0) else if i=r+3 then (r+1,0,0) else (i-1,1,0)

theorem induced (r i j : ℤ) (hr : 1≤r) (hi : 0≤i) (hij : i<j) (hj : j≤r+3) :
    Walk98.dist (site r i) (site r j)=1 ↔ j=i+1 := by
  unfold site Walk98.dist
  split_ifs <;> simp only [abs, sup_eq_max, sub_zero, sub_self, add_zero] <;> omega

theorem avoids (r i k : ℤ) (hk : 1≤k) (hk' : k≤r) :
    site r i ≠ (k,0,0) := by
  unfold site
  split_ifs <;> simp <;> omega

theorem injective_on_path (r i j : ℤ) (hij : i<j) (hr : 1≤r) :
    site r i ≠ site r j := by
  unfold site
  split_ifs <;> simp <;> omega

end Bypass102
