import Seam66
namespace Shell67

-- Returns of a relative walk are measured along either length-2d branch.
def countMarks (d : ℕ) (first last : Option ℕ) : ℕ :=
  match first,last with
  | some a, some b => (2*a-1)*(4*d-2*b-1)
  | _,_ => (4*d).choose 2

def bridges (d : ℕ) : ℕ → ℕ → ℤ → Option ℕ → Option ℕ → ℕ
  | 0, _, h, a, b => if h=0 then countMarks d a b else 0
  | n+1, s, h, a, b =>
    let hit := s>0 && h==0
    let first := if hit then a.orElse (fun _ => some s) else a
    let last := if hit then some s else b
    bridges d n (s+1) (h+1) first last + bridges d n (s+1) (h-1) first last

theorem first_eight : (List.range 8).all (fun k =>
    let d := k+1
    bridges d (2*d) 0 0 none none + 4*4^d == (12*d+2)*(2*d).choose d) = true := by
  native_decide

-- (8D²-2D)P + ((4D-1)P)^2/(1-P), z=√(1-4x), D=x d/dx.
theorem collapse (z : ℝ) (hz : z ≠ 0) :
    8*((1-z^4)/(4*z^3))-2*((1-z^2)/(2*z))+
    (4*((1-z^2)/(2*z))-(1-z))^2/z =
      2-4/z-4/z^2+6/z^3 := by field_simp; ring

theorem coeff_collect (d : ℕ) (b : ℤ) :
    -4*b - 4*4^d + 6*((2*(d:ℤ)+1)*b) = (12*d+2)*b-4*4^d := by push_cast; ring

-- m layer interfaces. Nonadjacent two-interface insertions drop out in log Z.
theorem layer_log_four (m s b v : ℚ) :
    m*b+(m-1)*v+(m-1)*(m-2)/2*s^2 - (m*s)^2/2 =
      m*(b-s^2/2)+(m-1)*(v-s^2) := by ring

end Shell67
