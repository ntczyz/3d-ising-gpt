import Line44

namespace Junction45

-- Doubled height exponents on a bond are conserved by the change of kernel.
theorem bond_height (i j : ℕ) : min i j + max i j = i + j := by omega

-- Subtracting the second row from the first in an ordered principal minor
-- leaves only a leading entry; this is the scalar geometric-gap factor.
theorem gap_factor (u h : ℝ) (a : u ≠ 1) (b : u*h ≠ 1) :
    u/(1-u) - u*h/(1-u*h) = u*(1-h)/((1-u)*(1-u*h)) := by
  have ha : 1-u ≠ 0 := sub_ne_zero.mpr (Ne.symm a)
  have hb : 1-u*h ≠ 0 := sub_ne_zero.mpr (Ne.symm b)
  field_simp [ha,hb]; ring

-- Eliminate the common prefix of two consecutive height differences.
theorem resolvent_step (wm w wp g h z s : ℝ)
    (a : wm-w = (1-h)*g*(1+z*s))
    (b : w-wp = (1-h)*(h*g)*(1+z*(s+w))) :
    wp = (1+h-(1-h)*h*g*z)*w-h*wm := by
  linarith [show (1-h)*(h*g)*(1+z*(s+w)) =
    h*((1-h)*g*(1+z*s)) + (1-h)*h*g*z*w by ring,
    congrArg (fun t : ℝ => h*t) a]

end Junction45


