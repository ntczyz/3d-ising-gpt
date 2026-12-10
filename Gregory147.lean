import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Gregory147

theorem shifted_series {k : Type*} [Field k] [CharZero k] (z A : k) (h : z ≠ 0) :
    A/z-(A-z/2)/z^2 = ((z-1)*A+z/2)/z^2 := by
  field_simp
  ring

theorem initial_mass : (1/2:ℚ)-1/12=5/12 := by norm_num

#print axioms shifted_series
#print axioms initial_mass
end Gregory147
