import Words160Asym
/-! Integer exponents under local mirror elimination. No division by t. -/
noncomputable section
namespace Words160Power

theorem active_pow (t a : ℝ) (u v : ℕ) (a2 : a*a=1) :
    t^u+t^v*a =
    t^(min u v)*(1+t^(max u v-min u v)*a)*(if v<u then a else 1) := by
  rcases le_or_lt u v with h|h
  · rw [if_neg (not_lt.mpr h),min_eq_left h,max_eq_right h,mul_one,mul_add,
      mul_one,←mul_assoc,←pow_add,Nat.add_sub_of_le h]
  · rw [if_pos h,min_eq_right h.le,max_eq_left h.le,mul_add,mul_one,
      ←mul_assoc,←pow_add,Nat.add_sub_of_le h.le,add_mul,mul_assoc (t^u) a a,a2,mul_one,
      add_comm]

theorem local_pow (t x a : ℝ) (u v : ℕ) (x2 : x*x=1) (a2 : a*a=1) :
    (1+t^u*x)*(1+t^v*x*a) =
    (1+t^(u+v)*a) +
      x*(t^(min u v)*(1+t^(max u v-min u v)*a)*(if v<u then a else 1)) := by
  rw [Words160Asym.scalar _ _ _ _ x2,pow_add,active_pow _ _ _ _ a2]

#print axioms active_pow
#print axioms local_pow
end Words160Power
