import Shell187Local
import Shell187Recover

namespace Jet187

/-- The constant-term discrepancy in the actual free 4 by 3 tube. -/
theorem tube :
    (-988:ℤ) - (9*(-1285)-36*8359+84*109551-126*675803+
      126*2932628-84*10112298+36*29532900-9*76006096+177052739) = 24 := by
  norm_num

/-- Inputs p4,p6,p8 are the per-site simple-polygon counts. Subtract
    pairs of squares sharing one edge and identical pairs before deriving u. -/
theorem bulk (p4 p6 p8 : ℚ) (a : p4=3) (b : p6=22) (c : p8=207) :
    let f := p8 - 3*(4*3/2) - p4/2
    let u3 := 4*p4/3
    let u5 := (6*p6-4*p4)/3
    let u7 := (8*f-6*p6)/3
    f=375/2 ∧ u3=4 ∧ u5=40 ∧ u7=456 ∧ -2*u7-2*u3*u5= -1232 := by
  subst p4
  subst p6
  subst p8
  norm_num

theorem eighth_input : multiplicity 10 0 = 10 ∧ multiplicity 10 1 = 30 ∧
    multiplicity 18 2 = 198 ∧ multiplicity 18 1 = 54 := by decide

/-- The degree-four mismatch in c1 - t^2 c0 has positive sign. -/
theorem mismatch (t a b : ℝ) (ht : 0<t)
    (h : |a| + |b| ≤ 2) :
    t^2*(1-t^2+t^2*b) < t^2*(1+4*t^2+t^2*a) := by
  apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos ht)
  have e : b-a < 5 := by linarith [le_abs_self b,neg_le_abs a]
  linarith [mul_lt_mul_of_pos_left e (sq_pos_of_pos ht)]

#print axioms tube
#print axioms bulk
#print axioms eighth_input
#print axioms mismatch
end Jet187
