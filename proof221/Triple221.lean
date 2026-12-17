import Grid221
set_option autoImplicit false
namespace Interval221

noncomputable def ternary (r x y z : ℝ) := P (r*x) (P (r*y) (r*z))
def combine (S : ℝ→Prop) (r : ℝ) (u : ℝ) :=
  ∃x y z,S x∧S y∧S z∧ u=ternary r x y z

theorem ternarySym (r x y z : ℝ) (p : 0≤r) (a : 0≤x) (b : 0≤y) (c : 0≤z) :
    ternary r x y z=ternary r y x z := by
  have e := mul_nonneg p a
  have f := mul_nonneg p b
  have g := mul_nonneg p c
  unfold ternary
  rw [←P_assoc _ _ _ e f g,P_comm (r*x) (r*y),P_assoc _ _ _ f e g]

theorem ternaryCap (r x : ℝ) (p : 0<r) (s : r≤1/10) (a : 0≤x) (b : x≤1) :
    0≤ternary r x x x ∧ ternary r x x x ≤ 3/10 := by
  have q := mul_nonneg p.le a
  have w := P_pos _ _ q q
  have e := mul_le_of_le_one_right p.le b
  exact ⟨P_pos _ _ q w,le_trans (P_limit _ _ q w) (by linarith [P_limit _ _ q q])⟩

theorem ternary_gain (r x y z w : ℝ) (p : 0<r) (s : r≤1/10)
    (a : 0≤x) (b : x≤y) (c : y≤1) (z0 : 0≤z) (z1 : z≤1) (w0 : 0≤w) (w1 : w≤1) :
    2/3*r*(y-x)≤ternary r y z w-ternary r x z w ∧
    ternary r y z w-ternary r x z w≤r*(y-x) := by
  have e := mul_nonneg p.le z0
  have f := mul_nonneg p.le w0
  have g := P_pos _ _ e f
  have h : P (r*z) (r*w) ≤ 1/5 := by
    linarith [P_limit _ _ e f,mul_le_of_le_one_right p.le z1,mul_le_of_le_one_right p.le w1]
  have u : r*y≤1 := le_trans (mul_le_of_le_one_right p.le c) (by linarith)
  obtain ⟨q,v⟩ := third _ _ _ (mul_nonneg p.le a) (mul_le_mul_of_nonneg_left b p.le) u g h
  unfold ternary
  constructor <;> linarith only [q,v]

theorem span (r a b : ℝ) (p : 0<r) (s : r≤1/10) (u : 0≤a) (v : a≤b) (w : b≤1) :
    2*r*(b-a) ≤ ternary r b b b-ternary r a a a := by
  have a1 := le_trans v w
  have b0 := le_trans u v
  have l := (ternary_gain _ _ _ _ _ p s u v w u a1 u a1).1
  have m := (ternary_gain _ _ _ _ _ p s u v w b0 w u a1).1
  have n := (ternary_gain _ _ _ _ _ p s u v w b0 w b0 w).1
  rw [ternarySym _ _ _ _ p.le u b0 u] at m
  rw [ternarySym _ _ _ _ p.le u b0 b0] at n
  have h : ternary r b a b=ternary r b b a := by unfold ternary;rw [P_comm (r*a) (r*b)]
  rw [h] at n
  linarith only [l,m,n]

#print axioms ternarySym
#print axioms ternaryCap
#print axioms ternary_gain
#print axioms span
end Interval221
