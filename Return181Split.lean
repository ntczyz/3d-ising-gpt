import Return181Chord
namespace Return181
def Corner180Sign (x : ℤ) : ℤ := if x<0 then -1 else if x=0 then 0 else 1
def clip (x : ℤ) := max (-2) (min 2 x)

theorem outward (x d : ℤ) (s : d=0 ∨ (d=1 ∧ 0≤x) ∨ (d= -1 ∧ x≤0)) :
    clip (clip x+d)=clip (x+d) := by
  unfold clip
  omega

theorem inward (x d : ℤ) (s : -1≤d ∧ d≤1) :
    Corner180Sign (clip x+d)=Corner180Sign (x+d) := by
  unfold clip Corner180Sign
  split_ifs <;> omega

section
variable {R : Type*} [Ring R]
/-- Rectangular blocks may be embedded in a block ring. -/
theorem strip (B C D X I J : R) (split : X=B*D*C) (l : I*B=1) (r : C*J=1) :
    I*X*J=D := by
  rw [split,←mul_assoc,←mul_assoc,l,one_mul,mul_assoc,r,mul_one]
end
#print axioms outward
#print axioms inward
#print axioms strip
end Return181
