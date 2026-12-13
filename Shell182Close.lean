import Shell182Normalize
namespace Shell182
section
variable {R I J : Type} [CommRing R] [Fintype I] [DecidableEq I]

/-- Cross-multiplied normalized step; the empty output retains
its full weight, including the loops in b*T. -/
theorem close_layer (q d : R) (T H : I → J → R) (a b x : I → R)
    (e : I) (v : J → R) (hT : ∀ i j, T i j=v j*(if i=e then 1 else 0)+q*H i j)
    (h : ∀ i, a i=b i+d*x i) (zero : x e=0) (o : J) (ratio : R)
    (ratio_spec : turn T b o*ratio=turn T a o) :
    turn T b o*(ratio-1)=d*q*turn H x o := by
  apply gain _ _ _ _ _ _ ratio_spec
  exact remove q d T H a b x e v hT h zero o

theorem advance (q d : R) (T H : I → J → R) (a b x : I → R)
    (e : I) (v : J → R) (hT : ∀ i j, T i j=v j*(if i=e then 1 else 0)+q*H i j)
    (h : ∀ i, a i=b i+d*x i) (zero : x e=0) (o j : J)
    (A B : R) (hA : turn T a o*A=turn T a j)
    (hB : turn T b o*B=turn T b j) :
    turn T a o*(A-B) = d*q*(turn H x j-turn H x o*B) := by
  have r := remove q d T H a b x e v hT h zero
  rw [mul_sub,hA]
  exact normalize _ _ _ _ _ _ _ _ (r o) (r j) hB

/-- A missing denominator starting at q^2 changes the third coefficient. -/
theorem third (u0 u1 u2 v2 r0 r1 r2 : R) (p : u0=r0)
    (s : u1=r1) (t : u2=r2+v2*r0) :
    r0=u0 ∧ r1=u1 ∧ r2=u2-v2*u0 := by
  rw [p,s,t]
  simp

theorem audit_numbers :
    (305:ℤ)-16*19=1 ∧ (10597:ℤ)-42*125=5347 := by decide
end
#print axioms close_layer
#print axioms advance
#print axioms third
#print axioms audit_numbers
end Shell182
