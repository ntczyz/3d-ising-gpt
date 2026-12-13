import Shell184Boundary
namespace Shell185
section
variable {R : Type} [CommRing R]

/-- Coefficients in the outgoing parity moment at one vertex:
(1+q e₂+q² e₄)(l+q h+q² j)=l+q e₃+q² e₅ mod q³. -/
theorem vertex (l e₂ e₃ e₄ e₅ : R) :
    let h := e₃-l*e₂
    let j := e₅-l*e₄-h*e₂
    h+e₂*l=e₃ ∧ j+e₂*h+e₄*l=e₅ := by
  dsimp
  constructor <;> ring

/-- Forming (b_{A Δ U} - b_A b_U) removes the direct pairing of
four distinct sources. The all-in-one star has three pairings. -/
theorem four (ab cd ac bd ad bc star : R) :
    (ab*cd+ac*bd+ad*bc-2*star)-ab*cd =
      ac*bd+ad*bc-2*star := by ring

theorem star : (1:ℤ)+1+1-2 = 1 := by decide

/-- Numerator and denominator contributions for a disjoint input pair.
p,q are the two reference source weights. -/
theorem vacuum (a b c d r : R) :
    r*(a*b*c*d)-(a*b)*(r*(c*d))=0 := by ring

theorem quotient (q u v w d : R) :
    (1+q^2*d)*(u+q*v+q^2*(w-u*d)) =
    u+q*v+q^2*w+q^3*(d*v+q*d*(w-u*d)) := by ring

/-- The empty output is retained only for the final evaluation. -/
theorem terminal (x₀ x₁ x₂ a b c d : R) (e : x₀=a) (f : x₁=b)
    (g : x₂+d*x₀=c) : x₂=c-d*a ∧ x₁=b := by
  rw [← e]
  exact ⟨by rw [← g]; ring,f⟩

/-- Expand the separated pair up to weight two. -/
theorem separated (l h j r s v w L H J R' S V W : R) :
    (j+r+s-l^2*v)*L + l*(J+R'+S-L^2*V) + (h+w)*(H+W) =
    j*L+l*J+h*H + r*L+w*H+l*R'+h*W + s*L+l*S+w*W -
      l*L*(l*v+L*V) := by ring
end

#print axioms vertex
#print axioms four
#print axioms star
#print axioms vacuum
#print axioms quotient
#print axioms terminal
#print axioms separated
end Shell185
