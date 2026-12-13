import Shell185Symbol
namespace Shell185
section
variable {R : Type} [CommRing R]
def jet (q x a b c : R) : Prop := ∃ y : R, x=a+q*b+q^2*c+q^3*y

theorem literal (q a b c : R) : jet q (a+q*b+q^2*c) a b c :=
  ⟨0,by ring⟩

theorem product {q x a b c y u v w : R} (hx : jet q x a b c) (hy : jet q y u v w) :
    jet q (x*y) (a*u) (a*v+b*u) (a*w+b*v+c*u) := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  refine ⟨b*w+c*v+q*c*w+s*y+(a+q*b+q^2*c)*t,?_⟩
  rw [hs,ht]
  ring

theorem inverse_step (q a b d : R) :
    jet q ((1+q*8+q^2*88)*(a+q*(b-8*a)+q^2*(d-8*b-24*a))) a b d := by
  refine ⟨8*(d-8*b-24*a)+88*(b-8*a)+q*88*(d-8*b-24*a),?_⟩
  ring

theorem scale_pow (m : ℕ) (q c : R) :
    jet q ((1+q*8+q^2*c)^m) 1 (8*m) (32*m*(m-1)+c*m) := by
  induction m with
  | zero =>
    exact ⟨0,by simp⟩
  | succ m h =>
    rw [pow_succ]
    have u := product h (literal q 1 8 c)
    rw [Nat.cast_succ]
    convert u using 1 <;> ring

theorem substitute (q c n r b : R) :
    let s := q*(1+q*8+q^2*c)
    jet q (n+s*r+s^2*b) n r (8*r+b) := by
  dsimp
  refine ⟨c*r + b*(16+q*(64+2*c)+q^2*(16*c)+q^3*c^2),?_⟩
  ring

theorem transform (m : ℕ) (q c n a d : R) :
    let s := q*(1+q*8+q^2*c)
    let r := a-8*m*n
    let b := d-(32*m*(m-1)+c*m)*n-8*(m+1)*r
    ∃ t : R, s^m*(n+s*r+s^2*b) =
        q^m*(n+q*a+q^2*d)+q^(m+3)*t := by
  dsimp only
  let r := a-8*m*n
  let b := d-(32*m*(m-1)+c*m)*n-8*(m+1)*r
  have h : jet q ((1+q*8+q^2*c)^m *
      (n+q*(1+q*8+q^2*c)*r+(q*(1+q*8+q^2*c))^2*b)) n a d := by
    have u := product (scale_pow m q c) (substitute q c n r b)
    convert u using 1 <;> dsimp only [b,r] <;> ring
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  rw [mul_pow, mul_assoc,ht,pow_add]
  ring

end

/-- A second-order coefficient with bounded residual forces c=88,
using the uniqueness argument for a sequence with the drift rescaled. -/
theorem unique_second (c B : ℝ) (a : ℕ → ℝ)
    (h : ∀ m : ℕ, |a m - 88*m| ≤ B)
    (k : ∀ m : ℕ, |a m - c*m| ≤ B) : c = 88 := by
  have t := Shell184.unique_drift (c-80) B (fun m => a m-80*(m:ℝ))
    (by intro m; dsimp; rw [show a m-80*m-8*m = a m-88*m by ring]; exact h m)
    (by intro m; dsimp; rw [show a m-80*m-(c-80)*m = a m-c*m by ring]; exact k m)
  linarith

#print axioms literal
#print axioms product
#print axioms inverse_step
#print axioms scale_pow
#print axioms substitute
#print axioms transform
#print axioms unique_second
end Shell185
