import Contact210
namespace Contact210

variable {R : Type} [CommRing R]

theorem fresh {x y d : R} (h : x=y+2*d) (k : ℕ) :
    ∃ v, x^(2^k)=y^(2^k)+2^(k+1)*v := by
  induction k with
  | zero => exact ⟨d,by simpa using h⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨y^(2^k)*t+2^k*t^2,?_⟩
    rw [pow_succ 2 k,pow_mul x,pow_mul y,ht,pow_succ (2:R) (k+1),pow_succ (2:R) k]
    ring

/-- Q is a Laurent-polynomial denominator. Double replaces all
    variables by their squares. The difference starts at modulus 2. -/
theorem same_denominator (double : R →+* R) {Q d : R} {k : ℕ}
    (h : Q^2=double Q+2*d) (dead : (2:R)^(k+1)=0) :
    double (Q^(2^k)) = Q^(2^k) * Q^(2^k) := by
  obtain ⟨v,hv⟩ := fresh h k
  rw [dead,zero_mul,add_zero,←pow_mul,mul_comm 2, pow_mul,sq] at hv
  rw [map_pow,hv]

theorem active_step (double : R →+* R) (sec : R → R)
    (hsec : ∀ x y, sec (double x*y)=x*sec y)
    {Q d F P : R} {k : ℕ} (h : Q^2=double Q+2*d)
    (dead : (2:R)^(k+1)=0) (hf : Q^(2^k)*F=P) :
    Q^(2^k)*sec F = sec (Q^(2^k)*P) := by
  rw [←hsec,same_denominator double h dead,mul_assoc,hf]

theorem count_box {x y z r B : ℤ} (hx : -B ≤ x ∧ x ≤ B)
    (hy : -B ≤ y ∧ y ≤ B) (hr : r=0 ∨ r=1) (h : x+y=2*z+r) :
    -B ≤ z ∧ z ≤ B := by omega

theorem exponent_match {x y n e : ℤ} :
    2*x+y=2*n+e ↔ y=2*(n-x)+e := by omega

/-- Least-significant first. The word is arbitrary, including
    nonminimal words padded by zeroes. -/
def value : List Bool → ℕ
  | [] => 0
  | b::s => 2*value s+b.toNat

theorem automaton_correct {S V : Type} (F : S → ℕ → V)
    (step : S → Bool → S)
    (update : ∀ s b i, F (step s b) i = F s (2*i+b.toNat))
    (word : List Bool) (s : S) :
    F (word.foldl step s) 0 = F s (value word) := by
  induction word generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldl_cons,ih,update,value]

#print axioms fresh
#print axioms same_denominator
#print axioms active_step
#print axioms count_box
#print axioms exponent_match
#print axioms automaton_correct
end Contact210
