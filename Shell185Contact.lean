import Shell185Spectrum
namespace Shell185
open Finset

section
variable {R : Type} [Ring R]
/-- Resolve the no-contact resolvent first.  Arbitrary finite-contact
operators are inserted at most twice, in their original order. -/
theorem insert_contact (u v w a b c d : R)
    (lu : a*u = 1) (lv : a*v = b*u) (lw : a*w = b*v+c*u) (e : R) :
    a*(v+u*d*u)=(b+d)*u ∧
    a*(w+v*d*u+u*d*v+u*e*u+u*d*u*d*u) =
      (b+d)*(v+u*d*u)+(c+e)*u := by
  constructor
  · rw [mul_add,← mul_assoc,← mul_assoc,lu,lv]
    simp only [one_mul,add_mul]
  · simp only [mul_add,add_mul,← mul_assoc,lu,lv,lw,one_mul]
    abel

/-- Noncommutative right and left inverses with all contact terms included. -/
theorem solve_contact (a b : R) (l : a*b = 1)
    (p q : R) (h : b*p=b*q) : p=q := by
  have w := congrArg (fun t => a*t) h
  simpa only [← mul_assoc,l,one_mul] using w

end

noncomputable section
def maj (p f : ℕ → ℝ) (A : ℝ) := ∀ n, |f n| ≤ A*p n
def conv (f g : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), f i*g (n-i)

/-- If p has bounded mass and p_i ≤ B p_n for i ≥ n/2 up to n,
then a contact convolution stays at the same pointwise scale. -/
theorem contact (p f g : ℕ → ℝ) (A B C : ℝ)
    (pos : ∀ n, 0 ≤ p n) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (mass : ∀ n, (∑ i ∈ range (n+1), p i) ≤ 1)
    (regular : ∀ n i : ℕ, i ≤ n → n ≤ i+i → p i ≤ B*p n)
    (hf : maj p f A) (hg : maj p g C) : maj p (conv f g) (2*B*A*C) := by
  intro n
  have mirror : (∑ i ∈ range (n+1), p (n-i)) = ∑ i ∈ range (n+1), p i := by
    simpa using (sum_range_reflect p (n+1))
  have h : ∑ i ∈ range (n+1), p i*p (n-i) ≤ 2*(B*p n) := by
    apply Shell184.convolution _ p (fun i => p (n-i)) _ (mul_nonneg hb (pos n)) (mass n)
      (mirror.trans_le (mass n))
    intro i hi
    have k := mem_range.mp hi
    refine ⟨pos _,pos _,?_⟩
    by_cases u : n ≤ i+i
    · exact Or.inl (regular n i (by omega) u)
    · exact Or.inr (regular n (n-i) (by omega) (by omega))
  unfold conv
  calc
    _ ≤ ∑ i ∈ range (n+1), |f i*g (n-i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (n+1), A*C*(p i*p (n-i)) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, mul_mul_mul_comm]
      exact mul_le_mul (hf i) (hg _) (abs_nonneg _) (mul_nonneg ha (pos _))
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha hc)]

theorem two_contacts (p f g h : ℕ → ℝ) (A B C D : ℝ)
    (pos : ∀ n, 0 ≤ p n) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (mass : ∀ n, (∑ i ∈ range (n+1), p i) ≤ 1)
    (regular : ∀ n i : ℕ, i ≤ n → n ≤ i+i → p i ≤ B*p n)
    (hf : maj p f A) (hg : maj p g C) (hh : maj p h D) :
    maj p (conv (conv f g) h) (2*B*(2*B*A*C)*D) := by
  exact contact _ _ _ _ _ _ pos (by positivity) hb hd mass regular
    (contact p f g A B C pos ha hb hc mass regular hf hg) hh

end
#print axioms insert_contact
#print axioms solve_contact
#print axioms contact
#print axioms two_contacts
end Shell185
