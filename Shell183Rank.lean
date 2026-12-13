import Shell182Close

namespace Shell183
open Finset
theorem diagonal_index (i j k a b c n : ℕ) :
    (i+b+c=n ∧ j+a+c=n ∧ k+a+b=n ∧ a+b+c=n) ↔
    (i=a ∧ j=b ∧ k=c ∧ a+b+c=n) := by omega

theorem direction (x y z u v w : ℤ)
    (adj : |x-(u-1)| + |y-v| + |z-w| = 1) :
    x < u ∨ (x = u ∧ y = v ∧ z = w) := by
  have a := le_abs_self (x-(u-1))
  have b := le_abs_self (y-v)
  have c := neg_le_abs (y-v)
  have d := le_abs_self (z-w)
  have e := neg_le_abs (z-w)
  omega

theorem outward (x y z : ℤ) (h : x ≤ 0) :
    |x-1| + |y| + |z| = (|x|+|y|+|z|)+1 := by
  rw [abs_of_nonpos (show x-1 ≤ 0 by omega), abs_of_nonpos h]
  ring

theorem matching {ι : Type} (s : Finset ι) (x y z u v w : ι → ℤ)
    (adj : ∀ i ∈ s, |x i-(u i-1)| + |y i-v i| + |z i-w i| = 1)
    (tie : ∑ i ∈ s, u i ≤ ∑ i ∈ s, x i) :
    ∀ i ∈ s, x i = u i ∧ y i = v i ∧ z i = w i := by
  intro i hi
  have dir := fun j hj => direction _ _ _ _ _ _ (adj j hj)
  rcases dir i hi with bad | good
  · have h : ∑ j ∈ s, x j < ∑ j ∈ s, u j := by
      apply sum_lt_sum _ ⟨i,hi,bad⟩
      intro j hj
      rcases dir j hj with h | h
      · exact h.le
      · exact h.1.le
    exact False.elim ((not_lt.mpr tie) h)
  · exact good

section
variable {ι R A : Type} [CommRing R] [LinearOrder A]
/-- A leading unit pivot for every surviving row works even over finite quotients. -/
theorem pivot (s : Finset ι) (score : ι → A) (T : ι → ι → R) (d f : ι → R)
    (diag : ∀ i ∈ s, T i i = 1)
    (tri : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → T i j ≠ 0 → score j < score i) :
    (∀ j ∈ s, ∑ i ∈ s, f i * (d i * T i j) = 0) ↔
    (∀ i ∈ s, f i * d i = 0) := by
  classical
  constructor
  · intro h
    by_contra! bad
    obtain ⟨i,hi,hn⟩ := bad
    let t := s.filter fun j => f j * d j ≠ 0
    have tn : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
    obtain ⟨k,hk,hm⟩ := exists_max_image t score tn
    obtain ⟨hs,hf⟩ := mem_filter.mp hk
    have e := h k hs
    rw [sum_eq_single_of_mem k hs] at e
    · rw [diag k hs,mul_one] at e
      exact hf e
    · intro j hj ne
      rw [← mul_assoc]
      by_cases hz : f j * d j = 0
      · rw [hz, zero_mul]
      · have hj' := hm j (mem_filter.mpr ⟨hj,hz⟩)
        have z : T j k = 0 := by
          by_contra nz
          exact (not_lt.mpr hj') (tri j hj k hs ne nz)
        rw [z,mul_zero]
  · intro h j _
    apply sum_eq_zero
    intro i hi
    rw [← mul_assoc, h i hi, zero_mul]

theorem projected (q b h p r : R) (k : ℕ) :
    q^(k+1)*(h+q*r) - q^(k+1)*p*(q*b) = q*(q^k*(h+q*(r-p*b))) := by ring

theorem spin_gate (t : R) :
    (1+t)*(1+t)-(1-t)*(1-t) = 4*t := by ring

end
#print axioms diagonal_index
#print axioms direction
#print axioms outward
#print axioms matching
#print axioms pivot
#print axioms projected
#print axioms spin_gate
end Shell183
