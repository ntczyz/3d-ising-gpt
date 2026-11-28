import Count59
namespace Historical59
-- An endpoint Z multiplies by its spin sign. Midpoint X flips that bit.
-- In the computational basis, these functions give each operator's output amplitude.
def twoZ (v : Nat → ℤ) (s : Nat) := (if s.testBit 0 == s.testBit 2 then 1 else -1)*v s
def stringZXZ (v : Nat → ℤ) (s : Nat) := twoZ (fun j => v (j ^^^ 2)) s
def witness (s : Nat) : ℤ := if s=0 then 1 else if s=2 then -1 else 0
theorem very_same_vector : twoZ witness 0=1 ∧ stringZXZ witness 0=(-1) := by decide
theorem operators_differ : twoZ ≠ stringZXZ := by
  intro h
  have e := congrFun (congrFun h witness) 0
  rw [very_same_vector.1,very_same_vector.2] at e
  norm_num at e

-- Twice sinh(log u); compare the proposed critical equation in two orientations.
noncomputable def S (u : ℝ) := u-1/u
theorem swapped_axes (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    S a*S (b*c)-S b*S (a*c)=S c*S (a/b) := by
  unfold S
  field_simp [ha.ne',hb.ne',hc.ne']; ring
theorem incompatible (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (sz : S c ≠ 0) (sa : S (a/b) ≠ 0) :
    ¬ (S a*S (b*c)=4 ∧ S b*S (a*c)=4) := by
  rintro ⟨p,q⟩
  have e := swapped_axes a b c ha hb hc
  rw [p,q,sub_self] at e
  exact (mul_ne_zero sz sa) e.symm
end Historical59
namespace Historical59
-- The cited November 2026 preprint's rational upper endpoint is an external input.
theorem exclusion_given_upper (r : ℝ) (hp : 1≤r)
    (publishedUpper : r < 18874999999514449/11930000000000000) : r^2-r-1 ≠ 0 := by
  have b : r < 8/5 := by linarith
  have p : 0 < (8/5-r)*(8/5+r-1) := mul_pos (sub_pos.mpr b) (by linarith)
  nlinarith
end Historical59

