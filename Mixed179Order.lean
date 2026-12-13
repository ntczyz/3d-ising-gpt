import Mixed179Gap
namespace Mixed179
noncomputable section

/-- x(T)=exp(-2K), where T=tanh K. -/
def cold (t : ℝ) := (1-t)/(1+t)
def factor (x : ℝ) := x^2*(1-x^2)

theorem strict_factor {s t : ℝ} (p : 0<s) (h : s<t) (k : t≤1/6) :
    factor (cold s) < factor (cold t) := by
  have q : 0<t := p.trans h
  have x : (5:ℝ)/7 ≤ cold t := by
    rw [cold,le_div_iff (by positivity)]
    linarith
  have y : cold t < cold s := by
    rw [cold,cold,div_lt_div_iff (by positivity) (by positivity)]
    nlinarith
  have a : (cold t)^2 < (cold s)^2 := by nlinarith
  have b : 1 < (cold t)^2+(cold s)^2 := by
    linarith only [a,pow_le_pow_left (by norm_num) x 2]
  unfold factor
  linarith only [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]

/-- H(t)=exp(-2(p(K)-3K)).  The finite box Lipschitz bound on p
gives its monotonicity, without differentiating the pressure. -/
theorem strict_W {s t Hs Ht : ℝ} (p : 0<s) (h : s<t) (k : t≤1/6)
    (pos : 0<Hs) (mono : Hs≤Ht) :
    factor (cold s)*Hs < factor (cold t)*Ht := by
  have q := p.trans h
  have tt : 0<cold t := div_pos (by linarith) (by positivity)
  have mx : cold t ≤ 1 := by
    rw [cold,div_le_iff (by positivity)]
    linarith
  have nn : 0 ≤ factor (cold t) := mul_nonneg (sq_nonneg _) (by nlinarith)
  exact (mul_lt_mul_of_pos_right (strict_factor p h k) pos).trans_le
    (mul_le_mul_of_nonneg_left mono nn)

theorem unique_match (H : ℝ → ℝ) (pos : ∀ s, 0<H s) (mono : Monotone H)
    {s t : ℝ} (p : 0<s) (q : 0<t) (hs : s≤1/6) (ht : t≤1/6)
    (e : factor (cold s)*H s = factor (cold t)*H t) : s=t := by
  rcases lt_trichotomy s t with lt|eq|gt
  · exact ((strict_W p lt ht (pos s) (mono lt.le)).ne e).elim
  · exact eq
  · exact ((strict_W q gt hs (pos t) (mono gt.le)).ne e.symm).elim

/-- R=m*L suffices. n counts the nonmatching inputs, m the matching ones.
L is the maximal order of input derivatives in a proposed description. -/
theorem jet_count {d m : ℕ} (short : m<d) (n L : ℕ) :
    (n+m)*(m*L+L+1) < n*(m*L+L+1)+d*(m*L+1) := by
  have h := Nat.mul_le_mul_right (m*L+1) (show m+1≤d by omega)
  nlinarith

#print axioms strict_W
#print axioms unique_match
#print axioms jet_count
end
end Mixed179
