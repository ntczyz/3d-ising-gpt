import Shell185Contact
namespace Shell185
open Finset
noncomputable section

/-- Keep k steps on both ends for the killed-walk mass bounds. -/
theorem segment (x : ℝ) (n k : ℕ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hn : 1 ≤ n) (h : 4*k ≤ n) (h' : n ≤ 4*(k+1)) :
    |r1 x n| ≤ 72*x^(2*k) ∧ |r2 x n| ≤ 3824*x^(2*k) := by
  have v (a C : ℝ) (bound : |x^(2*k)*a| ≤ C) :
      |x^n*a| ≤ C*x^(2*k) := by
    have s := pow_le_one (n-4*k) hx hu
    calc
      _ = |x^(2*k)*a| * x^(n-4*k)*x^(2*k) := by
        have eq : x^n=x^(2*k)*x^(n-4*k)*x^(2*k) := by
          rw [← pow_add,← pow_add,show 2*k+(n-4*k)+2*k=n by omega]
        rw [eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx (2*k)),
            abs_of_nonneg (pow_nonneg hx (n-4*k))]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
        exact (mul_le_of_le_one_right (abs_nonneg _) s).trans bound
  exact ⟨v _ _ (bound1 x k n hx hu h'),v _ _ (bound2 x k n hx hu h' hn)⟩

/-- Normalizing q first or re-expanding in s changes the second jet
by a bounded multiple of the first centered jet. -/
theorem convert_second (m N A C : ℝ) :
    C-(32*m*(m-1)+88*m)*N-8*(m+1)*(A-8*m*N) =
    C-(32*m*(m-1)+88*m)*N-8*m*(A-8*m*N)-8*(A-8*m*N) := by ring

theorem residual (N E D u v : ℝ)
    (h : |E| ≤ u*N) (k : |D| ≤ v*N) :
    |D-8*E| ≤ (v+8*u)*N := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 8 by norm_num)]
  linarith only [h,k]

/-- Quantitative coefficient limit, with both residuals given at the scale N. -/
theorem ratio (m N A C u v : ℝ) (hp : 1 ≤ m) (hn : 0 < N)
    (h : |A-8*m*N| ≤ u*N)
    (k : |C-(32*m*(m-1)+88*m)*N-8*(m+1)*(A-8*m*N)| ≤ v*N) :
    |C/(m^2*N)-32| ≤ (56+16*u+v)/m := by
  have p : 0 < m := by linarith
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp h).1 (show 0 ≤ 8*(m+1) by linarith)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp h).2 (show 0 ≤ 8*(m+1) by linarith)
  have t := mul_nonneg (sub_nonneg.mpr hp) ((abs_nonneg _).trans h)
  have w := mul_nonneg (sub_nonneg.mpr hp) ((abs_nonneg _).trans k)
  have den : C/(m^2*N)*(m^2*N) = C := by field_simp [hn.ne',p.ne']
  have u' : (56+16*u+v)/m*(m^2*N) = (56+16*u+v)*m*N := by
    field_simp [p.ne']
    ring
  have pp : 0 < m^2*N := by positivity
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ pp
    rw [neg_mul,u',sub_mul,den]
    linarith only [h1,(abs_le.mp k).1,t,w,mul_pos p hn]
  · apply le_of_mul_le_mul_right _ pp
    rw [u',sub_mul,den]
    linarith only [h2,(abs_le.mp k).2,t,w]

theorem dominates (x e m : ℝ) (hm : 0 < m) (he : e ≤ m) (h : |x-32| ≤ e/m) :
    1 ≤ x ∧ x ≤ 33 := by
  have a := (abs_le.mp (h.trans ((div_le_one hm).mpr he)))
  constructor <;> linarith [a.1,a.2]
end
#print axioms segment
#print axioms convert_second
#print axioms residual
#print axioms ratio
#print axioms dominates
end Shell185
