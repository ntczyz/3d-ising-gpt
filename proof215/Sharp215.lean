import Roots214
namespace Pinned215
open Kernel202 Poisson202 Dirichlet202 Boundary214 Finset
open scoped ComplexConjugate
noncomputable section

theorem radialSharp (r : ℝ) (z : ℂ) (n : ℕ) (hu : Complex.abs z=1) (hr : 0<r) (h : r<1) :
    (1-r^n)^2*P r (chord z) ≤ radial n r z ∧ radial n r z ≤ (1+r^n)^2*P r (chord z) := by
  have hw : Complex.abs (((r:ℂ)*z)^n) = r^n := by
    rw [Complex.abs_pow,map_mul,Complex.abs_ofReal,abs_of_pos hr,hu,mul_one]
  have f := abs_le.mp (Complex.abs_re_le_abs (((r:ℂ)*z)^n))
  rw [hw] at f
  have v : 0 ≤ P r (chord z) :=
    div_nonneg (by nlinarith) (add_nonneg (sq_nonneg _)
      (mul_nonneg hr.le (Complex.normSq_nonneg _)))
  have k : Complex.normSq (1-((r:ℂ)*z)^n) =
      1+(r^n)^2-2*(((r:ℂ)*z)^n).re := by
    rw [Complex.normSq_sub,map_one,one_mul,Complex.conj_re,
      ←Complex.sq_abs (((r:ℂ)*z)^n),hw]
  rw [radialIdentity _ _ _ hu hr.le h,k,mul_comm (P r (chord z))]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) v,mul_le_mul_of_nonneg_right (by linarith) v⟩

theorem sharp (u : ℕ → ℝ) (M : ℝ → ℝ) (h : realises u M) (r : ℝ)
    (p : 0<r) (q : r<1) (n : ℕ) :
    (1-r^n)^2*M r ≤ window u n r ∧ window u n r ≤ (1+r^n)^2*M r := by
  have near (d : ℝ) (hd : 0<d) :
      (1-r^n)^2*M r ≤ window u n r + 4*d ∧ window u n r ≤ (1+r^n)^2*M r+4*d := by
    obtain ⟨s,e,cl⟩ := h n r p q d hd
    have a (i : Fin s.k) := radialSharp r (s.z i) n (s.unit i (mem_univ i)) p q
    have l : (1-r^n)^2*s.field r ≤ window u n r := by
      rw [Roots.field,←rootJ _ _ _ n e le_rfl,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (a i).1 (s.pos i hi)
    have b : window u n r ≤ (1+r^n)^2*s.field r := by
      rw [Roots.field,←rootJ _ _ _ n e le_rfl,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (a i).2 (s.pos i hi)
    have v := pow_le_one n p.le q.le
    have w := pow_nonneg p.le n
    have g : (1-r^n)^2 ≤ 4 := by nlinarith
    have j : (1+r^n)^2 ≤ 4 := by nlinarith
    constructor
    · linarith only [l,mul_le_mul_of_nonneg_right g hd.le,
        mul_le_mul_of_nonneg_left (abs_le.mp cl).1 (sq_nonneg (1-r^n))]
    · linarith only [b,mul_le_mul_of_nonneg_right j hd.le,
        mul_le_mul_of_nonneg_left (abs_le.mp cl).2 (sq_nonneg (1+r^n))]
  constructor
  · by_contra! x
    linarith only [x,(near (((1-r^n)^2*M r-window u n r)/8) (by linarith)).1]
  · by_contra! x
    linarith only [x,(near ((window u n r-(1+r^n)^2*M r)/8) (by linarith)).2]

theorem windowCongr (u v : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (h : ∀ i : ℕ, 1≤i → i<n → u i=v i) : window u n r=window v n r := by
  rw [window,window]
  congr 2
  apply sum_congr rfl
  intro i hi
  have t := mem_range.mp hi
  by_cases a : i+1=n
  · subst n
    simp [tap]
  · rw [h (i+1) (by omega) (by omega)]

theorem modulus (u v : ℕ → ℝ) (M H : ℝ → ℝ) (r : ℝ) (n : ℕ)
    (p : 0<r) (q : r<1) (hn : 0<n) (a : realises u M) (b : realises v H)
    (e : ∀ i : ℕ, 1≤i → i<n → u i=v i) :
    M r ≤ ((1+r^n)/(1-r^n))^2 * H r := by
  have t : 0 < 1-r^n := sub_pos.mpr (pow_lt_one p.le q hn.ne')
  rw [div_pow,div_mul_eq_mul_div,le_div_iff (by positivity),mul_comm (M r)]
  have l := (sharp _ _ a r p q n).1
  rw [windowCongr u v n r e] at l
  exact l.trans (sharp _ _ b r p q n).2

#print axioms radialSharp
#print axioms sharp
#print axioms windowCongr
#print axioms modulus
end
end Pinned215
