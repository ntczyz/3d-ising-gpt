import Pile191
import Joint190

/-! Collapse all independently weighted edge monomials to the radial
coefficients. The geometric correspondence is isolated by the hypotheses. -/
namespace Range191
open Green191 Charge191 Joint190 Finset
open scoped BigOperators
noncomputable section

theorem scales (a : ℝ) (ap : 0<a) (asq : a^2=s) :
    18/100 ≤ t*a ∧ t*a≤19/100 ∧ 17/20≤a := by
  norm_num [s,t] at *
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem reweight (a : ℝ) (asq : a^2=s) (k h : ℕ) (u : h ≤ k) :
    a*(t^(2*k+1)*s^h) = (t*a)^(2*k+1)*(4/3)^(k-h) := by
  rw [mul_pow, pow_succ a, pow_mul a, asq]
  have e : s^k*(4/3)^(k-h) = s^h := by
    have j : s^k=s^h*s^(k-h) := by rw [←pow_add,Nat.add_sub_of_le u]
    rw [j,mul_assoc,←mul_pow,show s*(4/3)=1 by norm_num [s],one_pow,mul_one]
  linear_combination -a*t^(2*k+1)*e

theorem bucket (k h : ℕ) (a : ℝ) (ha : 0<a) (asq : a^2=s) (u : h ≤ k)
    {m : ℕ} (P : Fin m → ℝ) (H : Fin m → ℕ × ℕ) (d : ℝ)
    (q : d*(t*a)^(2*k+1)=∑ i, if H i=(k,h) then P i else 0) :
    a*(|d| * t^(2*k+1)*s^h) ≤
    ∑ i, if H i=(k,h) then (4/3)^(k-h)*|P i| else 0 := by
  have ap : 0≤t*a := le_trans (by norm_num) (scales a ha asq).1
  calc
    _ = |d*(t*a)^(2*k+1)| * (4/3)^(k-h) := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg ap _)]
      linear_combination |d| * reweight a asq k h u
    _ ≤ _ := by
      rw [q]
      apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
        (by positivity : (0:ℝ) ≤ (4/3)^(k-h)))
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      split_ifs <;> simp [mul_comm]

structure Cover (D : ℕ → ℕ → ℝ) (l : ℕ) (a : ℝ) where
  m : ℕ
  P : Fin m → ℝ
  H : Fin m → ℕ × ℕ
  w : Fin 8 → Fin m → ℝ
  pos : ∀ j i, 0≤w j i
  bounded : ∀ j, mark (w j) P ≤ 340
  radius : ∀ i, (H i).2<(H i).1 → (4/3)^((H i).1-(H i).2) ≤ ∑ j, w j i
  law : ∀ k<l, ∀ h<k, D (k-h) h*(t*a)^(2*k+1)=∑ i, if H i=(k,h) then P i else 0

theorem once (l : ℕ) (H : ℕ × ℕ) (p q : ℝ) (u : 0≤p) (v : 0≤q)
    (h : H.2<H.1 → (4/3)^(H.1-H.2) ≤ q) :
    (∑ k ∈ range l, ∑ j ∈ range k, if H=(k,j) then (4/3)^(k-j)*p else 0) ≤ q*p := by
  obtain ⟨a,b⟩ := H
  simp only [Prod.mk.injEq] at *
  by_cases valid : a<l ∧ b<a
  · rw [sum_eq_single a]
    · rw [sum_eq_single b]
      · simpa using mul_le_mul_of_nonneg_right (h valid.2) u
      · intro j _ hj
        simp [hj.symm]
      · exact fun h => (h (mem_range.mpr valid.2)).elim
    · intro k _ hk
      simp [hk.symm]
    · exact fun h => (h (mem_range.mpr valid.1)).elim
  · apply le_trans _ (mul_nonneg v u)
    apply le_of_eq
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro j hj
    simp only [mem_range] at hk hj
    rw [if_neg (by omega)]

theorem finite_bound (D : ℕ → ℕ → ℝ) (l : ℕ) (a : ℝ) (ap : 0<a)
    (asq : a^2=s) (c : Cover D l a) :
    (∑ k ∈ range l, slice D t s k) ≤ 3200 := by
  let Q := fun i => ∑ j, c.w j i
  have w (i) : 0 ≤ Q i := sum_nonneg fun _ _ => c.pos _ _
  have u : a*(∑ k ∈ range l, slice D t s k) ≤ ∑ i, Q i*|c.P i| := by
    rw [mul_sum]
    apply le_trans (b:=∑ k ∈ range l, ∑ i, ∑ h ∈ range k,
      if c.H i=(k,h) then (4/3)^(k-h)*|c.P i| else 0)
    · apply sum_le_sum
      intro k hk
      rw [slice,mul_sum,sum_comm (s:=univ)]
      apply sum_le_sum
      intro h hh
      exact bucket k h a ap asq (mem_range.mp hh).le c.P c.H _
        (c.law k (mem_range.mp hk) h (mem_range.mp hh))
    · rw [sum_comm]
      exact sum_le_sum fun i _ => once l _ _ _ (abs_nonneg _) (w i) (c.radius i)
  have v : (∑ i, Q i*|c.P i|) ≤ 2720 := by
    simp only [Q,sum_mul]
    rw [sum_comm]
    apply le_trans (sum_le_sum fun j _ => c.bounded j)
    norm_num
  have y := mul_le_mul_of_nonneg_right (scales a ap asq).2.2
    (show 0≤∑ k ∈ range l, slice D t s k from sum_nonneg (fun k _ =>
      positive D (by norm_num [t]) (by norm_num [s]) k))
  linarith only [u,v,y]

theorem converges (D : ℕ → ℕ → ℝ) (a : ℝ) (ap : 0<a) (asq : a^2=s)
    (h : ∀ l, Nonempty (Cover D l a)) :
    Summable (slice D t s) ∧ (∑' k, slice D t s k) ≤ 3200 := by
  have e (l : ℕ) : (∑ k ∈ range l,slice D t s k) ≤ 3200 :=
    finite_bound D l a ap asq (Classical.choice (h l))
  have u := summable_of_sum_range_le
    (positive D (by norm_num [t]) (by norm_num [s])) e
  exact ⟨u,le_of_tendsto u.hasSum.tendsto_sum_nat (Filter.eventually_of_forall e)⟩

#print axioms scales
#print axioms reweight
#print axioms bucket
#print axioms once
#print axioms finite_bound
#print axioms converges
end
end Range191
