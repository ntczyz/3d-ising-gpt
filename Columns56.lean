import Spatial55
namespace Columns56

-- Half the difference of conditional spin means, including arbitrary future bias b.
theorem response (t b : ℝ) (ht : 0<t) (ht1 : t<1) (hb : |b|<1) :
    ((b+t)/(1+b*t)-(b-t)/(1-b*t))/2=t*(1-b^2)/(1-t^2*b^2) := by
  have hbt : |b*t|<1 := by rw [abs_mul,abs_of_pos ht]; nlinarith [abs_nonneg b]
  have h1 : 0<1+b*t := by linarith [(abs_lt.mp hbt).1]
  have h2 : 0<1-b*t := by linarith [(abs_lt.mp hbt).2]
  have hd : 1-t^2*b^2=(1+b*t)*(1-b*t) := by ring
  rw [hd]
  field_simp [h1.ne',h2.ne']; ring

theorem bounded_response (t b : ℝ) (ht : 0<t) (ht1 : t<1) (hb : |b|<1) :
    0<t*(1-b^2)/(1-t^2*b^2) ∧ t*(1-b^2)/(1-t^2*b^2) ≤ t := by
  have bm : 0<1-b := by linarith [(abs_lt.mp hb).2]
  have bp : 0<1+b := by linarith [(abs_lt.mp hb).1]
  have bb : b^2<1 := by nlinarith [mul_pos bp bm]
  have tt : t^2<1 := by nlinarith [mul_pos ht (sub_pos.mpr ht1)]
  have hprod : t^2*b^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr tt.le) (sq_nonneg b)]
  have hd : 0<1-t^2*b^2 := by linarith
  constructor
  · exact div_pos (mul_pos ht (sub_pos.mpr bb)) hd
  · apply (div_le_iff hd).mpr
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le

-- Composing bent or strongly biased transitions never increases the transmission bound.
theorem path_bound (t : ℝ) (ht : 0≤t) (xs : List ℝ)
    (bounds : ∀ s ∈ xs, 0≤s ∧ s≤t) : 0≤xs.prod ∧ xs.prod≤t^xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bounds x (by simp)
    have htail := ih (fun s hs => bounds s (by simp [hs]))
    simp only [List.prod_cons,List.length_cons,pow_succ]
    rw [mul_comm (t^xs.length)]
    exact ⟨mul_nonneg hx.1 htail.1,mul_le_mul hx.2 htail.2 htail.1 ht⟩

-- Normalized two-point density with neutral intervening fields.
theorem neutral (m n c : ℝ) :
    ((1+c)*(1+m)*(1+n)+(1-c)*(1+m)*(1-n)
     +(1-c)*(1-m)*(1+n)+(1+c)*(1-m)*(1-n))/4 = 1+m*n*c := by ring
end Columns56
namespace Columns56
-- Exact conditional odds at an edge with positive likelihood u and Ising weight r.
noncomputable def odds (r u : ℝ) := (r*u+1)/(u+r)
theorem odds_at_one (r u : ℝ) (hr : r>0) (hu : u>0) :
    odds r u - 1 = (r-1)*(u-1)/(u+r) := by
  have hn : u+r ≠ 0 := by linarith
  unfold odds
  field_simp [hn]; ring

-- Ratio between candidate retained spins (edge weights r for agreement, 1 otherwise).
theorem local_odds (r l a : ℝ) (hr : 0<r) (hl : 0<l) (ha : 0<a) :
    (r*(a*l)+l)/(a*l+r*l)=odds r a := by
  have hn : a+r ≠ 0 := by linarith
  have hm : a*l+r*l ≠ 0 := by positivity
  unfold odds
  field_simp [hn,hm]; ring

-- Any message update with global Lipschitz constant tau, also for varying fields.
theorem forget (tau E : ℝ) (ht : 0≤tau) (e : ℕ → ℝ)
    (start : e 0≤E) (step : ∀ n, e (n+1)≤tau*e n) :
    ∀ n, e n≤ E*tau^n := by
  intro n
  induction n with
  | zero => simpa using start
  | succ n ih =>
    calc e (n+1) ≤ tau*e n := step n
         _ ≤ tau*(E*tau^n) := mul_le_mul_of_nonneg_left ih ht
         _ = _ := by rw [pow_succ]; ring

-- Sum of interval increments for a single right endpoint.
theorem telescope (a : ℕ → ℝ) (n : ℕ) :
    a 0 + ∑ k ∈ Finset.range n, (a (k+1)-a k) = a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; linarith
end Columns56

