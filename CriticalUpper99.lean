import CriticalPower99

namespace CriticalUpper99
open BigOperators

theorem linear_factor (k : ℕ) : 2*(k:ℝ)+1 ≤ 2^(k+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      have p : (2:ℝ) ≤ 2^(k+1) := by
        rw [pow_succ]
        linarith [one_le_pow_of_one_le (by norm_num : (1:ℝ)≤2) k]
      push_cast
      linarith

theorem block_weight (e o : ℕ → ℝ) (n : ℕ) (t b : ℝ) (ht : 0≤t)
    (tmax : t≤1/4) (bmax : b≤1)
    (even : ∀ k<n, e k≤t^k)
    (odd : ∀ k<n, o k≤b*(2*(k:ℝ)+1)*t^k) :
    (∑ k∈Finset.range n, e k) + (∑ k∈Finset.range n, o k) ≤ 6 := by
  have quarter : ∀ k : ℕ, t^k≤(1/4:ℝ)^k := fun k => pow_le_pow_left ht tmax k
  have half : ∀ k : ℕ, t^k≤(1/2:ℝ)^k :=
    fun k => pow_le_pow_left ht (by linarith) k
  have ev := CriticalPower99.geometric e (1/2) n (by norm_num) (by norm_num)
    (fun k hk => (even k hk).trans (half k))
  have ob : ∀ k<n, o k/2≤(1/2:ℝ)^k := by
    intro k hk
    have non : 0≤2*(k:ℝ)+1 := by positivity
    have w : b*(2*(k:ℝ)+1) ≤ 2^(k+1) :=
      (by simpa using mul_le_mul_of_nonneg_right bmax non :
        b*(2*(k:ℝ)+1)≤2*(k:ℝ)+1).trans (linear_factor k)
    have scaled := mul_le_mul w (quarter k) (pow_nonneg ht _) (by positivity)
    have eq : (2:ℝ)^(k+1)*(1/4)^k=2*(1/2)^k := by
      rw [pow_succ]
      calc
        (2:ℝ)^k*2*(1/4)^k = 2*((2*(1/4))^k) := by rw [mul_pow]; ring
        _ = 2*(1/2)^k := by norm_num
    rw [eq] at scaled
    linarith [odd k hk]
  have ov := CriticalPower99.geometric (fun k => o k/2) (1/2) n
    (by norm_num) (by norm_num) ob
  rw [←Finset.sum_div] at ov
  norm_num at ov ev
  linarith

-- Finite Gibbs convexity at a field increment h, using exp(x)≥1+x.
-- With w the Gibbs law at h, the RHS is log[Z(2h)/Z(h)].
theorem finite_secant {I : Type*} (s : Finset I) (w X : I → ℝ)
    (h M : ℝ) (wp : ∀ i∈s,0≤w i) (unit : ∑ i∈s,w i=1)
    (mean : ∑ i∈s,w i*X i=M) :
    h*M ≤ Real.log (∑ i∈s,w i*Real.exp (h*X i)) := by
  have lower : 1 ≤ ∑ i∈s, w i*Real.exp (h*X i-h*M) := by
    calc
      1 = ∑ i∈s,w i*(h*X i-h*M+1) := by
        simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib]
        simp_rw [show ∀ i, w i*(h*X i)=h*(w i*X i) by intro i; ring]
        rw [←Finset.mul_sum,←Finset.sum_mul,mean,unit]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (wp i hi))
  simp_rw [Real.exp_sub,←mul_div_assoc] at lower
  rw [←Finset.sum_div] at lower
  have big := (le_div_iff (Real.exp_pos (h*M))).1 lower
  rw [one_mul] at big
  simpa using Real.log_le_log (Real.exp_pos _) big

theorem convex_to_increase (h C p0 ph p2h : ℝ)
    (sec : h*C≤p2h-ph) (mono : p0≤ph) : h*C≤p2h-p0 := by linarith

-- h=t^7 and an O(h^(8/7)) pressure increase (at twice the field, with
-- its numerical factor already included in B) imply O(h^(1/7)).
theorem tail (h B C delta : ℝ) (hh : 0<h) (convex : h*C≤delta)
    (upper : delta≤B*(CriticalPower99.seventh h)^8) :
    C≤B*CriticalPower99.seventh h := by
  have hyp := convex.trans upper
  have id : B*(CriticalPower99.seventh h)^8=h*(B*CriticalPower99.seventh h) := by
    rw [pow_succ, CriticalPower99.seventh_pow h hh]
    ring
  rw [id] at hyp
  exact le_of_mul_le_mul_left hyp hh

end CriticalUpper99
