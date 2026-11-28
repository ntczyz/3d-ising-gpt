import Torus89

namespace Bracket90
noncomputable section

def a (t s : ℝ) := 1+t*s+t^2*(s^2-4)+t^3*(s^3-7*s)
def l (t u s : ℝ) := u-s-t*(s^2-4)-t^2*(s^3-7*s)
def d (t u s : ℝ) := u-s+(4-u*s)*t+3*u*t^2-u^2*t^3

theorem lanes (t u s : ℝ) : 1+u*t-a t s = t*l t u s := by
  unfold a l
  ring

def residual (t u s : ℝ) :=
  s^4-10*s^2+u^2+12 +
  t*(s^4*u-3*s^3-10*s^2*u+s*u^2+21*s+12*u) +
  t^2*(-3*s^3*u+s^2*u^2+21*s*u-4*u^2) +
  t^3*((s^3-7*s)*u^2)

theorem third_order_gap (t u s : ℝ) :
    (1-t^2)*l t u s-a t s*d t u s=t^3*residual t u s := by
  unfold residual a l d
  ring

theorem point_difference (t u s : ℝ) (hl : l t u s ≠ 0) (hd : d t u s ≠ 0) :
    (1-t^2)/d t u s-a t s/l t u s =
    t^3*residual t u s/(d t u s*l t u s) := by
  field_simp [hd,hl]
  linarith only [third_order_gap t u s]

-- Removing m edges, with each conditional deletion costing at most eps,
-- loses at most m*eps of the initial weight.
theorem avoidance (eps : ℝ) (h1 : eps≤1) (m : ℕ) :
    1-(m:ℝ)*eps ≤ (1-eps)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1),
      mul_nonneg (show 0≤(m:ℝ) by positivity) (sq_nonneg eps)]

-- The nonbacktracking axial growth polynomial at the directed-walk growth.
theorem edge_gap (t : ℝ) :
    (1-4*t+5*t^2)*a t 4-1-t^2*(a t 4)^2 =
    -t^4*(124-12*t+432*t^2+864*t^3+1296*t^4) := by
  unfold a
  ring

end
end Bracket90

namespace Bracket90
-- Three disjoint source paths force n≥3k away from nearest neighbors.
-- The excess m beyond 3k costs R/r, and each extra axial unit costs
-- 2 R²/r³ in the weighted inverse series.
theorem tail_factor (R r : ℝ) (j m : ℕ) :
    2^(2+j)*R^(3+2*j+m)/r^(6+3*j+m) =
    (4*R^3/r^6)*(2*R^2/r^3)^j*(R/r)^m := by
  simp only [pow_add,pow_mul,div_pow,mul_pow]
  ring

theorem disc_budget :
    let R : ℚ := 1/10000000
    let r : ℚ := 1/1000
    (11/9:ℚ)^3 < 2 ∧ 1/(2-(11/9:ℚ)^3)<6 ∧
    R/r<1 ∧ 2*R^2/r^3<1 ∧ 4*R^3/r^6 ≤ 2*R^2/r^4 ∧
    70*R+6*(2*R^2/r^4)<1/2 ∧ (2+2*R)/(1-5*R)<3 := by
  native_decide

-- Smooth piece of Omega/t after combining the constant and forward bond.
theorem local_inverse (t u s : ℂ) (ht : t≠0) (hz : 1+u*t≠0) :
    (1+6*t^2-(t+t^3)*(1/(t*(1+u*t))+t*(1+u*t)+s))/t =
    u/(1+u*t)-s+6*t-t*(1+u*t)-t/(1+u*t)-t^2*s-t^3*(1+u*t) := by
  field_simp [ht,hz]
  ring

theorem second_period (p q r : ℝ) (pf : 45*r+59*q+5*p=0) :
    (5^2-1)*p+(2*5^3-5*5)*q+((5^2-4)^2/2)*r =
    -p/2-641*q/10 := by linarith

theorem stable_denominator (z e : ℂ) (hz : 1 ≤ ‖z‖) (he : ‖e‖ ≤ 1/2) :
    1/2 ≤ ‖z+e‖ := by
  have h := norm_sub_le (z+e) e
  rw [add_sub_cancel_right] at h
  linarith

-- Scale every allowed high-order inverse-kernel monomial on the complex disc.
theorem tail_bound (n k : ℕ) (hn : 6≤n) (hk : 3*k≤n) :
    let R : ℝ := 1/10000000
    let r : ℝ := 1/1000
    2^k * R^(n-k-1)/r^n ≤ 4*R^3/r^6 := by
  let R : ℝ := 1/10000000
  let r : ℝ := 1/1000
  change 2^k*R^(n-k-1)/r^n ≤ 4*R^3/r^6
  by_cases h : 2≤k
  · let j := k-2
    let m := n-3*k
    have h1 : k=2+j := by dsimp [j]; omega
    have h2 : n=6+3*j+m := by dsimp [j,m]; omega
    have h3 : n-k-1=3+2*j+m := by omega
    rw [h3,h1,h2,tail_factor]
    have hp : (2*R^2/r^3)^j ≤ 1 := pow_le_one _ (by positivity) (by norm_num [R,r])
    have hq : (R/r)^m ≤ 1 := pow_le_one _ (by positivity) (by norm_num [R,r])
    calc
      _ ≤ (4*R^3/r^6)*1*1 := by gcongr
      _ = _ := by ring
  · let m := n-6
    have h1 : n=6+m := by dsimp [m]; omega
    have h2 : n-k-1=(5-k)+m := by omega
    rw [h2,h1,pow_add R,pow_add r]
    have eq : 2^k*(R^(5-k)*R^m)/(r^6*r^m) =
      (2^k*R^(5-k)/r^6)*(R/r)^m := by
        rw [div_pow R r m]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
    rw [eq]
    have hp : (R/r)^m ≤ 1 := pow_le_one _ (by positivity) (by norm_num [R,r])
    calc
      _ ≤ (2^k*R^(5-k)/r^6)*1 := by gcongr
      _ ≤ _ := by interval_cases k <;> norm_num [R,r]
end Bracket90
