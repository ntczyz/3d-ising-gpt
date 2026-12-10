import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EdgeApprox147

noncomputable section
/-- p is the normalized Fejér polynomial in the distance x from the spectral
edge. q integrates using only moments, and has positive approximation error. -/
def poly (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | k+1 =>
    let (p,q) := poly x k
    let a := (4:ℝ)^k
    (p*(1-a*x*p), q+2*a*p^3-a^2*x*p^4)

theorem certificate (x : ℝ) (k : ℕ) :
    x*(poly x k).2+(poly x k).1^2 = 1 := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    change x*((poly x k).2+2*4^k*(poly x k).1^3-(4^k)^2*x*(poly x k).1^4) +
      ((poly x k).1*(1-4^k*x*(poly x k).1))^2=1
    linear_combination ih

theorem bounds {x : ℝ} (hx : 0≤x) (x1 : x≤1) (k : ℕ) :
    0≤(poly x k).1 ∧ (poly x k).1≤1 ∧ 4^k*x*(poly x k).1≤1 ∧
    3*(1-(poly x k).1)≤(4^k-1)*x := by
  induction k with
  | zero => simpa [poly] using x1
  | succ k ih =>
    let p := (poly x k).1
    let a := (4:ℝ)^k
    let d := a*x*p
    obtain ⟨hp,hp1,hd1,err⟩ := ih
    change 0≤p at hp
    change p≤1 at hp1
    change d≤1 at hd1
    change 3*(1-p)≤(a-1)*x at err
    have ha : 0≤a := pow_nonneg (by norm_num) _
    have ax := mul_nonneg ha hx
    have hd : 0≤d := mul_nonneg ax hp
    change 0≤p*(1-d) ∧ p*(1-d)≤1 ∧ 4^(k+1)*x*(p*(1-d))≤1 ∧
      3*(1-p*(1-d))≤(4^(k+1)-1)*x
    rw [pow_succ]
    change 0≤p*(1-d) ∧ p*(1-d)≤1 ∧ a*4*x*(p*(1-d))≤1 ∧
      3*(1-p*(1-d))≤(a*4-1)*x
    have dec : p*(1-d)≤p := by nlinarith [mul_nonneg hp hd]
    have pd : p*d≤a*x := (mul_le_of_le_one_left hd hp1).trans
      (mul_le_of_le_one_right ax hp1)
    refine ⟨mul_nonneg hp (sub_nonneg.mpr hd1),dec.trans hp1,?_,?_⟩
    · calc
        _ = 4*d*(1-d) := by dsimp [d]; ring
        _ ≤ 1 := by nlinarith [sq_nonneg (2*d-1)]
    · nlinarith

end
end EdgeApprox147
#print axioms EdgeApprox147.certificate
#print axioms EdgeApprox147.bounds
