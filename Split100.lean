import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Split100
open Filter Topology

def sqfun (B : ℂ → ℂ) := fun s => B s * B s
noncomputable def correction (F : ℂ → ℂ) (s : ℂ) :=
  s*(deriv F s+s*(deriv (deriv F) s/2-4*F s))

theorem correction_at_root (B D : ℂ → ℂ) (s b₂ : ℂ)
    (diff : ∀ᶠ x in 𝓝 s, HasDerivAt B (D x) x) (twice : HasDerivAt D b₂ s)
    (zero : B s=0) : correction (sqfun B) s=s^2*(D s)^2 := by
  have first : deriv (sqfun B) =ᶠ[𝓝 s] fun x => D x*B x+B x*D x := by
    filter_upwards [diff] with x h
    exact (h.mul h).deriv
  have atRoot := diff.self_of_nhds
  have second := ((twice.mul atRoot).add (atRoot.mul twice)).deriv
  unfold correction
  rw [first.self_of_nhds,first.deriv_eq,second]
  simp [sqfun,zero]
  ring

def principal (b s x : ℂ) := b^2*(x^2+s^2)

theorem factors (b s x : ℂ) : principal b s x =
    b^2*(x-Complex.I*s)*(x-(-Complex.I*s)) := by
  unfold principal
  linear_combination (b*s)^2*Complex.I_sq

theorem roots_iff (b s x : ℂ) (hb : b≠0) :
    principal b s x=0 ↔ x=Complex.I*s ∨ x= -Complex.I*s := by
  rw [factors]
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0),hb,false_or,sub_eq_zero]

theorem separated (s : ℂ) (hs : s≠0) : Complex.I*s≠ -Complex.I*s := by
  intro h
  have t : (2:ℂ)*(Complex.I*s)=0 := by linear_combination h
  exact mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero hs) t

theorem regular (b s : ℂ) (hb : b≠0) (hs : s≠0)
    (x : ℂ) (root : principal b s x=0) :
    HasDerivAt (principal b s) (b^2*(x+x)) x ∧ b^2*(x+x)≠0 := by
  constructor
  · have d := ((((hasDerivAt_id x).mul (hasDerivAt_id x)).add_const (s^2)).const_mul (b^2))
    change HasDerivAt (fun y => b^2*(y^2+s^2)) _ _
    simpa [pow_two] using d
  · have nz : x≠0 := by
      rcases (roots_iff _ _ _ hb).1 root with r|r
      · rw [r]; exact mul_ne_zero Complex.I_ne_zero hs
      · rw [r]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hs
    rw [←two_mul]
    exact mul_ne_zero (pow_ne_zero _ hb) (mul_ne_zero (by norm_num) nz)

-- A circle of radius r about one factor root cannot be closer than
-- distance(a,c)-r to the other. The absolute lower bound is symmetric.
theorem circle_lower (a c b x : ℂ) (r : ℝ) (circle : ‖x-a‖=r) :
    ‖b‖^2*r*(‖a-c‖-r) ≤ ‖b^2*(x-a)*(x-c)‖ := by
  have tri := norm_add_le (a-x) (x-c)
  rw [show a-x+(x-c)=a-c by ring,norm_sub_rev a x, circle] at tri
  rw [norm_mul,norm_mul,norm_pow,circle]
  have rpos : 0≤r := circle ▸ norm_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg _) rpos)

theorem root_distance (s : ℂ) : ‖Complex.I*s-(-Complex.I*s)‖ = 2*‖s‖ := by
  rw [show Complex.I*s-(-Complex.I*s)=(2:ℂ)*(Complex.I*s) by ring,
    norm_mul,norm_mul,Complex.norm_I,one_mul]
  norm_num

theorem positive_margin (b s : ℂ) (hb : b≠0) (r : ℝ) (hr : 0<r) (sep : r<‖s‖) :
    0<‖b‖^2*r*(2*‖s‖-r) := by
  have bn := norm_pos_iff.mpr hb
  exact mul_pos (mul_pos (pow_pos bn _) hr) (by linarith)

theorem rouche_input (b s x error : ℂ) (r : ℝ)
    (circle : ‖x-Complex.I*s‖=r ∨ ‖x-(-Complex.I*s)‖=r)
    (small : ‖error‖ < ‖b‖^2*r*(2*‖s‖-r)) :
    ‖error‖ < ‖principal b s x‖ ∧ principal b s x+error≠0 := by
  have bound : ‖b‖^2*r*(2*‖s‖-r) ≤ ‖principal b s x‖ := by
    rw [factors]
    rcases circle with h|h
    · simpa only [root_distance] using circle_lower (Complex.I*s) (-Complex.I*s) b x r h
    · have v := circle_lower (-Complex.I*s) (Complex.I*s) b x r h
      rw [norm_sub_rev (-Complex.I*s) _,root_distance] at v
      convert v using 2
      ring
  have lt := small.trans_le bound
  refine ⟨lt,?_⟩
  intro zero
  have e : error= -(principal b s x) := by linear_combination zero
  rw [e,norm_neg] at lt
  exact (lt_irrefl _) lt

end Split100
