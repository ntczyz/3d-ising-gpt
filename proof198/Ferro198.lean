import Double105

namespace Ferro198
open GraphSources105 Double105
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Weight (V : Type*) := (V → Bool) → ℝ

def bond (d : Weight V) (t : ℝ) (b : V → ℕ) : Weight V :=
  fun σ => d σ*(1+t*chi b σ)

/-- Arbitrary nonnegative finite interactions in tanh coordinates.
One-site sources encode fields, two-site sources encode bonds. -/
inductive Ferro : Weight V → Prop
  | init : Ferro (fun _ => 1)
  | scale {d : Weight V} (a : ℝ) (ha : 0<a) (hd : Ferro d) :
      Ferro (fun σ => a*d σ)
  | add {d : Weight V} (t : ℝ) (b : V → ℕ) (ht : 0≤t) (lt : t<1) (hd : Ferro d) :
      Ferro (bond d t b)

def mom (w : Weight V) (p : V → ℕ) := ∑ σ, chi p σ * w σ
def Z (w : Weight V) := mom w 0
def mean (w : Weight V) (p : V → ℕ) := mom w p / Z w
def cov (w : Weight V) (p q : V → ℕ) := mean w (p+q) - mean w p*mean w q

theorem chi_add (p q : V → ℕ) (σ : V → Bool) : chi (p+q) σ = chi p σ*chi q σ :=
  chi_mul p q σ

theorem chi_zero (σ : V → Bool) : chi 0 σ=1 := by simp [chi]

theorem chi_sq (p : V → ℕ) (σ : V → Bool) : chi p σ * chi p σ = 1 := by
  rw [←sq,←sq_abs,chi_abs,one_pow]

theorem bound (p : V → ℕ) (σ : V → Bool) : -1≤chi p σ ∧ chi p σ≤1 :=
  abs_le.mp (chi_abs p σ).le

theorem pos {w : Weight V} (hw : Ferro w) (σ : V → Bool) : 0<w σ := by
  induction hw with
  | init => norm_num
  | scale _ ha _ ih => exact mul_pos ha ih
  | add t b ht lt _ ih =>
    apply mul_pos ih
    have h := mul_le_mul_of_nonneg_left (bound b σ).1 ht
    linarith

theorem mass (w : Weight V) : Z w = ∑ σ,w σ := by simp only [Z,mom,chi_zero,one_mul]

theorem zpos {w : Weight V} (hw : Ferro w) : 0<Z w := by
  rw [mass]
  exact Finset.sum_pos (fun σ _ => pos hw σ) Finset.univ_nonempty

theorem mstep (d : Weight V) (t : ℝ) (p b : V → ℕ) :
    mom (bond d t b) p = mom d p + t*mom d (p+b) := by
  unfold mom
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [bond,chi_add]
  ring

theorem positive {w : Weight V} (hw : Ferro w) (p : V → ℕ) : 0≤mom w p := by
  induction hw generalizing p with
  | init =>
    simp only [mom,mul_one,average]
    split_ifs <;> positivity
  | @scale d a ha _ ih =>
    have he : mom (fun σ => a*d σ) p = a*mom d p := by
      simp only [mom, Finset.mul_sum, mul_left_comm a]
    rw [he]
    exact mul_nonneg ha.le (ih p)
  | add t b ht _ _ ih =>
    rw [mstep]
    exact add_nonneg (ih _) (mul_nonneg ht (ih _))

theorem interval {w : Weight V} (hw : Ferro w) (p : V → ℕ) : 0≤mean w p ∧ mean w p≤1 := by
  refine ⟨div_nonneg (positive hw _) (zpos hw).le,(div_le_one (zpos hw)).2 ?_⟩
  rw [mass]
  exact Finset.sum_le_sum fun σ _ => mul_le_of_le_one_left (pos hw σ).le (bound p σ).2

theorem mask {w : Weight V} (hw : Ferro w) (η : V → Bool) :
    Ferro (fun σ => w σ*w (twist σ η)) := by
  induction hw with
  | init => simpa using (Ferro.init (V:=V))
  | @scale d a ha _ ih =>
    convert Ferro.scale (a*a) (mul_pos ha ha) ih using 1
    funext σ
    ring
  | @add d t b ht lt _ ih =>
    have k : chi b η=1 ∨ chi b η= -1 := by
      exact or_iff_not_imp_left.mpr fun hn =>
        (mul_eq_zero.mp (show (chi b η-1)*(chi b η- -1)=0 by nlinarith [chi_sq b η])).resolve_left
          (sub_ne_zero.mpr hn) |> sub_eq_zero.mp
    rcases k with h|h
    · convert Ferro.add t b ht lt (Ferro.add t b ht lt ih) using 1
      funext σ
      simp only [bond,chi_twist,h]
      ring
    · convert Ferro.scale (1-t*t) (by nlinarith) ih using 1
      funext σ
      simp only [bond,chi_twist,h]
      linear_combination -t^2*d σ*d (twist σ η)*(chi_sq b σ)

#print axioms zpos
#print axioms mstep
#print axioms interval
#print axioms mask
end
end Ferro198
