import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Animals22
def mix (p a b : ℝ) := (1-p)*a+p*b
def mean : List ℝ → (List Bool → ℝ) → ℝ
  | [], f => f []
  | p::s, f => mix p (mean s (fun x => f (false::x))) (mean s (fun x => f (true::x)))
def decreasing : ℕ → (List Bool → ℝ) → Prop
  | 0, _ => True
  | n+1, f => (∀ x, f (true::x) ≤ f (false::x)) ∧
    decreasing n (fun x => f (false::x)) ∧ decreasing n (fun x => f (true::x))
def valid (s : List ℝ) := ∀ p ∈ s, 0≤p ∧ p≤1
theorem mix_mono {p a b c d : ℝ} (hp : 0≤p ∧ p≤1) (h : a≤c) (k : b≤d) :
    mix p a b ≤ mix p c d := by
  unfold mix
  exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left k hp.1)
theorem monotone (s : List ℝ) (hs : valid s) (f g : List Bool → ℝ)
    (h : ∀ x, f x ≤ g x) : mean s f ≤ mean s g := by
  induction s generalizing f g with
  | nil => exact h []
  | cons p s ih =>
    exact mix_mono (hs p (by simp)) (ih (fun q hq => hs q (by simp [hq])) _ _ (fun x => h _))
      (ih (fun q hq => hs q (by simp [hq])) _ _ (fun x => h _))
theorem product_law (s : List ℝ) (hs : valid s) (f g : List Bool → ℝ)
    (hf : decreasing s.length f) (hg : decreasing s.length g) :
    mean s f * mean s g ≤ mean s (fun x => f x*g x) := by
  induction s generalizing f g with
  | nil => exact le_rfl
  | cons p s ih =>
    have ht : valid s := fun q hq => hs q (by simp [hq])
    have hp := hs p (by simp)
    obtain ⟨a,b,c⟩ := hf
    obtain ⟨u,v,w⟩ := hg
    have h0 := ih ht _ _ b v
    have h1 := ih ht _ _ c w
    have F := monotone s ht _ _ a
    have G := monotone s ht _ _ u
    have pos := mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
      (mul_nonneg (sub_nonneg.mpr F) (sub_nonneg.mpr G))
    apply le_trans _ (mix_mono hp h0 h1)
    simp only [mean, mix]
    nlinarith
theorem code_weight (k : ℕ) :
    (3:ℝ)^k*(3/2)^(2*k+4) = (81/16)*(27/4)^k := by
  rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow]
  norm_num
  ring
theorem log_budget (x : ℝ) (h : x<1) :
    -Real.log (1-x) ≤ x/(1-x) := by
  have hp := sub_pos.mpr h
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hh
  have he : (1-x)⁻¹-1=x/(1-x) := by field_simp [hp.ne']
  linarith
theorem uniform_base : (27/4:ℝ)/88 < 1/13 := by norm_num
end Animals22
