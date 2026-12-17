import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false
namespace Field223

def test (d s p G H : ℝ) := ∀ x : ℝ, 0≤d+s*(x+G)^2-p*(x+H)^2

theorem complete (d s p G H x : ℝ) :
    (s-p)*(d+s*(x+G)^2-p*(x+H)^2) =
    (s-p)*d-s*p*(G-H)^2+((s-p)*x+s*G-p*H)^2 := by ring

variable {d s p G H e u q : ℝ}

theorem leading (h : test d s p G H) : p≤s := by
  by_contra! b
  let B := d+s*G^2-p*H^2
  have c : 0≤B := by simpa [B] using h 0
  let x := B/(p-s)+1
  have v := sub_pos.mpr b
  have k : 1≤x := le_add_of_nonneg_left (div_nonneg c v.le)
  have j : x*(p-s)=B+(p-s) := by dsimp only [x];rw [add_mul,div_mul_cancel₀ _ v.ne',one_mul]
  have w : B<x^2*(p-s) := by
    have a : x≤x^2 := by nlinarith
    linarith only [j,v,mul_le_mul_of_nonneg_right a v.le]
  dsimp only [B] at w
  linarith only [h x,h (-x),w]

theorem bounds (h : test d s p G H) (a : 0<s) (b : 0<p) :
    0≤d ∧ 0≤1/p-1/s ∧ (G-H)^2≤d*(1/p-1/s) := by
  have j := leading h
  have m : 0≤d := by
    linarith only [h (-G),mul_nonneg b.le (sq_nonneg (-G+H))]
  refine ⟨m,sub_nonneg.mpr (one_div_le_one_div_of_le b j),?_⟩
  rcases j.eq_or_lt with r|r
  · subst p
    by_cases y : G=H
    · simp [y]
    let x := (-(d+1)-s*(G^2-H^2))/(2*s*(G-H))
    have f : x*(2*s*(G-H))= -(d+1)-s*(G^2-H^2) :=
      div_mul_cancel₀ _ (mul_ne_zero (by positivity) (sub_ne_zero.mpr y))
    linarith only [h x,f]
  let x := (p*H-s*G)/(s-p)
  have z : (s-p)*x+s*G-p*H=0 := by
    dsimp only [x]
    rw [mul_div_cancel₀ _ (sub_pos.mpr r).ne']
    ring
  have t := mul_nonneg (sub_nonneg.mpr r.le) (h x)
  rw [complete,z] at t
  rw [div_sub_div 1 1 b.ne' a.ne',←mul_div_assoc,le_div_iff (by positivity)]
  linarith only [t]

theorem sufficient (a : 0<s) (b : 0<p) (c : 0≤d) (j : 0≤1/p-1/s)
    (k : (G-H)^2≤d*(1/p-1/s)) : test d s p G H := by
  have h : p≤s := by
    have u := sub_nonneg.mp j
    rw [div_le_div_iff a b,one_mul,one_mul] at u
    exact u
  intro x
  rcases h.eq_or_lt with r|r
  · subst p
    have z : G=H := by
      simp only [sub_self,mul_zero] at k
      nlinarith [sq_nonneg (G-H)]
    rw [z]
    linarith
  rw [div_sub_div 1 1 b.ne' a.ne',←mul_div_assoc,le_div_iff (by positivity)] at k
  apply (mul_nonneg_iff_of_pos_left (sub_pos.mpr r)).mp
  rw [complete]
  linarith only [k,sq_nonneg ((s-p)*x+s*G-p*H)]

theorem carry (a : 0<s) (b : 0<p) (c : 0<u) (r : 0<q) (j : d≤e)
    (m : 1/p-1/s≤1/q-1/u) (h : test d s p G H) : test e u q G H := by
  obtain ⟨k,l,f⟩ := bounds h a b
  exact sufficient c r (k.trans j) (l.trans m) (f.trans (mul_le_mul j m l (k.trans j)))

#print axioms complete
#print axioms leading
#print axioms bounds
#print axioms sufficient
#print axioms carry
end Field223
