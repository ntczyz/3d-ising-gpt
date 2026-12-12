import Vacuum166Rows
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Vacuum166

def half (t : ℝ) (s b : Bool) (i j : Port) :=
  if s then (if b then W t else V t)
  else if j=0 ∨ j=i then (if b then M t else P t)
  else if b then 0 else B t^2

theorem eval_half (t : ℝ) (s b : Bool) (i j : Port) :
    G t s i j + spin b * G (-t) s i j = 2 * half t s b i j := by
  cases s <;> cases b <;> by_cases h : j=0 ∨ j=i <;>
    simp only [half,G,spin,h,if_true,if_false,Bool.false_eq_true,P,M,V,W,B] <;> ring

def triple (t : ℝ) (s : Bool) (d j : Port) :=
  half t s (fx d) 1 j * half t s (fy d) 3 j * half t s (fz d) 7 j

theorem eval_orbit {x : State Port} {d : Port} (h : ok x d) (t : ℝ) (s : Bool) (j : Port) :
    orbit t x (rep s j) = 16 * (triple t s d j * chi x (rep s j)) := by
  obtain ⟨a,b,c,e⟩ := h
  rw [factor,a,b,c,e,rowX,rowX,rowY,rowY,rowZ,rowZ,eval_half,eval_half,eval_half,triple]
  ring

def clean (k : ℕ) (d : Port) (t : ℝ) (i : Port) :=
  if k=0 then
    if i=0 then (0:ℝ) else if (i=1 ∨ i=3 ∨ i=7) then P t*B t^4 else B t^6
  else if k=1 ∧ i=d then M t*B t^4 else 0

theorem clean_eq (k : ℕ) (d : Port) (t : ℝ) (i : Port) :
    clean k d t i = coeff k d t i := by
  unfold clean coeff neighbor
  split_ifs <;> rfl

theorem triple_one (t : ℝ) (d j : Port) :
    triple t true d j = mix (V t) (W t) (wt d) := by
  fin_cases d
  · change V t * V t * V t = (V t)^3 * (W t)^0
    ring
  · change W t * V t * V t = (V t)^2 * (W t)^1
    ring
  · change W t * W t * V t = (V t)^1 * (W t)^2
    ring
  · change V t * W t * V t = (V t)^2 * (W t)^1
    ring
  · change V t * W t * W t = (V t)^1 * (W t)^2
    ring
  · change W t * W t * W t = (V t)^0 * (W t)^3
    ring
  · change W t * V t * W t = (V t)^1 * (W t)^2
    ring
  · change V t * V t * W t = (V t)^2 * (W t)^1
    ring

theorem triple_0 (t : ℝ) (j : Port) :
    triple t false 0 j =
      (if j=0 then mix (P t) (M t) (wt 0) else 0) + clean (wt 0) 0 t j := by
  fin_cases j
  · change P t * P t * P t = (P t)^3 * (M t)^0 + 0
    ring
  · change P t * (B t)^2 * (B t)^2 = 0 + P t*(B t)^4
    ring
  · change (B t)^2 * (B t)^2 * (B t)^2 = 0 + (B t)^6
    ring
  · change (B t)^2 * P t * (B t)^2 = 0 + P t*(B t)^4
    ring
  · change (B t)^2 * (B t)^2 * (B t)^2 = 0 + (B t)^6
    ring
  · change (B t)^2 * (B t)^2 * (B t)^2 = 0 + (B t)^6
    ring
  · change (B t)^2 * (B t)^2 * (B t)^2 = 0 + (B t)^6
    ring
  · change (B t)^2 * (B t)^2 * P t = 0 + P t*(B t)^4
    ring

theorem triple_1 (t : ℝ) (j : Port) :
    triple t false 1 j =
      (if j=0 then mix (P t) (M t) (wt 1) else 0) + clean (wt 1) 1 t j := by
  fin_cases j
  · change M t * P t * P t = (P t)^2 * (M t)^1 + 0
    ring
  · change M t * (B t)^2 * (B t)^2 = 0 + M t*(B t)^4
    ring
  · change 0 * (B t)^2 * (B t)^2 = 0 + 0
    ring
  · change 0 * P t * (B t)^2 = 0 + 0
    ring
  · change 0 * (B t)^2 * (B t)^2 = 0 + 0
    ring
  · change 0 * (B t)^2 * (B t)^2 = 0 + 0
    ring
  · change 0 * (B t)^2 * (B t)^2 = 0 + 0
    ring
  · change 0 * (B t)^2 * P t = 0 + 0
    ring

theorem triple_2 (t : ℝ) (j : Port) :
    triple t false 2 j =
      (if j=0 then mix (P t) (M t) (wt 2) else 0) + clean (wt 2) 2 t j := by
  fin_cases j
  · change M t * M t * P t = (P t)^1 * (M t)^2 + 0
    ring
  · change M t * 0 * (B t)^2 = 0 + 0
    ring
  · change 0 * 0 * (B t)^2 = 0 + 0
    ring
  · change 0 * M t * (B t)^2 = 0 + 0
    ring
  · change 0 * 0 * (B t)^2 = 0 + 0
    ring
  · change 0 * 0 * (B t)^2 = 0 + 0
    ring
  · change 0 * 0 * (B t)^2 = 0 + 0
    ring
  · change 0 * 0 * P t = 0 + 0
    ring

theorem triple_3 (t : ℝ) (j : Port) :
    triple t false 3 j =
      (if j=0 then mix (P t) (M t) (wt 3) else 0) + clean (wt 3) 3 t j := by
  fin_cases j
  · change P t * M t * P t = (P t)^2 * (M t)^1 + 0
    ring
  · change P t * 0 * (B t)^2 = 0 + 0
    ring
  · change (B t)^2 * 0 * (B t)^2 = 0 + 0
    ring
  · change (B t)^2 * M t * (B t)^2 = 0 + M t*(B t)^4
    ring
  · change (B t)^2 * 0 * (B t)^2 = 0 + 0
    ring
  · change (B t)^2 * 0 * (B t)^2 = 0 + 0
    ring
  · change (B t)^2 * 0 * (B t)^2 = 0 + 0
    ring
  · change (B t)^2 * 0 * P t = 0 + 0
    ring

theorem triple_4 (t : ℝ) (j : Port) :
    triple t false 4 j =
      (if j=0 then mix (P t) (M t) (wt 4) else 0) + clean (wt 4) 4 t j := by
  fin_cases j
  · change P t * M t * M t = (P t)^1 * (M t)^2 + 0
    ring
  · change P t * 0 * 0 = 0 + 0
    ring
  · change (B t)^2 * 0 * 0 = 0 + 0
    ring
  · change (B t)^2 * M t * 0 = 0 + 0
    ring
  · change (B t)^2 * 0 * 0 = 0 + 0
    ring
  · change (B t)^2 * 0 * 0 = 0 + 0
    ring
  · change (B t)^2 * 0 * 0 = 0 + 0
    ring
  · change (B t)^2 * 0 * M t = 0 + 0
    ring

theorem triple_5 (t : ℝ) (j : Port) :
    triple t false 5 j =
      (if j=0 then mix (P t) (M t) (wt 5) else 0) + clean (wt 5) 5 t j := by
  fin_cases j
  · change M t * M t * M t = (P t)^0 * (M t)^3 + 0
    ring
  · change M t * 0 * 0 = 0 + 0
    ring
  · change 0 * 0 * 0 = 0 + 0
    ring
  · change 0 * M t * 0 = 0 + 0
    ring
  · change 0 * 0 * 0 = 0 + 0
    ring
  · change 0 * 0 * 0 = 0 + 0
    ring
  · change 0 * 0 * 0 = 0 + 0
    ring
  · change 0 * 0 * M t = 0 + 0
    ring

theorem triple_6 (t : ℝ) (j : Port) :
    triple t false 6 j =
      (if j=0 then mix (P t) (M t) (wt 6) else 0) + clean (wt 6) 6 t j := by
  fin_cases j
  · change M t * P t * M t = (P t)^1 * (M t)^2 + 0
    ring
  · change M t * (B t)^2 * 0 = 0 + 0
    ring
  · change 0 * (B t)^2 * 0 = 0 + 0
    ring
  · change 0 * P t * 0 = 0 + 0
    ring
  · change 0 * (B t)^2 * 0 = 0 + 0
    ring
  · change 0 * (B t)^2 * 0 = 0 + 0
    ring
  · change 0 * (B t)^2 * 0 = 0 + 0
    ring
  · change 0 * (B t)^2 * M t = 0 + 0
    ring

theorem triple_7 (t : ℝ) (j : Port) :
    triple t false 7 j =
      (if j=0 then mix (P t) (M t) (wt 7) else 0) + clean (wt 7) 7 t j := by
  fin_cases j
  · change P t * P t * M t = (P t)^2 * (M t)^1 + 0
    ring
  · change P t * (B t)^2 * 0 = 0 + 0
    ring
  · change (B t)^2 * (B t)^2 * 0 = 0 + 0
    ring
  · change (B t)^2 * P t * 0 = 0 + 0
    ring
  · change (B t)^2 * (B t)^2 * 0 = 0 + 0
    ring
  · change (B t)^2 * (B t)^2 * 0 = 0 + 0
    ring
  · change (B t)^2 * (B t)^2 * 0 = 0 + 0
    ring
  · change (B t)^2 * (B t)^2 * M t = 0 + M t*(B t)^4
    ring

theorem triple_two (t : ℝ) (d j : Port) :
    triple t false d j =
      (if j=0 then mix (P t) (M t) (wt d) else 0) + coeff (wt d) d t j := by
  rw [←clean_eq]
  fin_cases d
  · exact triple_0 t j
  · exact triple_1 t j
  · exact triple_2 t j
  · exact triple_3 t j
  · exact triple_4 t j
  · exact triple_5 t j
  · exact triple_6 t j
  · exact triple_7 t j

#print axioms eval_orbit
#print axioms triple_one
#print axioms triple_two
end Vacuum166
