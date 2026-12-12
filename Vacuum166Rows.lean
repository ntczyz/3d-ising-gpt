import Vacuum166Rep
import Mathlib.Tactic.FinCases
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Vacuum166

def ok (x : State Port) (d : Port) :=
  chi x all=1 ∧ chi x fx=spin (fx d) ∧ chi x fy=spin (fy d) ∧ chi x fz=spin (fz d)
def wt (d : Port) := (fx d).toNat + (fy d).toNat + (fz d).toNat

def G (t : ℝ) (s : Bool) (i j : Port) :=
  if s then (1+t)^3*(1-t) else if j=0 ∨ j=i then (1+t)^4 else (1+t)^2*(1-t)^2

theorem at_key (a b : Port) (t : ℝ) (y : State Port) :
    key a b t y = if y a=y b then 1+t else 1-t := by
  rw [key,rel_eq,rel]
  split <;> ring

set_option maxHeartbeats 500000 in
theorem rowX (s : Bool) (j : Port) (t : ℝ) :
    gx t (rep s j) = G t s 1 j := by
  fin_cases j <;> cases s
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^4
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^4
    ring
  · change (1+t*(1*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring

set_option maxHeartbeats 500000 in
theorem rowY (s : Bool) (j : Port) (t : ℝ) :
    gy t (rep s j) = G t s 3 j := by
  fin_cases j <;> cases s
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^4
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^4
    ring
  · change (1+t*(1*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring

set_option maxHeartbeats 500000 in
theorem rowZ (s : Bool) (j : Port) (t : ℝ) :
    gz t (rep s j) = G t s 7 j := by
  fin_cases j <;> cases s
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^4
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*((-1)*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^2*(1-t)^2
    ring
  · change (1+t*(1*1)) * (1+t*(1*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring
  · change (1+t*((-1)*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^4
    ring
  · change (1+t*(1*(-1))) * (1+t*(1*1)) * (1+t*(1*1)) * (1+t*(1*1)) = (1+t)^3*(1-t)
    ring

#print axioms rowX
#print axioms rowY
#print axioms rowZ
end Vacuum166
