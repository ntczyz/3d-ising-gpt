import Gate165Network
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Vacuum166

def P (t : ℝ) := 1 + 6*t^2 + t^4
def M (t : ℝ) := 4*t*(1+t^2)
def B (t : ℝ) := 1-t^2
def V (t : ℝ) := 1-t^4
def W (t : ℝ) := 2*t*B t
def mix (p m : ℝ) (k : ℕ) := p^(3-k) * m^k
def neighbor (i : Port) := i=1 ∨ i=3 ∨ i=7

def coeff (k : ℕ) (d : Port) (t : ℝ) (i : Port) :=
  if k=0 then
    if i=0 then (0:ℝ) else if neighbor i then P t*B t^4 else B t^6
  else if k=1 ∧ i=d then M t*B t^4 else 0

def formula (k : ℕ) (d : Port) (t : ℝ) (x : State Port) :=
  mix (P t) (M t) k + mix (V t) (W t) k * (∑ i, spin (x i)) +
    ∑ i, coeff k d t i * (spin (x 0) * spin (x i))

theorem positive (t : ℝ) (a : 0≤t) (b : t≤1) :
    0≤P t ∧ 0≤M t ∧ 0≤B t ∧ 0≤V t ∧ 0≤W t := by
  have l : 0≤B t := by unfold B; nlinarith
  have v : V t = B t * (1+t^2) := by unfold V B; ring
  refine ⟨by unfold P; positivity,by unfold M; positivity,l,?_,?_⟩
  · rw [v]; positivity
  · unfold W; positivity

theorem coeff_nn (k : ℕ) (d : Port) {t : ℝ} (a : 0≤t) (b : t≤1) :
    0≤mix (P t) (M t) k ∧ 0≤mix (V t) (W t) k ∧ ∀ i, 0≤coeff k d t i := by
  obtain ⟨p,m,_,v,w⟩ := positive t a b
  refine ⟨by unfold mix; positivity, by unfold mix; positivity,?_⟩
  intro i
  unfold coeff
  split_ifs <;> positivity

theorem nonempty {k : ℕ} (g : k≠0) (d : Port) (t : ℝ) (x : State Port) :
    formula k d t x = mix (P t) (M t) k + mix (V t) (W t) k * (∑ i,spin (x i)) +
      if k=1 then M t * B t^4 * (spin (x 0) * spin (x d)) else 0 := by
  by_cases h : k=1
  · simp [formula,coeff,g,h,ite_mul]
  · simp [formula,coeff,g,h]

#print axioms coeff_nn
#print axioms nonempty
end Vacuum166

