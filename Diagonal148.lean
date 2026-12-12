import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Diagonal148
open scoped BigOperators

-- On a Walsh input, a,b,c denote sizes of S\\U, S∩U and U\\S.
theorem vertical_power (v : ℝ) (a b c : ℕ) :
    v^(a+b)*v^(b+c) = v^(a+c)*(v^2)^b := by
  rw [← pow_add, ← pow_mul, ← pow_add, show a+b+(b+c)=a+c+2*b by omega]

theorem vertical_flips (v : ℝ) (b : ℕ) :
    ((1+v^2)/2 + (1-v^2)/2)^b=1 ∧
    ((1+v^2)/2 - (1-v^2)/2)^b=(v^2)^b := by
  rw [show (1+v^2)/2 + (1-v^2)/2 = 1 by ring,
      show (1+v^2)/2 - (1-v^2)/2 = v^2 by ring, one_pow]
  exact ⟨rfl,rfl⟩

theorem horizontal_flip (w x : ℝ) (h : x^2=1) :
    (1+w*x)*(1+w^2-2*w*x)=(1-w*x)*(1-w^2) := by
  linear_combination (-2*w^2)*h

theorem persistent (t : ℝ) (ht : 0 < t) (lt : t < 1) :
    1 < (1+t^2)/(2*t) := by
  rw [lt_div_iff (by positivity : 0 < 2*t)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr lt)]

section Signs
variable {ι : Type*} [DecidableEq ι]
def toggle (S : Finset ι) (x : ι) :=
  if x ∈ S then S.erase x else insert x S

noncomputable def color (z : ι → ℝ) (S : Finset ι) := ∏ x ∈ S, z x

theorem toggle_color (z : ι → ℝ) (hz : ∀ x, z x ^ 2 = 1) (S : Finset ι) (x : ι) :
    color z (toggle S x) = z x * color z S := by
  unfold color toggle
  by_cases hx : x ∈ S
  · rw [if_pos hx, ←Finset.mul_prod_erase S z hx, ←mul_assoc, ←sq, hz, one_mul]
  · rw [if_neg hx, Finset.prod_insert hx]

-- Edge occurrences can be repeated across distinct steps of a path.
def fire (S : Finset ι) : List (ι × ι) → Finset ι
  | [] => S
  | (x,y)::es => fire (toggle (toggle S x) y) es

theorem checker_sign (z : ι → ℝ) (hz : ∀ x, z x ^ 2 = 1)
    (S : Finset ι) (E : List (ι × ι))
    (adj : ∀ e ∈ E, z e.1 * z e.2 = -1) :
    color z (fire S E) = (-1:ℝ)^E.length * color z S := by
  induction E generalizing S with
  | nil => simp [fire]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    have h : z x * z y = -1 := adj (x,y) (by simp)
    rw [fire, ih _ (fun e he => adj e (by simp [he])),
      toggle_color z hz, toggle_color z hz, List.length_cons, pow_succ]
    linear_combination ((-1:ℝ)^es.length * color z S) * h

theorem crossing_sign (z : ι → ℝ) (hz : ∀ x, z x ^ 2 = 1)
    (S : Finset ι) (E : List (ι × ι))
    (adj : ∀ e ∈ E, z e.1 * z e.2 = -1) (w : ℝ) :
    (-2*w)^E.length * color z (fire S E) = (2*w)^E.length * color z S := by
  rw [checker_sign z hz S E adj, ←mul_assoc, ←mul_pow]
  ring_nf

end Signs

theorem degree_three (s₁ s₂ a₁ a₂ a₃ : ℕ) (first : s₁ ≤ 6)
    (visited : s₂ ≤ 2+a₁+a₂) :
    2+s₁+s₂ ≤ 10+a₁+a₂+a₃ := by omega

def first : List (ℤ × ℤ) := [(-1,0),(0,1),(2,0),(1,-1)]
def second : List (ℤ × ℤ) :=
  [(-2,0),(-1,-1), (0,2),(-1,1), (3,0),(2,1), (1,-2),(2,-1)]

def adjacent (p q : ℤ × ℤ) :=
  (p.1-q.1).natAbs + (p.2-q.2).natAbs == 1

theorem two_round_witness :
    (([(0,0),(1,0)] ++ first ++ second).eraseDups).length=14 ∧
    ((List.range 4).all fun i =>
      adjacent first[i]! (if i<2 then (0,0) else (1,0)) &&
      adjacent first[i]! second[2*i]! && adjacent first[i]! second[2*i+1]!)=true := by
  decide

-- The growing half-plane uses rows indexed by i≥0 with alternating signs.
-- Ribs never meet because each horizontal cross-section is a domino.
def rib (i h e : ℕ) : ℕ × ℤ :=
  (i+e, if i%2=0 then (h:ℤ)+1 else -((h:ℤ)+1))

theorem rib_injective (i j h k e f : ℕ) (he : e ≤ 1) (hf : f ≤ 1)
    (same : rib i h e = rib j k f) : i=j ∧ h=k ∧ e=f := by
  simp only [rib, Prod.mk.injEq] at same
  split_ifs at same <;> omega

theorem rib_outside (i h e : ℕ) : (rib i h e).2 ≠ 0 := by
  simp only [rib]
  split <;> norm_num <;> omega

theorem rib_steps (i h : ℕ) :
    (rib i (h+1) 0).1 = (rib i h 0).1 ∧
    ((rib i (h+1) 0).2 - (rib i h 0).2 = 1 ∨
     (rib i (h+1) 0).2 - (rib i h 0).2 = -1) ∧
    (rib i h 1).1 = (rib i h 0).1 + 1 ∧ (rib i h 1).2 = (rib i h 0).2 := by
  simp only [rib]
  split <;> norm_num

def sites (r : ℕ) := 2+2*r*(r+1)
theorem site_step (r : ℕ) : sites (r+1) = sites r + 4*(r+1) := by
  unfold sites
  ring

-- Grow for n steps, then hold for two. An edge added at r earns n+1-r.
def gain : ℕ → ℕ
  | 0 => 0
  | n+1 => gain n + 2*(n+1)*(n+2)

theorem gain_cubic (n : ℕ) : 3*gain n=2*n*(n+1)*(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gain, mul_add, ih]
    ring

#print axioms vertical_power
#print axioms vertical_flips
#print axioms horizontal_flip
#print axioms persistent
#print axioms checker_sign
#print axioms crossing_sign
#print axioms degree_three
#print axioms two_round_witness
#print axioms rib_injective
#print axioms rib_outside
#print axioms rib_steps
#print axioms site_step
#print axioms gain_cubic
end Diagonal148
