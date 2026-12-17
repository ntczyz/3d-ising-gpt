import Mob222
set_option autoImplicit false
namespace Rays222
open Real
def digit (v w : ℝ) := w=v^4 ∨ w=v^2 ∨ w=1 ∨ w=(v^2)⁻¹ ∨ w=(v^4)⁻¹
noncomputable def chain (v : ℝ) : List ℝ → ℝ → ℝ
  | [] => id
  | a::z => fun x=>step v (a*chain v z x)

def law (v : ℝ) (n : ℕ) (x : ℝ) :=
  ∃ z : List ℝ, z.length=n ∧ (∀ w ∈ z, digit v w) ∧ x = chain v z (step v v)

variable {f : ℝ→ℝ} {v x y w r : ℝ}
theorem digit.pos (k : 0<v) (a : digit v w) : 0<w := by
  rcases a with rfl|rfl|rfl|rfl|rfl <;> positivity

theorem stepGood (a : 0<v) (b : v<1) (h : good f) : good (fun x=> f (step v x)) := by
  simpa only [one_mul] using attach h (show (0:ℝ)<1 by norm_num) a b

theorem ordered (u : good f) (p : 0<x) (q : x<y) : f x < f y := by
  by_contra! e
  exact (not_le.mpr (strictLog u p q)) (log_le_log (u.pos (p.trans q)) e)

theorem flipEdge (a : 0<v) (b : 0<x) : step v x⁻¹=(step v x)⁻¹ := by
  unfold step
  rw [inv_div,div_eq_div_iff (by positivity) (by positivity)]
  field_simp

theorem band (p : 0<v) (q : v<r) (h : r<1) (s : step v (v^4*r)=r) :
    r<step v v ∧ step v v<r⁻¹ := by
  have g := p.trans q
  have a := q.trans h
  have e : v^4*r<v := by
    have t : v^3<1 := pow_lt_one p.le a (by decide)
    have z := mul_lt_mul_of_pos_right t p
    have u := mul_lt_mul_of_pos_left h (pow_pos p 4)
    linarith
  have l : step v (v^4*r)<step v v := ordered (stepGood p a star) (by positivity) e
  rw [s] at l
  refine ⟨l,lt_trans (b:=1) ?_ ?_⟩
  · show step v v<1
    unfold step
    rw [div_lt_one (by positivity)]
    linarith only [mul_pos (sub_pos.mpr a) (sub_pos.mpr a)]
  · rw [←one_div,lt_div_iff g];linarith

#print axioms digit.pos
#print axioms stepGood
#print axioms ordered
#print axioms flipEdge
#print axioms band
end Rays222
