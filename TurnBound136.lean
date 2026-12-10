import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TurnBound136

def quarter (v : ℤ × ℤ) : ℤ × ℤ := (-v.2,v.1)

/-- The four consecutive steps of three identical quarter turns revisit their start. -/
theorem square_return (v : ℤ × ℤ) :
    v + quarter v + quarter (quarter v) + quarter (quarter (quarter v)) = 0 := by
  ext <;> simp [quarter]

noncomputable section
def den (t : ℝ) := 1-2*t-2*t^2-t^3
def bound (t : ℝ) : ℝ × ℝ × ℝ := ((1+t+t^2)/den t,(1+t)/den t,1/den t)

/-- The three continuation states have a final equal-turn run of length 0, 1 or 2. -/
def extend (t : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1+t*(x.1+2*x.2.1), 1+t*(x.1+x.2.1+x.2.2), 1+t*(x.1+x.2.1))

theorem fixed (t : ℝ) (h : den t ≠ 0) : extend t (bound t)=bound t := by
  apply Prod.ext
  · dsimp [extend,bound]; field_simp [h]; unfold den; ring
  · apply Prod.ext <;> dsimp [extend,bound] <;> field_simp [h] <;> unfold den <;> ring

theorem monotone_extend (t : ℝ) (ht : 0 ≤ t) : Monotone (extend t) := by
  intro a b hab
  rcases hab with ⟨h₀,h₁,h₂⟩
  exact ⟨add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) ht) 1,
         add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) ht) 1,
         add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) ht) 1⟩

def truncated (t : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0,0,0)
  | n+1 => extend t (truncated t n)

theorem all_lengths (t : ℝ) (ht : 0 ≤ t) (hd : 0 < den t) (n : ℕ) :
    truncated t n ≤ bound t := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩ <;> dsimp [truncated,bound] <;> positivity
  | succ n ih => exact (monotone_extend t ht ih).trans_eq (fixed t hd.ne')

def susceptibility (t : ℝ) := 1+4*t*(bound t).1

theorem rate_condition (t : ℝ) (hd : 0 < den t) :
    t * susceptibility t < 1 ↔ 0 < 1-3*t-4*t^2-3*t^3-3*t^4 := by
  have hh : (1-t*susceptibility t)*den t = 1-3*t-4*t^2-3*t^3-3*t^4 := by
    dsimp [susceptibility,bound]
    field_simp [hd.ne']
    unfold den
    ring
  rw [← hh, mul_pos_iff_of_pos_right hd]
  constructor <;> intro h <;> linarith

theorem numerical : (109/500:ℝ)^2*(susceptibility (109/500))^2 < 552/1000 := by
  norm_num [susceptibility,bound,den]

theorem tail_step (r : ℝ) (n : ℕ) :
    r^n*((n+1:ℕ)-(n:ℝ)*r) -
    r^(n+1)*((n+2:ℕ)-((n+1:ℕ):ℝ)*r) =
    ((n+1:ℕ):ℝ)*r^n*(1-r)^2 := by
  simp only [pow_succ,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

#print axioms square_return
#print axioms fixed
#print axioms all_lengths
#print axioms rate_condition
#print axioms numerical
#print axioms tail_step
end
end TurnBound136
