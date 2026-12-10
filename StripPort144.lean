import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace StripPort144
noncomputable section

/-- First entry is the numerator of the right-boundary sine transform;
the second is the shared denominator of both ports. -/
def advance (t p b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (t^2*(p^2+b^2)*x.1+b*x.2, t^2*b*x.1+x.2)

def state (t p b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (b,1)
  | n+1 => advance t p b (state t p b n)

theorem port_ratio (t p b g : ℝ) (x : ℝ × ℝ) (d : x.2≠0)
    (q : (advance t p b x).2 ≠ 0) :
    (advance t p b x).1/(advance t p b x).2 =
      b+t^2*p^2*(x.1/x.2)/(1+t^2*b*(x.1/x.2)) ∧
    (t*p*g)/(advance t p b x).2 =
      t*p*(g/x.2)/(1+t^2*b*(x.1/x.2)) := by
  have rel : 1+t^2*b*(x.1/x.2)=(advance t p b x).2/x.2 := by
    dsimp [advance]
    field_simp
    ring
  rw [rel]
  dsimp [advance] at *
  constructor
  · field_simp
    ring
  · field_simp

theorem denominator_recurrence (t p b : ℝ) (n : ℕ) :
    (state t p b (n+2)).2 =
      (1+t^2*(p^2+b^2))*(state t p b (n+1)).2-(t*p)^2*(state t p b n).2 := by
  simp only [state,advance]
  ring

theorem positive (t p b : ℝ) (hb : 0≤b) (n : ℕ) :
    0≤(state t p b n).1 ∧ 0<(state t p b n).2 := by
  induction n with
  | zero => exact ⟨hb,zero_lt_one⟩
  | succ n ih =>
    obtain ⟨h,g⟩ := ih
    simp only [state,advance]
    constructor <;> positivity

theorem zero_angle (t p : ℝ) (n : ℕ) : state t p 0 n=(0,1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [state,advance,ih]

/-- Two-column factorization; combines with λ(1+ab)=1+v², λ(a+b)=2v,
λ(a-b)=2vt to recover the two-column transfer spectrum exactly. -/
theorem width_two (a b X : ℝ) :
    ((1+a*b)-(a+b)*X)^2+(a-b)^2*(1-X^2)=
      (1+a^2-2*a*X)*(1+b^2-2*b*X) ∧
    (1+a*b)^2-(a+b)^2=(1-a^2)*(1-b^2) := by constructor <;> ring

/-- Interface resummation for a noncommuting finite-height response:
g = c + (pq)g is precisely the left Schur equation. -/
theorem seam_schur {R : Type*} [Ring R] (p q c g : R) (h : g=c+p*q*g) :
    (1-p*q)*g=c := by
  rw [sub_mul,one_mul,sub_eq_iff_eq_add]
  exact h

theorem width_three_value :
    let t : ℚ := 9/16
    let P : ℚ := 15/13
    let b : ℚ := 16/13
    P*(t*P)^2/((1+t^2*(P^2+b^2))*(1+t^2*b^2)-(t*P)^2)=10935/53773 := by
  norm_num

#print axioms port_ratio
#print axioms denominator_recurrence
#print axioms positive
#print axioms width_two
#print axioms width_three_value
end
end StripPort144
