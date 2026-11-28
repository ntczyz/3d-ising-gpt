import Wall62

namespace Renew63

-- Deleting one forbidden simultaneous state (rank-one projector e)
-- splits the subtracted product into left and right interval propagators.
theorem delete_one {R : Type*} [Ring R] (l e r : R) :
    l * (1-e) * r = l*r-l*e*r := by rw [mul_sub, mul_one, sub_mul]

-- First forbidden hit expansion, in ordered products with no commutation.
def unrestricted {R : Type*} [Ring R] : List (R × R) → R
  | [] => 1
  | (w, _) :: tail => w * unrestricted tail
def allowed {R : Type*} [Ring R] : List (R × R) → R
  | [] => 1
  | (w, e) :: tail => w * (1-e) * allowed tail
def firstHit {R : Type*} [Ring R] : List (R × R) → R
  | [] => 0
  | (w, e) :: tail => w*e*unrestricted tail + w*(1-e)*firstHit tail

theorem first_partition {R : Type*} [Ring R] (ws : List (R × R)) :
    unrestricted ws = allowed ws + firstHit ws := by
  induction ws with
  | nil => simp [unrestricted, allowed, firstHit]
  | cons p ws ih =>
    rcases p with ⟨w,e⟩
    simp only [unrestricted, allowed, firstHit]
    rw [ih, mul_add, mul_sub, mul_one]
    simp only [sub_mul, mul_add]
    abel

-- Unit-time unrestricted pinned return after adjoining an independent column.
theorem add_column (a b x y g : ℝ) (n : ℕ) :
    g * (a*x^n+b*y^n) = a*(x^n*g)+b*(y^n*g) := by ring

def step (q h : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1+q*v.2, h*(q*v.1+v.2))
theorem one_column_rec (q h : ℝ) (v : ℝ × ℝ) :
    (step q h (step q h v)).1 =
      (1+h)*(step q h v).1 - h*(1-q^2)*v.1 := by simp [step]; ring

def partialGen (c : ℕ → ℝ) (m : ℕ) (x : ℝ) :=
  (Finset.range m).sum (fun n => c n*x^n)
theorem two_dilations (a b u v x : ℝ) (c : ℕ → ℝ) (m : ℕ) :
    partialGen (fun n => c n*(a*u^n+b*v^n)) m x =
      a*partialGen c m (u*x) + b*partialGen c m (v*x) := by
  unfold partialGen
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_pow]
  ring

theorem overlap_gap (q : ℝ) :
    (1+q^6)*(q^2+q^4)-(q+q^5)^2 = q^4*(1-q^2)^2 := by ring
theorem overlap_strict (q : ℝ) (hp : 0 < q) (hq : q < 1) :
    (q+q^5)^2 < (1+q^6)*(q^2+q^4) := by
  have h : 0 < 1-q^2 := by nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1+q by linarith)]
  have pos := mul_pos (pow_pos hp 4) (pow_pos h 2)
  linarith [overlap_gap q]

end Renew63
