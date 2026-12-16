import Transfer188

/-! A certified finite-data test for polynomial distance tails.
The sign convention is dif f 1 n = f n - f (n+1). The stored Newton
coordinates use conventional forward differences, i.e. the opposite sign. -/
namespace Rows188
open Transfer188

def hd : List ℤ → ℤ
  | [] => 0
  | a::_ => a

def step : List ℤ → List ℤ
  | [] => []
  | a::w => (a+hd w)::step w

def state (w : List ℤ) : ℕ → List ℤ
  | 0 => w
  | n+1 => step (state w n)

def gen (w : List ℤ) (n : ℕ) : ℤ := hd (state w n)

theorem tail_state (w : List ℤ) (n : ℕ) :
    (state w n).tail = state (w.tail) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,state,← ih]
    cases state w n <;> rfl

theorem gen_succ (w : List ℤ) (n : ℕ) :
    gen w (n+1) = gen w n + gen w.tail n := by
  unfold gen
  rw [state,← tail_state]
  cases state w n <;> simp [step,hd]

theorem next_diff (w : List ℤ) (k n : ℕ) :
    dif (gen w) (k+1) n = - dif (gen w.tail) k n := by
  induction k generalizing n with
  | zero => simp [dif, gen_succ]
  | succ k ih =>
    rw [dif, ih, ih, dif, neg_sub_neg, neg_sub]

theorem gen_degree (w : List ℤ) (k n : ℕ) (len : w.length ≤ k) :
    dif (gen w) k n = 0 := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil =>
      have e : state [] n = [] := by induction n <;> simp_all [state,step]
      simp [dif,gen,e,hd]
    | cons a w => simp at len
  | succ k ih =>
    rw [next_diff, ih w.tail (by simp only [List.length_tail]; omega),neg_zero]

theorem window (f g : ℕ → ℤ) (k n : ℕ)
    (h : ∀ j, n ≤ j → j ≤ n+k → f j = g j) : dif f k n = dif g k n := by
  induction k generalizing n with
  | zero => exact h n (by omega) (by omega)
  | succ k ih =>
    rw [dif,dif,ih n (by intros; apply h <;> omega),
        ih (n+1) (by intros; apply h <;> omega)]

/-- A k-th difference recurrence from m onwards needs only
values at 0,...,m+k-1, no tests at infinitely many distances. -/
theorem unique (f g : ℕ → ℤ) (k m : ℕ)
    (early : ∀ j, j < m+k → f j = g j)
    (late : ∀ j, dif f k (m+j) = dif g k (m+j)) :
    ∀ j, f j = g j := by
  induction k with
  | zero =>
    intro j
    by_cases b : j<m
    · exact early j (by omega)
    · specialize late (j-m)
      rw [show m+(j-m)=j by omega] at late
      exact late
  | succ k ih =>
    apply ih (fun j hj => early j (by omega))
    intro j
    induction j with
    | zero => exact window f g k m (by intros; apply early; omega)
    | succ j hj =>
      have e := late j
      rw [dif,dif,hj] at e
      exact sub_right_inj.mp e

def model (w : List ℤ) (c d : ℤ) (n : ℕ) :=
  gen w n + if n=0 then c else if n=1 then d else 0

theorem stable (w : List ℤ) (c d : ℤ) (k n : ℕ)
    (hl : w.length ≤ k) (hn : 2 ≤ n) :
    dif (model w c d) k n = 0 := by
  rw [window (model w c d) (gen w) k n, gen_degree w k n hl]
  intro j h _
  simp [model,show j≠0 by omega, show j≠1 by omega]

/-- At relative order 2r, r≥1, check just the first 3r+2 values.
No identification of a spectral band is necessary for this implication. -/
theorem certify (f : ℕ → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (w : List ℤ) (c d : ℤ) (hl : w.length ≤ 2*r+1)
    (early : ∀ n, n < 3*r+2 → f n = model w c d n)
    (far : ∀ n, dif f (2*r+1) (n+r+1) = 0) :
    ∀ n, f n = model w c d n := by
  apply unique f (model w c d) (2*r+1) (r+1) (fun j hj => early j (by omega))
  intro j
  rw [stable w c d _ _ hl (by omega), show r+1+j = j+r+1 by omega, far]

/-- Extend the zero-difference conclusion over a finite signed sum of sections. -/
theorem combine (f g : ℕ → ℤ) (c : ℤ) (k n : ℕ) :
    dif (fun j => f j + c * g j) k n = dif f k n + c * dif g k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [dif, ih, ih, dif, dif]
    ring

#print axioms gen_succ
#print axioms gen_degree
#print axioms unique
#print axioms certify
#print axioms combine
end Rows188
