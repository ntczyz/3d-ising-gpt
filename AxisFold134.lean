import Mathlib.Algebra.BigOperators.Group.Finset

/-! The simultaneous specialization of three squared activities is by total
degree. Rotating the three directional exponents preserves each coefficient.
The diagonal orbit has size one; every other cyclic orbit has size three. -/
namespace AxisFold134
open scoped BigOperators
variable {A : Type*} [AddCommMonoid A]

def cubeSum (n : ℕ) (f : ℕ → ℕ → ℕ → A) : A :=
  ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1), f a b c

def grade (n : ℕ) (f : ℕ → ℕ → ℕ → A) (a b c : ℕ) : A :=
  if a+b+c=n then f a b c else 0

def diagonal (f : ℕ → ℕ → ℕ → A) (a b c : ℕ) : A :=
  if a=b ∧ b=c then f a b c else 0

def representative (f : ℕ → ℕ → ℕ → A) (a b c : ℕ) : A :=
  if b≤a ∧ c<a then f a b c else 0

theorem rep_bounds {n a b c : ℕ} (hn : a+b+c=n) (hb : b≤a) (hc : c≤a) :
    (n+2)/3 ≤ a ∧ b+c ≤ 2*n/3 := by omega

private theorem cube_rotate (n : ℕ) (f : ℕ → ℕ → ℕ → A) :
    cubeSum n (fun a b c => f b c a) = cubeSum n f := by
  unfold cubeSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem cube_add (n : ℕ) (f g : ℕ → ℕ → ℕ → A) :
    cubeSum n (fun a b c => f a b c + g a b c) = cubeSum n f + cubeSum n g := by
  simp [cubeSum, Finset.sum_add_distrib]

private theorem point_partition (f : ℕ → ℕ → ℕ → A)
    (h : ∀ a b c, f a b c = f b c a) (a b c : ℕ) :
    f a b c = diagonal f a b c + representative f a b c +
      representative f b c a + representative f c a b := by
  have hp := h a b c
  have hq := hp.trans (h b c a)
  simp only [diagonal, representative]
  split_ifs <;> first | omega | simp only [add_zero, zero_add] <;> assumption

def foldedShell (n : ℕ) (f : ℕ → ℕ → ℕ → A) (a b c : ℕ) : A :=
  if b+c ≤ 2*n/3 ∧ a+b+c=n then f a b c else 0

/-- The physical coefficient [t^n] F(t,t,t) only reads transverse grades
at most floor(2*n/3), even if the stored data have arbitrary values elsewhere. -/
theorem recover (n : ℕ) (f : ℕ → ℕ → ℕ → A)
    (h : ∀ a b c, f a b c = f b c a) :
    cubeSum n (grade n f) =
      cubeSum n (diagonal (foldedShell n f)) +
        3 • cubeSum n (representative (foldedShell n f)) := by
  let g := grade n f
  have hg : ∀ a b c, g a b c = g b c a := by
    intro a b c
    dsimp only [g, grade]
    rw [show b+c+a = a+b+c by omega, h a b c]
  have hd : diagonal g = diagonal (foldedShell n f) := by
    funext a b c
    dsimp only [diagonal, g, grade, foldedShell]
    split_ifs <;> first | rfl | exfalso; omega
  have hr : representative g = representative (foldedShell n f) := by
    funext a b c
    dsimp only [representative, g, grade, foldedShell]
    split_ifs <;> first | rfl | exfalso; omega
  let r := representative g
  calc
    _ = cubeSum n (fun a b c => diagonal g a b c + r a b c + r b c a + r c a b) := by
      apply congrArg (cubeSum n)
      funext a b c
      exact point_partition g hg a b c
    _ = cubeSum n (diagonal g) + cubeSum n r + cubeSum n r + cubeSum n r := by
      rw [cube_add, cube_add, cube_add, cube_rotate n r,
        cube_rotate n (fun a b c => r b c a), cube_rotate n r]
    _ = _ := by simp [r, hd, hr, succ_nsmul, zero_nsmul, add_assoc]

#print axioms rep_bounds
#print axioms recover

/-- The three-axis cutoff is sharp for arbitrary symmetric coefficient data.
Even with a largest exponent used longitudinally, a balanced shell can attain
the bound exactly. -/
theorem sharp_shell (n : ℕ) :
    ∃ a b c : ℕ, a+b+c=n ∧ b≤a ∧ c≤a ∧ b+c=2*n/3 ∧
      ((a=b ∧ b=c) ∨ (b≤a ∧ c<a)) := by
  refine ⟨(n+2)/3, (n+1)/3, n/3, ?_⟩
  have hmod : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hmod with hm | hm | hm <;> omega

def squareSum (n : ℕ) (f : ℕ → ℕ → A) : A :=
  ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1), f a b

/-- With only two axes a reflection pairs unequal exponents; the smaller one
never exceeds floor(n/2). -/
theorem recover_two (n : ℕ) (f : ℕ → ℕ → A) (h : ∀ a b, f a b = f b a) :
    squareSum n (fun a b => if a+b=n then f a b else 0) =
      squareSum n (fun a b => if a+b=n ∧ a=b ∧ b≤n/2 then f a b else 0) +
      2 • squareSum n (fun a b => if a+b=n ∧ b<a ∧ b≤n/2 then f a b else 0) := by
  let diag := fun a b => if a+b=n ∧ a=b ∧ b≤n/2 then f a b else 0
  let rep := fun a b => if a+b=n ∧ b<a ∧ b≤n/2 then f a b else 0
  have hsum : squareSum n (fun a b => rep b a) = squareSum n rep := Finset.sum_comm
  have hadd (g k : ℕ → ℕ → A) : squareSum n (fun a b => g a b + k a b) =
      squareSum n g + squareSum n k := by simp [squareSum, Finset.sum_add_distrib]
  calc
    _ = squareSum n (fun a b => diag a b + rep a b + rep b a) := by
      apply congrArg (squareSum n)
      funext a b
      dsimp only [diag, rep]
      split_ifs <;> first | omega | simp only [zero_add, add_zero] <;> exact h _ _
    _ = _ := by rw [hadd, hadd, hsum]; simp [diag, rep, two_nsmul, add_assoc]

#print axioms sharp_shell
#print axioms recover_two
end AxisFold134
