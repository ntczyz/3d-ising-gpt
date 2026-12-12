import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Momentum148Loops

abbrev V := ℤ × ℤ × ℤ
abbrev E := V × V

def dirs : List V :=
  [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]

def A : V := (0,0,0)
def B : V := (0,1,0)
def len (p : V) : ℕ := p.1.natAbs+p.2.1.natAbs+p.2.2.natAbs

-- Twice the real Fourier weight on a y-directed bond in the plane z=1.
def phase (x y : V) : ℤ :=
  if x.2.2=1 ∧ y.2.2=1 ∧ x.1=y.1 ∧ x.2.1≠y.2.1 then
    (if x.1%2=0 then 1 else -1) * (if min x.2.1 y.2.1 % 3=0 then 2 else -1)
  else 0

def walk : ℕ → V → List V → ℤ → ℕ × ℤ
  | 0,x,_,w => if len x=1 then (1,w) else (0,0)
  | m+1,x,seen,w =>
    dirs.foldl (fun z d =>
      let y := x+d
      if len y>m+1 ∨ y ∈ seen then z else
        let h := walk m y (y::seen) (w+phase x y)
        (z.1+h.1,z.2+h.2)) (0,0)

def loops (n : ℕ) := walk (n-2) B [B,A] 0

def square (x y d : V) : List E := [(x,y),(y,y+d),(y+d,x+d),(x+d,x)]
def weight (p : List E) : ℤ := (p.map (fun e => phase e.1 e.2)).foldl (· + ·) 0

def across (p : List E) (x y : V) : ℤ :=
  (dirs.map (fun d =>
    if x+d=y ∨ y+d=x ∨ x+d ∈ p.map Prod.fst then (0:ℤ)
    else weight p + weight (square x y d))).foldl (· + ·) 0

-- If both plaquettes contain the base edge they occur twice, as required
-- by its derivative multiplicity. Otherwise the first one is unique.
def overlap : ℤ :=
  (dirs.map (fun d =>
    if A+d=B ∨ B+d=A then (0:ℤ) else
      let p := square A B d
      (p.map (fun e => across p e.1 e.2)).foldl (· + ·) 0)).foldl (· + ·) 0

theorem loop_table : loops 4 = (4,2) ∧ loops 6 = (44,-6) ∧ loops 8 = (552,-8) := by
  native_decide

theorem overlap_table : overlap = 26 := by
  native_decide

def z8 := (loops 8).2 - overlap - 2*(loops 4).2

theorem actual_scalar :
    (loops 4).2 = 2 ∧ (loops 6).2 - 2*(loops 4).2 = -10 ∧
    z8 - 2*(loops 6).2 + (loops 4).2 = -24 := by
  unfold z8
  rw [loop_table.1,loop_table.2.1,loop_table.2.2,overlap_table]
  decide

-- At P=(pi,2*pi/3), C = -5+4 sin^2 x + 4 sqrt(3) sin x sin y.
-- Integrate 4 cos^2 y C^2, using averages 1/2,3/8,1/8.
theorem effective_scalar :
    (4:ℚ)*(1/2*(25-40*(1/2)+16*(3/8))+48*(1/2)*(1/8))=34 := by
  ring

-- At t=0 the normalized transfer is a projection. In the truncated
-- matrix ring modulo t^5 its defect lies in the fifth-nilpotent ideal.
def jump (f : ℕ → ℤ) (i : ℕ) : ℤ := f (i+2) - f (i+1)

theorem transfer_recurrence {R : Type*} [Ring R] (P : R) (l : R →+ ℤ)
    (h : (P^2-P)^5=0) :
    jump (jump (jump (jump (jump (fun i : ℕ => l (P^i)))))) = (fun _ => 0) := by
  let g := fun (j i : ℕ) => l (P^i * (P^2-P)^j)
  have step : ∀ j, jump (g j) = g (j+1) := by
    intro j
    funext i
    simp only [jump, g]
    rw [pow_add, pow_add P i 1, pow_one, pow_succ' (P^2-P) j]
    rw [← mul_assoc (P^i) (P^2-P), mul_sub, sub_mul, map_sub]
  have base : (fun i : ℕ => l (P^i)) = g 0 := by
    funext i
    simp [g]
  rw [base, step, step, step, step, step]
  change g 5 = _
  funext i
  simp [g,h]

-- Six times the actual fourth coefficient for n=i+1.
def candidate (i : ℕ) : ℤ :=
  let x : ℤ := (i:ℤ)+1
  x^4-20*x^3+65*x^2+2*x-192

theorem candidate_recurrence (i : ℕ) :
    jump (jump (jump (jump (jump candidate)))) i=0 := by
  simp only [jump, candidate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem extend_table (f : ℕ → ℤ)
    (rec : ∀ i, jump (jump (jump (jump (jump f)))) i = 0)
    (tab : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9] =
           [-24,-12,-10,-28,-72,-144,-242,-360,-488,-612])
    (n : ℕ) : 6*f n = candidate n := by
  have base : ∀ i < 10, 6*f i = candidate i := by
    simp only [List.cons.injEq] at tab
    intro j hj
    have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
    rcases choices with h|h|h|h|h|h|h|h|h|h <;> subst j <;> norm_num [candidate] <;> omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 10
    · exact base n hn
    obtain ⟨i,he⟩ : ∃ i, n = i+10 := ⟨n-10, by omega⟩
    subst n
    have r := rec i
    have c := candidate_recurrence i
    norm_num [jump, Nat.add_assoc] at r c
    have h5 := ih (i+5) (by omega)
    have h6 := ih (i+6) (by omega)
    have h7 := ih (i+7) (by omega)
    have h8 := ih (i+8) (by omega)
    have h9 := ih (i+9) (by omega)
    omega

theorem missing_feedback (n : ℚ) :
    (n^4-20*n^3+65*n^2+2*n-192)/6 -
      (34*(n+1)*n/2 - 18*(n+1)*n*(n-1)/6 + 4*(n+1)*n*(n-1)*(n-2)/24)
    = -6*n^2-20*n-32 := by ring

#print axioms transfer_recurrence
#print axioms candidate_recurrence
#print axioms extend_table
#print axioms missing_feedback
#print axioms loop_table
#print axioms overlap_table
#print axioms actual_scalar
#print axioms effective_scalar
end Momentum148Loops


