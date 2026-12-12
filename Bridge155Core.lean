import Bridge155Glow
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
abbrev Halo (X Y : Type*) (r : ℕ) := Y → Y → Line X r → ℝ
variable {X Y : Type*} [Fintype X] [DecidableEq X] {r n : ℕ}

def shell (D : X → ℝ) (V : X → X → ℝ) (h : Halo X Y (r+2)) : Halo X (X×Y) r :=
  fun p q => glow D V p.1 q.1 (h p.2 q.2)

def beam (V : X → X → ℝ) (x y : Line X n) := ∏ i, V (x i) (y i)

def tri (D : X → ℝ) (V : X → X → ℝ) (s : X) :
    (n : ℕ) → Line X n → Line X n → (Line X (n+1) → ℝ) → ℝ
  | 0, _, _, h => h (fun _ => s)
  | n+1, a, d, h =>
    let b := a (Fin.last n)
    let e := d (Fin.last n)
    ∑ w : Line X n, strip D V b e w * h (corn b w e) *
      tri D V s n (Fin.init a) (Fin.init d) (fun v => beam V (Fin.tail v) w)

def Full {Z : Type*} [Fintype Z] (A : Sq Z) :=
  ∀ c : Z → ℝ, (∀ i, ∑ j, A i j * c j = 0) → ∀ j,c j=0

def lower (D : X → ℝ) (V : X → X → ℝ) (s : X) (h : Halo X Y (n+1)) :
    Sq (Line X n × Y) :=
  fun p q => tri D V s n p.1 q.1 (h p.2 q.2)

def Strong [Fintype Y] (D : X → ℝ) (V : X → X → ℝ) (h : Halo X Y (n+1)) :=
  ∀ s, Full (lower D V s h)

theorem strip_empty (D : X → ℝ) (V : X → X → ℝ) (b e : X) (x : Line X 0) :
    strip D V b e x=V b e := by simp [strip,lastOf_zero]

theorem tri_one (D : X → ℝ) (V : X → X → ℝ) (s : X) (a d : Line X 1) (h : Line X 2 → ℝ) :
    tri D V s 1 a d h = V (a 0) (d 0) * h (corn (a 0) (fun i : Fin 0 => i.elim0) (d 0)) := by
  simp [tri,strip_empty,beam]
  rfl

#print axioms tri_one
end Bridge155
