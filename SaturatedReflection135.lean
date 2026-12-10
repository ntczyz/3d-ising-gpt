import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.BigOperators.Ring

namespace SaturatedReflection135
open scoped BigOperators

/-- Each variable indexes a positive-direction bond by its lower endpoint. -/
@[ext] structure Grid where
  xBond : ℤ → ℤ → ℤ → Bool
  yBond : ℤ → ℤ → ℤ → Bool
  zBond : ℤ → ℤ → ℤ → Bool

@[ext] structure Plane where
  xBond : ℤ → ℤ → Bool
  yBond : ℤ → ℤ → Bool

/-- Horizontal entries n live at height n+1. Vertical entries n connect n,n+1. -/
@[ext] structure Upper where
  xBond : ℤ → ℤ → ℕ → Bool
  yBond : ℤ → ℤ → ℕ → Bool
  zBond : ℤ → ℤ → ℕ → Bool

def mirror (g : Grid) : Grid where
  xBond x y z := g.xBond x y (-z)
  yBond x y z := g.yBond x y (-z)
  zBond x y z := g.zBond x y (-z-1)

def planePart (g : Grid) : Plane where
  xBond x y := g.xBond x y 0
  yBond x y := g.yBond x y 0

def upperPart (g : Grid) : Upper where
  xBond x y n := g.xBond x y (.ofNat (n+1))
  yBond x y n := g.yBond x y (.ofNat (n+1))
  zBond x y n := g.zBond x y (.ofNat n)

def pairedHorizontal (p : Bool) (u : ℕ → Bool) : ℤ → Bool
  | .ofNat 0 => p
  | .ofNat (n+1) => u n
  | .negSucc n => u n

def pairedVertical (u : ℕ → Bool) : ℤ → Bool
  | .ofNat n => u n
  | .negSucc n => u n

def glue (p : Plane) (u : Upper) : Grid where
  xBond x y := pairedHorizontal (p.xBond x y) (u.xBond x y)
  yBond x y := pairedHorizontal (p.yBond x y) (u.yBond x y)
  zBond x y := pairedVertical (u.zBond x y)

@[simp] theorem split_glue_plane (p : Plane) (u : Upper) : planePart (glue p u) = p := rfl
@[simp] theorem split_glue_upper (p : Plane) (u : Upper) : upperPart (glue p u) = u := rfl

private theorem horizontal_fixed (p : Bool) (u : ℕ → Bool) (z : ℤ) :
    pairedHorizontal p u (-z) = pairedHorizontal p u z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private theorem down (n : ℕ) : Int.ofNat (n+1) - 1 = Int.ofNat n := by
  change (n : ℤ) + 1 - 1 = (n : ℤ)
  omega

private theorem vertical_fixed (u : ℕ → Bool) (z : ℤ) :
    pairedVertical u (-z-1) = pairedVertical u z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => rw [show -Int.negSucc n - 1 = Int.ofNat n from down n]; rfl

theorem glue_fixed (p : Plane) (u : Upper) : mirror (glue p u) = glue p u := by
  apply Grid.ext
  · funext x y z; exact horizontal_fixed _ _ _
  · funext x y z; exact horizontal_fixed _ _ _
  · funext x y z; exact vertical_fixed _ _

theorem glue_split (g : Grid) (h : mirror g = g) :
    glue (planePart g) (upperPart g) = g := by
  apply Grid.ext
  · funext x y z
    cases z with
    | ofNat n => cases n <;> rfl
    | negSucc n =>
      have eq := congrArg (fun d : Grid => d.xBond x y (.negSucc n)) h
      exact eq
  · funext x y z
    cases z with
    | ofNat n => cases n <;> rfl
    | negSucc n =>
      have eq := congrArg (fun d : Grid => d.yBond x y (.negSucc n)) h
      exact eq
  · funext x y z
    cases z with
    | ofNat n => rfl
    | negSucc n =>
      have eq := congrArg (fun d : Grid => d.zBond x y (.negSucc n)) h
      change g.zBond x y (-Int.negSucc n - 1) = _ at eq
      rw [show -Int.negSucc n - 1 = Int.ofNat n from down n] at eq
      exact eq

/-- Outgoing and incoming in-plane bonds use the same global x,y indexing. -/
def horizontalDegree (xb yb : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (xb x y).toNat + (xb (x-1) y).toNat + (yb x y).toNat + (yb x (y-1)).toNat

def degree (g : Grid) (x y z : ℤ) : ℕ :=
  horizontalDegree (fun i j => g.xBond i j z) (fun i j => g.yBond i j z) x y
    + (g.zBond x y z).toNat + (g.zBond x y (z-1)).toNat

def upperDegree (u : Upper) (x y : ℤ) (n : ℕ) : ℕ :=
  horizontalDegree (fun i j => u.xBond i j n) (fun i j => u.yBond i j n) x y
    + (u.zBond x y (n+1)).toNat + (u.zBond x y n).toNat

theorem degree_plane (p : Plane) (u : Upper) (x y : ℤ) :
    degree (glue p u) x y 0 =
      horizontalDegree p.xBond p.yBond x y + (u.zBond x y 0).toNat + (u.zBond x y 0).toNat := rfl

theorem degree_positive (p : Plane) (u : Upper) (x y : ℤ) (n : ℕ) :
    degree (glue p u) x y (.ofNat (n+1)) = upperDegree u x y n := by
  unfold degree
  rw [down]
  rfl

theorem degree_negative (p : Plane) (u : Upper) (x y : ℤ) (n : ℕ) :
    degree (glue p u) x y (.negSucc n) = upperDegree u x y n := by
  change _ + (u.zBond x y n).toNat + (u.zBond x y (n+1)).toNat =
    _ + (u.zBond x y (n+1)).toNat + (u.zBond x y n).toNat
  exact Nat.add_right_comm _ _ _

def EvenGrid (g : Grid) := ∀ x y z, degree g x y z % 2 = 0
def EvenPlane (p : Plane) := ∀ x y, horizontalDegree p.xBond p.yBond x y % 2 = 0
def EvenAbove (u : Upper) := ∀ x y n, upperDegree u x y n % 2 = 0

theorem even_glue (p : Plane) (u : Upper) :
    EvenGrid (glue p u) ↔ EvenPlane p ∧ EvenAbove u := by
  constructor
  · intro h
    constructor
    · intro x y
      have hh := h x y 0
      rw [degree_plane] at hh
      omega
    · intro x y n
      exact (degree_positive p u x y n) ▸ h x y (.ofNat (n+1))
  · rintro ⟨hp,hu⟩ x y z
    cases z with
    | ofNat n =>
      cases n with
      | zero =>
        change degree (glue p u) x y 0 % 2 = 0
        rw [degree_plane]
        have := hp x y
        omega
      | succ n => exact (degree_positive p u x y n).symm ▸ hu x y n
    | negSucc n => exact (degree_negative p u x y n).symm ▸ hu x y n

def PlaneStar (p : Plane) := p.xBond 0 0 ∧ p.xBond (-1) 0 ∧ p.yBond 0 0 ∧ p.yBond 0 (-1)
def UpperStar (u : Upper) := u.zBond 0 0 0 = true
def GridStar (g : Grid) := PlaneStar (planePart g) ∧ g.zBond 0 0 0 ∧ g.zBond 0 0 (-1)

theorem star_glue (p : Plane) (u : Upper) :
    GridStar (glue p u) ↔ PlaneStar p ∧ UpperStar u := by
  change (_ ∧ u.zBond 0 0 0 = true ∧ u.zBond 0 0 0 = true) ↔ _
  simp [UpperStar]

/-- Each component can be selected independently, subject only to its own
evenness and marked-edge predicate. -/
def markedEquiv :
    {g : Grid // mirror g = g ∧ EvenGrid g ∧ GridStar g} ≃
      {p : Plane // EvenPlane p ∧ PlaneStar p} × {u : Upper // EvenAbove u ∧ UpperStar u} where
  toFun g := by
    have hg := glue_split g.val g.property.1
    have e := (even_glue (planePart g.val) (upperPart g.val)).mp (hg.symm ▸ g.property.2.1)
    have s := (star_glue (planePart g.val) (upperPart g.val)).mp (hg.symm ▸ g.property.2.2)
    exact (⟨planePart g.val, e.1, s.1⟩, ⟨upperPart g.val, e.2, s.2⟩)
  invFun b := ⟨glue b.1.val b.2.val, glue_fixed _ _,
    (even_glue _ _).mpr ⟨b.1.property.1, b.2.property.1⟩,
    (star_glue _ _).mpr ⟨b.1.property.2, b.2.property.2⟩⟩
  left_inv g := by
    apply Subtype.ext
    change glue (planePart g.val) (upperPart g.val) = g.val
    exact glue_split g.val g.property.1
  right_inv _ := rfl

/-- Under an x-axis sign change perpendicular bonds have lower x coordinate -x-1. -/
def flipX (p : Plane) : Plane where
  xBond x y := p.xBond (-x-1) y
  yBond x y := p.yBond (-x) y

def halfTurn (u : Upper) : Upper where
  xBond x y n := u.xBond (-x-1) (-y) n
  yBond x y n := u.yBond (-x) (-y-1) n
  zBond x y n := u.zBond (-x) (-y) n

def quarterTurn (u : Upper) : Upper where
  xBond x y n := u.yBond (-y) x n
  yBond x y n := u.xBond (-y-1) x n
  zBond x y n := u.zBond (-y) x n

theorem quarter_squared (u : Upper) : quarterTurn (quarterTurn u) = halfTurn u := rfl

theorem halfTurn_squared (u : Upper) : halfTurn (halfTurn u) = u := by
  apply Upper.ext <;> funext x y n <;> simp [halfTurn]

theorem flip_squared (p : Plane) : flipX (flipX p) = p := by
  apply Plane.ext <;> funext x y <;> simp [flipX]

theorem flip_preserves (p : Plane) (he : EvenPlane p) (hs : PlaneStar p) :
    EvenPlane (flipX p) ∧ PlaneStar (flipX p) := by
  constructor
  · intro x y
    have h := he (-x) y
    unfold horizontalDegree at h ⊢
    simp only [flipX, show -(x-1)-1 = -x by omega]
    omega
  · change p.xBond (-1) 0 ∧ p.xBond 0 0 ∧ p.yBond 0 0 ∧ p.yBond 0 (-1)
    exact ⟨hs.2.1, hs.1, hs.2.2⟩

theorem quarter_preserves (u : Upper) (he : EvenAbove u) (hs : UpperStar u) :
    EvenAbove (quarterTurn u) ∧ UpperStar (quarterTurn u) := by
  refine ⟨?_, hs⟩
  intro x y n
  have h := he (-y) x n
  unfold upperDegree horizontalDegree at h ⊢
  dsimp only at h
  simp only [quarterTurn, show -(y-1)-1 = -y by omega]
  omega

private theorem sameBit (a b : Bool) (h : a.toNat % 2 = b.toNat % 2) : a = b := by
  revert h
  cases a <;> cases b <;> decide

/-- A plane with a finite occupied y-ray cannot have an axis reflection
symmetry, since parity propagates its marked outgoing y-bond. -/
theorem plane_no_flip (p : Plane) (he : EvenPlane p) (hs : PlaneStar p)
    (endRay : ∃ n : ℕ, p.yBond 0 (n : ℤ) = false) : flipX p ≠ p := by
  intro fix
  have run : ∀ n : ℕ, p.yBond 0 (n : ℤ) = true := by
    intro n
    induction n with
    | zero => exact hs.2.2.1
    | succ n ih =>
      let y : ℤ := (n : ℤ)+1
      have pair := congrArg (fun f : Plane => f.xBond 0 y) fix
      change p.xBond (-1) y = p.xBond 0 y at pair
      have e := he 0 y
      change (_ + (p.xBond (-1) y).toNat + (p.yBond 0 y).toNat +
        (p.yBond 0 (y-1)).toNat) % 2 = 0 at e
      rw [pair, show y-1 = (n : ℤ) by dsimp [y]; omega, ih] at e
      change p.yBond 0 y = true
      apply sameBit
      change (p.yBond 0 y).toNat % 2 = 1
      change ((p.xBond 0 y).toNat + (p.xBond 0 y).toNat + (p.yBond 0 y).toNat + 1) % 2 = 0 at e
      omega
  obtain ⟨n,hn⟩ := endRay
  rw [run] at hn
  contradiction

/-- A bounded upper piece with the marked vertical edge cannot be invariant
under a half turn around the vertical axis. -/
theorem upper_no_halfTurn (u : Upper) (he : EvenAbove u) (hs : UpperStar u)
    (endRay : ∃ n : ℕ, u.zBond 0 0 n = false) : halfTurn u ≠ u := by
  intro fix
  have run : ∀ n, u.zBond 0 0 n = true := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      have xpair := congrArg (fun f : Upper => f.xBond 0 0 n) fix
      have ypair := congrArg (fun f : Upper => f.yBond 0 0 n) fix
      change u.xBond (-1) 0 n = u.xBond 0 0 n at xpair
      change u.yBond 0 (-1) n = u.yBond 0 0 n at ypair
      have e := he 0 0 n
      change ((u.xBond 0 0 n).toNat + (u.xBond (-1) 0 n).toNat +
        (u.yBond 0 0 n).toNat + (u.yBond 0 (-1) n).toNat +
        (u.zBond 0 0 (n+1)).toNat + (u.zBond 0 0 n).toNat) % 2 = 0 at e
      rw [xpair, ypair, ih] at e
      apply sameBit
      change (u.zBond 0 0 (n+1)).toNat % 2 = 1
      simp only [Bool.toNat_true] at e
      omega
  obtain ⟨n,hn⟩ := endRay
  rw [run] at hn
  contradiction

/-- These two counts range over the actual legal lower bond endpoints in the
square [-R,R]^2; x- and y-bonds on their outgoing face are excluded. -/
def hCount (R : ℕ) (xb yb : ℤ → ℤ → Bool) : ℕ :=
  ∑ i : Fin (2*R+1), ∑ j : Fin (2*R+1),
    ((if i.val < 2*R then (xb ((i.val : ℤ)-R) ((j.val : ℤ)-R)).toNat else 0) +
     (if j.val < 2*R then (yb ((i.val : ℤ)-R) ((j.val : ℤ)-R)).toNat else 0))

def vCount (R : ℕ) (zb : ℤ → ℤ → Bool) : ℕ :=
  ∑ i : Fin (2*R+1), ∑ j : Fin (2*R+1), (zb ((i.val : ℤ)-R) ((j.val : ℤ)-R)).toNat

def hLayer (R : ℕ) (g : Grid) (z : ℤ) :=
  hCount R (fun x y => g.xBond x y z) (fun x y => g.yBond x y z)

def vLayer (R : ℕ) (g : Grid) (z : ℤ) := vCount R (fun x y => g.zBond x y z)

/-- Horizontal levels are 0 and ±(n+1); the vertical bond lower endpoints
are n and -(n+1), for n=0,...,R-1. These cover the open cubic box once. -/
def boxGrade (R : ℕ) (g : Grid) : ℕ :=
  hLayer R g 0 + ∑ n ∈ Finset.range R,
    (hLayer R g (.ofNat (n+1)) + hLayer R g (.negSucc n) +
     vLayer R g (.ofNat n) + vLayer R g (.negSucc n))

def upperGrade (R : ℕ) (u : Upper) : ℕ :=
  ∑ n ∈ Finset.range R,
    (hCount R (fun x y => u.xBond x y n) (fun x y => u.yBond x y n) +
     vCount R (fun x y => u.zBond x y n))

theorem grade_glue (R : ℕ) (p : Plane) (u : Upper) :
    boxGrade R (glue p u) = hCount R p.xBond p.yBond + 2 * upperGrade R u := by
  unfold boxGrade upperGrade
  rw [Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · rfl
  · apply Finset.sum_congr rfl
    intro n _
    let h := hCount R (fun x y => u.xBond x y n) (fun x y => u.yBond x y n)
    let v := vCount R (fun x y => u.zBond x y n)
    change h + h + v + v = 2 * (h+v)
    omega

#print axioms glue_split
#print axioms glue_fixed
#print axioms even_glue
#print axioms star_glue
#print axioms markedEquiv
#print axioms plane_no_flip
#print axioms upper_no_halfTurn
#print axioms quarter_squared
#print axioms halfTurn_squared
#print axioms flip_squared
#print axioms flip_preserves
#print axioms quarter_preserves
#print axioms grade_glue
end SaturatedReflection135
