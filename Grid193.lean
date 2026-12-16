import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! Coordinates in a rectangular binary spin box, indexed by the non-base
points on each axis. The labels live in any additive commutative group.
Taking it to be ZMod 2 turns the differences into spin disagreements. -/
namespace Grid193
variable {X Y Z G : Type*} [AddCommGroup G]

structure Labels (X Y Z G : Type*) where
  o : G
  a : X → G
  b : Y → G
  c : Z → G
  ab : X → Y → G
  ac : X → Z → G
  bc : Y → Z → G
  abc : X → Y → Z → G

abbrev Spin (X Y Z G : Type*) := Option X → Option Y → Option Z → G

def recover (u : Labels X Y Z G) : Spin X Y Z G
  | none, none, none => u.o
  | some i, none, none => u.o + u.a i
  | none, some j, none => u.o + u.b j
  | none, none, some k => u.o + u.c k
  | some i, some j, none => u.o + u.a i + u.b j + u.ab i j
  | some i, none, some k => u.o + u.a i + u.c k + u.ac i k
  | none, some j, some k => u.o + u.b j + u.c k + u.bc j k
  | some i, some j, some k => u.o + u.a i + u.b j + u.c k +
      u.ab i j + u.ac i k + u.bc j k + u.abc i j k

def encode (s : Spin X Y Z G) : Labels X Y Z G where
  o := s none none none
  a i := s (some i) none none - s none none none
  b j := s none (some j) none - s none none none
  c k := s none none (some k) - s none none none
  ab i j := s (some i) (some j) none - s (some i) none none -
    s none (some j) none + s none none none
  ac i k := s (some i) none (some k) - s (some i) none none -
    s none none (some k) + s none none none
  bc j k := s none (some j) (some k) - s none (some j) none -
    s none none (some k) + s none none none
  abc i j k := s (some i) (some j) (some k) - s (some i) (some j) none -
    s (some i) none (some k) - s none (some j) (some k) +
    s (some i) none none + s none (some j) none + s none none (some k) -
    s none none none

theorem decode (s : Spin X Y Z G) : recover (encode s) = s := by
  funext i j k
  cases i <;> cases j <;> cases k <;> simp only [recover,encode] <;> abel

theorem invert (u : Labels X Y Z G) : encode (recover u) = u := by
  cases u
  simp only [encode,recover,Labels.mk.injEq]
  repeat' apply And.intro
  all_goals (try rfl)
  all_goals (repeat' funext; abel)

def coord : Spin X Y Z G ≃ Labels X Y Z G := ⟨encode,recover,decode,invert⟩

def line (f : Option Y → Option Z → G) (j : Y) (k : Z) :=
  f (some j) (some k) - f (some j) none - f none (some k) + f none none

def dx (s : Spin X Y Z G) (i : X) (j : Option Y) (k : Option Z) :=
  s (some i) j k - s none j k
def dy (s : Spin X Y Z G) (j : Y) (i : Option X) (k : Option Z) :=
  s i (some j) k - s i none k
def dz (s : Spin X Y Z G) (k : Z) (i : Option X) (j : Option Y) :=
  s i j (some k) - s i j none

theorem overlap (s : Spin X Y Z G) (i : X) (j : Y) (k : Z) :
    line (dx s i) j k=(encode s).abc i j k ∧
    line (dy s j) i k=(encode s).abc i j k ∧
    line (dz s k) i j=(encode s).abc i j k := by
  simp only [dx,dy,dz,line,encode]
  constructor
  · abel
  constructor <;> abel

theorem pairs (s : Spin X Y Z G) (i : X) (j : Y) (k : Z) :
    (dx s i (some j) none - dx s i none none = (encode s).ab i j) ∧
    (dy s j (some i) none - dy s j none none = (encode s).ab i j) ∧
    (dx s i none (some k) - dx s i none none = (encode s).ac i k) ∧
    (dz s k (some i) none - dz s k none none = (encode s).ac i k) ∧
    (dy s j none (some k) - dy s j none none = (encode s).bc j k) ∧
    (dz s k none (some j) - dz s k none none = (encode s).bc j k) := by
  simp only [dx,dy,dz,encode]
  repeat' apply And.intro
  all_goals abel

def path (s : ℕ → G) (i : ℕ) := s (i+1)-s i
def accum (f : ℕ → G) : ℕ → G
  | 0 => 0
  | i+1 => accum f i + f i

theorem telescope (s : ℕ → G) (i : ℕ) : accum (path s) i=s i-s 0 := by
  induction i with
  | zero => simp [accum]
  | succ i ih => rw [accum,ih,path]; abel

theorem reverse (f : ℕ → G) (i : ℕ) : path (accum f) i=f i := by
  simp [path,accum]

#print axioms decode
#print axioms invert
#print axioms overlap
#print axioms pairs
#print axioms telescope
#print axioms reverse
end Grid193
