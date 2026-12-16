import Mathlib.Tactic.Ring

/-! Four-column checker. Edges ab, ac, ad, bd, cd have even-mask
XOR indices 1, 2, 4, 5, 6. An unused column consists of an open
vertical chain, which contributes the constant 1.
No packed addition or multiplication can carry across coefficients:
at most 68 edges per box, at most 136 across two copies.
The largest exponent inspected is 12. No native_decide. -/
namespace Tiny188

def base : ℕ := 2^144

structure Vec where
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  m5 : ℕ
  m6 : ℕ
  m7 : ℕ

def start : Vec := ⟨1,0,0,0,0,0,0,0⟩

def flip (e : ℕ) (z : Vec) : Vec :=
  match e with
  | 1 => ⟨z.m1,z.m0,z.m3,z.m2,z.m5,z.m4,z.m7,z.m6⟩
  | 2 => ⟨z.m2,z.m3,z.m0,z.m1,z.m6,z.m7,z.m4,z.m5⟩
  | 4 => ⟨z.m4,z.m5,z.m6,z.m7,z.m0,z.m1,z.m2,z.m3⟩
  | 5 => ⟨z.m5,z.m4,z.m7,z.m6,z.m1,z.m0,z.m3,z.m2⟩
  | 6 => ⟨z.m6,z.m7,z.m4,z.m5,z.m2,z.m3,z.m0,z.m1⟩
  | _ => z

def gate (z : Vec) (e : ℕ) : Vec :=
  let u := flip e z
  ⟨z.m0+base*u.m0,z.m1+base*u.m1,z.m2+base*u.m2,z.m3+base*u.m3,
   z.m4+base*u.m4,z.m5+base*u.m5,z.m6+base*u.m6,z.m7+base*u.m7⟩

def up (z : Vec) : Vec :=
  ⟨z.m0,base^2*z.m1,base^2*z.m2,base^2*z.m3,base^2*z.m4,base^2*z.m5,base^2*z.m6,base^4*z.m7⟩

def next (edges : List ℕ) (z : Vec) : Vec := edges.foldl gate (up z)
def advance (edges : List ℕ) (z : Vec) : ℕ → Vec
  | 0 => z
  | n+1 => next edges (advance edges z n)

/-- Open top and bottom, with two full layers of padding on each side. -/
def evals (edges : List ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
  let a := advance edges start 3
  let w := advance edges (flip 1 a) n
  let z := (advance edges start (n+5)).m0
  let e := (advance edges w 2).m0
  let f := (advance edges (flip 1 w) 2).m0
  (z,e,f)

def digit (x d : ℕ) := x / base^d % base

def value (edges : List ℕ) (n : ℕ) : ℤ :=
  let (z,e,w) := evals edges n
  let k := 2*n+4
  (digit (z*w) k : ℤ) - digit (e*e) k - 2*digit z 4

def sanity (edges : List ℕ) (n : ℕ) : Bool :=
  let (z,e,w) := evals edges n
  z % (base^4) == 1 &&
   (z*w) % base^(2*n+1) == (e*e) % base^(2*n+1) + base^(2*n)

def check (edges : List ℕ) :=
  ((List.range 5).all (sanity edges),(List.range 5).map (value edges))

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
theorem root : check [1] = (true,[-4,-5,-5,-4,-2]) := by decide
theorem one : check [1,2] = (true,[-4,-6,-11,-19,-28]) := by decide
theorem same : check [1,2,4] = (true,[-4,-7,-15,-24,-24]) := by decide
theorem cross : check [1,2,5] = (true,[-4,-6,-8,2,46]) := by decide
theorem rail : check [1,2,5,6] = (true,[-6,-8,2,52,186]) := by decide

#print axioms root
#print axioms one
#print axioms same
#print axioms cross
#print axioms rail
end Tiny188
