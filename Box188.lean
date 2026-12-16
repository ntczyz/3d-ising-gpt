import Pack188

/-! Six open rectangles. At most 85 edges per box,
so even products of two copies have fewer than B terms. -/
namespace Box188

def layout : Pack188.Layout := ⟨5,192,9⟩
def B := layout.B
def evals := layout.evals
def digit := layout.digit

def a2 (edges : List ℕ) (root n : ℕ) : ℤ :=
  let (z,e,w) := evals edges root 2 n
  let k := 2*n+4
  (digit (z*w) k : ℤ) - digit (e*e) k - 2*digit z 4

def sanity (edges : List ℕ) (root n : ℕ) : Bool :=
  let (z,e,w) := evals edges root 2 n
  z % (B^4) == 1 &&
   (z*w) % B^(2*n+1) == (e*e) % B^(2*n+1) + B^(2*n)

def check (edges : List ℕ) (root : ℕ) :=
  (sanity edges root 1 && sanity edges root 2, a2 edges root 1, a2 edges root 2)

def b21 : List ℕ := [1]
def b22 : List ℕ := [1,2,5,6]
def b31 : List ℕ := [1,3]
def b23 : List ℕ := [1,2,5,6,10,20,24]
def b32 : List ℕ := [1,4,3,9,18,12,24]
def b41 : List ℕ := [1,3,6]

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
theorem r21 : check b21 1 = (true,-5,-5) := by decide
theorem r22 : check b22 1 = (true,-8,2) := by decide
theorem r31 : check b31 1 = (true,-6,-11) := by decide
theorem r23 : check b23 1 = (true,-6,12) ∧ check b23 6 = (true,-9,31) := by decide
theorem r32 : check b32 1 = (true,0,41) := by decide
theorem r41 : check b41 1 = (true,-5,-6) ∧ check b41 3 = (true,-6,-8) := by decide

def bulk (n : ℕ) : ℤ :=
  2*a2 b23 1 n + a2 b23 6 n + 4*a2 b32 1 n + 2*a2 b41 1 n + a2 b41 3 n
  - 3*(2*a2 b22 1 n+2*a2 b31 1 n) + 3*a2 b21 1 n

theorem result : bulk 1 = 32 ∧ bulk 2 = 238 := by decide

#print axioms r21
#print axioms r22
#print axioms r31
#print axioms r23
#print axioms r32
#print axioms r41
#print axioms result
end Box188
