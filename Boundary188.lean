import Pack188
import Short188
import Mathlib.Tactic.NormNum

/-! Same t^0...t^8 data for two different free tubes.
The largest box below has 9*9+8*8=145 edges. Counting both copies
and the displayed coefficient sum (< 512) costs < 300 bits. -/
namespace Boundary188
def layout : Pack188.Layout := ⟨7,320,9⟩
def B := layout.B

/-- Ordered sites: a, b, (-1,-1), (-1,0), (0,-2), (0,-1), (0,1), (1,-1). -/
def L : List ℕ := [1,4,16,32,65,6,18,24,80]
/-- Ordered sites: a, b, (-1,-1), (-1,0), (0,-1), (0,1), (1,-2), (1,-1). -/
def R : List ℕ := [1,4,8,16,65,6,10,72,96]

def z0 (edges : List ℕ) := layout.agrees edges 1 4 0 1 (B^2+6*B^4+49*B^6+350*B^8)
def z1 (edges : List ℕ) := layout.agrees edges 1 3 1 (B^2+2*B^4+B^6) (57*B^8)
def z2 (edges : List ℕ) := layout.agrees edges 1 2 2 (B^4+9*B^6+53*B^8) 0
def z3 (edges : List ℕ) := layout.agrees edges 1 1 3 (B^6+20*B^8) 0
def z4 (edges : List ℕ) := layout.agrees edges 1 0 4 (B^8) 0

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
theorem left0 : z0 L = true := by decide
theorem right0 : z0 R = true := by decide
theorem left1 : z1 L = true := by decide
theorem right1 : z1 R = true := by decide
theorem left2 : z2 L = true := by decide
theorem right2 : z2 R = true := by decide
theorem left3 : z3 L = true := by decide
theorem right3 : z3 R = true := by decide
theorem left4 : z4 L = true := by decide
theorem right4 : z4 R = true := by decide

def signature (es : List ℕ) := [z0 es,z1 es,z2 es,z3 es,z4 es]
theorem both :
    signature L = [true,true,true,true,true] ∧
    signature R = [true,true,true,true,true] := by
  unfold signature
  rw [left0,left1,left2,left3,left4,right0,right1,right2,right3,right4]
  exact ⟨rfl,rfl⟩

theorem counter :
    signature L = signature R ∧ Short188.left.Q 0 ≠ Short188.right.Q 0 := by
  constructor
  · unfold signature
    rw [left0,left1,left2,left3,left4,right0,right1,right2,right3,right4]
  · rw [Short188.examples.1,Short188.examples.2]
    norm_num

#print axioms left0
#print axioms right0
#print axioms both
#print axioms counter
end Boundary188
