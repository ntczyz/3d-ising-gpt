import Coarse169Recur
open Gate165 Grid165 Coarse169 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Marked175

variable {m n p : ℕ}

/-- false selects layer 2r, true selects the preceding layer 2r-1, periodically. -/
def root (r : Segment p) (odd : Bool) : Box m n p :=
  ((0,0,if odd then (turnBy p).symm r else r),false,false,odd)

theorem pair_height (r : Segment p) :
    (axisScale m n p (root r false)).2.2 = pack r false ∧
    turnBy (twice p) (axisScale m n p (root r true)).2.2 = pack r false := by
  refine ⟨rfl,?_⟩
  change turnBy (twice p) (pack ((turnBy p).symm r) true) = _
  rw [←forward]
  simp

def bond (r : Segment p) (u : State (Cells m n p)) :=
  spin (u (0,0,r))*spin (u (turnBy m 0,0,r))

def edge (r : Segment p) (d : Bool) (q : State (Box m n p)) :=
  spin (q (root r d)) * spin (q (advance (torus m n p) .x (root r d)))

theorem same_start (r : Segment p) (d : Bool) :
    B (torus m n p) (root r d)=(0,0,r) := by
  cases d <;> simp [root,B,torus,translated,liftBit]

theorem marked (r : Segment p) (d : Bool) (q : State (Box m n p)) (h : Gauge (Cells m n p)) :
    edge r d (act A (B (torus m n p)) q h) = edge r d q * bond r h.2 := by
  rw [edge,edge,bond]
  simp only [act,changeA,changeB,show Coarse169.odd .x (root r d : Box m n p)=false from rfl,
    Bool.false_eq_true, if_false,same_start]
  rw [Bool.xor_comm (h.1 _),Bool.xor_comm (h.1 _),spin_cancel]
  rfl

def parity (r : Segment p) (q : State (Box m n p)) := edge r true q * edge r false q

theorem edge_sq (r : Segment p) (d : Bool) (q : State (Box m n p)) :
    edge r d q ^ 2=1 := by rw [edge,mul_pow,spin_sq,spin_sq,one_mul]

theorem invariant (r : Segment p) (q : State (Box m n p)) (h : Gauge (Cells m n p)) :
    parity r (act A (B (torus m n p)) q h) = parity r q := by
  rw [parity,marked,marked,mul_mul_mul_comm,←sq,bond,mul_pow,spin_sq,spin_sq,one_mul,mul_one]
  rfl

theorem gate (r : Segment p) (q : State (Box m n p)) (s : ℝ) :
    edge r true q + s * edge r false q = edge r true q * (1+s*parity r q) := by
  rw [parity]
  have e := congrArg (fun x : ℝ => s*x*edge r false q) (edge_sq r true q)
  dsimp only at e
  linarith only [e]

#print axioms pair_height
#print axioms marked
#print axioms invariant
#print axioms gate
end Marked175
