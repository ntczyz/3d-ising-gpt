import Pack188
import Rows188

/-! Seven rooted profiles determine the complete relative t^4 row on
an arbitrary induced free section. n=0,...,4 and two layers of padding.
The 5-site graph with two outer routes has at most 85 edges per box. -/
namespace Mini188
open Rows188 Transfer188

def c : Pack188.Layout := ⟨4,192,13⟩
def B := c.B
def raw (edges : List ℕ) (n : ℕ) :=
  let (z,e,w) := c.evals edges 1 2 n
  let k := 2*n+4
  ((z%(B^4) == 1 && (z*w)%B^(2*n+1) == (e*e)%B^(2*n+1) + B^(2*n)),
    (c.digit (z*w) k : ℤ) - c.digit (e*e) k - 2*c.digit z 4)

def seeds (edges : List ℕ) := (List.range 5).map (raw edges)
def target (w : List ℤ) := (List.range 5).map (fun n => (true,gen w n))

/-- Root edge, one extra leaf, two leaves at the same end, one at
each end, opposite pair with rail, one and two routes to an outer site. -/
def graphs : List (List ℕ) :=
  [[1],[1,2],[1,2,4],[1,2,5],[1,2,5,6],[1,2,6],[1,2,4,10,12]]

def weights : List (List ℤ) :=
  [[-4,-1,1],[ -4,-2,-3,0,2],[-4,-3,-5,4,6],
   [-4,-2,0,12,10],[-6,-2,12,28,16],
   [-4,-1,0,3,3],[-4,5,13,18,10]]

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem values : graphs.map seeds = weights.map target := by decide

theorem table (f : ℕ → ℤ) (w : List ℤ) (hw : w.length ≤ 5)
    (init : ∀ j, j<5 → f j = gen w j)
    (late : ∀ n, dif f 5 n = 0) : ∀ n, f n = gen w n := by
  refine unique f (gen w) 5 0 init ?_
  intros
  rw [late,gen_degree w 5 _ hw]

#print axioms values
#print axioms table
end Mini188
