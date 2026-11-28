import Lean
namespace Rotate121

abbrev Vertex (h w l : Nat) := Fin h × Fin w × Fin l
def swap {h w l : Nat} (p : Vertex h w l) : Vertex h l w := (p.1,p.2.2,p.2.1)
def gap (x y : Nat) := (x-y)+(y-x)
def distance {h w l : Nat} (p q : Vertex h w l) :=
  gap p.1.val q.1.val + gap p.2.1.val q.2.1.val + gap p.2.2.val q.2.2.val
theorem involution {h w l : Nat} (p : Vertex h w l) : swap (swap p)=p := rfl
theorem real_bonds {h w l : Nat} (p q : Vertex h w l) :
    distance (swap p) (swap q)=distance p q := by
  simp only [distance,swap]; omega

-- Integer partition sums for same/opposite weights 61,39 on every edge.
def box (h l w : Nat) : Nat := Id.run do
  let a := h*l
  let n := 2^a
  let mut v := Array.mkArray n 1
  for j in [:w] do
    if j>0 then
      for k in [:a] do
        let old := v
        v := (Array.range n).map fun x => 61*old[x]!+39*old[x ^^^ 2^k]!
    for x in [:n] do
      let mut z := v[x]!
      for r in [:h] do
        for c in [:l] do
          let p := r*l+c
          if c+1<l then z := z*(if x.testBit p == x.testBit (p+1) then 61 else 39)
          if r+1<h then z := z*(if x.testBit p == x.testBit (p+l) then 61 else 39)
      v := v.set! x z
  return v.foldl (·+·) 0

theorem orientation_check :
    box 2 4 3 = box 2 3 4 ∧ box 2 5 3 = box 2 3 5 ∧ box 3 4 2 = box 3 2 4 := by native_decide
end Rotate121
