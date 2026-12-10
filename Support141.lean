import Mathlib.Tactic.Ring
import Mathlib.Data.List.Sort

namespace Support141

abbrev Vertex := ℤ × ℤ
def adjacent (p : Vertex) : List Vertex :=
  [(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)]

def walks : ℕ → Vertex → List (List Vertex)
  | 0,p => [[p]]
  | n+1,p => (adjacent p).bind fun q => (walks n q).map (p :: ·)

def bonds (x y : ℤ) : List Vertex → List ℕ
  | p :: q :: rest =>
    (2*((min p.1 q.1-x).toNat*9+(min p.2 q.2-y).toNat)
      + (if p.1 == q.1 then 0 else 1)) :: bonds x y (q::rest)
  | _ => []

def translate (w : List Vertex) : List ℕ :=
  let x := w.foldl (fun v p => min v p.1) 0
  let y := w.foldl (fun v p => min v p.2) 0
  (bonds x y w).mergeSort (· ≤ ·)

def closed := (walks 8 (0,0)).filter (fun w => w.getLast? == some (0,0))

theorem actual_walks : closed.length = 4900 := by native_decide
theorem embedded_multisets : (closed.map translate).eraseDups.length = 319 := by native_decide

/-- Denominator 32 clears the four independently computed rational weights. -/
theorem embedded_sum {R : Type*} [CommRing R] (X Y : R) :
    4*X^2*Y^6+4*X^4*Y^4+4*X^6*Y^2-16*X^4*Y^4-
      4*2*X^4*Y^4+2*6*X^4*Y^4 =
    4*X^2*Y^2*(X^2-Y^2)^2 := by ring

#print axioms actual_walks
#print axioms embedded_multisets
#print axioms embedded_sum
end Support141
