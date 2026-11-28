import Mathlib.Tactic.Ring
namespace BackJet100
abbrev Pt := Int × Int × Int
abbrev End := Int × Int
def F : Pt := (1,0,0)
def B : Pt := (-1,0,0)
def E : List Pt := [(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def add (a b : Pt) : Pt := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def go : List Pt → Pt → List Pt → Option End
  | [], p, _ => some p.2
  | d::ds, p, visited =>
    let q := add p d
    if visited.contains q then none else go ds q (q::visited)
def test (moves : List Pt) := go moves (0,0,0) [(0,0,0)]
def one (pattern : Pt → List Pt) := E.filterMap (fun e => test (pattern e))
def two (pattern : Pt → Pt → List Pt) :=
  E.bind (fun e => E.filterMap (fun f => test (pattern e f)))
def E2 := E.bind (fun e => E.map (fun f => (add e f).2))
def denied := List.replicate 4 ((0,0):End)

theorem third_end : (one (fun e => [B,e,F])).Perm (E.map Prod.snd) := by native_decide

-- At the two required changes of sign in the interior the two
-- transverse steps must not reverse. The outer straight tails have
-- heights strictly outside the local two-level region.
theorem fourth_interior :
    (two (fun e f => [F,e,B,f,F]) ++ denied).Perm E2 := by native_decide

-- For an initial backwards step, two moves at the forced turn, one
-- before the first axial edge, one just after the return, or one higher.
theorem fourth_ends :
    (two (fun e f => [B,e,f,F]) ++ denied).Perm E2 ∧
    (two (fun e f => [f,B,e,F]) ++ denied).Perm E2 ∧
    (two (fun e f => [B,e,F,f]) ++ denied).Perm E2 ∧
    (two (fun e f => [B,e,F,F,f])).Perm E2 := by native_decide

-- Enumerate the four transverse sides of the face anchored on axial
-- edge i. The minimum x-coordinate and the unique nonzero transverse
-- offset recover its labels. Distinct axis edges therefore never
-- subtract the same plaquette.
def face (i : Nat) (e : Pt) : List Pt :=
  let p : Pt := (i,0,0)
  [p,add p F,add (add p F) e,add p e]
def decode : List Pt → Int × End
  | [p,_,_,q] => (p.1,q.2)
  | _ => (0,(0,0))
theorem face_labels (i : Nat) (e : Pt) (he : e∈E) :
    decode (face i e)=((i:ℤ),e.2) := by
  simp [E] at he
  rcases he with h|h|h|h <;> rw [h] <;> simp [decode,face,add,F]

theorem removed_faces (d : Nat) :
    ((List.range d).bind (fun i => E.map (face i))).length=4*d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [List.range_succ,List.append_bind,List.length_append,ih]; simp [E]; omega

-- I,J are the symbols E² and δ, or fixed endpoint coefficients thereof.
theorem normalise (d I J : ℤ) :
    d*(I-4*J)+2*(3*(I-4*J)+d*I)-4*d*J =
      (3*d+6)*I-(8*d+24)*J := by ring

-- Independent enumeration, not grouped by position of the reverse step.
def exhaustive : Nat → Nat → Nat → Nat → Pt → List Pt → List End
  | 0,f,b,t,p,_ => if f+b+t==0 then [p.2] else []
  | n+1,f,b,t,p,seen => Id.run do
    let mut result := []
    for (s,df,db,dt) in [(F,1,0,0),(B,0,1,0)] ++ E.map (fun e => (e,0,0,1)) do
      let q := add p s
      if df≤f && db≤b && dt≤t && !seen.contains q then
        result := exhaustive n (f-df) (b-db) (t-dt) q (q::seen) ++ result
    return result
def paths (d b t : Nat) :=
  exhaustive (d+2*b+t) (d+b) b t (0,0,0) [(0,0,0)]
def audit (d : Nat) : Bool :=
  let at3 := paths d 1 1
  let at4 := paths d 1 2
  let twoBack := paths d 2 0
  twoBack.isEmpty && (paths d 1 0).isEmpty &&
    decide (at3.Perm ((List.replicate 2 (E.map Prod.snd)).join)) &&
    decide ((at4 ++ List.replicate (4*d+24) ((0,0):End)).Perm
      ((List.replicate (3*d+6) E2).join))
theorem through_ten : (List.range 10).all (fun i => audit (i+1))=true := by native_decide
end BackJet100
