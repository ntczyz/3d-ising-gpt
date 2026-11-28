import GraphRead36
import Bands34
namespace Level36
open GraphRead36
abbrev Rule := List (Nat × Nat × Int)
def stationary : Nat → Rule
  | 0 => [(0,0,1),(5,1,1),(10,1,1),(15,2,1),(0,2,1),(3,2,-1),(12,2,-1)]
  | 3 => [(12,2,1),(0,2,-1)]
  | 5 => [(0,1,1),(10,2,1)]
  | 6 => [(9,2,1)]
  | 9 => [(6,2,1)]
  | 10 => [(0,1,1),(5,2,1)]
  | 12 => [(3,2,1),(0,2,-1)]
  | 15 => [(0,2,1)]
  | _ => []
def verifyLevels (g : G) : Bool := Id.run do
  let active:=g.rows.toList.filter (fun r => r.cut<16)
  let ids:=active.map fun r => 16*r.blockId+r.cut
  if ids.eraseDups.length != ids.length then return false
  for r in g.rows do
    if r.level>8 || !([0,3,5,6,9,10,12,15,16].contains r.cut) then return false
    let mut v : Rule := []
    for e in r.codes do
      if dest e≥g.rows.size then return false
      let d:=g.rows[dest e]!
      if d.level<r.level then return false
      if d.level=r.level then
        if d.blockId != r.blockId then return false
        v:=(d.cut,grade e,coeff e)::v
    let ref:=stationary r.cut
    if v.length != ref.length || !(ref.all v.contains) then return false
  return true
theorem stationary_blocks : graphs.all verifyLevels=true := by native_decide

abbrev V := Nat → ℝ
def act (y : ℝ) (v : V) (i : Nat) : ℝ :=
  ((stationary i).map fun (j,h,c) => (c:ℝ)*y^h*v j).sum
def quad (y : ℝ) (v : V) (i : Nat) :=
  act y (act y v) i-(1+3*y^2)*act y v i+y^4*v i
set_option maxHeartbeats 3000000 in
theorem annihilate (y : ℝ) (v : V) (i : Nat)
    (hi : i∈([0,3,5,6,9,10,12,15] : List Nat)) :
    act y (act y (quad y v)) i-y^4*quad y v i=0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h <;> subst i <;>
    norm_num [act,quad,stationary] <;> ring

-- If E times the degree-four equal-level annihilator lowers the maximum
-- possible support level once, its ninth power kills every vector.
theorem filtration {ι V : Type*} (op : V → V) (height : ι → Nat)
    (ev : V → ι → ℝ) (bounded : ∀ i, height i<9)
    (lowers : ∀ d v, (∀ i, d+1≤height i → ev v i=0) →
      ∀ i, d≤height i → ev (op v) i=0) (v : V) :
    ∀ i, ev (op^[9] v) i=0 := by
  have h (n : ℕ) (hn : n≤9) : ∀ i, 9-n≤height i → ev (op^[n] v) i=0 := by
    induction n with
    | zero => intro i hi; have := bounded i; omega
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply lowers
      intro i hi
      exact ih (by omega) i (by omega)
  exact fun i => h 9 (by decide) i (by omega)
theorem finite_prefix {R : Type*} [Zero R] (v : ℕ → R) (d : Nat) (f : (Fin d → R) → R)
    (z : f (fun _ => 0)=0)
    (step : ∀ n, v (n+d)=f (fun j => v (n+j.val))) (start : ∀ n<d,v n=0) : ∀ n,v n=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<d
    · exact start n h
    · rw [show n=(n-d)+d by omega,step]
      convert z using 2
      funext j
      apply ih
      have := j.isLt
      omega
end Level36

