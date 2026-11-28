import Shell60

namespace Wall61

def jump (a b : Bool) : ℕ := if a = b then 0 else 1

-- One spin crosses the interface once, plus two steps per backward flip.
theorem flip_cost (a b : Bool) :
    jump false a + jump a b + jump b true =
      1 + 2 * (if a && !b then 1 else 0) := by cases a <;> cases b <;> decide

-- lambda+ - lambda- includes the slope of the diagonal self energy.
theorem gap_balance (p m dP dM bP bM slope : ℚ)
    (hp : p = dP + bP) (hm : m = dM - bM)
    (hs : dP - dM = slope * (p-m)) :
    (1-slope)*(p-m) = bP+bM := by linarith

def ns := List.range 64
def bonds : List (Nat × Nat) := [(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
def walls (s : Nat) := (bonds.filter (fun b => s.testBit b.1 != s.testBit b.2)).length
def twos := ns.filter (fun s => walls s == 2)
def nests := (twos.map (fun a => (twos.filter (fun b => a &&& b == a)).length)).sum
def corners := ((List.range 6).filter (fun i => walls (2^i) == 2)).length
def backSteps (a b : Nat) :=
  ((List.range 6).filter (fun i => a.testBit i && !(b.testBit i))).length
theorem first_overhang_count :
    (twos.map (fun a => (twos.filter (fun b => backSteps a b == 1)).length)).sum = 52 := by
  native_decide
theorem diagram_coeff :
    [twos.length, (ns.filter (fun s => walls s == 3)).length,
     (ns.filter (fun s => walls s == 4)).length + nests - corners] = [12,18,56] := by
  native_decide

-- Independent direct eigen-equation in the 2-by-3 physical spin basis.
def shift (s u : Nat) :=
  walls u + ((List.range 6).filter (fun i => s.testBit i != u.testBit i)).length
def branchJetAt (order : Nat) (sign : Int) : Array Int := Id.run do
  let mut vs := #[((ns.map (fun s => if s == 0 then (1:Int) else if s == 63 then sign else 0)).toArray)]
  let mut ls := #[(1:Int)]
  for j in List.range order do
    let k := j+1
    let v := (ns.map (fun s => (ns.map (fun u =>
      let h := shift s u
      if 0 < h && h ≤ k then (vs.get! (k-h)).get! u else 0)).sum)).toArray
    ls := ls.push (v.get! 0)
    vs := vs.push ((ns.map (fun s => v.get! s - ((List.range k).map (fun i =>
      ls.get! (i+1) * (vs.get! (k-1-i)).get! s)).sum)).toArray)
  return ls

def branchJet := branchJetAt 10

theorem physical_gap :
    (branchJet 1).toList.zipWith (· - ·) (branchJet (-1)).toList =
       [0,0,0,0,0,0,2,0,24,36,112] := by native_decide

end Wall61
