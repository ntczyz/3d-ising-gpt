import Pole42
namespace Density43
def ids := Array.range 512
def pop (s : Nat) := ((List.range 9).filter (fun i => s.testBit i)).length
def maskEdges := [3,6,24,48,192,384,9,18,36,72,144,288]
def wt (p q n bad : Nat) := (q+p)^(n-bad)*(q-p)^bad
def horizontal (p q : Nat) (wired : Bool) (s : Nat) :=
  let internalBad := (maskEdges.filter (fun e => pop (s &&& e)==1)).length
  let sides : List Nat := [2,1,2,1,0,1,2,1,2]
  let outsideBad := if wired then ((List.range 9).map (fun j => if s.testBit j then sides[j]! else 0)).sum else 0
  wt p q (if wired then 24 else 12) (internalBad+outsideBad)
def gate (p q : Nat) (v : Array Nat) (j : Nat) :=
  ids.map fun i => (q+p)*v[i]!+(q-p)*v[i ^^^ (1 <<< j)]!
def join (p q : Nat) (w : Array Nat) (js : List Nat) := js.foldl (gate p q) w
def overlap (a b : Array Nat) (k : Nat) :=
  (List.range 512).foldl (fun z i => z+a[i]!*b[i ^^^ k]!) 0
def count (x u : Nat) (wired : Bool) : Nat × Nat := Id.run do
  let q := 1000
  let h := ids.map (horizontal x q wired)
  let outer := ids.map fun i => h[i]!*(if wired then wt u q 9 (pop i) else 1)
  let inner := join u q outer (List.range 9)
  let half := ids.map fun i => h[i]!*inner[i]!
  let openCut := join u q half ((List.range 9).erase 4)
  return ((q+u)*overlap half openCut 0,(q-u)*overlap half openCut 16)
def bounds : Bool := Id.run do
  let (a,b) := count 218 217 false
  let (c,d) := count 219 220 true
  -- corr_free>0.2818, corr_wired<0.5847
  return decide (10000*a > 10000*b+2818*(a+b) ∧
    10000*c < 10000*d+5847*(c+d))
theorem physical_counts : bounds=true := by native_decide

theorem density_range (s c : ℝ) (hs : 217/1000 ≤ s ∧ s ≤ 220/1000)
    (hc : 2818/10000 ≤ c ∧ c ≤ 5847/10000) :
    14/1000 ≤ s*(c-s)/(1-s^2) ∧ s*(c-s)/(1-s^2) ≤ 86/1000 := by
  have hh : 0<1-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤220/1000+s by linarith)]
  constructor
  · apply (le_div_iff hh).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (show 0≤c-s by linarith),
      mul_nonneg (sub_nonneg.mpr hs.1) (show 0≤s+217/1000 by linarith)]
  · apply (div_le_iff hh).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤c-s by linarith),
      mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤220/1000+s by linarith)]
end Density43
