import SlabCert144

namespace WeightedFilm144
open SlabCert144

def w3m3 := slabWeights% "WeightedFilm144-w3m3.hex"
def w3m5 := slabWeights% "WeightedFilm144-w3m5.hex"
def w4m7 := slabWeights% "WeightedFilm144-w4m7.hex"

/-- Recover proposed weights by y and slab-height reflections; the opposite
    marking uses x reflection as well. Rows are regenerated from coordinates. -/
def expand (packed : String) (w m : ℕ) (rev : Bool) : Array ℕ := Id.run do
  let buf := packed.toUTF8
  let base := 6^m
  let mut a := Array.mkArray (w*base) 0
  for i in [:buf.size/12] do
    let key := hex6 buf (12*i)
    let val := hex6 buf (12*i+6)
    for j in [:4] do
      let g := 2*j+(if rev then 1 else 0)
      let z := key/base
      let height := if (g/4)%2=1 then w-1-z else z
      a := a.set! (height*base+transformWord m g (key%base)) val
  return a

def factor (p q : ℕ) (rev : Bool) (k : ℕ) : ℕ :=
  if k=0 then (if rev then q*q else p*p)
  else if k=1 then (if rev then p*p else q*q) else p*q

def dirs (w : ℕ) (h : Prefix) : List ℕ :=
  (List.range 6).filter fun k => allowed w h.seen (move h.now k)

def testRow (w m p q b lo : ℕ) (rev : Bool) (a : Array ℕ) (h : Prefix) : Bool :=
  let tailBase := 6^(m-1)
  let base := 6*tailBase
  let here := a[h.root.z.toNat*base+h.word]!
  let newZ := (move h.root (h.word/tailBase)).z.toNat
  let next := newZ*base+(h.word%tailBase)*6
  let ds := dirs w h
  lo≤here && here≤10000000 && ds.all (fun k => lo≤a[next+k]!) &&
    10000*(ds.map (fun k => factor p q rev k*a[next+k]!)).sum ≤ b*(p*q)*here

/-- Integer numerator of the mass majorant. At depth m use the checked
    geometric tail. Within the first m steps enumerate the true slab sites. -/
def mass (w m p q b lo : ℕ) (rev : Bool) (a : Array ℕ) : ℕ → Prefix → ℕ
  | 0,h => 500000*a[h.root.z.toNat*6^m+h.word]!
  | n+1,h =>
    (50*p*q)^(n+1)*lo*(500000-11*b) +
    11*((dirs w h).map (fun k => factor p q rev k*mass w m p q b lo rev a n (step h k))).sum

def verify (packed : String) (w m p q b lo cap : ℕ) (rev : Bool) : Bool :=
  let a := expand packed w m rev
  (List.range w).all fun z =>
    checkFrom w (testRow w m p q b lo rev a) m (start z) &&
    mass w m p q b lo rev a m (start z) ≤ cap*(50*p*q)^m*lo*(500000-11*b)

def both (d : String) (w m p q b lo cap : ℕ) : Bool :=
  verify d w m p q b lo cap false && verify d w m p q b lo cap true

theorem width_three_short : both w3m3 3 3 3 2 44765 3767009 193=true := by native_decide
theorem width_three : both w3m5 3 5 8 5 45091 1917566 707=true := by native_decide
theorem width_four : both w4m7 4 7 10 7 45384 516736 14187=true := by native_decide

theorem physical_history {d : String} {w m p q b lo cap z : ℕ} {rev : Bool} {h : Prefix}
    (cert : verify d w m p q b lo cap rev=true) (hz : z<w) (physical : Reach w m (start z) h) :
    testRow w m p q b lo rev (expand d w m rev) h=true := by
  apply checked_history _ physical
  have he := List.all_eq_true.mp cert z (List.mem_range.mpr hz)
  cases hrow : checkFrom w (testRow w m p q b lo rev (expand d w m rev)) m (start z)
  · simp [hrow] at he
  · rfl

theorem factors :
    (11:ℕ)*44765 < 500000 ∧ 11*45091 < 500000 ∧ 11*45384 < 500000 ∧
    (2:ℚ)/(3/2)^2 = 8/9 ∧ (2:ℚ)/(8/5)^2 = 25/32 ∧ (2:ℚ)/(10/7)^2 = 49/50 := by
  norm_num

#print axioms width_three_short
#print axioms width_three
#print axioms width_four
#print axioms physical_history
#print axioms factors
end WeightedFilm144
