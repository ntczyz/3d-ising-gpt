import Kink44
namespace Animals44
abbrev Shape := List Nat
def norm (s : Shape) : Shape :=
  let x := s.foldl (fun v j => min v (j%8)) 8
  let y := s.foldl (fun v j => min v (j/8)) 8
  (s.map (fun j => j-(8*y+x))).mergeSort (r := (· ≤ ·))
def grow (s : Shape) : List Shape :=
  let a := s.map (·+9)
  a.bind fun i => (([i-1,i+1,i-8,i+8] : List Nat).filter
    (fun j => !(a.contains j))).map (fun j => norm (j::a))
def next (ss : List Shape) := (ss.bind grow).eraseDups
def shapes := (List.range 4).foldl (fun (gs : List (List Shape)) _ =>
    (next gs.head!)::gs) [[[0]]]
abbrev storage := Array Rat
def old (v : Array storage) (s k : Nat) := (v[s]!)[k]!
def ell (a : Shape) : storage := Id.run do
  let n := a.length
  let ids := List.range (2^n)
  let marks := List.range n
  let pop := fun (s : Nat) => (marks.filter (fun i => s.testBit i)).length
  let ed := marks.bind fun i => (marks.filter (fun j =>
    i<j && (a[j]! - a[i]! == 8 || (a[j]! - a[i]! == 1 && a[i]!/8==a[j]!/8)))).map (fun j => 2^i+2^j)
  let d := (ids.map (fun s => ((25:Rat)/39)^(4*pop s-2*(ed.filter (fun e => s &&& e == e)).length))).toArray
  let mut f := Array.mkArray (2^n) (Array.mkArray 11 (0:Rat))
  f := f.set! 0 ((f[0]!).set! 0 1)
  let mut lams := (Array.mkArray 11 (0:Rat)).set! 0 1
  let mut ls := Array.mkArray 11 (0:Rat)
  for k in [1:11] do
    let v := (ids.drop 1).foldl (fun z s => if pop s≤k then z+old f s (k-pop s) else z) 0
    lams := lams.set! k v
    for s in ids.drop 1 do
      if pop s%2==k%2 then
        let g := ids.foldl (fun z j =>
          let l := pop (s ^^^ j)
          if j != s && l≤k then z+old f j (k-l) else z) 0
        let h := (List.range k).foldl (fun z j => z+lams[j+1]!*old f s (k-(j+1))) 0
        f := f.set! s ((f[s]!).set! k ((d[s]!*g-h)/(1-d[s]!)))
    let lg := (List.range k).foldl (fun (z : Rat) (j : Nat) => z+(j:Rat)*ls[j]!*lams[k-j]!) 0
    ls := ls.set! k (v-lg/(k:Rat))
  return ls
def calculate : storage := Id.run do
  let mut previous : List (Shape × storage) := []
  let mut total := Array.mkArray 11 (0:Rat)
  for ss in shapes.reverse do
    for s in ss do
      let mut w := ell s
      for m in [1:2^s.length-1] do
        let subset := norm (((s.zip (List.range s.length)).filter (fun p => m.testBit p.2)).map Prod.fst)
        if let some (_,smaller) := previous.find? (fun p => p.1==subset) then
          w := (Array.range 11).map (fun k => w[k]!-smaller[k]!)
      previous := (s,w)::previous
      total := (Array.range 11).map (fun k => total[k]!+w[k]!)
  return total

theorem animal_counts : shapes.reverse.map List.length=[1,2,6,19,63] := by native_decide
def expected : Array Rat := #[(0:Rat)/1,(0:Rat)/1,(390625:Rat)/1922816,(0:Rat)/1,(2819697266724261962890625:Rat)/25981477557496981263220736,(0:Rat)/1,(100588662253921682728744241039140732081451416015625:Rat)/1423962362921500806882732694805256016668034590572544,(0:Rat)/1,(35592494779254476000608080089208102843155768210767011492417827379786096208109304820709228515625:Rat)/421073659342897165926045439012083074357041719701758356560204683261820220398469995862519854399488,(0:Rat)/1,(22340807698722035537742777542293198195766603195906363855540721383144828490558885918244409984481788329178037775715255359490148774670350962072997577475833892822265625:Rat)/294427234438104387420425855331390900756208414876553281519928063617446901211537319501225452161307770631399697160066683198691461795026595940501608176168502585664208896]
theorem ten_coefficients : calculate=expected := by native_decide
end Animals44


