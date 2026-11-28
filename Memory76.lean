import Cut75

namespace Memory76

def transform (s turns : Nat) (mirror : Bool) : Nat := Id.run do
  let mut mask := 0
  for i in List.range 9 do
    if s.testBit i then
      let mut r := i/3
      let mut c := if mirror then 2-i%3 else i%3
      for _ in List.range turns do
        let old := r
        r := c
        c := 2-old
      mask := mask+2^(3*r+c)
  return mask

def orbit (s : Nat) := (((List.range 4).map (transform s · false)) ++
  ((List.range 4).map (transform s · true))).eraseDups

def hidden := ((List.range 512).filter (fun s =>
  (Interface74.bits s == 6 || Interface74.bits s == 8) &&
  (orbit s).all (fun a => s ≤ a))).map orbit

def sign (s a : Nat) : ℤ := if Interface74.bits (Nat.land s a) % 2 == 0 then 1 else -1
def charSum (s a : Nat) := ((orbit a).map (sign s)).sum
def mode (s : Nat) := charSum s 95-charSum s 125+charSum s 245
def cuts (s : Nat) := (Interface74.edges.filter (fun a => sign s a == -1)).length
theorem mode_support : (List.range 512).all (fun s => mode s == 0 || cuts s == 6) = true := by
  native_decide
theorem nonzero : (List.range 512).any (fun s => mode s != 0) = true := by native_decide
theorem mode_degree :
    ([95,125,245].bind orbit).all (fun s => Interface74.bits s == 6) = true := by native_decide

def signature : Array Int := #[1,-3,0,8,-6,-6,8,0,-3,1]
def shellCheck : Bool := Id.run do
  let m := ((List.range 512).map mode).toArray
  let pc := ((List.range 512).map Interface74.bits).toArray
  for s in List.range 512 do
    let mut sums := Array.mkArray 10 (0 : Int)
    for r in List.range 512 do
      let j := pc[Nat.xor s r]!
      sums := sums.set! j (sums[j]!+m[r]!)
    if sums != signature.map (fun v => v*m[s]!) then
      return false
  return true

theorem exact_shells : shellCheck = true := by native_decide
theorem shell_sum (a b : ℝ) :
    a^9-3*a^8*b+8*a^6*b^3-6*a^5*b^4-6*a^4*b^5+8*a^3*b^6-3*a*b^8+b^9 =
    (a-b)^6*(a+b)^3 := by ring
theorem vertical_factor (u : ℝ) :
    ((1+u)-(1-u))^6*((1+u)+(1-u))^3=512*u^6 := by ring
theorem plane_factor (t : ℝ) : (1+t)^6*(1-t)^6=(1-t^2)^6 := by ring

-- Finite-field image of the high-block moments at t=u=5/23.
def modulus := 1009
def inv (a : Nat) := a^1007 % modulus
def moments : Array Nat := Id.run do
  let p := modulus
  let norm := inv (23^12 % p)
  let u := 5*inv 23 % p
  let c := Cut75.raw.map (fun x => (x%p)*norm%p)
  let os := hidden
  let row := fun a => (os.map (fun o =>
    ((o.map (fun b => c[Nat.xor a b]!)).sum * u^(Interface74.bits o.head!))%p)).toArray
  let h := (os.map (fun o => row o.head!)).toArray
  let readout := row 170
  let dot := fun (a b : Array Nat) => ((List.range a.size).map (fun i => a[i]!*b[i]!)).sum%p
  let mut v := (os.map (fun o => c[o.head!]!)).toArray
  let mut out := #[]
  for _ in List.range 35 do
    out := out.push (dot readout v)
    v := h.map (fun r => dot r v)
  return out

-- Elimination without row swaps. A zero pivot returns zero instead of certifying rank.
def hankelDet (seq : Array Nat) (n : Nat) : Nat := Id.run do
  let p := modulus
  let mut a := ((List.range n).map (fun i => ((List.range n).map
    (fun j => seq[i+j]!)).toArray)).toArray
  let mut det := 1
  for k in List.range n do
    let pivot := (a[k]!)[k]!
    det := det*pivot%p
    let v := inv pivot
    for i in [k+1:n] do
      let f := (a[i]!)[k]!*v%p
      let mut r := a[i]!
      for j in [k+1:n] do
        r := r.set! j ((r[j]!+p-(f*(a[k]!)[j]!)%p)%p)
      a := a.set! i r
  return det

theorem hidden_size : hidden.length = 19 := by native_decide
theorem excursion_minor : hankelDet moments 18 = 646 := by native_decide

theorem separated_inputs (a b c e : ℝ) :
    (a+e*b)*(1-e*c)-(a-e*b)*(1+e*c)=2*e*(b-a*c) := by ring

theorem explicit_covariance :
    Cut75.raw[0]! * Cut75.raw[5]! > Cut75.raw[170]! * Cut75.raw[175]! := by native_decide

def hist : Array (Array Int) := Id.run do
  let mut a := Array.mkArray 512 (Array.mkArray 7 (0 : Int))
  for (s,k,_) in Interface74.graphs do
    if k ≤ 6 then
      let r := a[s]!
      a := a.set! s (r.set! k (r[k]!+1))
  return a

def triple (a b c : Array Int) (k : Nat) : Int :=
  ((List.range (k+1)).map (fun i => ((List.range (k-i+1)).map
    (fun j => a[i]!*b[j]!*c[k-i-j]!)).sum)).sum

def loss (k : Nat) : Int :=
  let h := hist
  (((List.range 512).filter (fun s => Interface74.bits s == 6)).map (fun s =>
    triple h[s]! h[0]! h[Nat.xor 170 s]! k - triple h[170]! h[s]! h[s]! k)).sum

theorem free_loss : (List.range 7).map loss = [0,0,0,0,0,0,164] := by native_decide

theorem memory_ratio : (5/23 : ℚ)^6*(1+5/23)^12 < 1/890 := by norm_num

end Memory76
