import Root97
namespace EigenJet99

def horner (z : ℤ) (c : List ℤ) := c.foldr (fun a v => a+z*v) 0
def u (z : ℤ) := horner z [1,1,1,0,-1,-1,-1]
def quotU (z : ℤ) (k : Nat) := horner z <| match k with
  | 1 => [1,2,3,3,2,1]
  | 2 => [1,1,2,1,1]
  | 3 => [1,1,1,1]
  | 4 => [1,1,1]
  | _ => []

theorem common_denominator (z : ℤ) :
    ((1-z)*quotU z 1 = u z) ∧ ((1-z^2)*quotU z 2 = u z) ∧
    ((1-z^3)*quotU z 3 = u z) ∧ ((1-z^4)*quotU z 4 = u z) := by
  simp [quotU,horner,u]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

-- Enumerate subsets of the true nearest-neighbour transverse edges, retaining
-- both directional degrees and the XOR boundary in the Walsh basis.
def moves (w h : Nat) : Array (List (Nat × Nat)) := Id.run do
  let d := 2^(w*h)
  let mut bonds : Array (Nat × Nat × Nat) := #[]
  for i in [0:w] do
    for j in [0:h] do
      let v := i*h+j
      if i+1<w then bonds := bonds.push (2^v+2^(v+h),1,0)
      if j+1<h then bonds := bonds.push (2^v+2^(v+1),0,1)
  let mut table := Array.mkArray (35*d) 0
  for subset in [1:2^bonds.size] do
    let mut a := 0
    let mut b := 0
    let mut mask := 0
    for i in [0:bonds.size] do
      if subset.testBit i then
        let e := bonds[i]!
        a := a+e.2.1
        b := b+e.2.2
        mask := mask ^^^ e.1
    if a≤6 && b≤4 && a+b≤8 then
      let pos := (5*a+b)*d+mask
      table := table.set! pos (table[pos]!+1)
  return ((List.range 35).map fun idx =>
    ((List.range d).filterMap fun mask =>
      let v := table[idx*d+mask]!
      if v == 0 then none else some (mask,v))).toArray

-- The majorant run uses the coefficient l1 norm, |s|=1, ||U||≤6,
-- positive quotU polynomials, and additions in place of subtractions.
def volume (w h : Nat) (z : ℤ) (major : Bool) : Array ℤ := Id.run do
  let d := 2^(w*h)
  let mv := moves w h
  let z := if major then 1 else z
  let U := if major then 6 else u z
  let powU := ((List.range 9).map (fun k => U^k)).toArray
  let mult := ((List.range d).map fun m =>
    let k := ((List.range (w*h)).filter (fun i => m.testBit i)).length/2
    (z^k,quotU z k)).toArray
  let zero := Array.mkArray d (0:ℤ)
  let mut fs := Array.mkArray 35 zero
  let mut vec := Array.mkArray 35 zero
  let mut roots := Array.mkArray 35 (0:ℤ)
  let mut der := roots
  for m in [0:9] do
    for i in [0:min 6 m+1] do
      let j := m-i
      if j>4 then continue
      let p := 5*i+j
      let f := fs[p]!
      let l := f[0]!
      roots := roots.set! p l
      let mut r := zero
      let mut ulog := (i:ℤ)*l*U
      if m==0 then r := r.set! 0 1
      else
        for k in [1:d] do
          r := r.set! k (f[k]! * (mult[k]!).1)
        for a in [0:i+1] do
          for b in [0:j+1] do
            let deg := a+b
            if deg==0 || deg==m then continue
            let weight := roots[5*a+b]!
            if weight==0 then continue
            let sg := if major then weight else -weight
            let pp := 5*(i-a)+j-b
            let prev := vec[pp]!
            ulog := ulog + U*sg*der[pp]!
            for k in [1:d] do
              r := r.set! k (r[k]! + sg*prev[k]!)
        for k in [1:d] do
          r := r.set! k (r[k]!*(mult[k]!).2)
      vec := vec.set! p r
      der := der.set! p ulog
      for a in [0:7-i] do
        for b in [0:5-j] do
          if a+b==0 || m+a+b>8 then continue
          let idx := 5*(i+a)+j+b
          let steps := mv[5*a+b]!
          if steps.isEmpty then continue
          let mut dest := fs[idx]!
          for k in [0:d] do
            let v := r[k]!
            if v==0 then continue
            let coeff := v*powU[a+b-1]!
            for (mask,cnt) in steps do
              let t := k ^^^ mask
              dest := dest.set! t (dest[t]!+coeff*(cnt:ℤ))
          fs := fs.set! idx dest
  return der

def numerator (a b : Nat) : List ℤ :=
  if a==2 then [1,13,13,1]
  else if a==6 then [1,124,1753,8544,20406,26952,20406,8544,1753,124,1]
  else if b==2 then [1,54,293,472,293,54,1]
  else [5,1020,15219,76136,184120,243960,184120,76136,15219,1020,5]
def den (a b : Nat) (z : ℤ) :=
  (if b==4 then 2 else 1)*(1-z)^(a+b-1)*(1+z)^((a+b)-5)

def certify (a b : Nat) (major : Bool) : Bool := Id.run do
  let B : ℤ := 2^512
  let w := a/2+1
  let h := b/2+1
  let p := 5*a+b
  let v := fun w h => (volume w h B major)[p]!
  let top := if major then v w h + v (w-1) h + v w (h-1) + v (w-1) (h-1)
             else v w h - v (w-1) h - v w (h-1) + v (w-1) (h-1)
  if major then
    let denBound : ℤ := 2^(2*(a+b)+1)
    return top*denBound + (a:ℤ)*6^(a+b)*(numerator a b).sum < B
  return top*den a b B == (a:ℤ)*(u B)^(a+b)*horner B (numerator a b)

theorem kronecker_checks : ([(2,2),(4,2),(6,2),(4,4)] : List (Nat × Nat)).all
    (fun e => certify e.1 e.2 false && certify e.1 e.2 true) = true := by native_decide

-- Uniqueness of bounded balanced-base evaluation, independent of degree.
theorem zero_digits {B : ℤ} (nz : B ≠ 0) (c : List ℤ)
    (small : ∀ a ∈ c, a.natAbs < B.natAbs)
    (hx : horner B c = 0) : ∀ a ∈ c, a = 0 := by
  induction c with
  | nil => simp
  | cons a cs ih =>
    change a+B*horner B cs = 0 at hx
    have ha : a = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ (small a (by simp))
      refine ⟨-horner B cs, ?_⟩
      rw [mul_neg]
      omega
    have tail : horner B cs = 0 := by simpa [ha,nz] using hx
    intro b hb
    rcases List.mem_cons.mp hb with h|h
    · simpa [h] using ha
    · exact ih (fun v hv => small v (List.mem_cons_of_mem _ hv)) tail b h

-- Multiply the first four coefficients of twice the pressure by
-- (1-s)^7(1+s)^3 and compare with the exact numerator.
def coeff44 (k : Nat) : ℤ := ((List.range (k+1)).map fun j =>
  (-1:ℤ)^j*(Nat.choose 7 j : ℤ)*Nat.choose 3 (k-j)).sum
def low44 : List ℤ := [5,1040,19364,150432]
theorem correlation44 :
    ((List.range 4).map (fun k => ((List.range (k+1)).map (fun j =>
      coeff44 j * low44[k-j]!)).sum)) = (numerator 4 4).take 4 ∧
    3*low44[3]!-2*low44[2]! = 412568 := by native_decide
end EigenJet99
