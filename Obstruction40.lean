import Collective39
namespace Obstruction40
abbrev P := List Int

def plus : P → P → P
  | [], b => b
  | a, [] => a
  | x::a, y::b => (x+y)::plus a b
def times : P → P → P
  | [], _ => []
  | x::a, b => plus (b.map (fun y => x*y)) (0::times a b)

def val (y : ℝ) : P → ℝ
  | [] => 0
  | a::p => a + y*val y p

theorem val_plus (y : ℝ) (a b : P) : val y (plus a b)=val y a+val y b := by
  induction a generalizing b with
  | nil => simp [plus,val]
  | cons x a ih => cases b with
    | nil => simp [plus,val]
    | cons k b => simp [plus,val,ih]; ring

theorem val_scale (y : ℝ) (k : Int) (b : P) :
    val y (b.map (fun a => k*a))=k*val y b := by
  induction b with
  | nil => simp [val]
  | cons a b ih => simp [val,ih]; ring

theorem val_times (y : ℝ) (a b : P) : val y (times a b)=val y a*val y b := by
  induction a with
  | nil => simp [times,val]
  | cons k a ih => rw [times,val_plus,val_scale]; simp [val,ih]; ring

-- Integer numerator after t=y/(1+y): each horizontal edge acts as
-- (1+y)I+yX, each vertical edge multiplies a source by y and others by 1+y.
def gate (v : Array P) (e : Nat) := (Array.range 512).map fun i =>
  plus v[i]! (0::plus v[i]! v[i ^^^ e]!)
def raiseV (i k : Nat) (p : P) :=
  if i.testBit k then (0::p) else plus p (0::p)
def layer (v : Array P) :=
  let h := Collective39.floorEdges.foldl gate v
  (Array.range 512).map fun i => (List.range 9).foldl (fun p k => raiseV i k p) h[i]!
def physical := layer (layer ((Array.mkArray 512 ([] : P)).set! 0 [1]))
def residual (w cross left right : P) : P :=
  plus (plus w cross) ((plus left right).map (fun a => (-1 : Int)*a))

theorem val_residual (y : ℝ) (w cross left right : P) :
    val y (residual w cross left right) = val y w + val y cross-val y left-val y right := by
  unfold residual
  rw [val_plus,val_plus,val_scale,val_plus]
  push_cast
  ring

def polys :=
  let v := physical
  let w := times v[0]! v[27]!
  let p := times v[3]! v[24]!
  let q := times v[17]! v[10]!
  let r := times v[9]! v[18]!
  [residual w q p r,residual w p q r,residual w r p q]

def positiveCert : Bool := polys.all (fun p =>
  p.all (fun c => decide (0≤c)) && p.any (fun c => decide (0<c)))
theorem physical_certificate : positiveCert=true := by native_decide

theorem val_nonneg (p : P) (y : ℝ) (hy : 0≤y) (hn : ∀ c ∈ p, 0≤c) : 0≤ val y p := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    have ha : 0≤a := hn a (by simp)
    have hp := ih (fun c hc => hn c (by simp [hc]))
    simp only [val]
    exact add_nonneg (by exact_mod_cast ha) (mul_nonneg hy hp)

theorem val_pos (p : P) (y : ℝ) (hy : 0<y) (hn : ∀ c ∈ p, 0≤c)
    (hp : ∃ c ∈ p, 0<c) : 0< val y p := by
  induction p with
  | nil => simp at hp
  | cons a p ih =>
    have ha : 0≤a := hn a (by simp)
    have hn' : ∀ c ∈ p, 0≤c := fun c hc => hn c (by simp [hc])
    obtain ⟨c,hc,h⟩ := hp
    rcases List.mem_cons.mp hc with he|ht
    · subst c
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast h) (mul_nonneg hy.le (val_nonneg _ _ hy.le hn'))
    · exact add_pos_of_nonneg_of_pos (by exact_mod_cast ha) (mul_pos hy (ih hn' ⟨c,ht,h⟩))

theorem all_orders_all_temperatures (y : ℝ) (hy : 0<y) (p : P) (h : p ∈ polys) :
    0 < val y p := by
  have hc := physical_certificate
  unfold positiveCert at hc
  rw [List.all_eq_true] at hc
  have hh := hc p h
  simp only [Bool.and_eq_true, List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at hh
  exact val_pos p y hy hh.1 hh.2

-- In the order ab,bc,cd,da,ac,bd the Pfaffian is A*C+B*D-E*F.
def pf (a b c d e f : ℝ) := a*c+b*d-e*f
theorem two_sector (a b c d e f s h : ℝ) :
    (pf (a+s) b (c+h) d e f + pf (a-s) b (c-h) d e f)/2 =
    pf a b c d e f + s*h := by unfold pf; ring

theorem realize_any (a b c d e f m s : ℝ) (hs : s≠0) :
    let h := (m-pf a b c d e f)/s
    (pf (a+s) b (c+h) d e f + pf (a-s) b (c-h) d e f)/2 = m := by
  dsimp
  rw [two_sector]
  field_simp [hs]


theorem two_planar_laws (u : ℝ) :
    u^2-pf (u/2) (u/2) (u/2) (u/2) 0 0 = u^2/2 := by unfold pf; ring
end Obstruction40


namespace Obstruction40
theorem gate_value (y : ℝ) (h k : P) :
    val y (plus h (0::plus h k))=(1+y)*val y h+y*val y k := by
  rw [val_plus,val,val_plus]; push_cast; ring

theorem vertical_value (y : ℝ) (i k : Nat) (h : P) :
    val y (raiseV i k h)=(if i.testBit k then y else 1+y)*val y h := by
  unfold raiseV
  split <;> (simp [val,val_plus]; try ring)

def firstTerms : Bool := ((polys.zip [(14,4),(6,2),(6,2)]).all fun q =>
  (q.1.take q.2.1).all (· == 0) && q.1[q.2.1]! == q.2.2)
theorem leading_certificate : firstTerms=true := by native_decide

-- Verify positivity of both rational component spin laws for the actual tensor at t=1/2.
def binaryExample : Bool := Id.run do
  let v := physical
  let m : Nat → Rat := fun i => (v[i]!.sum : Rat)/(v[0]!.sum : Rat)
  let a := m 3
  let b := m 18
  let c := m 24
  let d := m 9
  let e := m 17
  let f := m 10
  let target := m 27
  let defect := target-(a*c+b*d-e*f)
  return defect == (391412673792:Rat)/227947071535404841 &&
    ([(1:Rat),-1].all fun s =>
      let aa := a+s/1024
      let cc := c+s*1024*defect
      let mm := aa*cc+b*d-e*f
      (List.range 16).all fun mask =>
        let ch : Nat → Rat := fun j => if Collective39.pop (mask &&& j)%2==0 then 1 else -1
        decide (0<1+aa*ch 3+b*ch 6+cc*ch 12+d*ch 9+e*ch 5+f*ch 10+mm*ch 15))
theorem positive_physical_mixture : binaryExample=true := by native_decide
end Obstruction40
namespace Obstruction40
-- Eq. (2.4) of Galashin--Pylyavskyy, with zero-based row and column indices.
def liftPair (m : Nat → Nat → Rat) (i k : Nat) : Rat :=
  let j := k/2
  if i==j then 1 else
    let q := m i j
    if (i+j+(if i<j then 1 else 0)+k%2)%2==0 then q else -q

-- Laplace expansion on consecutive rows, starting at row r.
def detMinor (m : Nat → Nat → Rat) : Nat → Nat → List Nat → Rat
  | 0, _, _ => 1
  | n+1, r, cs => ((cs.zip (List.range cs.length)).map (fun q =>
    let term := m r q.1 * detMinor m n (r+1) (cs.eraseIdx q.2)
    if q.2%2==0 then term else -term)).sum

def columnSets : List (List Nat) := ((List.range 256).map fun mask =>
  (List.range 8).filter (fun j => mask.testBit j)).filter (fun cs => cs.length==4)

def planarExampleAt (y t : Rat) : Bool := Id.run do
  let v := physical
  let ev := fun (p : P) => p.foldr (fun c (z : Rat) => (c : Rat)+y*z) 0
  let m : Nat → Rat := fun i => ev v[i]! / ev v[0]!
  let shift := t^7/8
  let a := m 3
  let b := m 18
  let c := m 24
  let d := m 9
  let e := m 17
  let f := m 10
  let delta := m 27-(a*c+b*d-e*f)
  return columnSets.length==70 && ([(1:Rat),-1].all fun s =>
    let aa := a+s*shift
    let cc := c+s*delta/shift
    let mat := #[#[1,aa,e,d],#[aa,1,b,f],#[e,b,1,cc],#[d,f,cc,1]]
    let phi := liftPair (fun i j => (mat[i]!)[j]!)
    columnSets.all fun cs => decide (0<detMinor phi 4 0 cs))
theorem both_planar_certificates : planarExampleAt 1 (1/2)=true := by native_decide
theorem near_critical_planar_certificates : planarExampleAt (7/25) (7/32)=true := by native_decide
end Obstruction40


