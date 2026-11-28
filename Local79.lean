import Half78
import Lean.Data.HashMap
namespace Local79

-- Axis steps encoded by 0,1 = +/- x, 2,3 = +/- y, 4,5 = +/- z.
-- The last nine increments are stored most recent first.
def directions := List.range 6
def allowed (rev : List Nat) (d : Nat) : Bool := Id.run do
  let mut xyz : Array Int := #[0,0,0]
  for s in d::rev do
    let i := s/2
    xyz := xyz.set! i (xyz[i]! + (if s%2==0 then 1 else -1))
    if xyz == #[0,0,0] then return false
  return true

-- Canonicalize by the first occurrence of each unsigned axis, read in reverse time.
def canon (w : List Nat) : List Nat := Id.run do
  let mut out := []
  let mut axis := #[6,6,6]
  let mut next := 0
  for s in w do
    let i := s/2
    if axis[i]! == 6 then
      axis := axis.set! i (next+s%2)
      next := next+2
    out := (Nat.xor (axis[i]!) (s%2))::out
  return out.reverse

def key (w : List Nat) := w.foldl (fun x d => 6*x+d) 1
def states : Array (List Nat) := Id.run do
  let mut rows := #[[]]
  for _ in [:9] do
    let mut seen : Lean.HashMap Nat Nat := {}
    let mut nxt := #[]
    for w in rows do
      for d in directions do
        if allowed w d then
          let r := canon (d::w)
          if !seen.contains (key r) then
            seen := seen.insert (key r) nxt.size
            nxt := nxt.push r
    rows := nxt
  return rows

def walkCertificate : Bool := Id.run do
  let words := states
  let mut idx : Lean.HashMap Nat Nat := {}
  for i in [:words.size] do
    idx := idx.insert (key words[i]!) i
  let mut rows := #[]
  for w in words do
    let mut row := #[]
    for d in directions do
      if allowed w d then
        let k := key (canon ((d::w).take 9))
        match idx.find? k with
        | some j => row := row.push j
        | none => return false
    rows := rows.push row
  let mut v := Array.mkArray words.size 1
  let step := fun (a : Array Nat) => rows.map (fun r => r.foldl (fun n j => n+a[j]!) 0)
  for _ in [:12] do v := step v
  let y := step v
  let total := words.foldl (fun n w =>
    n + ([1,6,24,48] : List Nat).get! ((w.map (fun d => d/2)).eraseDups.length)) 0
  return words.size==39640 && total==1853886 && (Array.range words.size).all (fun i =>
    25906455 ≤ v[i]! && v[i]! ≤ 155358289 && 25*y[i]! ≤ 119*v[i]!)

theorem all_rows : walkCertificate = true := by native_decide

theorem derivative_bound (t m : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    t*(1-m^2) ≤ t*(1-t^2*m^2) := by
  have h₀ : 0 ≤ 1-t := by linarith
  have h : 0 ≤ t*m^2*(1-t)*(1+t) := by positivity
  nlinarith

theorem threshold : (21/100 : ℚ)*(119/25) = 2499/2500 ∧
    (155358289 : ℚ)/25906455 < 6 ∧
    6*1853886 < 9*(119/25 : ℚ)^9 := by norm_num

theorem toggle_cost (t : ℝ) (h : 0 < t) (h' : t ≤ 1) {n m k : ℕ}
    (cost : n ≤ m+4*k) : t^m * (t^4)^k ≤ t^n := by
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one h.le h' cost

def up (octant dir : Nat) : Bool := octant.testBit (dir/2) == (dir%2==1)
theorem turn_average : directions.all (fun a => directions.all (fun b =>
    a==b || ((List.range 8).filter (fun o => up o a && up o b)).length ≤ 2)) = true := by
  native_decide

-- Restoring an edge multiplies the even-subgraph partition by 1+t times its correlation
-- added to one, i.e. 1+t*C. Two disjoint length-three routes have even weight 1+t^6.
theorem two_paths (t : ℝ) :
    (1+t^6)+t*(t^3+t^3)=1+t^6+2*t^4 := by ring
theorem detour_order (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t^3 ≤ 2*t^3/(1+t^6) := by
  apply (le_div_iff (by positivity)).2
  have h : t^6 ≤ 1 := by simpa using pow_le_pow_left ht ht' 6
  nlinarith [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr h)]

def certified (t : ℚ) := ((119/25 : ℚ)*t)^2 <
  (1+t^4)*(1+2*t^4/(1+t^6))
theorem benchmark : certified (2107/10000) ∧ ¬certified (5/23) := by
  unfold certified
  norm_num

theorem cavity_step (a plus minus : ℝ) (ha : 0<a) (hm : 0<minus) (hp : 0<plus) :
    (a*plus+minus)/(plus+a*minus) =
    (a*(plus/minus)+1)/(plus/minus+a) := by
  field_simp

-- Convert a rowwise integer certificate to a bound at every continuation depth.
def continuations {ι : Type*} (rows : ι → List ι) : ℕ → ι → ℝ
  | 0, _ => 1
  | k+1, i => ((rows i).map (continuations rows k)).sum

theorem every_depth {ι : Type*} (rows : ι → List ι) (v : ι → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hv : ∀ i, 1 ≤ v i)
    (hrow : ∀ i, ((rows i).map v).sum ≤ b*v i) (k : ℕ) (i : ι) :
    continuations rows k i ≤ b^k*v i := by
  induction k generalizing i with
  | zero => simpa [continuations] using hv i
  | succ k ih =>
    have bound (l : List ι) : (l.map (continuations rows k)).sum ≤ b^k*(l.map v).sum := by
      induction l with
      | nil => simp
      | cons j js h =>
        simp only [List.map_cons,List.sum_cons,mul_add]
        exact add_le_add (ih j) h
    calc
      _ ≤ _ := bound (rows i)
      _ ≤ b^k*(b*v i) := mul_le_mul_of_nonneg_left (hrow i) (pow_nonneg hb k)
      _ = _ := by rw [pow_succ]; ring
end Local79
