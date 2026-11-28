import Hidden31
namespace Center33
abbrev Table := Array Int
def keep := 186
def table (d : Nat) (f : Nat → Nat → Int) := Array.ofFn fun i : Fin ((d+1)*512) =>
  f (i.val/512) (i.val%512)
def coeff (w : Table) (k m : Nat) := w[k*512+m]!
def seed (d : Nat) := table d fun k m => if k=0 ∧ m=0 then 1 else 0
def bond (d : Nat) (w : Table) (e : Nat) := table d fun k m =>
  coeff w k m + (if k=0 then 0 else coeff w (k-1) (m ^^^ e))
def step (d : Nat) (w : Table) :=
  let b := Hidden31.edges.foldl (bond d) w
  table d fun k m => if Hidden31.sourceSize m ≤ k then coeff b (k-Hidden31.sourceSize m) m else 0
def proj (d : Nat) (w : Table) := table d fun k m => if m &&& keep=m then coeff w k m else 0
def row (d : Nat) (w : Table) (m : Nat) := (List.range (d+1)).map fun k => coeff w k m
def butterfly (d : Nat) (w : Table) (i : Nat) := table d fun k m =>
  let u := coeff w k (m ^^^ (2^i))
  let z := coeff w k m
  if m.testBit i then u-z else z+u
def transform (d : Nat) (w : Table) := (List.range 9).foldl (butterfly d) w
-- Spin-basis product W1(s) W2(a)/W1(a), a = five-spin projection.
def condAt (d : Nat) (old denom num : Table) (s : Nat) : Array Int := Id.run do
  let mut r : Array Int := #[]
  for k in List.range (d+1) do
    let b := (List.range (k+1)).foldl (fun y i => y + coeff old i s * coeff num (k-i) s) (0:Int)
    let v := (List.range k).foldl (fun y j => y + r[j]!*coeff denom (k-j) s) (0:Int)
    r := r.push (b-v)
  return r
def conditional (d : Nat) (old new : Table) :=
  let x := transform d old
  let z := transform d (proj d old)
  let y := transform d (proj d new)
  let atSpin := Array.ofFn fun s : Fin 512 => condAt d x z y s.val
  let out := transform d (table d fun k m => (atSpin[m]!)[k]!)
  out.map fun a => a/512
def cornerEdges : List Nat := [3,6,9,36,72,192,288,384]
def repair (d : Nat) (w trueW : Table) := table d fun k m =>
  if m ∈ cornerEdges then coeff trueW k m else coeff w k m
def norm (d : Nat) (w : Table) (m : Nat) : Array Int := Id.run do
  let mut a : Array Int := #[]
  for k in List.range (d+1) do
    let s := (List.range k).foldl (fun ss i => ss+a[i]!*coeff w (k-i) 0) (0:Int)
    a := a.push (coeff w k m-s)
  return a
def first (d : Nat) (a b : Table) (m k : Nat) (w : Int) : Bool :=
  let x := norm d a m
  let y := norm d b m
  (List.range k).all (fun i => x[i]! == y[i]!) && x[k]!-y[k]! == w
def omitted (_d : Nat) (a b : Table) (n : Nat) : Bool :=
  (List.range (n*512)).all (fun i => a[i]! == b[i]!) &&
  (List.range 512).all (fun m => coeff a n m-coeff b n m == if m ∈ cornerEdges then 1 else 0)
set_option maxRecDepth 8000 in
theorem free_prediction :
    let d := 14
    let w := step d (seed d)
    let v := step d w
    let g := proj d v
    let b := conditional d w v
    let c := repair d b v
    let target := step d v
    let p := step d g
    let h := step d b
    let j := step d c
    proj d b=proj d v ∧ proj d c=proj d v ∧
    omitted d v g 3 ∧ omitted d v b 5 ∧
    first d target p 34 6 2 ∧ first d target p 130 8 38 ∧ first d target p 170 10 16 ∧
    first d target h 34 8 2 ∧ first d target h 130 10 118 ∧ first d target h 170 12 16 ∧
    first d target j 34 10 66 ∧ first d target j 130 10 102 ∧ first d target j 170 14 684 := by
  native_decide
-- Dense coefficient arithmetic; these lemmas connect the exact full-degree
-- array test with polynomial evaluation for every real t.
def add : List Int → List Int → List Int
  | [],b => b | a,[] => a | a::as,b::bs => (a+b)::add as bs
def scale (n : Int) (a : List Int) := a.map (n*·)
def mul : List Int → List Int → List Int
  | [],_ => []
  | a::as,b => add (scale a b) (0::mul as b)
open Hidden31 (poly)
theorem eval_add (a b : List Int) (t : ℝ) : poly (add a b) t=poly a t+poly b t := by
  induction a generalizing b with
  | nil => simp [add,poly]
  | cons i l ih =>
    cases b with
    | nil => simp [add,poly]
    | cons j k => simp [add,poly,ih]; ring
theorem eval_scale (x : Int) (b : List Int) (t : ℝ) :
    poly (scale x b) t=x*poly b t := by
  induction b with
  | nil => simp [scale,poly]
  | cons i l ih =>
    change ((x*i:Int):ℝ)+t*poly (scale x l) t= x*(i+t*poly l t)
    rw [ih,Int.cast_mul]; ring
theorem eval_mul (a b : List Int) (t : ℝ) : poly (mul a b) t=poly a t*poly b t := by
  induction a with
  | nil => simp [mul,poly]
  | cons i l ih =>
    simp only [mul,eval_add,eval_scale,poly,Int.cast_zero,zero_add,ih]
    ring
def direct := step 63 (step 63 (step 63 (seed 63)))
def reduced := step 63 (proj 63 (step 63 (step 63 (seed 63))))
def rawGap (m : Nat) := add (mul (row 63 direct m) (row 63 reduced 0))
    (scale (-1) (mul (row 63 reduced m) (row 63 direct 0)))
def pref := ([1,0,-4,0,6,0,-4,0,1] : List Int)
def zeros : Nat → List Int → List Int | 0,l => l | n+1,l => 0::zeros n l
theorem eval_zeros (n : Nat) (l : List Int) (t : ℝ) : poly (zeros n l) t=t^n*poly l t := by
  induction n with
  | zero => simp [zeros]
  | succ n ih => simp [zeros,poly,ih,pow_succ]; ring
theorem eval_pref (t : ℝ) : poly pref t=(1-t^2)^4 := by simp [pref,poly]; ring
def quotient (m p : Nat) : List Int := Id.run do
  let rowA := (rawGap m).toArray
  let mut v : Array Int := #[]
  for i in List.range (119-p) do
    let atShift (k : Nat) := if i<k then 0 else v[i-k]!
    v := v.push (rowA[i+p]!+4*atShift 2-6*atShift 4+4*atShift 6-atShift 8)
  return v.toList
def ok (m p : Nat) (c : Int) : Prop :=
  rawGap m = zeros p (mul pref (quotient m p)) ∧ (quotient m p).head?=some c ∧
  ∀ j ∈ quotient m p, (0:Int)≤j
set_option maxRecDepth 8000 in
theorem factors : ok 34 6 2 ∧ ok 130 8 38 ∧ ok 170 10 16 := by
  unfold ok; native_decide
theorem eval_nonneg (l : List Int) (h : ∀ i ∈ l, (0:Int)≤i) (t : ℝ) (ht : 0≤t) :
    0≤poly l t := by
  induction l with
  | nil => simp [poly]
  | cons i s ih =>
    have hi : (0:Int)≤i := h i (by simp)
    exact add_nonneg (Int.cast_nonneg.mpr hi) (mul_nonneg ht (ih (fun j hj => h j (by simp [hj]))))
theorem eval_pos (l : List Int) (c : Int) (hf : l.head?=some c)
    (hc : 0<c) (h : ∀ i ∈ l, (0:Int)≤i) (t : ℝ) (ht : 0≤t) : 0<poly l t := by
  cases l with
  | nil => simp at hf
  | cons a b =>
    have ha : a=c := by simpa using hf
    subst a
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr hc)
      (mul_nonneg ht (eval_nonneg b (fun j hj => h j (by simp [hj])) t ht))
theorem strict_gap (m p : Nat) (c : Int) (h : ok m p c) (hc : 0<c)
    (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    poly (row 63 reduced m) t * poly (row 63 direct 0) t <
    poly (row 63 direct m) t * poly (row 63 reduced 0) t := by
  obtain ⟨he,hh,hr⟩ := h
  have he' := congrArg (fun l => poly l t) he
  simp only [rawGap,eval_add,eval_scale,eval_mul,Int.cast_neg,Int.cast_one,
    neg_one_mul,eval_zeros,eval_pref] at he'
  have v := eval_pos _ c hh hc hr t ht.le
  have pos : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht1) (show 0<1+t by linarith)]
  have cross := mul_pos (pow_pos ht p) (mul_pos (pow_pos pos 4) v)
  linarith
end Center33


