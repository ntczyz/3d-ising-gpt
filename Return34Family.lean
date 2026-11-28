import Return34
namespace Return34Family
-- Scale each internal step by t², and the entry and exit steps by t³.
-- Only six series coefficients are needed, independently of return length.
def tab (f : Nat → Nat → Int) := Array.ofFn fun i : Fin (6*512) => f (i.val/512) (i.val%512)
def atC (w : Array Int) (k m : Nat) := w[k*512+m]!
def allowed (fam s : Nat) := Return34.inQ s &&
  (match fam with | 0 => true | 1 => Hidden31.sourceSize s == 2 | _ => Return34.least s == 3) &&
  (Hidden31.sourceSize s % 2 == 0)
def init (fam : Nat) := tab fun k m => if allowed fam m then Return34.entry m 0 (k+3) else 0
def bond (v : Array Int) (e : Nat) := tab fun k m => atC v k m+
  (if k=0 then 0 else atC v (k-1) (m ^^^ e))
def advance (fam : Nat) (w : Array Int) : Array Int × Array Int :=
  let h := Hidden31.edges.foldl bond w
  let out := Array.ofFn fun k : Fin 5 => atC h (k.val+1) 34
  (out,tab fun k m => if allowed fam m && Hidden31.sourceSize m ≤ k+2
    then atC h (k+2-Hidden31.sourceSize m) m else 0)
def coeffs (fam : Nat) := Id.run do
  let mut w := init fam
  let mut o : Array (Array Int) := #[]
  for _ in List.range 10 do
    let (a,b) := advance fam w
    o := o.push a
    w := b
  return o
def check := Id.run do
  let all := coeffs 0
  let pair := coeffs 1
  let near := coeffs 2
  for n in List.range 10 do
    let j : Int := n+1
    let a := all[n]!
    let p := pair[n]!
    let e := near[n]!
    for k in List.range 3 do
      if a[k]!-e[k]! != (if k=2 then 8*j^2+10*j-2 else 0) then return false
    for k in List.range 5 do
      if a[k]!-p[k]! != (if k=4 then (if n=0 then 44 else 36*j+14) else 0) then return false
  return true
theorem ten_lengths : check=true := by native_decide
-- At t=0 the scaled internal transfer is exactly the projection onto the two-source states.
theorem constant_step : ∀ s ∈ Return34.reps, Return34.inQ s=true →
    ∀ r ∈ Return34.reps, Return34.inQ r=true →
    Return34.entry s r 2=(if s=r ∧ Hidden31.sourceSize s=2 then 1 else 0) := by
  native_decide
def delta (f : Nat → Int) (n : Nat) := f (n+1)-f n
theorem finite_difference_unique (m : Nat) (f : Nat → Int)
    (samples : ∀ n<m, f n=0) (ann : ∀ n, (delta^[m] f) n=0) : ∀ n,f n=0 := by
  induction m generalizing f with
  | zero => simpa using ann
  | succ m ih =>
    have h : ∀ n, delta f n=0 := by
      apply ih
      · intro n hn
        unfold delta
        rw [samples _ (by omega),samples _ (by omega),sub_self]
      · intro n
        exact ann n
    intro n
    induction n with
    | zero => exact samples _ (by omega)
    | succ n hrec => have hz := h n; unfold delta at hz; omega
end Return34Family

