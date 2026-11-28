import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace HamiltonWindow22
noncomputable def path (t : ℝ) : Nat → (ℝ → ℝ → ℝ)
  | 0 => fun a b => 1+t*a*b
  | n+1 => fun a b => (path t n a 1*(1+t*b)+path t n a (-1)*(1-t*b))/2

theorem pathGap (t a b : ℝ) (n : Nat) : path t n a b = 1+t^(n+1)*a*b := by
  induction n generalizing a b with
  | zero => simp [path]
  | succ n ih => simp only [path, ih]; rw [pow_succ t (n+1)]; ring

def cycles : List (List Nat) :=
 [[0,3,4,13,22,23,5,8,6,15,9,12,21,24,25,7,16,10,19,1,2,11,14,17,26,20,18],
  [0,9,10,13,16,17,11,20,23,21,3,6,7,1,4,5,14,12,15,24,18,19,22,25,26,8,2],
  [0,1,10,11,9,18,21,22,4,7,8,17,15,16,25,19,20,2,5,3,12,13,14,23,26,24,6]]
def arcs (a : List Nat) := a.zip (a.drop 1 ++ a.take 1)
def legal (p : Nat × Nat) :=
  let i:=p.1
  let x:=i/9
  let y:=(i/3)%3
  let z:=i%3
  [9*((x+1)%3)+3*y+z,9*x+3*((y+1)%3)+z,9*x+3*y+((z+1)%3)].contains p.2

theorem decomposition : cycles.all (fun a =>
    a.length==27 && (List.range 27).all a.contains && (arcs a).all legal) &&
    (cycles.bind arcs).eraseDups.length==81 := by native_decide

def gaps (a w : List Nat) : List (Nat × Nat × Nat) :=
  let marks := a.enum.filter (fun (_,v) => w.contains v)
  (marks.zip (marks.drop 1++marks.take 1)).map (fun ((l,x),(r,y)) =>
    (w.indexOf x,w.indexOf y, if r>l then r-l else r+a.length-l))
def spectrum (start : Nat) : List Int := Id.run do
  let w:=(cycles.head!.drop start).take 4
  let mut states : Array (Nat × Nat) := #[(0,0)]
  for (i,j,d) in cycles.bind (fun a => gaps a w) do
    let old:=states
    for (m,k) in old do states:=states.push ((m ^^^ 2^i) ^^^ 2^j,k+d)
  let mut hist:=Array.mkArray 82 (0:Int)
  for (m,k) in states do
    if m==0 then hist:=hist.set! k (hist[k]!+1)
  return hist.toList

def plus : List Int → List Int → List Int
  | [],b => b
  | a,[] => a
  | x::a,y::b => (x+y)::plus a b
def oneMinus (p : List Int) := plus p (0::p.map Neg.neg)
def val (t : ℝ) : List Int → ℝ
  | [] => 0
  | x::r => x+t*val t r

theorem valPlus (t : ℝ) (a b : List Int) : val t (plus a b)=val t a+val t b := by
  induction a generalizing b with
  | nil => simp [plus,val]
  | cons x a ih =>
    cases b with
    | nil => simp [plus,val]
    | cons y b => simp [plus,val,ih]; ring
theorem valNeg (t : ℝ) (a : List Int) : val t (a.map Neg.neg) = -val t a := by
  induction a with
  | nil => simp [val]
  | cons x a ih => simp [val,ih]; ring

theorem valOneMinus (t : ℝ) (a : List Int) : val t (oneMinus a)=(1-t)*val t a := by
  simp [oneMinus,valPlus,val,valNeg]; ring

def residual : List Int :=
  [0,0,0,2,5,10,13,16,18,20,22,24,28,36,45,55,64,72,75,74,75,80,89,92,93,94,
   100,107,114,116,114,108,104,100,103,106,110,113,114,113,113,114,113,110,106,
   103,100,104,108,114,116,114,107,100,94,93,92,89,80,75,74,75,72,64,55,45,36,28,
   24,22,20,18,16,13,10,5,2,0,0,0]
theorem factorization : spectrum 16 = plus (spectrum 4) (oneMinus (oneMinus residual)) := by
  native_decide
theorem firstModes : (spectrum 4).take 7 = [1,0,0,0,0,0,4] ∧
   (spectrum 16).take 7 = [1,0,0,2,1,2,2] := by native_decide

theorem valNonneg (t : ℝ) (ht : 0≤t) (p : List Int)
    (hp : ∀ k∈p, 0≤k) : 0≤val t p := by
  induction p with
  | nil => simp [val]
  | cons x xs ih =>
    have hx : 0≤(x:ℝ) := Int.cast_nonneg.mpr (hp x (by simp))
    have hy := ih (fun k h => hp k (List.mem_cons_of_mem x h))
    exact add_nonneg hx (mul_nonneg ht hy)

theorem orderAllK (t : ℝ) (ht : 0<t) (h1 : t<1) : val t (spectrum 4)<val t (spectrum 16) := by
  have shape : residual=0::0::0::2::residual.drop 4 := by native_decide
  have hpos : 0<val t residual := by
    conv_rhs => rw [shape]
    simp only [val,Int.cast_zero,zero_add,Int.cast_ofNat]
    positivity
  rw [factorization,valPlus,valOneMinus,valOneMinus]
  have h : 0<1-t := by linarith
  linarith only [mul_pos h (mul_pos h hpos)]
end HamiltonWindow22




namespace HamiltonWindow22
theorem tripleEquality (a b c : ℝ) :
    (1+a)*(1+b)*(1+c)+(1-a)*(1-b)*(1-c)=2*(1+a*b+a*c+b*c) := by ring
theorem bridge (p q a b : ℝ) :
    (1+p*a)*(1+q*b) - (1-p*a)*(1-q*b) = 2*(p*a+q*b) := by ring

theorem oppositeBound (p q : ℝ) (hp : 0≤p) (hq : 0≤q) (h : p<1) (j : q<1) :
    |(p-q)/(1-p*q)| ≤ (p+q)/(1+p*q) := by
  have hprod : p*q<1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right h.le hq) (by simpa using j)
  have d : 0<1-p*q := sub_pos.mpr hprod
  have e : 0<1+p*q := by positivity
  rw [abs_le]
  constructor
  · rw [← neg_div]
    apply (div_le_div_iff e d).2
    nlinarith [mul_nonneg hp (mul_nonneg (by linarith : 0≤1-q) (by linarith : 0≤1+q))]
  · apply (div_le_div_iff d e).2
    nlinarith [mul_nonneg hq (mul_nonneg (by linarith : 0≤1-p) (by linarith : 0≤1+p))]

theorem distanceBound (p q s : ℝ) (hp : 0≤p) (hq : 0≤q)
    (ps : p≤s) (qs : q≤s) (h : s<1) : (p+q)/(1+p*q) ≤ 2*s/(1+s^2) := by
  have hs : 0≤s := hp.trans ps
  have q1 : q≤1 := qs.trans h.le
  have p1 : p≤1 := ps.trans h.le
  have k : 0≤1-q*s := by nlinarith [mul_le_mul_of_nonneg_right q1 hs]
  have j : 0≤1-p*s := by nlinarith [mul_le_mul_of_nonneg_right p1 hs]
  apply (div_le_div_iff (by positivity) (by positivity)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr ps) k,mul_nonneg (sub_nonneg.mpr qs) j]
end HamiltonWindow22
