import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TetraParam22
def bits (s : Nat) := ((List.range 6).filter s.testBit).length
def orders := [7,25,42,52]
def transitions (s m : Nat) := ((List.range 64).filter (fun u => u &&& m == u)).filterMap
  (fun u =>
    let old:=s &&& m
    let k:=bits old+bits u
    if k%2==0 then some ((s ^^^ old) ^^^ u,if k==2 then 25 else if k==4 then 5 else if k==6 then 1 else 0)
    else none)
def hist (src dst : Nat) (seq : List Nat) := Id.run do
  let mut paths:=#[(src,0)]
  for m in seq do
    let mut next:=#[]
    for (s,k) in paths do
      for (v,j) in transitions s m do next:=next.push (v,k+j)
    paths:=next
  let mut acc:=Array.mkArray 101 (0:Int)
  for (s,k) in paths do
    if s==dst then acc:=acc.set! k (acc[k]!+1)
  return acc
def delta (s e : Nat) :=
  (hist s e orders).zipWith (hist s e orders.reverse) (·-·)
def terms (l : List (Nat × Int)) :=
  l.foldl (fun r (i,n) => r.set! i n) (Array.mkArray 101 (0:Int))
theorem witnesses : delta 0 3=terms [(100,1),(80,-1),(75,2),(60,1),(55,-3),(50,1),(25,-1)] ∧
    delta 1 11=terms [(100,1),(75,1),(60,-1),(55,1),(50,-1),(40,1),(35,-2)] := by native_decide

def P (a b : ℝ) := a^3-a^2*b+2*a^2+a*b^2-3*a*b+a-1
def Q (a b : ℝ) := a^3+a^2-a*b^2+a*b-a+b^3-2*b^2

noncomputable def tune (a : ℝ) := (a+3+(a+1)*Real.sqrt ((4-3*a)/a))/2
theorem tunedFirst (a : ℝ) (ha : 0<a) (h1 : a<1) : P a (tune a)=0 := by
  let u:=Real.sqrt ((4-3*a)/a)
  have hu : u^2=(4-3*a)/a := Real.sq_sqrt (div_nonneg (by linarith) ha.le)
  have hrel := (eq_div_iff ha.ne').mp hu
  have ident : 4*P a (tune a)=(a+1)^2*(a*u^2+3*a-4) := by dsimp [P,tune,u]; ring
  have hzero : a*u^2+3*a-4=0 := by linarith [mul_comm a (u^2)]
  rw [hzero,mul_zero] at ident
  linarith

def U (a b : ℝ) := a^5-a^4-a^3*b^2+2*a^3*b+a^2*b^2-a^2*b-a^2+a*b^2-3*a*b-a+1
def V (a b : ℝ) := a^2*(a^2*b-3*a^2-a*b+2*a-b+4)
theorem bezout (a b : ℝ) : U a b*P a b+V a b*Q a b=(a-1)^5*(a+1)^3 := by
  unfold U V P Q
  ring
theorem incompatible (a b : ℝ) (ha : 0<a) (h1 : a<1) :
    ¬ (a*P a b=0 ∧ a*Q a b=0) := by
  rintro ⟨p,q⟩
  have h:=bezout a b
  rw [(mul_eq_zero.mp p).resolve_left ha.ne',(mul_eq_zero.mp q).resolve_left ha.ne',
      mul_zero,mul_zero,add_zero] at h
  exact (mul_ne_zero (pow_ne_zero _ (by linarith : a-1≠0))
    (pow_ne_zero _ (by linarith : a+1≠0))) h.symm
end TetraParam22

