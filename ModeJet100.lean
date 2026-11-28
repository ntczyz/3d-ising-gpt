import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ModeJet100
def C (m d : ℕ) := Nat.choose (d+m) m
theorem step (m d : ℕ) : C (m+1) d*(m+1)=(d+m+1)*C m d := by
 unfold C
 rw [←Nat.add_assoc]
 exact (Nat.succ_mul_choose_eq (d+m) m).symm
-- Positive and negative axial lengths may each be distributed over m+1 gaps.
theorem gap_count (m d k : ℕ) : C m (d+k)≤C m d*C m k := by
 induction m with
 | zero => simp [C]
 | succ m ih =>
  have hi : (d+k+m+1)*(m+1) ≤ (d+m+1)*(k+m+1) := by nlinarith
  have hp : 0<(m+1)*(m+1) := Nat.mul_pos (by omega) (by omega)
  apply (mul_le_mul_right hp).mp
  calc
   _ = (C (m+1) (d+k)*(m+1))*(m+1) := by ring
   _ = ((d+k+m+1)*(m+1))*C m (d+k) := by rw [step]; ring
   _ ≤ ((d+m+1)*(k+m+1))*(C m d*C m k) := Nat.mul_le_mul hi ih
   _ = (C (m+1) d*(m+1))*(C (m+1) k*(m+1)) := by rw [step,step]; ring
   _ = _ := by ring
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i.val)
def sites := List.range 9
def adj (i j : Nat) := i<9 ∧ j<9 ∧
 ((i/3=j/3 ∧ (i+1=j ∨ j+1=i)) ∨ i+3=j ∨ j+3=i)
instance (i j : Nat) : Decidable (adj i j) := by unfold adj; infer_instance
def edges := sites.bind fun i => (sites.filter fun j => i<j && decide (adj i j)).map fun j => 2^i+2^j
def pop (s : Nat) := (sites.filter fun i => s.testBit i).length
def masks (n : Nat) := (List.range 512).filter fun s => pop s=n
def horizontal := Id.run do
 let mut h:=tab 5 fun d => tab 512 fun s => (if d=0 ∧ s=0 then 1 else 0:Int)
 for e in edges do
  let old:=h
  h:=tab 5 fun d => tab 512 fun s => (old[d]!)[s]! + (if d=0 then 0 else (old[d-1]!)[s ^^^ e]!)
 return h
def raw (d s : Nat) := (horizontal[d]!)[s]!
def gCoef (d s : Nat) := raw d s - (if d=4 then raw 4 0*raw 0 s else 0)
def ends : Nat → Nat → Nat → Nat → Nat
 | 0,i,j,_ => if i=j then 1 else 0
 | d+1,i,j,seen => ((sites.filter fun k => decide (adj i k) && !(seen.testBit k)).map
   fun k => ends d k j (seen ||| 2^k)).sum
def auditG := sites.all fun i => sites.all fun j => (List.range 5).all fun d =>
 gCoef d ((2^i) ^^^ (2^j)) == (ends d i j (2^i):Int)
theorem planar_equals_saw_through_four : auditG=true := by native_decide
def J1 (i j : Nat) := ((masks 2).map fun t => raw 1 t*raw 0 (t ^^^ (2^i) ^^^ (2^j))).sum
def J2 (i j : Nat) :=
 ((masks 2).map fun t => raw 2 t*raw 0 (t ^^^ (2^i) ^^^ (2^j))+
   raw 1 t*raw 1 (t ^^^ (2^i) ^^^ (2^j))).sum-
 (if i=j then ((masks 2).map fun t => (raw 1 t)^2).sum else 0)
def W2 (i j : Nat) :=
 ((masks 3).map fun t => raw 1 (t ^^^ (2^i))*raw 1 (t ^^^ (2^j))).sum -
 (if i=j then ((masks 2).map fun t => (raw 1 t)^2).sum else 0)
def leg (i j : Nat) : Int := if adj i j then 1 else 0
def audit := sites.all fun i => sites.all fun j =>
  (J1 i j == leg i j) &&
  (J2 i j == 3*((sites.map fun k => leg i k*leg k j).sum - (if i=j then (sites.map fun k => leg i k).sum else 0))) &&
  (W2 i j == (sites.map fun k => leg i k*leg k j).sum -
   (if i=j then 2*(sites.map fun k => leg i k).sum else 0))
theorem cap_and_bulk : audit=true := by native_decide
theorem fourth_log (e : ℚ) :
 (e^4-10*e^2+4)-e*(e^3-7*e)-(e^2-4)^2/2+e^2*(e^2-4)-e^4/4 =
  e^4/4-3*e^2-4 := by ring
-- Weighted ℓ¹ proof on the independent axial circle |q|=ρ.
set_option maxHeartbeats 1000000 in
theorem axis_circle (t ρ : ℝ) (ht : 0≤t) (st : t≤1/128) (hr : 0≤ρ) (sr : ρ≤1/32) :
 let M:=1+1024*t^2
 let u:=M*ρ
 let a:=(1+u)/(1-u)
 let b:=4*t*M*a
 let e:=8*t*M/(1-u)^2
 0<1-u ∧ 0<1-b ∧ a*b^2/(1-b)≤M-1 ∧ 0<1-e ∧ M/(1-e)≤1+100*t := by
 dsimp only
 set m:=1+1024*t^2 with hm
 have m0 : 0≤m := by dsimp [m]; positivity
 have m1 : m≤1+8*t := by dsimp [m]; nlinarith only [mul_le_mul_of_nonneg_right st ht]
 have m2 : m≤2 := by linarith
 set u:=m*ρ
 have u0 : 0≤u := mul_nonneg m0 hr
 have u1 : u≤1/16 := by calc
  _ ≤ 2*(1/32) := mul_le_mul m2 sr hr (by norm_num)
  _ = _ := by norm_num
 have up : 0<1-u := by linarith
 set a:=(1+u)/(1-u)
 have a0 : 0≤a := div_nonneg (by linarith) up.le
 have a2 : a≤2 := (div_le_iff up).2 (by linarith)
 set b:=4*t*m*a
 have b0 : 0≤b := by dsimp [b]; positivity
 have b16 : b≤16*t := by
  have x:=mul_le_mul_of_nonneg_left (mul_le_mul m2 a2 a0 (by norm_num)) (show 0≤4*t by positivity)
  dsimp [b]; linarith only [x]
 have bp : 0<1-b := by linarith
 have budget : a*b^2/(1-b) ≤ m-1 := by
  apply (div_le_iff bp).2
  have bnd:=mul_le_mul a2 (pow_le_pow_left b0 b16 2) (sq_nonneg b) (by norm_num : (0:ℝ)≤2)
  have hh:=mul_le_mul_of_nonneg_right (show b≤1/8 by linarith) (sq_nonneg t)
  rw [hm]
  nlinarith only [hh,bnd,sq_nonneg t]
 set e:=8*t*m/(1-u)^2
 have den : 1/2 ≤ (1-u)^2 := by nlinarith [sq_nonneg u]
 have e32 : e≤32*t := by
  apply (div_le_iff (sq_pos_of_pos up)).2
  have w:=mul_le_mul_of_nonneg_left m2 ht
  have hh:=mul_le_mul_of_nonneg_left den (show 0≤32*t by positivity)
  linarith only [w,hh]
 have ep : 0<1-e := by linarith only [e32,st]
 refine ⟨up,bp,budget,ep,(div_le_iff ep).2 ?_⟩
 have step:=mul_le_mul_of_nonneg_left e32 (show 0≤1+100*t by linarith)
 nlinarith only [step,m1,mul_le_mul_of_nonneg_right st ht,ht]
end ModeJet100







