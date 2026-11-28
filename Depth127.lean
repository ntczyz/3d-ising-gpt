import Obstruction40
namespace Depth127
open Obstruction40
def edges : List (Nat × Nat) := [(0,3),(1,4),(2,5),(0,1),(1,2),(3,4),(4,5)]
def within (s : Nat) := (edges.filter fun e => s.testBit e.1 == s.testBit e.2).length
def agreement (s t : Nat) := ((List.range 6).filter fun i => s.testBit i == t.testBit i).length
def exponent (u v : Nat) := within u + within v + agreement u v
def monom (n : Nat) : P := List.replicate n 0 ++ [1]
def total (ps : List P) := ps.foldr plus []
def amp (i j : Nat) : P := total ((List.range 64).map fun u => monom (exponent u (i+8*j)))
def signed (k : Nat) : Int := if (((List.range 3).filter k.testBit).length+1)%2=0 then 1 else -1
def response : P := total ((List.range 8).map fun k =>
   (times (amp 0 k) (amp (k ^^^ 2) 3)).map (fun b => signed k * b))
def coeff : P := [0,0,0,0,0,0,0,0,0,1,1,0,7,-1,-36,-17,50,41,-10,-28,-46,-14,60,42,-24,-33,-15,4,15,7,0,-1,-2,-1]
theorem count : response = coeff := by native_decide

theorem eval_monom (a : ℝ) (n : Nat) : val a (monom n)=a^n := by
  induction n with
  | zero => simp [monom,val]
  | succ n ih =>
    change val a (0::monom n) = _
    simp [val,ih,pow_succ,mul_comm]
theorem eval_total (a : ℝ) (ps : List P) : val a (total ps) = (ps.map (val a)).sum := by
  induction ps with
  | nil => simp [total,val]
  | cons p ps ih => simp [total,List.foldr,val_plus,total] at *; exact ih
def A (a : ℝ) (i j : Nat) := ((List.range 64).map fun u => a^(exponent u (i+8*j))).sum
theorem physical (a : ℝ) :
    val a response = ((List.range 8).map fun k =>
      (signed k : ℝ)*A a 0 k*A a (k ^^^ 2) 3).sum := by
  have ha (i j : Nat) : val a (amp i j)=A a i j := by
    simp [amp,eval_total,List.map_map,Function.comp_def,eval_monom,A]
  simp [response,eval_total,List.map_map,Function.comp_def,val_scale,val_times,ha,mul_assoc]

def posPoly (u : ℝ) := u^10+10*u^9+49*u^8+152*u^7+326*u^6+499*u^5+546*u^4+420*u^3+224*u^2+80*u+16
theorem factor (a : ℝ) : val a response =
    -(a^9*(a-1)^5*(a+1)^7*(a^2+1)*posPoly (a-1)) := by
  rw [count]
  norm_num [coeff,val,posPoly]; ring
theorem fails (a : ℝ) (h : 1<a) : val a response < 0 := by
  rw [factor]
  unfold posPoly
  have : 0<a-1 := by linarith
  have : 0<a := by linarith
  apply neg_lt_zero.mpr
  positivity
end Depth127

