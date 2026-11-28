import Bands34
import Old37
import Mathlib.Data.List.Permutation
namespace Hankel37
abbrev Vec := Array Int
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn fun i : Fin n => f i
def pmul (a b : Vec) : Vec := tab 6 fun n =>
 ((List.range (n+1)).map fun k => a.getD k 0 * b.getD (n-k) 0).sum
def series (p q : Vec) : Vec := Id.run do
 let mut a:=#[]
 for n in List.range 15 do
   let old:=a
   let prev:=((List.range (min n (q.size-1))).map fun k => q[k+1]! * old[n-k-1]!).sum
   a:=a.push (p.getD n 0-prev)
 return a
def mult (a b : Vec) : Vec := tab (a.size+b.size) fun n =>
 ((List.range (n+1)).map fun k => a.getD k 0*b.getD (n-k) 0).sum
def d : Vec := #[1,-3,-3,1]
def polys : Array Vec :=
 let d2:=mult d d
 #[series #[1,-1] d,series #[0,2,28,-10,-4] d2,
   series (Numerator36.numerator.map (fun r => r.toList.sum)) (mult (mult d2 d) #[1,-1]),
   Coefficients37.actual.map (fun r => r.toList.sum)]
def entries := tab 15 fun n => polys.map fun row => row[n]!
def determinant (r c : List Nat) : Vec :=
 let perms := c.permutations
 perms.foldl (fun acc p =>
   let inv:=((p.enum.bind fun (i,j) => (p.drop (i+1)).filter fun k => k<j).length)
   let sign : Int:=(-1)^inv
   let term:=(r.zip p).foldl (fun f (i,j) => pmul f entries[6+i+j]!) #[sign]
   tab 6 (fun i => acc[i]!+term[i]!)) (Array.mkArray 6 0)
def fives := List.range 5
theorem fifth : determinant fives fives=#[0,0,0,0,0,131072] := by native_decide
-- A previously unknown epsilon^4 or epsilon^5 entry would only contribute via
-- these constant or linear cofactor coefficients. Two unknown entries cost epsilon^8.
theorem cofactors : fives.all (fun i => fives.all (fun j =>
  let d:=determinant (fives.erase i) (fives.erase j)
  d[0]! == 0 && d[1]! == 0))=true := by native_decide
end Hankel37

