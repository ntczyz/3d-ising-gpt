import Jet37
import Jet37Data
namespace Jet37Families
open Jet36
open Jet37Data (Spec)
abbrev Key := Int × Spec × Spec
def s (w : Word) : Spec := (w.head!.1,w.tail!)
def target (w : Word) : Int := (w.map Prod.snd).sum
def items : List (Int × Terms × Terms) :=
 let (u,g):=Jet37.solve
 [(2,u[0]!,u[6]!),(2,u[1]!,u[5]!),(2,u[2]!,u[4]!),(1,u[3]!,u[3]!),
  (-2,g[0]!,g[2]!),(-1,g[1]!,g[1]!),(-2,g[3]!,g[5]!),(-1,g[4]!,g[4]!)]
def contributions := items.bind fun (f,a,b) => a.bind fun (p,u) =>
  b.map fun (q,v) => (f*u*v,target p,target q,s p,s q)
def lex : List Step → List Step → Bool
 | [],_ => false
 | _::_,[] => true
 | x::xs,y::ys => if x.1!=y.1 then x.1>y.1 else if x.2!=y.2 then x.2>y.2 else lex xs ys
def canon (d : Int) (a b : Spec) : Key := if (if a.1!=b.1 then decide (a.1>b.1) else lex a.2 b.2) then (d,b,a) else (d,a,b)
def quantities : List (Key × Int) := contributions.foldl (fun acc (c,d,_,a,b) =>
 let k:=canon d a b
 let t:=(acc.lookup k).getD 0
 (k,t+c)::(acc.filter fun v => v.1!=k)) []
def expected := Jet37Data.terms.map fun (c,d,a,b) => (canon d a b,c)
def equals : Bool :=
 let ns:=quantities.filter (fun p => p.2!=0)
 contributions.all (fun (_,d,e,_,_) => d==e) &&
 expected.length==2315 && ns.length==2315 && expected.eraseDups.length==2315 &&
 ns.all (fun p => expected.contains p)
theorem exact_signed_families : equals=true := by native_decide
def budget (s : Spec) := s.1+(s.2.map Prod.fst).sum
theorem bounded_degree :
  (Jet37Data.terms.all (fun (_,d,a,b) => budget a+budget b≤6 && d.natAbs≤2))=true ∧
  (List.range 7).map (fun k => (Jet37Data.terms.filter (fun (_,_,a,b) => budget a+budget b==k)).length)
   =[0,2,9,67,282,760,1195] := by native_decide
end Jet37Families

