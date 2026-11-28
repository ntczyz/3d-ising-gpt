import Numerator36
import Coefficients37
import Old37Data
namespace Old37
abbrev Pol := Array (Array Int)
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn fun i : Fin n => f i
def zero : Pol := #[]
def c (v : Int) : Pol := #[#[v]]
def x : Pol := #[#[0,1]]
def U : Pol := #[#[1],#[0,-1]]
def D : Pol := #[#[1],#[-1,-2],#[0,-1,-2],#[0,0,0,1]]
def N₁ : Pol := #[#[],#[0,2],#[0,20,8],#[0,2,-8,-4],#[0,0,0,-4]]
def val (a : Pol) (i j : Nat) := (a.getD i #[]).getD j 0
def width (p : Pol) := p.foldl (fun m row => max m row.size) 0
def add (a b : Pol) : Pol := tab (max a.size b.size) fun i =>
 tab (max (a.getD i #[]).size (b.getD i #[]).size) fun j => val a i j+val b i j
def mul (a b : Pol) : Pol := Id.run do
 let w:=width a+width b
 let mut out:=Array.mkArray (a.size+b.size) (Array.mkArray w (0:Int))
 for i in List.range a.size do
  for j in List.range (a[i]!).size do
   let v:=val a i j
   if v != 0 then
    for k in List.range b.size do
     let mut row:=out[i+k]!
     for l in List.range (b[k]!).size do row:=row.modify (j+l) (·+v*val b k l)
     out:=out.set! (i+k) row
 return out
def equal (a b : Pol) := (List.range (max a.size b.size)).all fun i =>
 (List.range (max (a.getD i #[]).size (b.getD i #[]).size)).all fun j => val a i j==val b i j
local infixl:65 " ⊞ " => add
local infixl:70 " ⊠ " => mul
def pow (a : Pol) (n : Nat) : Pol := n.rec (c 1) (fun _ v => mul v a)
def S := x ⊠ x ⊠ pow (c 1 ⊞ x) 2
def O := #[S ⊠ U,S ⊠ N₁,Old37Data.old2,Old37Data.old3]
def A := #[S ⊠ D,Old37Data.den1,Old37Data.den2,Old37Data.den3]
def P := #[S ⊠ U,Old37Data.num1,Old37Data.num2,Old37Data.num3]
-- Physical functions at relative t^4 and t^6 split into an old-root part
-- and the principal parts at 1-xz=0; S=x²(1+x)² clears the x denominators.
def hidden : Bool :=
 let H : Pol := #[#[0,0,8,8]]
 let C₃ : Pol := #[#[0,32,64,32]]
 let C₂ : Pol := #[#[0,-56,-192,-136]]
 let C₁ : Pol := #[#[0,24,128,336]]
 equal (S ⊠ Numerator36.numerator) (U ⊠ O[2]! ⊞ H ⊠ pow D 3) &&
 equal (S ⊠ Coefficients37.numerator)
   (pow U 3 ⊠ O[3]! ⊞ pow D 4 ⊠ (C₃ ⊞ C₂ ⊠ U ⊞ C₁ ⊠ pow U 2))
theorem physical_split : hidden=true := by native_decide
-- Polynomial numerator data only through width 5; all higher coefficients
-- obey this same cubic over the ring of temperature jets, epsilon^4=0.
def cubic (n : Nat) := equal
 ((List.range n).foldl (fun acc k => acc ⊞ A[k+1]! ⊠ O[n-k-1]! ⊠ pow D k)
    (S ⊠ O[n]!))
 (S ⊠ P[n]! ⊠ pow D n)
theorem deformed : (List.range 3).all (fun i => cubic (i+1))=true ∧
    (A.all fun a => (a.toList.drop 4).all fun r => r.all (·==0))=true ∧ (P.all fun a => (a.toList.drop 6).all fun r => r.all (·==0))=true := by native_decide
end Old37

