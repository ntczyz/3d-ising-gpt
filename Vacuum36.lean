import Bands34
namespace Vacuum36
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i.val)
def bonds (w : Nat) : List Nat :=
  (List.range w).map (fun i => 3*2^(2*i)) ++
  (List.range (2*w-2)).map (fun i => 5*2^i)
def box (w depth : Nat) : Array Nat := Id.run do
  let n:=4^w
  let sz := tab n fun s => ((List.range (2*w)).filter fun i => s.testBit i).length
  let mut a:=tab n fun s => tab 9 fun d => if s=0 ∧ d=0 then 1 else 0
  for l in List.range depth do
    for e in bonds w do
      let p:=a
      a:= tab n fun s => tab 9 fun d => (p[s]!)[d]! + (if d>0 then (p[s ^^^ e]!)[d-1]! else 0)
    if l+1<depth then
      let p:=a
      a:=tab n fun s => tab 9 fun d => if sz[s]!≤d then (p[s]!)[d-sz[s]!]! else 0
  return a[0]!
def measured (w : Nat) : List (List Nat) := [3,6].map fun l =>
  let a:=box w l
  [a[4]!,a[6]!,a[8]!]
theorem boxes : (List.range 4).map (fun i => measured (i+1)) =
  [[[2,1,0],[5,4,9]],[[11,36,99],[26,96,531]],
   [[20,78,402],[47,204,1818]],[[29,120,793],[68,312,3562]]] := by native_decide
-- For formal series 1+a t^4+b t^6+c t^8+..., twice the order-eight
-- coefficient of its logarithm is additive under multiplication.
theorem log_add (a b c d : ℚ) :
  2*(c+d+a*b)-(a+b)^2=(2*c-a^2)+(2*d-b^2) := by ring
theorem two_source (w : ℚ) :
 -(((-391*w+554)+(3*w-2)^2)+(9*w^2-23*w+18))/2=
   -9*w^2+213*w-288 := by ring
end Vacuum36

