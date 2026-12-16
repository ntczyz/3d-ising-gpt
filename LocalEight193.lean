import Mathlib.Data.Nat.Bitwise
/-! One primitive eight-source S = A(δ_O + δ_(O+x+y)).
All 6^8 choices of its incident bonds, searched as two lists of size 6^4.
An endpoint is numbered x+16*y+256*z with O=(4,4,2). The syndrome
uses the two independent layers 1,Z after setting Z + 1/Z = H. -/
namespace LocalEight193
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

def O : Nat := 4+4*16+2*256
def C : Nat := O+17
def h (x : Nat) := (x <<< 1) ^^^ (x >>> 1) ^^^ (x <<< 16) ^^^ (x >>> 16)
def residue (v : Nat) : Nat :=
  let b := 1 <<< (v%256)
  match v/256 with
  | 0 => b ^^^ h (h b) ^^^ (h b <<< 256)
  | 1 => h b ^^^ (b <<< 256)
  | 2 => b
  | 3 => b <<< 256
  | _ => b ^^^ (h b <<< 256)

structure Node where
  sy : Nat
  mask : Nat
  axis : Nat
  parity : Nat
deriving Inhabited
def option (v a : Nat) : Node :=
  ⟨residue v,1 <<< v,a,v/2%2+(if v=O ∨ v=C then 1 else 0)⟩
def choices (v : Nat) : List Node :=
  [1,16,256].bind (fun a => [option (v+a) a,option (v-a) a])
def combine (a b : Node) : Node :=
  ⟨a.sy ^^^ b.sy, a.mask ^^^ b.mask, a.axis+b.axis, a.parity+b.parity⟩
def options : List Nat → List Node
  | [] => [⟨0,0,0,0⟩]
  | v::w => let r := options w; (choices v).bind (fun t => r.map (combine t))
def wt : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,u => if u=0 then 0 else wt n (u &&& (u-1))+1
def key (u : Node) := u.sy % 4093
abbrev Record := Nat × Nat × Nat
def join : Nat → List Node → List Node → List Record
  | 0,a,b => a.bind fun x =>
      (b.filter (fun y => x.sy==y.sy)).map (fun y =>
      let t := combine x y
      (wt 8 t.mask,t.parity%2,t.axis))
  | n+1,a,b =>
    if a.isEmpty || b.isEmpty then []
    else
      let lo := fun l : List Node => l.filter (fun x => !(key x).testBit n)
      let hi := fun l : List Node => l.filter (fun x => (key x).testBit n)
      join n (lo a) (lo b) ++ join n (hi a) (hi b)

def hits := join 12 (options [O-1,O-16,O-256,O+256]) (options [C+1,C+16,C-256,C+256])
def wanted : List Record :=
  [(0,0,2+16*2+256*4),(0,0,4+16*4),
   (6,1,2+16*4+256*2),(6,1,4+16*2+256*2),(6,0,2+16*2+256*4),
   (8,1,8),(8,1,16*8),(8,0,256*8),(8,0,4+16*4),(8,0,2+16*6),(8,0,6+16*2)]

theorem all_choices : hits.length=104 ∧
    wanted.map (fun w => hits.count w) = [64,16,6,6,2,2,2,2,2,1,1] := by decide

#print axioms all_choices
end LocalEight193
